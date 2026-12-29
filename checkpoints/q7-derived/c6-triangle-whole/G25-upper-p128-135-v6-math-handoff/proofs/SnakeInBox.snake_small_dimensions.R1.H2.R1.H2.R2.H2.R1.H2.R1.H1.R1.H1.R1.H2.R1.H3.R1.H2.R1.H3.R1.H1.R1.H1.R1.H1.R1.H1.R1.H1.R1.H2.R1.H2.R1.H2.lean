import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x41a91b286d09a5276222087ba1cc86cc7a71ef07a888521b288121ec877e1b10b042bf3c842bd3c7a1c986c017d05ec17a87761af871e1ae0ac49d20ab89ce0ab09cb0aae1ad1fa417105c07dd05bc7da1f6416d10e44320d683500d2c34a033428109f827b08f822b08a8143050013f else (if page < 2 then 0x1910648191c64119286495684642536464654d046556f445f117959f88f61e486dc3680d9c3660b1d4f586d824c51c5495525010a51fc10851ed47951c010488ce22c888a21787c21e3873a1b5306cc1c307936f48e532c2f350652f4d06b2f1d1b32f2d0602f650732f211dc4b00bd2 else 0x47d91f9594e27d899e2638902226887220c87d61e7874a1ba4211095425d08342657283f317133bacef553b0eef3bc5706899a26288fe22e889621b882e1f4879a1d186e55f82fd8bf82fe4be756e95b456dd6822bb0aeb5508af659c953d5988976260c975539097f25d14e21934645)) else (if page < 4 then 0x79858f57189cdd6c89c356bddd1b6cbdc4e6bf5cce6c65d196f459ce672dbc96fdd8dd6915a4166b59aa659596065c996765898c062f9417506141f5b2d6cc509175650694215b354255b417575b497588a2a280890e22987e21bd89092e14bb52ec4bc567a89fa24159951f759451ed else (if page < 5 then 0x75260c173d9cf5829a10a7229c8981da06f81b606c825206855e15e3829da5d80ed9e6660598080e603180c18fa75513ff4fa544b5155445513544f7c31ff174a5d307499d277b11d3a7b3dd287d01d2f7b15ec9467d19378cdb7b7a2db5e6e0dec16d89e236dcde80778ddb867819dd else 0x5e917a25e717865d8d7595cf972c5c616d45a7968959a960a55354ee4e19248427cfdb3cd0e0b36e8bfd2be49e426207fb1e104670db02cd0948188807201e808a133807e023809a13885be020809202784e617080a21227c65ee07b7e0ce8591ea17ac20b27929e4981fa1077529d51))) else (if page < 9 then (if page < 7 then 0x460117e45b51654555148410d027406d0063fb0f9a3e60f843df0f6a3d7ce9239f0e753950d67351cd3d2e7cb9d2e68b782d94b582d34b402cc0a9429fca77297ca522918a2a28689fb235c8c122e08a5225888921e086b216c6e914e4532147050d13f84ef13844c0125540480b5464 else (if page < 8 then 0x382170736d56711fe547e2b98add2b90fc14aa0ae23ef52a625b8edc256d23d25b4edb46c49663b611af1e087784ce8db41df0db348e077b44e0da91db4172051414205222cd8af978c5ded7785d3d74c5afd6bc5ae16af559956454b150f4f153c24ef93b54eb93974a0926c4991253 else 0x53453e374adfc756482d4176e016302119162d9fef6a4cc32478e06b4368c8a3214c8743790ca803d4d87c8e17585d21738586152851a11b84060ec60e5cec7a55fd073adf9273a1f9171ede3d71b5f7e71e9e3c7cd5c737cd1bc06f61bd77dedbcc674d9ac63898d2631d76a5c80e09)) else (if page < 10 then 0x41050ce2f6129b42716be1989bc201c1fec4660bfc4905d0e743e07f668199519f91a6411cf9d500129f5b25615565c8dd5c116e754c17555c6c04b5df5780500dffd4e7d58b7e3d2a37cc91ac5e817968b322bd8af22bb8ae62b88ade2b68ad62b48ace2b15e3803347119237099243 else (if page < 11 then 0x4bfd7a97ac85ce6100a9b2a748de2079cba58e9f79582c0302b948dc7a19c375e4d77e2fc60b385e5fcb5b3902b45513dd4efcba271ddd12432e0924ef56e2388d5c72faa01b112c0018051cc1491da537212012802d5b07bc0ba531b1cc22fb5e7777f1dfa5dda1783ec5cc77f31ff2 else 0x6e2e00e6a6ded26ca59457d9dbb67acdd7d0745a0467f9d0c6505cbf8415f738499fc87f35fca7089c1f8185c1e64782027312090640da8e8341d130cd5d7964a19027c11f087c19fed69c5a8179e5a265f59e78831dfe364b599b8069a25847579e01a003636212093ec85003051fba)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x7e8d1996445cc04fd5f8080360087901ed762b98af79798b1608599472898a76028d6a57acc4f1dc0ac92508ae0189870e4c2c7f648982a02de82164c743f93220c8f3218d730c8c1fb07e122a0d0d3594d6c3b80f343f343750e543810e10ec040706d01930b5c1ca0bb872f0bd419d else (if page < 14 then 0x384163058a2c97948c1d1586104583560f0b583db766c3dc1e61c46544dd7a6bbdf6d08b96fa261a0de0f495323e7ce99566567050092a146a104959ad2552ecc2fd06093eb515dfdb72041db4ba872d0bc10a107f92eb70a52211cd19f831f8bd64d31d7c682978f7ad9c1c70e5b7e else 0x2a815a270d15d15fc9df481895a9466a1767b69aea430c06a0371ba871d82a34758c7f068cc932980e030864f2e15357363d2421b18a45c12ed1da018bc08138485ae08694b552d8e1418b9cd21c2837e17bc62c162466004888fc8b1a07847090701751a7e01ac2ea154561a01a437c)) else (if page < 16 then 0x42fd0c030d4c6f50ece0c754a06516456d80e702da15fc256016c2dc06e85d710cd0b21ea817616d45fe0c4c295437c2a44fe873815892de6c511a005d541423d1be050f4a975d404ac20e081f71a592e82b20ab35bcc070714418313859a47603a20f50414316c3b63f010bd4655459 else (if page < 17 then 0x3208c2574e0c7d309881a4dc854e1968d043414afd374d0dc6f1041f0e31efd07483ad0e60448176990a31f1c25665864c4359d6024a205f3fbdd6258fd6f856a064b1c8410e4a4122b199d2173adc37b4fcd5a30c4163d05aa0aa7554f3530bc9720bc5fd4044112815bc0730cc8c37 else 0x4a51b045915baf7dc980427fd9895d4581269a1b3020809fe20e57ec5fb59ee5fac6855fbda695eada2c83d57ad53b5fe448750c92bb8af560fdc8b838d2cc1dd958c5970c1f365d1d569fc03a1754d726fb1b365d51be67c156d71628bdc5e2c1212a8c3c32b09d5a07b81c62e04282))) else (if page < 21 then (if page < 19 then 0x597959a5704ece3fa4e964118e952a6463001e8f9c17c969749453dc4e819d701f907e02487a21e3d6d133a93e470e1d0574fd43674912c625795be21f542e712c0ad4ae1c551261a7a125c05557495b145492bf15900ae70c1d175751c3a4f9dc165b188e00db92e64f513e64fa9b03 else (if page < 20 then 0x50985ca18f85d07ac461d0e8c3a44214ba450a063b19480da5b157941e415d502106437d54ca246243a7172c0651075b396cf16fd590145a85dd08a50c95cd447dbd341b03d87501f427f64501580561b56e51922fa5e9783153f96c6dadb60911532f89b3178c1ea5624a17a1c21752 else 0x63e518741f42974da5ae463584845c019fd23d8eab50589056cd5b604dac90a8075d3274b9ea87419cef6bf17494aa53754a75b9c4a4deb54ce13376f2cffb7ad20b46c4807d5e655f15e15ecd0f298ec7e6cbfb51449f65dfcef62a68ba34831e76472c2a9147c1250f883cf4618405)) else (if page < 22 then 0x9643787ed930078e534f716c38564711f42568ee113c581430e407b2ea09680b6c8f32eac97b0a643a10dd855b46fd5f016ad8e64f588074abd8186bc85a5321012024dc3be2560dd807001c12ed94224f812c478210c21cc1fdf60b08fb70510620b94e051dc833308a12d150a4071 else (if page < 23 then 0xb3179a15709d32f183e527e405a1990fea4b5804f4b14624491979f016442d0e0d3f87a4446b0e983a815c85bf46f85cd0e94c43021496401d809816182eb47143e34cf51574b2057c24e10cd70a1344103039e16145a401e183215e839d0c1cc050f091230e102e342ede0a2519b59 else 0x22ce4ad4bd456755d674f93c4455804457c978410a842e)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce14ee1ce873a1ce873a1ce873a1ce873a1ce186a1ce873a1ce873a1ce8738079292d8f9873a1ce8739051873a1ce00c61ce873a1ce873a1ce8738b74873a1ce8738fed55856a787395f40005f6581c9b61015e07581d1f26 else (if page < 2 then 0x873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce8739556873a1ce873a1ce873a1ce873a1ce873a1ce87394f7461d3dd873a1ce46121ce873a1ce873a1ce873a1ce873a1ce873a1ce87393db873a1ce873a1ce873a1ce873a1ce873a1ce718e1ce8739b4f873a1ce else 0x873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce8739235873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce)) else (if page < 4 then 0x873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce01e21ce873a1ce873a1ce873a1ce873a1ce873a1ce else (if page < 5 then 0x873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce else 0x873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce))) else (if page < 9 then (if page < 7 then 0x873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce else (if page < 8 then 0x873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce else 0x873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce)) else (if page < 10 then 0x873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce else (if page < 11 then 0x873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce else 0x873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce else (if page < 14 then 0x873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce else 0x873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce)) else (if page < 16 then 0x873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce else (if page < 17 then 0x873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce else 0x873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce))) else (if page < 21 then (if page < 19 then 0x873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce else (if page < 20 then 0x873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce else 0x873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce)) else (if page < 22 then 0x873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce else (if page < 23 then 0x873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce else 0x873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce873a1ce)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x8203f01d80be080fc0760379d8446740ba01f00f0076032015006bd80ec05601b9b84be6e11f9b84666e1119b02d807c03801b80c804c0169b02d80ec03e01c00dc0640169b02d80ec03801b80c804c0169784b65e1119684a65a11f9684765a111d603b015802fb01780ac017ac07602d015f602d015802fb01780b40572908cca4223b80bc04e007dc052027003de029013801e3e11d8f84463a1198e8446d80ec03600bb603b00f806fb00f806c0176c07601d00df601d00d802fb00f8074037f00e806c01719088d701b807c02f5c03e017003ee01f00b801eb80dc032017ae01900b801eb807c032017dc03e01900bfc032017003cf017804401f3c03e011007cd016807401b3405a011006cd00e804401b6807402200de804401a0059a02d006802ed00e80340173402200d005c9014806401324032011004d20190088026900c802400f48044012007c8044012007,0xa900a620a340a1e09ba098c09760960094a093408d0086c080807f207dc07c607b0079a07840756072906fb06ce06a1068b06750648061b05ee05d805c205ac05960568053a050d04df04b2048504590443041503e703ba038c035e0330030302d702a9027b024d021f01f101c40198016a013d010f00e100b300860059002c0000) else (if page < 2 then (0x610288124023c40a204d008e102881340234409a049008f1028813c023840a204f008f1030814409f4409e049008e1028813c0934409e04d008e1028813c09b9e06f027803f3c0de05f027e7813c09600fbe04f025803f7817c0a204fa685069a11da684476813408a00dba04d02280368813408a00d9e04d025802ed813c09a04ba484474812408a009d205902481173813c092047ae04f024811f140ca045002e281940aa045c5026811400b8a0650268117140aa04d022e281540920459a04902280168213ba084de8212fa084b68211fa0847682119a084468008002080f80780380180082800c002080f80780380180082800c0040010407803801800830410204101fc0810407e039c102080fc07bfc07e03700fff01f80dc05ffc07e03b00fff01f80ec05ff80ec05e01ffe03f01d80dff01d80dc03ff80ec06e02ffe04101f807ff810407e02f8203f017807ff810407e037fe04101f80ee080fc07601f,0xb0b0add0aaf0a810a530a2509f709c9099b096d093f091108e208b3088408560828081207fc07e607b8078a075c072e070006ea06bc068e06600632060305d405a505760547051804ea04d404be04a80492047c04660450043a03d60372030e02df02b002810253022501f701c9019c016e0141011400e600b8008a005c002e0000) else (0xf207703380dff81e40ee037fe07903b815ee2161b8853ee214db88506e212fb884b6e2129b8847ee211db88466e2111fe06f02780bff81bc0ce02ffe06f03580bf881bc09e02ffe07103780be040fa071036f1036813405b0207903881a7881a4092029f207103480a7c81c40d2049e206903280a7881a40ce029f2071034819ec214fb08536c2141b084dec212fb084b6c2129b0847ec211db08466c2111c205d02c8147f817c0ae01ffe05f02d807ff81840be01fc205f027807ff81840be04fc205f02b813f0817c0b604f8103e81840bbf40ba04d00ee102e813403bf40c205d026e102e816c03bf40c205d02de102e816c09b020790308167c8164092019f206102c806708164092019f206102c8127c81640ae019b20570248067081640ae049e2061028804788144092011,0x9740946091808ea08d408be08a80892087c08660850083a0824080e07f807ca079c076e0740071206e306b506860658062a05fc05ce05a00572055c05460530051a050404ee04d804c204ac049604800452042403f603c8039a036c033e031002e102b302850257022901fb01cd019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0x2ec15e0ad055db82bc14e087e10608284133c20c105082778414209d048e0828413a099a104e8264123c20c1050827f8414209f048e0828413e099a104f8264123820a104f82768413e09d048e082fc14209fdd050827412b7609f04d822e7c13a09b045d0826412e095b704f826412f3e09904b821ec415a091046d6827412208dad04e82341175a091046822ec4152091044d08264122089c90548264113920a9048822724132091044e4824411208799048822410f020710308106040f2061020c081e40e20418103c81c40c30207d0388186040fa079020c081f40f20718103f81840830207f0388106040fe071030c081fc0f20418103f81e40c30207f03c81c6040fe07d030c081fc0fa071bf85c6fe161bf8506fe12fbf847efe111be8507f81ec0b603bfe07b03580efe81ec0d603bfe07d03d80eff81f40f605bbc8586f2141f20770348167f81dc0ce037fe077033815fc81dc0ae037,0xad60aa70a780a490a1a09eb09bc098d095e092f090008d108a208730844081507e607b707880759072a06fb06cc069d066e063f061005e105b205830554052504f604c704980469043a040b03dc03ad037e034f032002f102c202930264024e02380222020c01f601e001ca019c016e0140011200e400ce00b8008a005c002e0000) else (if page < 5 then (0xe106f833c13ffe0e106f833ff41ba0cd04ef0837419a09dfd070837419b0107c83841b3f20d90648267841b20c904cfc83841b20c9f10708344193e20d10678327841a20cf064f0834419e0cdd10678334193bc0d0067832818c08e0276f833c18e04ffd076837419bba0cd06282377419a0cb062e7833419608be90648314113b20c90628227a41b20c9062f4832418e0c5d9064831c18b9e0c9063821e000c105f02f01700b00504001820be05e02e01600408003041780b80580280081820b90588106020c105f81070417e0a1020e082fc162041c105f82e4083820bf05c82c6020ff06082fffc17e0af04fff82fc16e09fbf05b82bc13f7e0bb057827efc1760b7057ff830417e09fff06082fc15f820bf057827ffc1820bf05be082fc16e09fc105f82dc15f820bf05d82bfd817c0b805b82c814c036f605f02e016e0b204b00dbc41820b1054f882c415a091f106082c415b620ad0548247c41620af048f883041620afb105782a4123820b105782a6c415e0ad048e082c415e0adef05882bc14fda0b10568296ec15e0ab045d782b415608b,0xcb00c810c520c230bf40bc50b950b660b370b080ad90aaa0a7b0a4c0a1d09c709980969093a090b08dc08ad087e084f082007f107c2076b071406bd068e065e062f060005d105a205720543051404e504b604870458042903fa03cb039c036d033e02e8029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x202081ff03ffe81f7e40f3e6073f1038f781bfb40dbd2069e1030ef817f740bbb2059d1028e68137240937e03fb901cd780beb405b5602ba7013d280967c03f3a01d9b00dcc80665c02f2a0158f007c680362c0171200987003c041e20e1060c041f20e1060c041f20f1060c041f20f1070c041fa0e1060c041fa0f1060c041fa0f9060c041fa0f9070c041fa0f9078c041fe0e1060c041fe0f1060c041fe0f9060c041fe0f9070c041fe0f9078c041fe0fd060c041fa0ed06ef883bc1da0b1ff077833c15fe20ef06782bffc1e20ef067c041fa0f1076fe83b419a0adfd07883b415bfa0f10768337e41d20c9054f883a41920a9f907883a4193c20df06e8367fc1be0cf04fff83841be09f,0x85e08480833081e080907f407df07ca07b507a0078b07760761074c07370722070d06f806e306ce06b906a4068f067a06650650063b0626061105fc05e705d205bd05a8059305630533050304d304a304730443041303e303b303830353032302f302c3029302640235020601d701a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x1f80f305b01f006df00f305b01e006de60ce05b013806de60cc05b013006de60c005b010006de60ba05b00e806df80f305701f005de60ce057013805de60cc057013005de60c0057010005de60b605700d805dfc0f305601f8059f80f305601f0059e60ce0560138059e60cc0560130059e60c00560100059e60ba05600e8059f80f305401f0051e60ce0540138051e60cc0540130051e60ba05400e8051f00f303c008fcc180040011f982e8074023fe07982780fc01efc07982780f801ef807982780f001ef3066027809801ef3060027808001ef305d027807401ef305b027806c01ef3057027805c01ef3056027805801ef807982700f001cf3067027009c01cf3066027009801cf3060027008001cf305d027007401cf305b027006c01cf3056027005801cf3054027005001cf304f027003c01cf807982600f0018f3067026009c018f30660260098018f30600260080018f305d0260074018f305b026006c018f3057026005c018f30560260058018f30540260050018f30600100027e60ce0480138021e60cc0480130021e60c00480100021e60ba04800e8021e60ae04800b8021e60ac04800b0021e60a804800a0021e609e0480078021e609804800600219e0c5060813c08a041e283138a044,0xe8d0e510e150dd90d9d0d610d250ce90cad0c710c350bf90bbd0b810b450b090acd0a910a550a1909dd09a109720943091408d8089c0860082407e807ac0770073406f806bc06800644060805cc05900554051804dc04a00464042803ec03b00374033802fc02c002910255021901dd01a10165012900ed00b10075002c00160000) else (if page < 8 then (0x69033809fb81a40cf9408a025be05d02ddf02b805ee815408bf407a01df405a01d8203d00ec101e80b7e80f4077e80ec03be80ec05b0407a03bf203900cf901c80a790148067c81040730407201982039014f901c80df901b8067901b80a6080e406fd402b28057a80f7d012f2015e404be80e7300af6037019da029012f40320159c02e0079c012007b802400f6007ed4757d846affe07e03cc0fc07cfe07c03cc0fc078fc07c03cc0f8078fe07983c00fc070fc07983c00f8070fe07983800fc060fc07983800f8060f807983800f0060f307803800e0060fc07983380f804ef807983380f004efc07983300f804cf3067033009c04cfe07983000fc040fc07983000f8040f807983000f0040f307803000e0040f307003000c0040f30660300098040f807982e80f003af306702e809c03af306602e809803af306002e808003a,0xa0f09ee09cd09ac098b096a09490928090808e708c608a50885086508440823080207e207c107a0077f075e073e071e06fd06e906d606c206af069c06890676066306430623060405e405c405a50594057c0564052804ec04b00474043803fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (0xf30640122000c105682a4140040ff079833c15e09ffd07983b01b80bcf307703781a00cf065032009d10038813405e02000880380194004001c408203e01e00e00400118003e41e60d8060d000e206102080f80780290107982e016e0af04b00db981ac0c8063821a000ff07983b817ddc0be05802bc14c08ea0030010004101f00c00419e0c105b813c06fc50668326e007903881b80d006102800c2c008003081780b80500105800c205e02e01600a0020b001e40e206102f01600a0020b802000e206c03401400617004001c40dc06c0278134061c20de06e03601a00c1e28134093e60b3fb079fb83cfd41e7e60ebf3073f98397cc1b7e60d7f306af203501980c80628213f417a09dfd05e82b7f41820bdc105e8277f417a0bbbd05d82770417a0bbf905c8267e41720a9b90548267e41820b9c105c8267041720a9f905c82dee416e099c105c82dfd01780b805902901297a095b904ade82e674132095cb04d822e6c11a08ba704b821e9c11e0878b043fd03c81d7d81bc0d7bc0ce027,0xc000bde0b940b580b1c0ab90a5509e409a7094308fa08be0881083807e107a50782071e06c70670060c05b50551050804e504d004bb04a60491047c04670452043d0428041303ca03a8038603640342032002fe02dc02ba0298027602540232021001ee01cc01aa0161014c01370122010000de00bc009a00780063004200210000))) else (if page < 10 then (0xf806d03581a80ae03c00bae008003881b80d004d0185f810007f03e81b80bc03b00ff982f81780bb05500ebab1c5c1d40e603881bc05f00079838017c09e03f0183f81e40e407103701a00c805e02a014007c03b0180088025e60bc05c029012955010804f00f803c009fe0f3078837817de60be05c02dc13c09801b70236183cc0c205f00ffc03cc13004101cc001fe0f307002f813dc00df06d035819c09eea06d03381980cbea06d033019608ada05d027813608aaf81c80b405602a004b1b17e416c036c6c5f905700bafd174415802ccbc63506001032f18d417403ae046ed07001836d1abc1ac0d402b0153581a1c19c04eb5057f04c0063961c5c1cc066e2c6ed0720193581a1c19804ceac74107801c3ab1cb41d406aaa808a0420028009da41fc0f803f01e3b583e00f1c506701038a0ce06071409c040e2830009dc405d710075c405b71006ddac1fc07eed60fc03e7683a0eb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da62bff6907f03f00fc07caa808604200180097e04001fc0fa06e02f00ec06f7009f04e826412c088dc0608274134099f807982d8082039,0xd640d0e0cb70c530c0a0bb10b5a0a9d0a610a1509d90983093708fb08b10868082c07f007b4076a0738070606d406a20670063e05f205c0058e055c052a04f804c604940455041603f103ce03ab03880365034f03390323030d02e802c302ab0293027b0263024b0233021b020301eb01d301bb01a30164012500c10078003c0000) else (if page < 11 then (0xe282ec077900a804c022410c0848003f41e60f1056d000f207102080ec03e011f107203501a20cf0628212e803cc13801cb4c09c00e5a604c0062d4027013001c00c79833019609be283e01e607802ac001f20f307402e3cc1c006002d01580a95500140060024e01e8076e803cc130018f107603a01a00cf05782b7cc1780b70520274133dac2000f306682ec0f9dac2000f306483040f1abc1e607f02f815003ffc0e006f83681ac0ced620f3fd07983b01c20bced60f306782f8102071030f141e60ae02a80bbcc1800be05782a4080036f306702780810107f83f41e607802079833813c01e8003e41e60e105b8267f81e60ce04f5c010007f03881b009e04d0187e03cc1e00ed0664001e60e106002e013207802070307981fc0e206f0325f8079830417009401600a38183cc0fe06f032013f811b0c1e605f027807ffc1e60ee06f0307cc19c0ae048007c01fe60c1048fc83cc1d00d8060ff83f41e60e00608273e01e60b604c00e7cc1da0c5054029411bf20f30708304133f20f30708360183fa0f30708334183abc1e607f02f815009fe20ec07403841a00c10585d0079827803d6004001840bc05c02481140410007e83cc1c00c104e6af07981840be05400fc001fa0f307803141780ac8003e41e60f006082a2000f907983c01700a8ed610106081f00f1c08d5e0f3b802000e206e027813406002df3070037419809c8003f41e60ec05e7101820bf,0x10781055100c0fcf0f780f220ef00ecb0ea60e670e380dfb0dbe0d750d430d220cf00c9a0c510c050bb90b6d0b240b0c0ad00a770a3a09e409b5096b093c08f208c3085f082307bf0773071a06ce0682064605fd05db059f0556051a04d104950459041d03d1037b034902e5029b024f01f801ae016401250100009c006000230000) else (0x4001e20ec06782bc123fe0f3078837819e0c1ee06082ec15e0ad0474001fe0f3067830415f00070837819a09d048f883241700ad0548222000f907b03d01920b8dc05e028013a09a04a7f030017e0ba05b02ba000e106f03701a00a08c016004001900b0023701780a004e8250119780a004e826812808cfe06002fc1740ae04f7402e01600a90530223f01800bd05d02b01390007c83d81e80e806c4001f20f607a03601710007f83e81ec0ee06f7e83e81e80ec06e02f2000fd07d03d01d80bc8003f41f40f406e02f3e01c00d906b0350131f00d906b0350190098f807003641ac0d40647003641ac0d40640262e014009904b02501112803400c00520260047e03741b40d40660273f01c00dd06d0350199a00b00488238118088be05802bc1540a60474001e20ee07603a01a1fc0e006f83681ac09e9601b006002d0150032000e106e03601a00a0d805c028013209604468028012208e0460222000f107603a01a00b08003c41dc0ec06802c2000f107703a01a00b08003fc1f40f606f02fb7814009f04d025811dbc0be050027c13408efc07683a81c80cc0567602f01600ad05502333015809c0480234109e00ed07503901980acff07983c41c20cf8003fc1e60cf05f6c030413a0990447502e81580ab0457e83e81f20dc060f6030415a0a90464001fa0fa0760373b584001f40f607703780fd55003e0110078012aa071422008402800b404001100600200092c02680f006002d01500938a0b701bdc00e206b034014009e030016db024006c010a001fc0c204101e00e006002f0104001fa0fa07a033418a0bc,0x1263121911d01187113d10f310aa106010170fce0f840f3a0ef10ea80e5f0e160dcd0d830d390cef0ca60c5c0c120bc90b800b370aee0aa50a5b0a1209c90980093708ed08a4085a081007c7077e073406ea06a00656060d05c4057b053204e904a00464042703eb03af0373033702fa02a1026201d5017e015b00f700c800570000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x4001fa0fa07c8334177e60be05b827c132036f106682b412208e0444001fa0f307002ec1390006082ec15e0a90204001fa0fa07602e7f41e60f10668306000f90798324183f20f30788304153fe0f3078830415fcc0ae054029c10dcc0b6054029c10dd40ba05702b0157cc0b6057029c10dc80ac0540294109b40ba04e026c115b40ba04f0270137ac0b604c025c10da809c04c0254109550108023e2033c09f0007903b01d00c205e02c0140070020ba04001e808203e01d80c004001a00ad80100071030817809a02000ed8010006102f013c09202000cce817407f02d80f807603200ed000fe06102080f006e030008c60092038010006402c014be02000fa07a02a81140797804001e40e805701c005ef008003c81d00be05701c4700b803c010007402800baf01f80be05a02b013803d4803401600a00490230022f808003e81e80e805c01e4b80dc03e01800bc04c00eb002000c205e02c01400416004001840bc05c02c0082c008003081700b00500104a00d003801800a404c0249600f006002d01500900192803400e006002901200225003801800a404c0240045e010007903a01a00b0038a601b00b805002681280197e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e010007c02c00e8f017807c02000f806801d2e03700c005e02a013003ae007103701b00d00500185c010007103701b00d0030b802000e206e03401400617004001c40dc06c02800c23c03e010007c0340160074b80dc03e01800bc05400e880140060020008803801110018008002200e006002220050018008002200e00646007002000c80580280088e00f004001d00d00500191c02e00f004001d00d00523805c01e008003a0140064400a00300100044018008,0x141f13d5138c134312f912af1272123611f911bd11811145110910cd1091105510190fdd0fa10f650f400f1d0ea00e230dbf0d5b0cf70c930c3c0be50b8e0b370ae00a890a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (if page < 14 then (0x22004f02280c005a02000880162004f02480c0040011003c400a004f01800a4040011003f6a381c001f20f307882a6800c003f810407803801800823c05e02780f804001f00b0046000f907983a01b1da80e406a03301900b405602a70207981680ac0548003081780b8050018008002200e0064780b604f01f00ec04001f00778832416e0af05482923c06102d80f807602000f803a3c05e01f00ec04001f00e805b881000608274133ab81c20d10270133f41c20de06c0340141c20cf05f027c12c091fd07c83d81c20d805c5f807883601a00c90630064022009d5c1c5032ed807981e40b2019dd80da06b03535784781e605e02a00f806e01f00e806c01dab819804cbf00ac0165f805400a357033809db6c1b405acb80c002065c05d00eb1a02d806d8d015c02edb20e006d01800b59781800ba02000eb8817e08f02000fe057010007e3803c01000740340190064d816c07601f00e006e032003c001820be0580280081c40608107fc1f40f607703841820be8003841bc0d006483041331802c00dc04001f00c8022f808003e81e40d806b01dc7009a03c01000740340148e017007801f00e805001940060020008203b01b80c25003701800b40520260045f010007d03a01c40d603bf306c030416c09e04e8266f008003c81d80e804901c4700b803b010007c03a014f306783141600a00488232c007f03881840b004f0105f80fe07d038813c07601fbf01fc0ec071030813c07df20e106f03701a00a0e106682f013a09904676b079833415a09d03e4001fe0f307802f815d0007c83cc1c00b804c6c03241820a904e8266000f1077033415a091,0x12c61262120b11a7118f115210ee108a104d0fe70fa80f2b0ec70e7e0e1a0db60d790d3a0cf10ca80c5f0bec0bc70b880b560ac90aa40a7f0a5a0a350a1009eb09c609a1097c093d08fe089a084307df07950772071c06c5066e061705c00569051204bb0464040e03b70360030a02b3025c020501bc0173012700dd0093004a0000) else (0x38a0fd07983301900b800e7983c0198061028813ff41e60cd062828013a099eac71707503980e206f027ee03301780ac05002741280900427141e60be05c02dc15c0a88003e41e60e807003238103cc0c205f02a013ffc1e60b704f826406dc5838a0f3ff07c83cc1c20cf057f0833417809d04a0246e007103701b00d004f02480c3cc15c04f008803c0091801c00800320160088017880f9048fe83e41e60e105b82663803b016808003a019005df810007f038819c0bc03e01bd8010007103081700b604f0105001c00c004001900b005002200e0047100fe07d01065e0e2030013804000e6362e882b8150037013d540138034014009c680ae05600ec0575f8120010eac71707981fc0e206fc680c105880b80595500520110050026e008003881b80ce0490180046aa04400a004901800b404001f008f1022208003f81840b602000fe682f01600ad0550292e008003f81c40d804f0180046aa0538220084037017809e04d02280c004001100263406682ec05c02c014554088013c0920300100074023550032011005002758197438a04c0246ae0e281300918d01d80bb01700b00517004001f40e206e02680c0023fc0fc078038419e0cd060027c13b55002755022005002680c0040019008803a5806c02680f006002d0120046e008003f81c40d604d0180046aa044009e04d0180080032011e406002f81680ac054027007802555009a011006801a3807d02d80ec04001d00cf3e376fc83cc1e20e1064df810007f03701ac0bc03b01bdf810007f03e81b80bc03b017d54088014009a02f0148080023c20de05f027c13a09a047554027804401e004aa8110028013c08a03001000440191802c012407002000c8050023abc1b40d606a01fc0c205f02a554017804401e00488013c092030010006402200e,0x14b2145b141213bc136312f3129c1252120611bd1198114f110610a2105910020fdf0f960f3f0edb0e770dfb0dcb0d7f0d330cf40cb50c900c440c050bc60b620aef0a8b0a4209de093708eb08850846080707d50789072506b5069d062a05c6056204fc048d044e03f703df03a3033f02db0275021f01e0016d010900a300640000))) else (if page < 16 then (0x17004001c40ca05002280c2e008003881b80ca0450185fc10007103701840bc04902280c00416004001840aa0500228083b81a00cf065031818208e020e3405b02b815002780030417c0b805682a41410007f83f01c20da06c035019e0cc064ee02780f806e02f01680a4032011e060ea07303900d4066032504100071037012408a030010004401d780b803e01e008003e01d00d0038019780b004f02480f806e01f00c8046aa04a0070030014809804801100555409701b807c02f01680a401c004dc03e01d80c005e02d0120038019780b003e010007c0320160070022aa044009e04901800b4040011aa81100278114060020008803fe81d00e206e03081340780309b02d808203b01b809802d2801b80c005202400c801e5806c01800b404801d008cb00d804d01e00b40520118e017007602000f80740191c01d808003a014008802ee007d03881b80d005001847009a03b010007403200bf9078830417c0bc05781023807d02680b404001d00a4780c204f01f007c02c011be02000fa074030816c077fa0cd0500274134091f305f02dc15e0a901b4600ae049010006400f7803e81e40ec058020c600b003700f8074033920c50608274132096f306082dc13e099020dd007e02700f801ce7e0fe07801f80e174813809000e0042e9027813001e00c5d204e0260038018f106482b4152099f90708274132088fd07d03c41c20cdfd07983c41c20cde06023f207103601840a004101f00f0052020aa8110042014009e04501800800220088003f81c40ce05e02800f806002f0074001e40e806803081780b005001c00825811c01800b405402000e80680237e03f81e40e206e02f00f806f2e037010407c02f015004401d1e02f00f807602000f807401d2e03881ac07c03b01800bc01df40e8071030817809a03c0104780bc03b010007c02c00ebe02000fa07903580ec05b7004001c40dc06c02481140618d01ec0be05c02c812c036e283e41e6041,0x1669161215bb153d14e61483144413ed136f130012a7122911ad113e10cb10580fe90f7a0f140eae0e4c0df50d9e0d470cf00c990c420beb0b940b3e0ae70a900a3909f009a7095d091308c90880083707f807b9077a073b06fc06c006840648060c05f4057804f8047b03fe038d032902c5026101fd019b014400ed008900300000) else (if page < 17 then (0xb002000c205e02a8140041e40c205e02c014008203e01e00c0041fe0f3077033c17c09fd6065d0e2858010006102f016009e020a001e40c204101f00f0060020ba00dc0608230038018c680ae04f010407f740120010fe07e03e4180011ba05a70115d22d4808ae9169c13c02200f5f809402a013009003c81c4060026b802000e206e0328140061e80c105c02c815a0a904a65c09702e815c0ac03700f806000e88013c09a030010007402200eff07e83c41d00d006782c23007903080800320160045e02e00f807602000f807402800e88018409a030016808002200ec6c0b6057024006c01f007d000fe07102080f807803801000474019e0af0568244118088b002000c205c02c013c0419a0c50608274134099df05d027813608ad5c1c5028813c023ab838a17004001c40dc06c02780c38810006082835704600c205500f806758197438a0cc06463406082fc06c02e8003841bc0dc0648314141ab838a055d6065d0e2819758197438a071028813f58197438a05102780463005802480a404001900a6b032e871400bf40be05d82a813403abc02000fa0790340160071c0c2fc17c0bc03900fe07d03c81c80c805e02a010407c0220095f82f008003f81e40e806702f00f80712c028813408a03c01800b405310038814005202000c804401d0006082f815a0a90206b032e87140c2051027c700b802000e8068019ac0cba1c502ac600b003801000640280078003f41f40ec0708337fc1fa0c105f02e01600a0cb80ba05702b00577104001e40d005802080f8060020f207403401840bc0500208067601700a004d02200f004001d00a0032fc07101e60bdd5c1c5002ce817406f03580f807803b0194600b00490208074032011aa804f017803c0092c03600f006002d0148032fe08003881b80c205e0268114060020,0x14d4147d140113b8133812d412881249122411e811c3119e115f10ec1095103f0fcc0f680f120ebb0e4c0de80d8f0d1e0cc80c710c280bec0bad0b3a0b0a0abe0a7f0a4009e909c40992094608fa08a30871082807d107030685062105bd0573052704dd04ab0454040a03b40375030402a2022601f401cf016b011400d5007e0000) else (0x1e60c105f02ec13403ad6065d0e2833c1600a004c82476d07141ac0d4032815b601920a90500264129f20f607a03c41b00b8f1077034017c0af05002441097402000c105f02e016001e00e6c02e014009904a0234115abc1e00da06b03500e1bc0cf05f02ec14009f04c82134015a0a9050024411dc20cd05682a413e091ba00c105080700317401820a100f0072e8030414201e00c57827c11e084cf04f823c109a00cd054828012208e04667824411e084afc5550096782bc11e084d006682c01520a0048823a2810c084fd07d03b01b80b00568233b584001fe0fa07c03b81cc0de06b67032815c0aa04f026812008c0430213b583f41ec0c103881a40930007f83d81dc0d606a02faf008003c81940b004501c5c0100071035813c09a030b002000c205e02c014003bc08d866ae0e283681ac06102e816403bf20f107483501980c50424001f20f40788324133b0838a0d4ba011c04f027013005c02080eee9027813809800f0057880ff079830409dc081e607903081680b3f40c205e02c014008203e01c00c0041970c6812c05d02b815806c02080f00497e03f81e80f206102f00f806fbc0b7050027c13408eaa811002800c00400170088020009ac0cba5540e2844009e03001480800230007103701a00a003801800a404c024e283d81700b7059029812d00070836019e09f048f0307801c3f81e60e005f028013e09a04b7e83c41dc0e806802c38181c80d40660326ae2aa071422004f0180080032011e200fc03fcfc2020e106081f80f955008a01d008803400d1c02a811407602000f80763c05e01b80bc04001f00c803be81e40e206102480e004001dff07083601a00cf06082822208003c81c409202000c8023581974aa81c5088013c0600200088023cc1e009e04801840a201e9d02e807c03c01d80c801a00b,0x14dd1494142e13e21399135012ed1287123111e51182113910f010b11072103310040fd50f7f0f500f2b0efc0ea60e840e2e0dbb0d3e0ce50c8e0c370be00b890b090ab30a690a4409de099209550909088d080d07a9076006ed066d05f00599054f052a04c7047e043f03cc03a9035d031102ba025601f4019e013a00ba00640000)))) else (if page < 21 then (if page < 19 then (0x35783cc1c007902d01678a0f9079813b8183cc0e206f032013ef012804001e40ce03701800a71a03cc1820a601b00bad383cc150028b4e0f305700bb880fe07e03cc150028e203f81f80f304e0072e008003881b00d00610180047880f3060027008001f00c80440095541e60ac0165540e204b025002d014809802397438a0f306001840bfe60c005f027c13a04001d7983801800b704f0102c00f306002e00c205e02e0140081c407d02f015e09d045d540e283cc16e09904201b80c205002780f806002f00f8044009c0c1e606f032013c05fabcaa80f302a007c03601900b80138a11e079838018009d020007c02d0007903401840bc050010006402ddac1e60cf05f02040f2061f3010c001e20c105e02a4140040f305682a413a099ff07e83cc1c209dff079838419e0c104ffe03e01e60f00408107fc1e60e106702f815c09fe283cc1780b104e824411a07f02000ef8a0f305e02e816209f04e826c12208903f810005a019e283cc1c007f02f813fcc17c0ba04f80e806c018f807982f013a08103f81072e87142000fd079833c1780b7050027c133c0caa80f306f02e816c0a004f827011c08404001fc0f206e03201780760370027030bf03cc10007f03c81b80c805e01f00ef8a0f306082dc13e099e283cc1c20c1057028013e09804801fc08003b00c8043cc1bc0be05d02d814009f04e026011dc507983841820a004f82400fe04001d80d803a01900875638115f81e60de05b028013e08e03f81e40a805002780f807603700c8038009d58e2e0f303f81bc09fc081e607f02f815009fab8c680f3070830413e09d02000db5718d01e60e1060827c13a07f02000fc077974ba20f3070830417c0a004f827013007f02000ec038019008d5409b033c1920b6047022010807f03c80ec06e004f3070831418209f04e8267f41c20d8067832414009fe283f81e60f0037813f841920c105482741330006082f01700af05001038a10007c03841a80d0066828013a098d5e0f30700182e803701b40c105d02b413c09d00c65c0e283f81e60e1056828013c09d03f818008002900c004401ddac2f80fc07c01fc0b803b8003f41e60c105682741320408003c41820b80568280081fa0e106082e01600a002065d0e283cc19e0cc0568280132091,0x19f619aa197a192e18ca187e184c181a17d01786172216b1167f161915cd1577152e14bd147313a5135912e61275120511ac11971140110410c8107f10360fe00f620eb00e660e100dba0d2d0c2b0b9e0b540aa20a2509730871082507d9076606d9060b0564050e04b8046e042503ce0350031e02ab01dd0184012000c900730000) else (if page < 20 then (0x3f81e60ad04081e4083c50a083cc15c05e02780f805c01f008f142820fc07982780f804f01f0046aa05041e6061027811407c01f008ff83f41e60f1056e5d2aa07142200f302780b402397438a110079813c09002d008803b5707142200f3027812005a01100775638b83cc0de04f017da7079827803dcfc1fc0fc04081e40832c079833016c0ac05401b0078036008dc01e60cc05402000f207103701b002310079811402200e002dd02aa83cc1c0060aaa0fc07981f2000f207603081780a002000c805b2e87142e00f303f81e40e204faa817f07981b80bc04f0268114022004cba5540e285c41e607f038818409e049008fc83cc1c20c906082e3b587101fc0fc01063407982f817008701b55408f83cc0dc05001f00bc02200ed5c5f80e283cc18206e030813c07c037017807c023c0caa812e07981b80c803e01b80bc01c004aa81c509703cc0b405602a013c07c037017803bcc1e20cf06282a4140091f3078833c18a0ad05002472e87141e606a0337141e606a03301680adc40a003cc083abcba0555079f0307981c40de064017fc03cc1e00bc04e820408397438a17007982000f2071037013fcc063e60c1050827c12bdac1e60f1067830407e03b017f141f80f807983c41820b805601e40dc050027810007c03b016007401dfe0f3078833c18209fff07983c419e0c105bff83cc1e20cf06082fbcc19809e04e026012004f01f00ec06e010d6065d0e281c40c2051e040f303f81840be054cba1c50b003f41e60e006082000bc04ff306082dc15e09601b6c307f03cc0be04f00ffe83cc1e20c1056ff83f41e60ee070833ffc1e60cf06002dc15e040f3067831416009f04e82478a0fe07e03e41e60c004878833c17c0b00578298109e60c005782a413e04001b6af079817c0a804f00ff9838419e0c505802a413e091ff07e83cc1e20cf06282c0153fa0f3078837015be6085e800f3d5e0f3009dd02aa83cc1e0070,0x161a15d1155314e2146f143313cd135a12e7129b1269121d119f112110d7109810660ff60f900f100e830e3a0dfb0daf0d3c0c950c080b6e0b180ac20a830a390a0909d7098b093508c208ad0871080b072506dc0693064a05c00574052804a8045f041303d7038e033802e2028b023501df0193013000cd0091007c0064003f0000) else (0x7141e60c105b82bc10fec0b7057827c10e036f307801bc0c804f017f1023c01f00c8044017e60e006002dc08003ff90798384132094048dc027c13a099048821f841820a100f0060021c0c1e607d03881b40cdfa0f105682a812208c8e017007601f00e80665004901b80bc05a029be01f40f206c02e01063006102480a403a019e106e036019e09f048fe83341780ad0548247cc1c00b6030010407f1c030816c07601d00cf101fa0f30708307880f305e02e013fc507982ec16e09ffd07983c41c20ad8003f41e60e104efe83cc1c20c104efe833413a099048f3f07c03c00f0070c0056027007a03bba05b02b808203ff305f02ec15a03af3068833c18a091f305e02ec13403ac680f305d82bbf01e604101ef982b008203df304e026012be60ae01d00bbcc1760ae8003fc1e60f006f033be41e60e10640264123550220084028012406002f0100074022004d5e0f306082ec0fb7007c83cc17007d03881b80d8050f305d81e7fc1e60de06782f815f1e02f00dc04001f00d003bcc17c0b7057826410ffa0f30788304177b0c1fc0f3030817c03fe60bb020fe03cc17609b03e00780395541f00f303c7c83cc17009903881a40535541e609c00e555079827803dc0c2fc1780b803cc1e007f03c81d80d803e01d80e2000fd07983c01760aca003cc0fe07902080f006f2c08e03cc05a02a00e8068017c507f03cc1e20af05602040fc07902080438a0f3056027010004f02080f807002c008801a3c0f305f02f01760b702f00e806c01f0077982000bc04101f00f007001f00d003bd817c0b7053027c10e0369701fc09e03e01800bc05400e,0x12a7125d121411cb1181113810ef10a6105d10110fc80f7e0f340eea0ea00e570e0e0dc50d7b0d3e0d010cc40c880c4b0c0f0bd30b940b580b1c0ae00aa40a680a360a0709d809a9097a0958090e08c5083807f907880766071d06c6067d064105f505d3057d054b04f504c3049103ea03a0034902e5025a01c2013700ba00640000))) else (if page < 22 then (0xaa811801800a404c02000c805802800adc05001f00dc05e029010006402200ee203cc1dc0de068033c1920be05e5d02aa85001e60cf03c810407c03ce203cc1dc0de06782f81780b8054e5d0e285f81e608003f81f409e03ec9062830417e0b705682a4140099bc05c02680f807601f00e804401de60f1067833015e0ac0540244111abc2f00f304001fc0f206102f80df5783cc19e079024810406002900cf9834018c09904881c40d2040014c001e60c1050027c0e00400170043f41e60e1067831418209f04c8213c81c40dc06102f014009203001055408801c409204100f8064022004ba010007f83e41dc0e406a02f803dc50a082d80f205702080ec06e019bc05c01f00ec04001f00e8038019ac0cba1c502f00ec06e01f00e80678817e08f01fc0e205e013808003fabc2c00f304001f40c205e02800677014007c03001780b4040011005ec02680f807602f016809802200ef205002480dc06001f00c804401d2808c00c0052026010006402c011bf02000fe07902f016c076037b803cc1800bb03881b80d0050aa816102f00f807601f00e8047e01e60e005c027c13a099043c001e60f1062830413a0990207982e015c04101f80bc038018bf02000fe07102d813c07c03bee06f02f81600af050027c109c506e83341600a805002601231e03f813c07602000f80740236003c81c40c205b02c014004155025806c01d80c005a00c0035402000f204901800a4040019bc05c01f00ec03e01d00c803a000fa071037012405a02900ccd816c07f03c80f80760370136102780f806001f00b0044011f40a004d01800740320110047102fc11e04001fc0b602000ffc03cc17c0ae04081c4083e60f1070830416e09f02079830014209103f80fc077e60f1067833015e0ac054dc0100071033813c0920308e01f40c202000e80680290007f83f41c80d406782fbc419e0c105f02bc1540848e018409a02d0100074033c406082e016009e04e02638a13a03e81ac076037017c400a0041014806402200cbc01f40f207103380e004f2c01800b405401d00d80565807d02680c005a0290065540e2047803e0190088026f808003f81f40ca04501dfe83341820ad04e81f00837481e6090027807c01e004,0x196c18ec187017ff178c171b16a8163815c9155914e6147314031392132212b3124011cd115c10ed107a10090f960f270eb80e490dd80d740d100caa0c470be30b800b1c0ab90a5509f1098d092708c4086207ff079b073906d70673061d05c70571051b04c4046d041603c00369031202bb0264020d01b6015f010600af00590000) else (if page < 23 then (0x6342e815501e60c105d02dc13c09903f814009e00bd5c0f306081f6820f30148098032016008dd007e03cc18a0c105b826407601f00ddd00e284782200f306082000bc04101e00ec05e01fba011e08803cc18209902f00f807601f0075d007983781820b7047022c03c01cd8665c08f03cc1820bf057815009e03701100380097e04001fc0fa07a03701900bc05401b80880258d01e60c105480d805dab838a0fc07983c41820ae054013c0772e07981b80c804f01f00ec05e02900880380098d038a0f306082b815003f01df141f00f305702a00f004f01d80dc05e011c681c5079830415e07901cdd02aa83f81e607ed865d008f03f81e60c105f82bc0a804f01d80dc04400e00265c09703cc1700ae05601b801d7e01e60a803401600a0019008803be41e60f0070830415a040cb81c507983041760adb505550480048021c0c1c808003f81c80e206402f014009e03e017804401d7e41e60c105f827c10007f03881900bc04f008803ac2061028013c08a04101b00c005c02900f0064023ab838a09c02f013c09803e01d80c005202000f80475783f41e60c103f81e40e206e0308140076037cba5f80e283cc18206e028013c06e02f00f80478183cc10007f03881900bc04f01d80bc02200ed5e0f307001f40f207103081780a003b01c00832e955038a17107981b80bc0500278044009ac0cba1c503e81e40e206e03080f0060019aa812e037010407c030017806c02e01100255408881b80bc03e01800bc04001f00c8012aa0440108050027811406002d01000640234104001c40d805c027813406002000880338185f02f00f303e81e40e206401d80df8104781e605e02a013c07603700f803b5787142820f305b01fc0f204f02080fb5787142fc0f305b01fc0f204f02080db5785f81e607f03c81900a804f02080eeaa071011408402800c005a01f00c8047c81c40d806102f01400600290100066e00fc07982b0100071037013c09a030fc07983841bc0cf066031414009c04ceaf0bf03cc10007f03e81900a804f01f7140fa06e03580f007603701800bc01d4f04001840bc04d02280c00400110074001e40d006102f014005202000c8046f013c09a03e01d80c004001f00e8046aa0140078038018007c03a0190088013fc1f20f1072035019e0c906282c0109550388111038814006002900f806402300071037017409a045018008002200eba01f00ec06002d015008003a01a0064001840bc04d022810407c02d01480837017806e03001780a404001f00c803af013605b02000fa07903380f806e032bc05c02680f807602000f807402200ebc05001d80dc06002f00f806402200ccb80ba05702b013c09c04801e80820308003c41920c506082e016c0ae05682a78105801e608003f81840a004d0100066000f3078833c19a0c806282bc150091,0x20271f801f4e1ef71e771dd01d431cd01c291b911b451ac51a2d19c7193c18e318a417e3177d170a16b416681629157514ce1429138212e8124e11b4111a108d10000f730ee60e590dce0d4e0cce0c4e0bce0b4e0ace0a5209d4095708d7085907db075e06e2066205e5056504e8046b03ee037202f4027801fc017c00fe007e0000) else (0x703357997438a0ff07983c419c0c105702000fa050027810407803b01c0088025fe0f3078833818209f03e814007c03bba00f306082b80fa05402780ec03f974ba00ff07983040fa061028013ffc1e60c103e81c409ffe0f3078038419c0c104ff983040fa040f307883841820be05b810006d55029006802c014009e04900880280096007f83cc1e20cf06081f40f2050d5e0f3078833c10207d03cdf82aa04401f00f3078030411004f024803ae804401f20f307083040e200e,0x5d304d1045403e1036e032502cf02a0023d01bd014c00f300660000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1485 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8910 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x8000000000000000000008000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000800a000000004002000040000000000120000000000180021900000400040000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8911 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8911 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8911 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8911 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8911 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8911 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8911 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8911 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8911 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8911 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8911 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8911 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8911 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8911 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8911 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8911 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8911 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8911 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8911 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8911 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8911 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8911 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8911 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 13, refAt (1472+i.val)<8911 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1485) : refAt i<8911 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8911, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1485) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8911, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1485
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe184db80386014e00e180c48038602e600e1805b80386016a00e1818080386089a00e1822580386088200e1821f8038605ee00e1821e803860b2200e182d68038605e600e1811580386044e00e1811680386068600e182a280386068200e181df80386152200e182cf80386161a00e18477803860ffa08988042c01dc010b0b8d0042c2df4010b05090042c1be4010b0a2f0042c12bc010b07810042c12e4010b03dd0042c06dc010b04050042c0bec010b0a3f0042c0c04010b079f0042c260c010b09b70042c253c010b04410042c10fc010b02f70042c10f4010b04430042c021401c300830070c063c01c300a70070c062401c301970070c067c01c30a850070c242401c306470070c20ac01c303f90070c155c01c307050070c190c0e390085803b80216171a008585be802160a120085837c80216145e00858257802160f020085825c8021607ba008580db80216080a0085817d80216147e008583cf802161306008584db80216129e008582a98021608820085821f8021605ee0085821e8021608860085836080216103a0085841c80216010a00e1805380386031200e180cb80386033e00e18415803860aae00e18382803860c8600e1838e8038607f200e180c6818ea010b05530042c1284010b049d0042c2df4010b0a2f0042c1344010b04930042c1b04010b00770042c0e14010b052d0042c0c44010b05090042c1be4010b04af0042c2e34010b07810042c12e4010b09b70042c261c010b044f0042c112c010b04410042c10fc010b043d0042c0b7c010b00850070c022401c3008b0070c0dd401c30b6d0070c1af401c303450070c106c01c3021d0070c29fc01c306c90070c235c01c3093b0070c0b2401c308d30070c2bac01c300070070c1cc401c300e10077c03f401df00fb0077c23bc01df090f0077c0a5c01df02110077c09fc01df01f1055e4038616fa00e1851780386068a00e182a980386094200e1824e8038609a200e1824980386091e00e1803b80386070a00e1829680386062200e185c6803860a1200e1837c80386095e00e183c080386097200e180db80386136e00e184a780386155200e185b98038605d600e1813f80386121e00e1856a80386026a085a803bc2e3400ef0b7d003bc142400ef06f9003bc28bc00ef04af003bc1e0400ef04b9003bc0f7400ef01b7003bc0c0c00ef0301003bc14b400ef0553003bc128400ef049d003bc26dc00ef0987003bc253c00ef044f003bc112c00ef0305003bc01dc01c305410070c129c01c300c30070c0c4401c304d10070c1b0401c300bb0070c124c01c308310070c20d401c302db0070c08a401c3048f0070c26fc01c3070b0070c038401df00850077c0dd401df093b0077c25dc01df0b6d0077c106c01df021d0077c29fc01df02d50077c1b2401df02c90077c234c01df08a70077c001c01df07570077c0b0401df004f0077c0f340fc900e1817d80386147e00e184db80386129e00e1805380386033e0af48061c0bec01870a3f0061c26dc0187094f0061c020c0187018f0061c029c018701970061c067c01870a850061c191c164900bb817d802ee147e00bb8257802ee136e00bb84a7802ee0d8200bb851c802ee011200bb8053802ee033e0af4803bc2df400ef0a2f003bc12bc00ef0303003bc0c0400ef0b8d003bc0c1400ef0509003bc14b400ef0553003bc128400ef049d003bc253c00ef044f003bc112c00ef0441003bc10fc00ef043d003bc2e4400ef08ef003bc19b400ef0077005dc0c44017704d1005dc1b0401770a39005dc007c01770493005dc207401770839005dc20d401770959005dc123c017709bf005dc2e4c0177090f005dc02ec018705450061c21cc01870b490061c263c018709d10061c0dd4018706210061c106c018702270061c0b24043900bb81168250a00ef0441003bc10f400ef0b7d003bc10fc00ef0b91003bc23bc00ef066d003bc28bc00ef04af003bc0c0c00ef0301003bc2e3400ef0305003bc14b400ef00c3003bc01dc01770545005dc08b401770943005dc243c017700f5005dc03bc017700eb005dc0c5401770461023f401de018600778220801de087a007785be801de087e007785c8801de11de00778336801de145e00778257801de060600778180801de171a00778182801de0a120077837c801de0f020077825c801de07ba007780db801de080a0077817d801de147e00778296801de136e007784a7801de010200778297801de014e00778057801de0166007780c4801de032e00778374801de0d8a0077805d801de140a007783c4801de0c8a0077847d801de099a00778323801de0a9a0077803b8038612b20610805dc2e3401770b7d005dc1424017706f9005dc28bc017704af005dc1e04017704b9005dc0f74017701b7005dc0bec01770a3f005dc253c017709b7005dc029c017700b3005dc11040177043d005dc10fc01770b91005dc23bc0177066d005dc0c0c01770301005dc0c140177052d005dc14bc017702a7005dc154c017702eb005dc263c017700e1005dc13b4017700bb03fac15340feb081d03fac18e40feb086103fac089c0feb023d03fac11fc0feb049703fac2c140fe900c382208030e087a00c385be8030e087e00c385c88030e11de00c383368030e145e00c382578030e060600c381808030e171a00c381828030e0a1200c3837c8030e0f0200c3825c8030e07ba00c380db8030e05f600c3851f8030e0a5a00c384db8030e129e00c385cc8030e092e00c382498030e0d7a00c382478030e00fe00c384df8030e10e200c380538030e172e00c3800f8030e015200c380578030e016600c382a28030e13ca00c385bb8030e172a00c381758030e01860b9b827682e6e12b20b9b84e682e6e044e06be85ccc11041733043d05ccc2df41733043f05ccc2e44173308ef05ccc19b417330a2f05ccc12bc1733030305ccc0c0417330b8d05ccc0c141733050905ccc1be41733078105ccc12e4173303dd05ccc06dc173302fb05ccc28fc1733079f05ccc260c1731) (ReplayFast.packedGroup 3 0x5900c7c01340ac900ef8296803be00ee00ef818b803be032e00ef80b9803be16fa00ef8284803be0df200ef8042803be094e00ef85c6803be145e00ef8257803be0f0200ef825c803be036e00ef8202803be060200ef84db803be088e00ef8220803be087e00ef8222803be087a00ef8221803be0cda00ef8115803be11de00ef8234803be0d3a00ef8179803be0e5600ef83fe803be072a00ef83f6803be08c200ef83a1811fa01c30b7d0070c142401c306f90070c021401c304a70070c038401df027d0077c0a040a8900e185be803860a1200e1837c80386010a00e1825380386055200e185c680386145e00e18257803860f0200e1825c8038607ba00e180db8038605f600e1851f80386129e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x94f0077c26dc01df00a70077c02cc01df00af0077c02a401df00770077c0c0401df052d0077c154c01df044d0077c112c01df03170077c132c01df049b0077c125c01df04930077c123c01df09bf0077c03bc031f037100c7c14bc031f0b7700c7c2794031f02eb00c7c1644031f05ad00c7c0bcc031f022700c7c1e44031f063900c7c0dec031f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe10077c2df401df05090077c1be401df00850077c129c01df02a90077c2e3401df0a2f0077c12bc01df07810077c12e401df03dd0077c06dc01df02fb0077c28fc01df) (ReplayFast.packedGroup 0 0x1df))))))
def a0 : List (Nat × Nat) := [(59,0x7983040fa04f), (66,0x7983040fe07d), (93,0x1e60ba05702000fe07d0278104074038), (97,0xd5e0f304001fc0fa04f0228104076038), (112,0x3cc1c20c103e80f807601e), (119,0x3cc1c20ce06081f407c03b)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x191821f80646087a0191804280646167e0191847780646137e0191850b80646133a019183e981352031f044700c7c1104031f005100c7c1294031f051f00c7c1384031f0a5b00c7c12dc031f02fd00c7c0acc031f098700c7c10f4031f044300c7c0c0c031f043b00c7c1564031f0a2b00c7c0b84031f0a5100c7c14b4031f044d00c7c112c031f059100c7c16b4031f0a3500c7c0bcc031f022b00c7c08b4031f023d00c7c2674031f054500c7c197c031f066700c7c168c031f001d00c7c2334031f0b5d00c7c27cc031f02bd0504404c60a120131837c804c600a201318252804c60566013184c3804c60a3e0131821e804c608860131852d804c606060131821d804c60ab201318515804c6086a01318226804c60892013182ea804c605d201318180804c60aa201318178804c614a2013182a9804c609420131824e804c609320131824a804c60922013183cf804c610d601318296804c6088e01318220804c6087e013184cd804c60b3e013184a3804c604fa013182ce804c60bf201318134804c605e601318477804c60b4201318355804c605be01318113804c614760131803b804c6096601318042804c602d2013180b2804c601c20131807b804c601de013181a4804c6067201318193804c614d603828077c26dc01df094f0077c030401df07650077c182c01df060f0077c217c01df000d0077c285c01df073302b740386062200e184d481612010b09b70042c1854010b04550042c03dc06290077816f801de0a5a007784db801de129e00778227801de08920077811e801de014e00778431801de02e60077830c801de13ce007780a880c2a00a3052d0028c154c00a304a10028c127400a309b70028c253c00a3044d0028c112c00a302fb0028c2df400a305090028c28bc00a306f90028c12bc00a30b8d0028c28fc00a307810028c12e400a301b70028c0f7400a300770028c021400a304a70028c014401c303110070c134401c303850070c1b0401c304930070c20c401c308390070c123c01c309bf0070c038401df090f0077c0aa401df09470077c09f401df059d0077c17e401df03450077c21cc01df05910077c089c01df0a390077c163c01df00a70077c0bcc01df03750077c02cc139900e185be80386145e00e1803b8038600a200e181c2803860a1200e1837c80386010a00e1825380386171a00e18257803860f0200e1825c8038607ba00e180db80386080a00e1817d80386147e00e1818180386136e00e184c380386129e00e1822080386087e00e1821e80386088600e18070803be11de00ef8153803be135600ef814a803be0aee00ef816f803be047e00ef82d8803be014e00ef82d7803be05e200ef80a1803be031200ef80cb803be05de00ef8533803be170e00ef8098818a201c30b7d0070c28bc01c300510070c1b0401c300770070c0e1401c3052d0070c0c4401c305090070c1be401c300850070c129c01c30b8d0070c12bc01c307810070c12e401c303dd0070c06dc01c304050070c0bec01c30a3f0070c253c01c305530070c040c01c300e10077c0a6401df05310077c0bac01df078b0077c1cc401df014f0077c042c0f2d00e182968038616fa00e185178038600a200e1818880386020600e182a980386095e00e1836080386107200e185c6803860a1200e1837c803860f0200e1825c8038607ba00e180db80386080a00e1817d80386147e00e184db80386129e00e1851c80386137a00e185a0803860fb200e18191803860e6200e1821180386029e00e1808580386111600e18560803861026045e8028c2df400a305090028c1be400a300850028c129c00a30b8d0028c28bc00a304af0028c1e0400a304b90028c0f7400a302fb0028c28fc00a3052d0028c26dc00a305530028c110400a3043f0028c10f400a300e10028c0b7c00a3007f0028c020400a300510077c167401df09ab0077c0aa401df08ef0077c243c01df00ef00c7c2924031f097300c7c1af4031f034100c7c1ecc031f057100c7c125c031f087b00c7c0bcc168100ef8487803be088200ef821e803be087e00ef8477803be129e00ef8514803be08f600ef8175803be11060b448028c2e3400a300e10028c01f400a300810028c01fc00a302df0028c2df400a305090028c1be400a300850028c129c00a300770028c28bc00a304af0028c1e0400a304b90028c14b400a309b70028c253c00a305530028c113c00a3044b0028c110400a3043f0028c10f400a303170028c132c00a3037b0028c0dc400a305450028c126c00a3041b0028c087c00a3021d0028c1ecc00a307bd0028c19b400a304970028c0b5400a302c90028c0ca400a3035b0028c23bc00a30b8f0028c124c00a300070028c219c00a3090f0028c014410b500e185be803860a1200e1837c80386010a00e182538038600ee00e185c680386145e00e18257803860f0200e1825c8038607ba00e180db80386080a00e1817d80386147e00e1818080386136e00e184a780386088200e1821f8038605ee00e1821e80386014e00e180c480386032e00e18070803be121e00ef83e0803be0d8a00ef84bf803be118e00ef83dc803be105a00ef8177803be07fa00ef844c803be0d3a00ef83c3803be032200ef8353803be11de00ef8323803be05e200ef8153803be099a00ef8321803be116200ef8172803be0b7e00ef82d9803be052a00ef810b80d9201c30b8d0070c2df401c305090070c1be401c30a2f0070c12bc01c307810070c12e401c303dd0070c06dc01c302fb0070c28fc01c3094f0070c26dc01c300a70070c065c01c301890070c05cc01c300b30070c021401c304a70070c101401c303010070c14b401c305530070c128401c3049d0070c126401c3044d0070c112c01c304470070c110401c3043f0070c111401c3043d0070c110c01c302a90070c038401df00ef00c7c167c031f027d00c7c1674031f05f900c7c23bc031f059100c7c089c031f069d00c7c0bcc031f07fd00c7c2cdc031f07ed00c7c0dac031f085500c7c2a340c71) (ReplayFast.packedGroup 4 0xaec014402bb050900aec1be402bb04a500aec296c02bb013100aec12dc02bb02b300aec261c02bb051f00aec10f402bb044300aec0c0c02bb043b00aec156402bb0a2b00aec0b8402bb030100aec10d402bb055100aec0bc402bb052d00aec154c02bb04a100aec127402bb049900aec125402bb09b700aec253c02bb044100aec10fc02bb00a700aec02a402bb00af00aec02c402bb00b300aec05cc02bb018f00aec0bac02bb028100aec151402bb001d00aec1bcc02bb0a0500aec279402bb019100aec27f402bb015d00cbc0fec032f095900cbc0214032f0b3f00cbc23bc032f09bf00cbc2674032f04d500cbc27cc10c101918028806460a120191837c80646094a0191821a806460aa201918178806460a3e0191829680646089a019182258064608820191821f80646087a0191833680646045601918477806460d5a019181798021202bb050900aec1be402bb005100aec129402bb02b300aec261c02bb051f00aec10f402bb044300aec296c02bb030300aec10ec02bb055900aec28ac02bb043500aec154402bb02f100aec154c02bb044100aec10fc02bb019100aec256402bb015d00cbc20e4032f08ef00cbc125c032f099d04574064600a201918284806460df20191825280646086a019182a88064605e201918528806460a3e01918296806460aa60191825080646093a0191824c80646092a019184db806460882))
def a1 : List (Nat × Nat) := [(40,0x3cc18207d), (59,0x1e60cc06082fc15a09404001e40e206e0360104078038), (66,0x170079833012008003881b80d804f), (112,0x3cc1980ba05b0278138098048013c07c010), (119,0x2d404401e60c50570270130050027813408a011), (152,0x6af07f83cc1c20cf0608200078038), (174,0x1abc1fe0f3070830410004f01f00f0070011), (200,0x6af0b803fc1e60e106082bc10004f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1650098c24cc026306030098c14fc026302df0098c0244026303bb0098c23bc02630b8b0098c0c8402630ae501a140386007a00e18284803860df200e1804380386094e00e1802880386094a00e1815980386130e00e1828f80386087a00e182218038614b600e1818180386087600e182ac80386145600e181808038614a200e182a980386094200e1824e80386093200e1824a80386092200e183cf8038610d600e184c1803860a5a00e181888038616aa00e1818480386062a00e183d68038603e200e1806080386017e00e1805e8038601c20131825b804c609660131846f804c615ca0131813f804c60a6a0131828e804c6060e01318495804c60b1209348070c014401c305090070c1be401c304a50070c296c01c303010070c0c0c01c3052d0070c147c01c303150070c02f401c300bf0070c030401c3003d0070c0c2401c301f10070c154c01c304a10070c127401c304990070c125401c304910070c294401c307ad0070c260c01c3079f0070c21ac01c30b550070c0acc01c309870070c10f401c304430070c10ec01c305590070c28ac01c303110070c021c01c304a70070c26dc01c3094f0070c020c01c300a70070c02b401c300ab0070c067c01c30b2f0070c0c5c01c30ae50070c246401c303070070c0b9c01c303bb0070c1f2401c3081b02b2400f60a12003d837c800f6010e003d8253800f600a2003d8252800f60566003d84c3800f60a3e003d821e800f60886003d852d800f60606003d821d800f60ab2003d8515800f6086a003d8226800f60892003d82ea800f605d2003d8528800f60a5a003d82a9800f60942003d824e800f60932003d824a800f60922003d84db800f6129e003d8070800f60966003d8045800f6014e003d8056800f6015e003d805b800f60312003d80cf800f6007a01318188804c6032207ac801ec253c007b09b7001ec022c007b00a7001ec067c007b0189001ec02dc007b00af001ec02a4007b00ad001ec28ac007b0303001ec0c04007b0441001ec10fc007b043d001ec04c4007b0191001ec0ce4007b0a17001ec0304007b00bd001ec163c007b0557001ec1884007b0a05001ec00f4032f003b00cbc1b14032f056500cbc00b40999019180458064614560191818080646136e019184a780646006a01918447806460d2e019182ab806460782019181e7806460ca601918371806460c9a01918414806460326019183228270a026305530098c12840263049d0098c26dc0263094f0098c1344026306c10098c0e0c026303350098c124c026308310098c2074026300170098c123c026305570098c207c026309bf0098c00cc0263058f0098c15940263060d0098c0ed40c4100e18168803860a8200e18284803860df200e182538038600a200e1825280386056600e184c3803860a3e00e1821e80386088600e1852d80386060600e1821d803860ab200e1851580386086a00e1822680386089200e182ea8038605d200e18180803860aa200e181788038614a200e181d7803860a5a00e184db80386129e00e1822080386087e00e1818280386133e00e18070804c6003a01318098806460d82019181c180646066a0191842f80646002e019180208064600ba019180b2806460d46019184ee80646079a01918477806460e46019184ce80d7a0263052d0098c1424026300510098c1be4026304a50098c147c02630a510098c296c026303010098c0c0c026302b30098c261c0263043d0098c110c0263043b0098c1564026300e10098c025c0263013100c8c0ce403230a1700c8c0304032300bf00c8c14d4032309db0499404c6012e01318296804c60a1201318028804c60df201318252804c60a3e01318528804c614b601318180804c6060601318159804c6130e0131821e804c608860131821d804c60ab201318070804c6003a0131821a804c6089a01318224804c60baa01318174804c60aa201318178804c6136e013184a7804c608820131821f804c6157201318578804c615620131856d804c602d601318193804c6002a0131839d804c60846013180fd804c606c601318482823ba01c30a2b0070c154c01c304a10070c127401c304990070c125401c304910070c253c01c303110070c0c5401c307ad0070c025c01c300c10070c02fc01c300350070c2a0401c305350070c187c01c3019b04994021e0a120087837c8021e00a2008782528021e0566008784c38021e0a3e0087821e8021e08860087852d8021e06060087821d8021e0ab2008785158021e086a008782268021e0892008782ea8021e05d2008781808021e14a2008782968021e0aa6008782508021e093a0087824c8021e092a008782488021e02620087825b8021e031e008782a28021e01c2008781758021e0322008780438065e06220197818a8065e0f5a019780408065e01820197801a8065e15020a0480c8c26dc0323094f00c8c0c5c0323038500c8c0e540323033b00c8c02040323001700c8c029c032300ad03e740386026200e18028803860a1200e1837c80386094a00e1815980386031e00e182a28038614b600e1825b8038605fa00e184c3803860a3e00e1821e80386088600e1818180386087600e182ac80386145600e18528803860a5a00e184db80386129e00e182a980386089a00e18225803860b2200e182d680386146a00e181798038605be00e1811580386044e00e184ce8038604da00e18053803860a5e00e1835580386016600e1843080386093600e1826580386010e00e080c7c1134031f044b00c7c08b4031f028102d640576089a015d82258057605be015d8040805760b5a015d814081462010f00510043c1424010f06f90043c1294010f0a5b0043c04c4010f04b70043c0acc010f09870043c147c010f043d0043c110c010f03030043c10ec010f05590043c28ac010f0a510043c26dc010f094f0043c1134010f044b0043c0574010f02df0043c16b4010f02810043c1514010f00810043c021c031f001d00c7c0e0c031f033500c7c28e4031f085f00c7c05940321) (ReplayFast.packedGroup 3 0x1318181804c60aa201318178804c60aa601318250804c6093a0131824c804c6092a01318248804c60f3e01318435804c61306013184db804c6130e013184a7804c6002e01318076804c602620191846c80646142a01918572806460992019181dd806460c06019180208064601ba0191842f8064601ca06268098c0144026305090098c1be4026304a50098c296c026304b30098c0c04026303030098c02fc026305350098c03b4026300170098c0304026304b70098c0acc026309870098c147c0263043d0098c110c0263043b0098c1564026304350098c1134026304490098c1754026302e90098c1544026302f10098c26dc0263094f0098c11040263043f0098c1c24026309db0098c01040263))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9bf0021c0eec008703010021c10d4008705510021c0bc4008709b70021c253c008704410021c10fc0087004300c8c017c0323016900c8c206c0323073b00c8c224403230ab500c8c23bc0323099d01b1404c600a201318284804c60df201318252804c614b601318259804c6096e0131821a804c6089a01318224804c60566013182ea804c605d2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5090021c1be4008704a50021c296c008709870021c147c0087043d0021c110c008703030021c10ec008702e10021c154c008707310021c125c008704930021c123c0087) (ReplayFast.packedGroup 0 0x21c01440087))))))
def a2 : List (Nat × Nat) := [(30,0x35783cc1c20c104000f007001f), (33,0x1abc23a0f3070830410007f02c013c09803b01c0074032011), (67,0x35783fc1e60e10608200078038), (112,0x35783cc1c20c104000f0070010), (152,0xd5e0f3070830410007f02f013408003c01d807803a011), (174,0x2e804001fe0f3070810407e03b), (199,0x2000ff079838418209f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8782508021e093a0087824c8021e092a008782488021e136e008784a78021e002e008780cb8021e00820087802e8021e0c06008783e78021e079a008781638021e116e008783918021e0846008780fd8021e067e008784818021e040a04f08038c253c00e305750038c146400e300170038c065c00e3004103e74010e007a004382848010e0df2004380288010e094a004381598010e130e0043828f8010e087a004382218010e14b6004381818010e0876004382ac8010e14560043821a8010e089a004382248010e0baa004381748010e14a2004382a88010e0aa6004382508010e093a004384db8010e129e004382688010e0d82004381c18010e066a004382498010e10620043800b8010e091e004384df8010e008600718259801c600e2008780768021e0e160087842f8021e0a320087858d8021e0082008781918021e0d46008782118021e03f6008781388021e058e008784818021e09e20087847c8021e040a06628021c154c008704a10021c1274008705090021c1be4008700510021c1294008702b30021c261c0087051f0021c10f4008704430021c296c008703030021c10ec008705590021c28ac008704d10021c124c0087048f0021c26fc008706c10021c20e4008708310021c126c008703830021c29440087052d0021c26dc0087094f0021c111c008704410021c10fc008701ad0021c06f4008700a10021c129c008708ef0021c063c0087099d0021c19b40087059f0021c197c008705a30021c1b2c008706bd0021c199c008704e10021c132c008709590021c2334008700ed0021c0af400870ad302b2400f60a12003d837c800f600a2003d8252800f60566003d84c3800f60a3e003d821e800f60886003d852d800f60606003d821d800f60ab2003d8515800f6086a003d8226800f60892003d82ea800f605d2003d8528800f60aa6003d8250800f6093a003d8043800f6094e003d801e8010e01c200438021804c609a201318360804c607060131819a804c6068a01318249804c610620131800b804c6091e013184df804c600e201318098806de032e01b780c880e12032f09b700cbc253c032f070b042f404c61456013184db804c6129e01318020804c6015201318301804c6014e01318507804c607760131816f824ea00e30a510038c0cd400e3051f0038c0e0c00e300170038c10d400e3044d0038c112400e302b30038c175400e302e90038c296c00e303030038c0c0400e309b70038c261c00e3094f0038c12dc00e304b30038c2b9400e300ed0038c0c8c00e307090038c0eec00e3004103014010e01c20043801e8010e0a120043837c8010e010e004382538010e00a2004382528010e0566004384c38010e0a3e0043821e8010e08860043852d8010e06060043821d8010e0ab2004381808010e14a2004382208010e087e00438021801c6065a007182ba801c606720071850b801c6091e00718060801c6017e0071805e801c609260071824b801c600e201318076804c60a6a0131828e804c61686013184ee804c613b601318499804c611de01318597804c601220131855180cca00e30a510038c06440675004380708010e007a004382848010e0df2004380438010e094e004380288010e094a004381598010e130e0043828f8010e087a004382218010e14b6004381818010e0876004382ac8010e086a004382268010e0892004382ea8010e05d2004381808010e0aa2004381788010e136e004384a78010e08820043821f8010e008600718041801c6014e00718056801c60162007180b9801c60312007180cf801c600e2013180988065e0322019781a48065e017a0197800b8065e0c060197840f8065e079a0197801c8065e0e46019783628065e067e019782668065e051e019780bd8284a0323098700c8c147c0323043d00c8c110c03230a5b00c8c0c0c0323043b00c8c09a40323044700c8c11040323043f00c8c07c4032308df00c8c2b940323027f00c8c24640323024f00c8c098c032304df00c8c103c0323040700c8c22ac0323065d02d5404c6010e01318070804c6008601318284804c60df201318253804c60106013184a7804c6136e01318053804c600e20131805a804c6015a01318028804c6094a01318159804c6130e0131828f804c6087a01318221804c614b601318181804c60876013182ac804c6086a01318226804c60892013182ea804c605d201318180804c60aa601318220804c6087e013182a0804c60996013181ca804c6093601318060804c6017a0131800b804c6092e01318301804c6103e01318249804c60782013181dd804c600720131801b804c6091e01318194804c60d8a013184df804c60f6601318266804c60aca013181bd804c6030206b28038c05cc00e305090038c1be400e304a70038c014400e304a50038c0acc00e309870038c147c00e3043d0038c110c00e30a5b0038c0c0c00e3043b0038c156400e303010038c10d400e305510038c0bc400e309b70038c113c00e3044b0038c110400e3043f0038c111400e303050038c2ccc00e3073b0038c150400e3041b0038c162400e302250038c23bc00e301f10038c092c00e3021f0038c087400e302110038c086c00e3040b03354010e01c20043801e8010e0a120043837c8010e010e004382538010e00a2004382528010e14b6004381818010e0602004382598010e00860071805e801c60a3a01308021c0144008705090021c1be4008704a50021c296c008704b30021c12dc008700e10021c00f4008700870021c129c008702b30021c261c0087051f0021c10f4008704430021c0c0c0087043b0021c1564008702e10021c10d40087044d0021c1124008705d50021c0ba4008703010021c253c008705530021c0d24008707310021c07c4008708df0021c2b940087027f0021c125c008709190021c0c9c008704930021c0b9c008702550021c0eec0087048f0021c26fc008700430038c180c00e306050038c004c00e308910038c0b3400e3081b0038c22ac00e3007100c8c24740d7d) (ReplayFast.packedGroup 3 0x131821e804c608860131821d804c60ab20131821a804c6089a01318224804c60baa01318174804c60aa201318178804c614a2013184db804c608820131821f804c600e201318247804c609260131824b804c6010e01318196804c6131e01318070804c6003201318198804c6051e01318477804c612f6013180aa804c61686061a8070c263c01c3070b0070c03b401c309b70070c253c01c304410070c10fc01c3043d0070c1c2401c300450070c036c01c307890070c189c01c300d30070c034401c305650070c1b1401c3002d02664021e14b6008781818021e0602008780608021e09660087821a8021e089a008782248021e0566008782ea8021e05d2008782a88021e05e2008785288021e0aa6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5530098c12840263049d0098c1264026304950098c1244026309b70098c253c026300c10098c04c4036f0a1500dbc285c036f003500dbc2a04036f001700dbc217c036f0041040f404c600a201318284804c60df201318252804c614b601318259804c601da01318180804c606060131805e804c6017e01318060804c60566013184c3804c60a3e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x510098c1424026306f90098c129402630a5b0098c12cc026304350098c1134026304490098c0acc026305d50098c0ba4026303030098c0c0402630a510098c14b40263) (ReplayFast.packedGroup 0 0x263))))))
def a3 : List (Nat × Nat) := [(30,0x1abc1e60e10608200078038), (33,0x35783cc1c20c101e00e8070011), (56,0x1740aa80f304f02700b804f02680ec022004), (67,0x2aa03f41e60e1060827809a04001e00ec03a011), (112,0xd5e55407981b00b8054027813408a03b00f8044018004), (152,0x1abc1e60e1060827810204d02000f0076011), (200,0x3f41e60e1067830413e04e), (203,0x2aa04401e604f0268074022004)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x551000ac0bc4002b0a51000ac14b4002b0553000ac1284002b049d000ac26dc002b0441000ac10fc002b0015001ec00f4008f04d10023c1b04008f03830023c0cd4008f04930023c20c4008f08390023c0fc4008f05630023c123c008f06cb0023c03b4008f09bf0023c0a3c008f01970023c23bc008f01650023c25ec008f06150023c05540c35003d8296800f600a2003d8284800f60df2003d8252800f614a2003d8159800f6130e003d828f800f6087a003d8221800f614b6003d8181800f60876003d82ac800f61456003d800a800f60602003d821a800f60aa2003d8178800f6136e003d8220800f6087e003d81f3800f607ca003d81f4800f60966003d82b9800f60aea003d819c800f6142e003d8198800f601da003d8247800f60182003d805f800f6017a003d8147800f60926003d8477800f6092e003d84bd800f6007a004784f68011e131e004785a18011e0c2a004780aa8186a007b0051001ec1424007b06f9001ec1294007b0a51001ec15d4007b048f001ec124c007b0497001ec285c007b0a5b001ec12cc007b0303001ec0c04007b051f001ec0ce4007b00c1001ec1c2c007b00bd001ec02fc007b04b7001ec0acc007b0987001ec10f4007b0443001ec10ec007b0559001ec154c007b04a1001ec1274007b0499001ec1254007b0491001ec1e7c007b086b001ec251c007b01f1001ec2b94007b04a7001ec15bc007b01a9001ec1474007b0b51048f400560aa60015825080056093a0015824c80056092a00158248800560622001581f481eb2002705090009c1be4002700510009c1294002702b30009c261c0027051f0009c10f4002704430009c296c002703030009c10ec002705590009c28ac0027079f0009c14b4002705530009c12840027049d0009c1264002704950009c12440027003d0009c004c002b074b000ac0c44002b048d000ac0054008f04b70023c010c008f08690023c251c008f01f10023c2b94008f04a70023c0c1c008f01a90023c24bc008f02db05734010e00a2004382848010e0df2004382528010e14b6004382598010e096e004381808010e0606004382968010e0a3e0043818a8010e017a004380608010e1306004382a98010e09420043824e8010e09320043824a8010e0922004383cf8010e10d6004385aa8010e0566004384c38010e087a004382218010e0876004382ac8010e1456004381888010e09de004384c78010e00860047816f8011e012e0047854c8129a008705530021c12840087049d0021c1264008704950021c12440087052d0021c2944008707ad0021c00d40087051f0021c0c54008704350021c1134008704490021c0acc008705d50021c0ba4008705510021c253c008707e90021c2ac4008708590021c006c008703070021c0b1c0087030d0021c108c008701fb0021c240c008702050278400560aa60015825080056093a0015824c80056092a00158248800560a5a00158028800560a120015837c80056094a00158528800560f5a0015828f80056062a0015815980056130e0015821e8005608860015852d8005606060015821d800560ab200158515800560622001584db80056129e0015822080056087e001580d680056037a0015805080056094e0015847780056031e001584ce800560cda0015818480056061a0015818780056006a001580298005600360b128009c00f4002705090009c1be4002700510009c1294002702b30009c261c0027051f0009c10f4002704430009c296c002703030009c10ec002705590009c28ac002704350009c1134002704490009c1754002702e90009c0c04002705510009c0bc400270a510009c14b4002709b70009c253c002704470009c11040027043f0009c010c00270013000ac06b4002b01bd000ac0284002b04a7000ac23bc002b018f000ac2674002b066d000ac167c002b065f000ac168c002b0667000ac1384002b0545000ac2334002b02bd000ac0054008f00470070c0cec01c303650070c0dc401c300170070c00d401c30053058940056130e0015821e800560886001581818005608760015817080056136e001584a7800560aa600158398800560672001581b180056102a0015801a80056002a0b128023c26dc008f094f0023c0304008f00bd0023c263c008f0b1d0023c285c008f071b00704004e00860013801e8004e0a120013837c8004e00a2001382528004e0566001384c38004e0a3e0013821e8004e08860013852d8004e06060013821d8004e0ab2001385158004e06020013821a8004e0aa2001381788004e14a2001382a98004e09420013824e8004e09320013824a8004e0922001383cf8004e10d6001382278004e0892001382208004e087e0013825b8004e0966001381348004e0026004784a38011e03e20047846f8011e15ca0047813f8011e094e0047848c8011e1476004780d48011e04a60047812a8011e11de004784ce8011e1546004784a68011e125a004783318011e05be004781148011e08320047811d8011e1136004781798011e008e00ef8060803be01da00ef8077803de00ba00f78037803de13d200f78556803de123a00f783a8826fa008f03270023c0d8c008f03790023c0d64008f07ef01b74004e130e001380288004e0a120013837c8004e094a0013828f8004e087a001382218004e14b6001381818004e08760013825b8004e04d2001382598004e00860013801e8004e0566001382ac8004e05c20013821a8004e089a001382248004e0baa001381748004e14a2001382a88004e0f3e001384db8004e0aa6001382208004e087e001380988004e0692001383988004e06720013824b8004e0926001382478004e137e001384368004e008e0013800a8004e06c6001381478004e11de0013807b8004e0352001382538004e04fa001383558004e002601b7858d815c2008f001d0023c1424008f06f90023c26dc008f094f0023c1104008f043f0023c10f4008f07cf0023c0104008f004700dbc182c036f0ab900dbc03dc036f04a700dbc167c11dd) (ReplayFast.packedGroup 3 0x47001ec124c007b04d9001ec125c007b0053001ec00f4008700430050c0c1c014303090050c29c4126d0053852d8014e0606005385288014e05660053821a8014e0aa6005382508014e093a0053824c8014e092a005382488014e065e005383d48014e03f60053823e8014e129a05108023c296c008f03030023c0acc008f04350023c123c008f06c90023c1584008f01fb0023c11f4008f094d0288400f6136e003d84a7800f60aa6003d8398800f6106a003d800b800f60c06003d8020800f601ba003d842f800f601ca0626800ac1424002b06f9000ac0144002b04a5000ac0acc002b0987000ac147c002b043d000ac110c002b0a5b000ac0c0c002b043b000ac1564002b0a2b000ac10d4002b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4a50009c10d40027052d0009c154c002704a10009c1274002704990009c261c0027044d0009c11240027043d0009c110c0027051f0009c1544002702b30009c296c002702f10009c1754002703030009c0ba40027043b0009c0b84002705590009c005400270013001ec0f1c007b03d7001ec0f74007b03e1001ec0f8c007b04b7001ec12cc007b) (ReplayFast.packedGroup 0 0x9c0144002705090009c1be40027))))
def a4 : List (Nat × Nat) := [(9,0x35783cc1c20c1), (35,0x2fc03f41e60e10608100050018)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53000fc03cc003f0497000fc1b04003f0493000fc2d2c003f048f000fc1afc003f09bf000fc21c4003f00dd000fc1584003f0931000fc1464003f0b7f000fc025c003f001f0070c2db401c306bd0070c1b2401c309a10070c1d1401c302c90555403760a5a00dd851580376095e00dd825980376018200dd817f80376088200dd821e80376087e00dd8028803760a1200dd837c80376094a00dd81588037611de00dd814f80376094e00dd802980376092e00dd824980376091e00dd843880376137e00dd84db80376002600dd848780376122e00dd84a78037601e600dd849e8037615c600dd823f8037608c200dd836080376169600dd818080376021e00dd834980376026600dd80bc803760fb600dd838f80376104a00dd83ff80376168e00dd85b680d6201830a2b0060c12bc018304b30060c12dc018303030060c0c040183003d0060c004c0183090f0060c0144018305090060c1be4018304a50060c10d4018305530060c12840183049d0060c1264018304950060c12440183079f0060c21ac018309830060c14b4018309b70060c253c0183044d0060c1124018305030060c1754018305150060c1604018302f10060c0ba4018300150060c02fc0183099d0060c03ac018300ef0060c06ac018309510060c044c018304a70060c08ac0183022d0060c26b4018305fd0060c0bac0183045b0060c04e4018301330060c0374018300c10070c038401eb09bf007ac25a401eb0a15007ac123c01eb06ff007ac2a0401eb04d7007ac223409b100c1818180306060200c182a980306094200c1824e80306093200c1824a80306092200c18284803060f3e00c1843580306130600c184a78030616aa00c1818a80306061e00c18184803060b0a00c18060803d6100a088c8075c03d401d700eb018a403be130e00ef8515803be095e00ef8181803be087a00ef8221803be087600ef8170803be096600ef825b803be060200ef8487803be0aa600ef8250803be093a00ef824c803be092a00ef8248803be0a1200ef83cf803be10d600ef84c1803be088200ef8062803be026a00ef8099803be027a00ef80a2803be031600ef806e803be01de00f78362803de01ee012380708048e137e012384b48048e091e012382498048e092e012383988048e13e60123800c8048e01ca0626807bc28ac01ef04af007bc0c0c01ef0301007bc154c01ef04a1007bc127401ef0499007bc125401ef0491007bc142401ef079f007bc21ac01ef0983007bc26dc01ef043f007bc10f401ef0871007bc0c4401ef0b55007bc0c5401ef030d007bc123c01ef00c1007bc02f401ef0493007bc133401ef0497007bc049401ef00f70091c159402470011055a403de07ce00f78087803de145600f78257803de136e00f784a7803de103600f78013803de079a00f784a9803de13be00f782c5803de07fa00f7802b8271201df0a2b0077c12bc01df03010077c043c01df08c70077c0c0c01df05530077c128401df049d0077c126401df04950077c124401df05090077c1e7c01df086b0077c260c01df09b70077c253c01df04470077c111401df04430077c048c01df00ef007bc0c4401ef0b55007bc0c5401ef030d007bc0f9c01ef00c1007bc034401ef0627007bc004401ef0565007bc206c01ef03cd007bc0f3c01ef058b007bc195401ef0629007bc015c01ef03fd03f6403be130e00ef8181803be087a00ef8221803be087600ef8170803be060200ef82a9803be01c200ef84df803be12d200ef8247803be092600ef824b803be0e6200ef8068803be003206268070c26dc01c309870070c253c01c3071f0070c2cec06c500dd818180376060200dd84db80376129e00dd818380376064e00dd826480376063a00dd80608037611b200dd83858215a018b090f0062c253c018b084f0062c1174018b012304bf402fe145600bf8257802fe060200bf8487802fe0a1200bf84a7802fe088200bf821f802fe087a00bf8477802fe0efa00bf80dd802fe014200bf80bc802fe109e00bf83ac825fa014309b70050c1854014307ff04bd400f605ba003d8021800f607ba003c8021c004c008700510021c1424008706f90021c1294008704350021c1134008704b90021c142c008705590021c165c008706850021c140c008705150021c097c008702cf0021c1dfc0dc1003d8009800f6121e003d8028800f60a12003d837c800f6094a003d8296800f6136e003d84a7800f60882003d821f800f6087a003d8515800f607ae003d8257800f60966003d801e8010e05fe0043814f8010e0562004382538010e122e004384778010e127a004380798010e15c60043823f8010e08c2004380218028600a600a1824b802860d8200a182498028616c600a1835f80286091e00a1849880286137e00a18438802860a3200a1835e8007e01e6001f81818007e0602001f84db8007e130e001f817b8007e0886001f804a8007e003e00a185a980286018a095a8029c004c00a70a2b0029c12bc00a7093d0029c014400a705090029c1be400a704a50029c277400a7017904d14010e1456004382578010e0606004381808010e07c6004381f08010e07ae0043817c8010e136e004384a78010e0a4e004381918010e064e0043818d8010e017e004384008010e12660043816f8010e012a004383de80c7a007b0a2b001ec12bc007b04b3001ec12dc007b0303001ec0c04007b03e3001ec0f84007b03c5001ec0b74007b0013001ec0144007b0509001ec1be4007b04a5001ec10d4007b0553001ec1284007b049d001ec1264007b0495001ec1244007b079f001ec21ac007b0983001ec14b4007b09b7001ec1134007b0449001ec1604007b05d5001ec1454007b0015001ec0c1c007b0323001ec0c9c007b04c9001ec1584007b031b001ec0304007b00bf001ec2364007b048f001ec1c2c007b003d0021c144400870a9f0021c1354008704d70021c0064008709590021c26cc0fc1003d8227800f60892003d8431800f603c6047c800ac10d4002b0907000ac2b0c0a21) (ReplayFast.packedGroup 3 0x24b0060c0844147100bf8009802fe121e00bf800f802fe037e00bf8515802fe095e00bf8181802fe00a200bf8284802fe0df200bf8252802fe086a00bf8296802fe136e00bf84a7802fe089a00bf8224802fe053e00bf8294802fe0a0600bf82ea802fe0b0200bf8178802fe05d200bf8075802fe017e00c1806280306133a00c1833680306028600c1851e8030610ee00c1816f80306149200c182348030609ca00c1820d80306053600c180f48205a003f0a2b000fc12bc003f0013000fc243c003f0051000fc1424003f06f9000fc1294003f052d000fc26dc003f0441000fc10fc003f043d000fc12cc003f00c1000fc0bfc003f029f000fc0ac4003f04a7000fc245c003f08ef000fc24f4003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3030060c0c040183001f0060c0c14018300bf0060c1504018305090060c1be4018304a70060c004c0183090f0060c06fc0183003d0060c0144018304a50060c10d40183052d0060c26dc0183094f0060c0ac40183099d0060c19cc018305150060c28f4018300eb0060c07a4018300c50060c050c018308770060c160c018302df0060c020c0183) (ReplayFast.packedGroup 0 0x1830a2b0060c12bc0183))))
def a5 : List (Nat × Nat) := [(10,0x8003f41e60c50608274132040), (15,0x6af07983040f2040), (30,0x35783cc182039), (33,0x6af0798304170078), (41,0x6af32e83cc18208003f81e40e204f), (80,0x7030b803cc100071036014009e045), (95,0xd5e0ff07983040f204f), (96,0x35783cc1e20c105c01e40b804f), (98,0x6af0b003cc1c008003c81700a004f), (117,0x1e60cc04801840a204f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x497007ac0ac401eb0515007ac267401eb00bf007ac06fc01eb0435007ac253c01eb0635007ac0b9c01eb097f007ac043c01eb0acb007ac0c9c01eb06bf007ac157401eb06830331403ce0a1200f3837c803ce01c200f38253803ce130e00f38515803ce095e00f38181803ce087a00f38221803ce00a200f38252803ce088200f3821f803ce0aa600f38296803ce002600f38487803ce007a00f3806e803ce11de00f38339803ce087600f38170803ce056200f3828a803ce133a00f3805f803ce003e00f380df803ce129e00f38175803ce0b7a00f3831a803ce05ce00f384bf803ce021e00f38077803ce070600f38398803ce064e00f38041803ce01d600f380ca803ce092e00f383d9803ce033e00f3845681afa01df04af0077c0c0401df052d0077c253c01df00fb0077c1d2c01df03110077c0c1c01df030d0077c123401df00830077c1a0c01df0b1104ba403860a5a00e1800980386121e00e1802980386007a00e18028803860a1200e1837c80386094a00e1822080386087a00e1821f803860aa600e1851580386095e00e1806e8038611de00e1833980386013a00e184c380386060600e1822180386087600e1800f80386133a00e1851e80386056200e1828a8038605ca00e1805f80386037e00e1818080386136e00e184a7803860b3a00e182fe80386052a00e1816f80386047e00e1817580386113600e1843b80386131600e1831a8038604ae00e1812980386016200e18087803860b3600e1818e80386063600e1841380c9a013b0317004ec03ec0729003d805f800f60026003d8487800f6003e003d80df800f61456003d8257800f60602003d8028800f60a12003d837c800f6094a003d82a9800f60942003d824e800f60932003d824a800f60922003d84a7800f6089a003d8225800f6007a009d825380276053e009d829480276013a00e1822e803860ff200e183198038605d600e182898038605ce00e18087803860b5a00e1811680386044e00e1834d81eaa013b0051004ec1424013b06f9004ec1294013b0435004ec00f4013b04a7004ec0a7c013b0503004ec0bc4013b0053004ec004c013b090f004ec007c013b01bf004ec28ac013b09b7004ec253c013b0441004ec10fc013b043d004ec110c013b0143004ec05e4013b009d0070c21dc01c302df0070c2a6401c304690070c0e1401c302f30070c01fc01c306150070c0dc401c3066d04774027600a2009d8284802760df2009d825280276086a009d801e80276094e009d814f802760a06009d81788027600a6009d800980276121e009d800f80276037e009d851580276095e009d82a9802760942009d824e80276136e009d822080276087e009d821e80276147a009d81f28027613ee009d8268802760d82009d81c28027611de009d841c802760bf2009d830a80276137a06bc801ec02fc007b0013001ec243c007b001f001ec06fc007b0a2b001ec12bc007b0301001ec00f4013b0051004ec1424013b06f9004ec1294013b052d004ec26dc013b0553004ec1104013b043f004ec0bdc013b043d004ec0384013b0143004ec04d4013b01a1004ec05e4013b013b004ec062c013b00eb004ec0c44013b06c1004ec126c013b081d004ec20e4013b0705004ec022c013b03cb004ec28f4013b009d0077c0fbc01df08290077c267401df03350077c226401df08ef0077c2a0c01df072102614022e0aa6008b82508022e093a008b85158022e0026008b84878022e003e008b80758022e09a2008b82968022e0622008b801e8022e136e008b84a78022e089e008b82258022e10ee008b85078022e0b06008b816f8022e011600ef84bb803be0d7e00ef85b6803be068a00ef816a803be083600ef810e803be06ae00ef849d803be05920acc8075c26dc01d7094f0075c0f9401d70083043b40386129e00e1822080386087e00e1821e8038608ba00e183fc81c12017f0013005fc243c017f001f005fc06fc017f0a2b005fc12bc017f0301005fc0144017f0509005fc1be4017f04a5005fc10d4017f052d005fc253c017f0553005fc1134017f0449005fc1104017f043f005fc10f4017f02e9005fc0fd4017f0479005fc1754017f02f1005fc0a4c017f029f005fc23bc017f04a7005fc1c14017f00dd005fc0304017f0173005fc05e4017f00bf0070c18dc01c303e50070c042c01c3097f0070c1b0401c30115039840376134e00dd808180376092e00dd8438803760926048e8060c26dc018306150060c1ffc0a7100bf8009802fe121e00bf8220802fe087a00bf821f802fe145600bf8257802fe060200bf81fa802fe0a1200bf837c802fe00a200bf8252802fe086a00bf8226802fe089200bf8174802fe0baa00bf814f802fe094e00bf8382802fe08f200bf8149802fe11de00bf800f802fe048600bf8178802fe007a00bf8296802fe0aa600bf8250802fe093a00bf84db802fe129e00bf843b802fe141e00bf82c1802fe010600bf8045802fe062200bf8268802fe068a00bf8081802fe092600bf85b6802fe127600bf859581b2200a700130029c243c00a7001f0029c06fc00a70a2b0029c12bc00a703010029c014400a705090029c1be400a704a50029c10d400a709b70029c253c00a7044d0029c112400a704410029c10fc00a7043d0029c02fc00a704a70029c030400a702e90029c11e400a705d50029c0bc400a702930029c23bc00a700f30029c014c01bb00a1006ec1b0401bb0173006ec0f9401bb0083043b403060a1200c1837c80306017e00c1825380306002600c1848780306003e00c180df80306145600c182578030600a200c18252803060a5a00c1822080306087e00c1821e8030601ba00c1847780306133a00c1833980306018200e1851e8038601d600e1820d80386018a00e180a180386034200e1850782cc201bb0509006ec1be401bb00bf006ec129c01bb0013006ec243c01bb001f006ec06fc01bb0a2b006ec26dc01bb094f006ec03cc01bb0053006ec031401bb06c1006ec050c01bb03e5006ec020c10ed) (ReplayFast.packedGroup 3 0xf582a9803d6145600f58257803d601ba00f58477803d60ce600f5804e803d6130e00f58181803d6088600f5821d803d605c200f58158803d60a2a00f58167803d6003e00f580df803d6070600f58398803d601d600f5824b803d6031200f58249803d6091e00f5807a803de025600f78576803de0a3200f7835f803de11be00f78112803de083600f785b9803de13a608d2807ac004c01eb090f007ac007c01eb0509007ac1be401eb00e1007ac129c01eb0051007ac129401eb0441007ac10f401eb043f007ac154c01eb052d007ac28ac01eb04af007ac00f401eb00dd007ac23bc01eb0673007ac0e0c01eb00eb007ac067c01eb0987007ac0c0c01eb0443007ac10ec01eb02e1007ac1cc401eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x43b005ec0ac4017b0515005ec2674017b00bf005ec007c017b01bf005ec0c04017b094f005ec0384017b04a7005ec03cc017b00bd0077c1c1401df06350077c0b9c01df010f0077403ce01e600f58284803d60df200f58070803d6094e00f58296803d6002600f58487803d600a600f5801e803d600a200f58252803d6088200f5821e803d6087e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x43d005ec110c017b0051005ec1424017b06f9005ec1294017b0441005ec10fc017b0553005ec14b4017b0013005ec243c017b003d005ec0374017b08ef005ec19cc017b) (ReplayFast.packedGroup 0 0x17b0987005ec28ac017b04af005ec0c0c017b))))))
def a6 : List (Nat × Nat) := [(30,0x6af07983040f2050), (41,0x6af07983040f204f), (69,0x6af0a004a02300f306081fc0f203c), (78,0x3cc19c0cc04801840a204e), (94,0x6af0b003cc182079), (96,0x7030b803cc10007f03881b00a0045), (110,0xd601c504801c40c2051), (117,0x5001e607f03c818408203b)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f8020800fe00ba003f8067800fe02ca003f82f6800fe0c7a003f82c3800fe1712003f813c800fe0192003f8063800fe0dde003f802a800fe007e009d850681ec20087097d0021c1db4008700130021c20ec008703010021c0144008705230021c24c4008703a10021c0dfc0087009100214022e00a2008b81a68022e0026008b84058022e0a5a008b824f8022e0936008b824b8022e0926008b82478022e10e2008b84be8022e13c2008b83858022e0f02008b84248022e0896008b82248022e0cde008b847b8022e056e008b85b58022e05ce008b82b48022e0452008b81088022e05de008b83588022e16b608e28029c004c00a7003d0029c12bc00a7083b0029c1be400a7097d0029c249400a7072f0029c202c00a7052d0029c127c00a7049b0029c125c00a704930029c123c00a708710029c014400a709e10029c1c2c00a707810029c212400a7076d0029c0c0400a706c10029c26dc00a7094f0029c112c00a704490029c025c00a700530045c0e940117066f0045c23dc011702b70045c0d7401170b6b0045c0b9c011705690045c2d34011702110045c0bbc011702cf0045c10cc011702470045c2d6c11cd0053804b8014e0762005384938014e0df2005384928014e0a5a005380098014e093e0053824d8014e092e005382498014e091e005384388014e00a2005384f08014e0e16005384db8014e129e0053817a8014e0086005381d08014e0a46005382908014e17020053815c8014e0ac2005381738014e167a005382878014e0fce0b6c8021c0ec4008709270021c1be4008709250021c26dc0087094f0021c111c008704450021c06bc008707fb0021c2afc008706250021c188c008706ed0021c060c008701930021c12fc098d003d837c800f60762003d8296800f60026003d824f800f60936003d824b800f60926003d8247800f610e2003d8028800f6130a003d8251800f6136e003d84c3800f6089a003d8220800f6087e003d8216800f61482003d850f800f60442003d816d800f60f8e003d8260800f6007a0043817f8010e055e0043815c8010e0742004381528010e0916004380218014e0206005381718014e00a6008b82548022e0956008b852c8022e0a92008b828c8022e0b7a008b846b8022e0116009d804e802f60e6e00bd81b3802f60e8e00bd81e9802f60bf600bd80ff802f605e600bd839e802f60b8200bd8169802f605aa00bd80fe802f6114a00bd8469802f6143200bd84ae82a4a013b0985004ec128c013b0051004ec122c013b012b004ec12a4013b04ad004ec0244013b052d004ec004c013b049f004ec126c013b0497004ec124c013b048f004ec21c4013b0103004ec2784013b043f004ec10f4013b0441004ec1b44013b09b7004ec253c013b0447004ec1114013b0443004ec1d04013b047f004ec0994013b0afb004ec0bcc013b009d005ec05ac017b019b005ec2194017b075b005ec1c4c017b04c5005ec12fc098d009d84c2802760946009d8028802760916009d8095802760952009d8296802760026009d824f802760936009d824b802760926009d82478027610e2009d80818027613c2009d84a780276013a00bd8295802f605ce00bd8139802f60c6e00bd82b0802f6026a00bd854381aa2013b09b7004ec253c013b02ef004ec0a2c013b0617004ec25c4013b01a3004ec05b4013b016f004ec2b5c12cd008b80958022e129e008b80228022e0332008b80998022e0e7e008b835b8022e10fe06ec8029c261400a704a30029c014400a7003d0029c0a9400a702af0029c122c00a709e10029c004c00a7049f0029c126c00a704970029c290400a702210029c10b400a7052d0029c124c00a7048f0029c21c400a709b70029c261c00a7094f0029c20ec00a7080b0029c25f400a7057f0029c2d5c00a7072f0029c249400a7070b0029c23fc00a704f90029c1b2c00a702cd0029c0b5c00a702030029c1f7400a708d30029c010400a700450029c017400a709d30029c1e5400a70a27050e4010e130a004382518010e00a20043801e8010e054a004381578010e09160043815c8010e0742004384f08010e05fe0043850f8010e085a004380098010e093e0043824d8010e092e004385208010e0442004383e38010e0982004382968010e0926004382478010e10e2004384db8010e129e004383668010e0a7a004380218014e0eda005384058014e12fa005385ab8014e0e92005383858014e1652005383658014e02ca08568021c14b4008700130021c127c0087049b0021c125c008704930021c123c008708710021c03f4008700510021c278400870a410021c0b6c008702210021c287c0087042d0021c2614008704a30021c26dc008709870021c253c0087044d0021c12ac008704ad0021c2964008705490021c1464008706570021c2254008708b50021c122c0087012b0021c014c0087096f0021c2574008708d30021c2894008700430045c158401170b2d03964014e158e06508021c12ac0087052d0021c004c0087049f0021c126c008704970021c124c0087048f0021c21c4008700fd0021c26dc0087094f0021c0af400870a250021c1c6c008705610021c2c5c008700070300400f6143e003d8216800f60026003d824f800f60936003d824b800f61482003d8110800f60f8e003d833b8143a003f0013000fc0144003f044d000fc1294003f04b9000fc142c003f0435000fc165c003f0425000fc19c4003f0503000fc11fc003f025f000fc1b34003f0451000fc12bc003f0a5b000fc2114003f0679000fc07d40d09001382848004e0df2001380098007e0972001f82128010a00270013000fc243c003f0051000fc1424003f06f9000fc1294003f052d000fc26dc003f094f000fc154c003f0441000fc10fc003f043d000fc110c003f0a2b000fc12bc003f001f001ec014c007b003d0045c0374011708ef0045c0ac40117099d0045c19cc01170a3d0045c0274011700bd0045c050c011701350045c04ec011708770045c022c017f02df005fc2a64094d) (ReplayFast.packedGroup 3 0x493001fc123c007f0871001fc26dc007f0985001fc253c007f0925001fc014c007f034d001fc022c007f04c1001fc010c007f0561001fc00fc013b0897004ec0bfc013b02b9004ec04cc013b064f01d0400fe0026003f801e800fe095e003f8397800fe0a5a003f824f800fe0936003f824b800fe0926003f8247800fe10e2003f8360800fe00a2003f8029800fe069a003f81d8800fe130a003f8045800fe0982003f8021800fe0ac2003f8004800fe072e003f8405800fe12fa003f84f0800fe0e16003f83c0800fe096e003f8424800fe0daa003f841d800fe136e003f817b800fe08e2003f82b4800fe05ce003f8177800fe0d0a003f85ac800fe1702003f8133800fe03e2003f813f800fe0d96))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x43824b8010e0926004382478010e10e2004381528010e0b3a004382fc8010e05be004381168010e044e0043835e8010e0a32004381bf8010e13de004384e88010e0a660b34801fc004c007f003d001fc12bc007f072f001fc0144007f09e1001fc25f4007f083b001fc127c007f049b001fc1b04007f06f9001fc0ec4007f052d001fc125c007f) (ReplayFast.packedGroup 0 0x4380288010e13c20043837c8010e0762004382968010e00260043824f8010e0936))))
def a7 : List (Nat × Nat) := [(9,0x1abc1e60c1), (15,0x3b583cc182078), (30,0xed40f907983041760b8), (31,0x3b503f01f20f306082e00fe04c), (33,0xed471736183fc1f80f9079833c182054028013c07600e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5382968014e092e005382498014e091e005384388014e087e005382208014e0da20053838b8014e130a005382518014e088e005382228014e149a005382888014e01fa005380298022e07ca008b8045802f605be00bd805e802fe019200bf81cc802fe0ef200bf805f8033e097600cf81168033e146a00cf80388033e14a204e28064c10fc0193043d0064c1104019306d10064c1c5c01930a4d0064c007c019303b10064c2614019304a30064c111c019304450064c0324019f07490067c13dc019f04bb0067c17e409fd00c9816f803260a5a00c9800980326093e00c9824d80326092e00c9824980326091e00c984388032600a200c981d480326086a00c9822680326089200c982ea803260a0600c9812f803260d9a00c9821f80326087a00c98220803260da200c9838b80326149a00c9807e8032605e200c9850d80326130a00c9825180326136e00c984a780326017e00c9825d803260bf200c981168032609fe00c9828c803260e0600c9806380326014e00c984dd803260a2a00c982ba8032604fa00c9813480326163600c9835580caa018f00fd0063c26dc018f094f0063c02a4018f00b30063c11d4018f060f0063c18e4018f000d03a7402fe136e00bf84a7802fe036200bf8429802fe02e60614805ec0904017b0013005ec127c017b049b005ec125c017b0493005ec1204017b04e7005ec0f64017b0af303644022e0026008b824f8022e0936008b80288022e003e008b801e8022e0752008b801f8022e0086008b83608022e00a6008b81f28022e0606008b821a8022e0a22008b816c8022e0a5a008b824b8022e0926008b82478022e10e2008b82268022e0892008b82ea8022e0a06008b812f8022e0d9a008b821f8022e087a008b82208022e0da2008b838b8022e149a008b807e8022e0eda008b81788022e0762008b84db8022e129e008b82278022e0896008b8045802f60d8e00bd82ce802f6075600bd83a4802f6010600bd80d8802f60c2a00bd80b9802f610a600bd81e8802f609ce00bd81ec802f60f0600bd8364802f60a6e00bd80ee81fca011700530045c01440117001f0045c00f4011703a90045c00fc011703030045c10d4011705110045c10fc0117043d0045c1104011706d10045c1c5c01170a4d0045c004c0117049f0045c126c011700430045c1b040117080b0045c1db4011703010045c1134011704490045c1754011705030045c097c011706cd0045c0ba4011702f10045c286c011703b10045c14b4011704970045c124c0117048f0045c21c4011709850045c128c011704470045c1114011703050045c1de40117008b005ec0824017b024b005ec0274017b0165005ec0214017b09bb005ec06c4017b0515005ec01c4017b0b8f025d402760026009d8405802760a5a009d824f802760936009d824b802760926009d82478027610e2009d84db80276129e009d844b80276032e08e68045c111c011704450045c10fc0117043d0045c1104011706d10045c1c5c01170a4d0045c007c011703b10045c1db4011707790045c004c0117080b0045c20ec011703010045c0144011703a90045c10d40117044d0045c1124011705d50045c140c0117025f0045c1b34011702f10045c286c011706f90045c14b40117049f0045c126c011704970045c124c0117048f0045c21c4011709b70045c261c0117094f0045c2a94011706870045c211c011703ab0045c0594011701770045c24940e71005382968014e00260053824f8014e09360053824b8014e0926005382478014e10e2005380288014e003e0053801e8014e07520053821a8014e089a005382248014e0baa005382818014e04be005383668014e087e0053821e8014e0882005383688014e0e2e005385268014e01fa0053801f8014e0606005382888014e0086005383608014e10160053836a8014e1176005383b68014e10760053850d8014e0df2005381d88014e088e005382228014e0966005383bc8014e00a6008b827f8022e0116009d84118027616ca009d83ba81afa0117052d0045c004c0117049f0045c126c011704970045c124c0117048f0045c21c40117070b0045c253c011702df0045c27440117008b004ec11f4013b06c9004ec1c3c013b006505b44022e05be008b82968022e0026008b824f8022e0936008b824b8022e0926008b82478022e10e2008b84db8022e129e008b80f28022e0a32008b82998022e163a008b83c48022e0dd2008b84738022e004a06ec8029c004c00a700510029c007c00a7003d0029c0ea400a7003f0029c202c00a7052d0029c127c00a7049b0029c125c00a704930029c123c00a708710029c286c00a704b30029c1c2c00a704b70029c010c00a706c10029c10f400a708bb0029c20ec00a704350029c113400a704490029c175400a705030029c097c00a706cd0029c0d5400a706f90029c26dc00a7094f0029c0b6c00a709130029c17e400a702090029c0eac00a702490029c249400a702df0029c08a400a7083f0029c146400a70b5f0029c2c7400a700450029c225c11cd004380098010e093e0043824d8010e1446004385ab82842007f0435001fc004c007f049f001fc126c007f0497001fc12bc007f0501001fc1abc007f0a41001fc288c007f0a11001fc08240491003d84c3800f6089a003d8224800f6087a003d8221800f6007a003f8257800fe0606003f801f8010e086a004381578010e0ce2004382c0810ea007f003d001fc12bc007f0781001fc12dc007f0013001fc25f4007f052d001fc127c007f049b001fc125c007f0493001fc123c007f0871001fc2124007f080b001fc10f4007f08bb001fc1db4007f083b001fc0c0c007f0301001fc1b04007f06f9001fc0ec4007f0051001fc2614007f04a3001fc26dc007f0987001fc253c007f0443001fc2784007f070b001fc010c007f048b001fc2494007f0927001fc00fc00a702e30029c10ec00a706710029c275c00a702ff0029c0adc00a703a10029c2c8400a704c10029c1ce400a70b150029c04cc08b9) (ReplayFast.packedGroup 3 0x8b81358022e0a5a008b82478022e10e2008b84db8022e088e008b82208022e047e008b82408022e1136008b81778022e04a2008b83fb8022e0c5a008b826f8022e058207448033c004c00cf049f0033c126c00cf04970033c124c00cf06cb0033c286c00cf052d0033c123c00cf08710033c26dc00cf04410033c10fc00cf043d0033c13fc00cf08150033c1c0c00cf06110033c019c0b75005380098014e093e0053824d8014e00a20053800f8014e007a005381d48014e007e005380218014e0d82005384c38014e086a005382268014e0892005382ea8014e0a060053812f8014e087a005382218014e06060053821d8014e1016005383b68014e0d9a005381748014e05e20053850d8014e0762))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3030045c26dc011709870045c0b6c0117066d0045c08a4011702230045c20fc011705190045c15040117058f0045c235c011702970045c2a7c011706c90045c200c011700610045c018c0117008b005ec2dc40965008b80098022e093e008b824d8022e092e008b82498022e133a008b83658022e077a008b84c38022e087a008b82218022e0876) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x52d0045c004c0117049f0045c126c011704970045c124c0117048f0045c21c4011706cd0045c2674011706cb0045c00640117080b0045c10f4011708bb0045c20ec0117) (ReplayFast.packedGroup 0 0x117))))))
def a8 : List (Nat × Nat) := [(30,0x76a07c83cc1820b8), (31,0x38810007e83cc1820b8), (33,0x38a10007e83cc1820bb), (41,0x2000f30780304170078), (51,0x7c03cc1820ba05702b00f006e03600f8018004), (69,0x5540e283f41f00f307883301820bf05781b0078022), (78,0x2aa07142200f3060828409e04d), (99,0xaa814107981c40dc04d01f00bc02200e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa4d0029c014c013b0503004ec1754013b02f1004ec0ba4013b0615004ec05e408b90099800980266007a0099820d8026609560099840580266093e0099824d80266092e0099824980266084200998364802660a5a009982478026610e200998211802660ac20099800380266084a0099850d8026600a2009981d480266003e0099837c80266130e009984a780266133a00998339802660d9600998366802660032009982c68026602660b028031c00f400c7041b0031c12ac00c7076d0031c014400c704250031c0ea400c704210031c007c00c703b10031c004c00c709850031c261c00c704470031c111400c709270031c1d2400c704b30031c1b1c00c704c10031c287c00c702450031c08f400c70a970031c267400c709930031c166400c704070334400fe129e003f8223800fe088a003f804c800fe0e06003f857e800fe02c2003f80af800fe097e04c6801ec007c007b06f9001ec0ec4007b052d001ec004c007b049f001ec126c007b0497001ec124c007b048f001ec21c4007b0051001ec10fc007b043d001ec1104007b06d1001ec1c5c007b09b7001ec111c007b0445001ec00f4007f03a9001fc286c007f003f0031c0bfc00c7029f0031c0ac400c702b30031c0eac00c70a4d0031c0e7c00c701030031c018c013b0a41004ec13fc013b04af004ec1b04013b015b004ec0254013b083b004ec1db4013b080b004ec2694013b0703004ec1e64013b04c7004ec12fc013b078d004ec064c013b019d03114018e0a5a006380098018e093e0063824d8018e092e006382498018e091e006384388018e003e0063801e8018e087e0063821e8018e0882006383688018e0e2e006380288018e07520063801f8018e0562006385268018e0566006381cf8018e02060063814f8018e07560063817f8018e086a0063850d8018e0df2006381d88018e129e0063816d8018e00a60063852c8018e0a32006382de8018e0256006380318027610fe009d822e8027605d2009d823c8027605e2009d804e802f602d600bd80d1802f60d6e00bd855381bb2013b06af004ec2964013b0549004ec1404013b052d004ec004c013b049f004ec126c013b0497004ec124c013b048f004ec21c4013b0103004ec10fc013b043d004ec1104013b06d1004ec26dc013b0443004ec1854013b096d004ec0bcc013b0749004ec2bdc013b04c5004ec05340d910063800f8018e007a006380288018e07520063801f8018e053e006381d58018e0566006381cf8018e00260063824f8018e09360063824b8018e0926006382478018e086a0063850d8018e087e0063821e8018e0882006383688018e0e2e006381588018e149a0063816d8018e00a60063852c8018e0a32006380958018e095a006382548018e0122006382808018e09560063817f8018e0df2006382968018e10e2006384c38018e129e006382268018e026a0063809c8018e0342006385638018e0d6e006385538018e067a006383768018e12ba006384218018e11a60063851280caa00a7052d0029c004c00a7049f0029c126c00a704970029c124c00a7048f0029c21c400a701030029c0bfc00a704350029c1be400a703b10029c26dc00a709870029c253c00a7044d0029c112400a703010029c20ec00a7076d0029c202c00a709a50029c1d2400a700630029c176400a702e90029c117400a701430029c04cc00a701790029c051c00a70053004ec185c013b04b3004ec1e6c013b0739004ec03340e5d006380098018e1076006384d28018e087a0063845d8018e0602006382968018e093e0063824d8018e092e006382498018e091e006384388018e02060063817f8018e136e006384a78018e08820063821f8018e05e20063814e8018e0c2a006380b98018e02ca006380bc8018e08ba0063831b8018e1182006380298018e0966006383848018e112e00638161821d200a7052d0029c004c00a7049f0029c126c00a704970029c124c00a7048f0029c21c400a709b70029c253c00a70a1f0029c1b0400a703e50029c020c00a7064b0029c11bc00a70b6d0364400fe00a2003f800f800fe007a003f81d4800fe086a003f850d800fe0a5a003f8009800fe093e003f824d800fe092e003f8249800fe091e003f8438800fe136e003f8227800fe089a003f8224800fe0a06003f82ea800fe05e2003f812f800fe0d9a003f801f8014e0086005383608014e00a6006384ce8018e0d96006381f38018e00ce006380458018e0422006383368018e0496006381248018e00c6009d83e8802760e46009d83648027605a6009d854f802760832009d84da8150200c702110031c004c00c7049f0031c126c00c704970031c124c00c706cb0031c261c00c7043d0031c110c00c703030031c10ec00c706cd0031c26dc00c7005d0031c018c013b009d005ec1b1c017b0993005ec09ac017b0297005ec2a7c017b02d5005ec16bc017b06c9005ec0bbc017b03d9005ec0ef40c61008b82968022e0026008b824f8022e0936008b824b8022e0926008b82478022e10e2008b83658022e0032008b83608022e08a2008b84058022e1436008b80288022e0752008b800f8022e0df2008b821f8022e087a008b82208022e0da2008b84db8022e129e008b827f8022e102a008b83818022e0b76008b802e8022e10ae008b84f88022e099e008b82598022e0d8e008b85288022e0322008b803f8022e0aea008b828c8022e006a0b128033c14b400cf00130033c127c00cf049b0033c125c00cf04930033c123c00cf08710033c1b3400cf00510033c0ea400cf099d0033c1b2c00cf00190033c1b0400cf03e70033c202c00cf076d0033c0d5400cf0a1b0033c007c00cf06f90033c0ec400cf043f0033c10f400cf04410033c1b4400cf09b70033c253c00cf04470033c111400cf02df0033c022c00cf04ff0033c205400cf0067005ec1c0c017b0ad1005ec16ec017b09ef005ec1004017b005d005ec12cc017b06c7005ec131c017b0857005ec12fc017b04cf005ec100c017b0a51005ec0644160d) (ReplayFast.packedGroup 3 0x4f827f8013e00a6004f817f8013e0366004f80d78013e0a06004f80218013e0b02004f825b8013e0966004f82608013e05e2004f846b8013e052e004f844b8013e133a004f81088013e00ce004f82338013e009e006383658018e05aa069e8029c00f400a704250029c110400a7043d0029c10fc00a7052d0029c004c00a7049f0029c126c00a704970029c124c00a7048f0029c21c400a7001f0029c0ec400a704210029c1b2400a704230029c158400a7041b0029c1afc00a70a1b0029c12ac00a7076d0029c202c00a7003f0029c13fc00a700630029c20ec00a706f90029c269400a700510029c0ea400a704130029c1b4400a707170029c26dc00a7094f0029c113400a704490029c026400a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f83b6800fe0606003f824f800fe0936003f824b800fe0926003f8210800fe0d92003f8296800fe091e003f8438800fe0846003f82b0800fe000e003f8212800fe1436003f8028800fe0752003f835f800fe0826003f800f800fe0762003f84db800fe130a003f84c3800fe129e003f8226800fe0892003f8220800fe087e003f821e800fe007e) (ReplayFast.packedGroup 0 0xfe0026003f801e800fe0836003f8255800fe1016))))
def a9 : List (Nat × Nat) := [(30,0x798304170078), (31,0x1e60c103f81e00c2050), (69,0x38a0f807983041740ae05601e00d804d)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f0033c28ac00cf04af0033c202c00cf083b0033c14b400cf049f0033c126c00cf04970033c124c00cf048f0033c21c400cf094f0033c110400cf00d30033c034400cf05650033c1ccc00cf06bb0033c159c00cf06d30033c009c0bd5006381f48018e002e006381dd8180a00a704350029c113400a704490029c175400a702e90029c007c00a703e30029c0b2c00a700130029c127c00a7049b0029c28ac00a706c10029c12bc00a704970029c124c00a7048f0029c12cc00a706c70029c010c00a70a510029c06441171004380098010e093e0043824d8010e003e004385158010e0d82004382578010e0966004381f28010e089a004382248010e06060043821a8010e0b02004383668010e0a06004381788010e05f2004382968010e092e004382498010e091e004384388010e087e0043821e8010e0882004383688010e136e004382678010e0a2a004380218014e0d92005383e88014e0d96005384ce8014e113e005384dd8014e01fa005380a88115a0087043f0021c10f4008704410021c1b44008704cf0021c1be4008705150021c004c0087049f0021c126c0087001f0021c28ac008706c10021c12bc008704b30021c0f94008706c70021c261c008703030021c110c0087044d0021c1124008704350021c16040087043b0021c0be40087052d0021c125c008704930021c123c008708710021c26dc0087094f0021c010c00a705190029c020400a705790029c029c00a7039d0029c24e400a705770029c0a2400a7021b0029c2174094d004381678010e00260043824f8010e09360043800f8010e1456004383608010e095e004382598010e07ca004383638010e05f20043824b8010e0926004382478010e136e004384a78010e007e0043835e8010e00fe004380538010e1272004384dd8010e135e04a6801fc0b44007f0421001fc0834007f02290479400f60026003d800f800f61456003d8257800f61016003d8296800f6093e003d824d800f6092e003d8249800f6091e003d8438800f6136e003d84a7800f6112e003d8363800f6007a003f8364800fe0842003f801f8010e0b1e004383818010e0a320043835e8010e0322004381148010e041a0043828a8010e059e08f2801fc004c007f049f001fc126c007f0497001fc124c007f003d001fc1b24007f0421001fc14b4007f048f001fc21c4007f09b7001fc253c007f001f001fc28ac007f04af001fc225c007f0987001fc0c0c007f043d001fc110c007f044d001fc1124007f0435001fc1604007f043b001fc1b34007f05d5001fc0b2c007f080b001fc0c04007f044f001fc111c007f0441001fc1c94007f02e5001fc03f4007f00d5001fc1834007f0001001fc1ccc007f0489001fc0b04007f04df001fc00fc008705110021c0e74008708630021c29440cb5003f8009800fe0d8e003f8126800fe057e003f8210800fe0596003f800f800fe05f2003f8296800fe093e003f824d800fe092e003f8249800fe091e003f8438800fe087e003f821e800fe0512003f810d800fe0dae003f82f1800fe0ba6003f8142800fe08120262801ec14b4007b0013001ec127c007b049b001ec125c007b0493001ec123c007b0871001ec26dc007b094f001ec007c007b0a2b001ec12bc007b0897001ec1134007b0449001ec0c0c007b0435001ec1604007b06cd001ec0f8c007b0301001ec001c007b003d001fc183c007f00d50306400f60026003d824f800f60936003d800f800f61456003d8360800f6095e003d8259800f607ca003d8363800f6089a003d8224800f60606003d821a800f60b02003d8366800f60a06003d8178800f61016003d836a800f60a5a003d824b800f60926003d8247800f610e2003d821f800f6087a003d8220800f60da2003d84db800f6129e003d82c7800f60e06003d828c800f60d7a003d80c8800f60bf2003d8267800f60746003d80d6800f60106003d8053800f60162003d80b9800f60fa2003d8365800f6133a003d844f800f601fa003d829c81852003f052d000fc004c003f049f000fc126c003f0497000fc124c003f048f000fc21c4003f0051000fc10fc003f043d000fc1104003f06d1000fc26dc003f094f000fc1134003f0449000fc007c007b06f9001ec00f4007f0413001fc1084007f0423001fc106c007f0425001fc1b24007f0561001fc12ac007f03a9001fc286c007f0007001fc202c007f003f0021c133c0087051f0021c0acc00870a510021c1b34008705d50021c010c00a705750029c0ba400a706c10029c0fa400a700170029c0eec00a706030029c010400a7060d0029c225c00a7058f0029c1b1c00a70191028c400fe007a003f820d800fe0956003f83b6800fe084a003f850d800fe00a2003f81d4800fe0026003f824f800fe0936003f824b800fe0926003f8247800fe0846003f82b0800fe0826003f800f800fe0762003f8296800fe10e2003f821f800fe087a003f8220800fe0da2003f838b800fe130a003f8251800fe136e003f84a7800fe088e003f8222800fe009e003f801f8014e09760053814f8014e0a06005381788014e00a6006385268018e00c6006782fc8019e07320067825b8019e0ef20067844b8019e0382006780b28185200c7003d0031c109400c7043f0031c10f400c704410031c1b4400c707170031c261400c704a30031c004c00c7052d0031c127c00c7049b0031c125c00c704930031c123c00c708710031c106c00c704ab0031c013c00c7003f0031c12ec00c700530031c293400c700510031c0ea400c7029f0031c010c00c706c10031c202c00c7076d0031c286c00c706bf0031c108c00c705610031c108400c706c90031c007c00c703b10031c253c00c704470031c111400c704ff0031c2d9c00c707030031c13dc15f9005380098014e00a20053801e8014e084a005381d48014e089a005382248014e0836005382558014e0606005382098014e053e005382c08014e0d9a005382818014e05e2005380218014e133a005383368022a009f00ff0027c03ec0e5d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4970029c124c00a7048f0029c21c400a709b70029c111c00a704450029c110c00a707210029c13f400a7014903f6400f6086a003d8009800f6003e003d8515800f6095e003d836a800f60606003d824f800f60936003d8360800f60a5a003d824b800f60926003d8247800f610e2003d821f800f6087a003d8220800f60da2003d84db800f6129e003d8226800f60892003d8281800f60baa003d82c0800f605e2003d8174800f60d9a003d801e8014e0082005380548014e00620053802e8014e01b6005380b28014e00a6006780768019e00c6006782ba8019e14a2006782678019e00ce008583138021600320085836580216133a0085844f8021612f6008580428022e02aa061a8033c004c00cf) (ReplayFast.packedGroup 2 0x9800f80026145600098257800260a5a0009800980026093e0009824d80026092e0009824980026091e0009843880026129e000980b28002600a60009839780026001208868029c004c00a7001f0029c28ac00a704af0029c1b5400a705390029c14b400a7049f0029c126c00a7))))
def a10 : List (Nat × Nat) := [(4,0x38184441e60c104001fc0e2019), (15,0x3cc182078), (30,0x15502000fd07983040c0019), (31,0x17402000c105782a413e01c), (33,0x5c028012c08003f41e60e0060818009c038), (39,0x6ae0e281840a2011), (41,0x38185c01e60c104001fc0e204d), (49,0x8e017009a03b0100074032011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b28012c004c004b049f0012c126c004b04970012c124c004b048f0012c001c004b05610012c07ec004b04230012c007c004b0a2b0012c12bc004b080b0012c0c0c004b06c10012c14b4004b08710012c0144004b09850012c128c004b09870012c253c004b04410012c10f4004b04430012c10cc004b04110012c246c004b04f10012c1464004b058f0012c0024004b043b0012c09a4004b02710012c2454004b07b50012c2224004b069b0012c1b24004b06630012c0b24004b048b0012c2de4004b00970012c242c004b06130012c02bc00cd0009821980026095e0009818180026109a0009834580026081a04dc8003c007c000f0a2b0003c12bc000f02f90003c14b4000f00130003c127c000f049b0003c125c000f04930003c123c000f08710003c0144000f094f0003c10fc000f043d0003c0b2c000f03e30003c0024000f03a10003c001c004b00310012c009401330099004ec0e5c013b072f004ec1184013b0267004ec0444013b05d1004ec1c1c013b02c7004ec0eec013b0575004ec10cc013b01f9004ec09e4013b05e9004ec17c4013b0453004ec1034013b027f042540266004a00998003802660062009980208026600a200998252802660df20099800f8026607c600998009802661456009982578026610160099841d80266093e0099824d802660d820099829680266092e0099824980266091e0099843880266129e0099804c802760f62009d81f480276002e009d81dd802760d6a009d83e4802760072009d82b2802760dda009d80848206a004b00070012c0114004b00a90012c0144004b04a50012c1be4004b001f0012c0f8c004b00130012c28ac004b04af0012c202c004b052d0012c127c004b049b0012c125c004b04930012c123c004b08710012c0e6c004b04b70012c1c2c004b00670012c0094013b02a9004ec063c06990099800380266008a009980548026600a200998252802660df20099800f8026607c600998009802661456009982578026610160099824f80266093600998360802660a5a0099824b802660926009982478026610e20099804c802760a32009d82c780276004a009d82598027600ce009d82bc802760b3e03a48012c10f4004b001f0012c28ac004b04af0012c22ec004b00130012c20ec004b049f0012c126c004b06c10012c125c004b094f0012c113c004b044b0012c14cc004b07890012c2cd4004b02c90012c0094013b06bf004ec1bb4013b041b004ec0874013b02df03744026603f2009980038026601520099802880266094a0099837c8026607620099800f8026607c60099800980266093e0099824d80266092e0099824980266091e009984c3802660cb20099843680266091a0099851580266095e0099840580266107600998360802660a5a0099843880266130a009982518026611be0099813f80266128e009982458026600ce00998259802661246009984908026601da009983858026608c609288033c261400cf04a30033c014400cf048b0033c004c00cf049f0033c126c00cf001f0033c28ac00cf06c10033c10fc00cf043d0033c110400cf06d10033c1c5c00cf09b70033c253c00cf0a3f0033c27ac00cf008300534001e00260007800f8001e1456000782578001e1016000781818001e0a5a0007824f8001e09360007824b8001e0926000782478001e10e2000780288001e136e000784c38001e129e000782208001e087a000782218001e112e000783638001e00ce000781718001e0876000781348001e000e00998162802660b1e0099838180266069a009981b98026604fe009981148026603e2009982d4802660ada0099813180266049e009981268026608a6009984698026603be05c68003c004c000f052d0003c127c000f049b0003c125c000f04930003c123c000f08710003c26dc000f094f0003c007c000f0a2b0003c12bc000f08970003c1b1c000f09870003c0c0c000f043d0003c110c000f00670003c0b8c000f043b0003c09a4000f03010003c0144000f04470003c1c94000f00fd0003c0354000f03a50003c1834000f02bf0003c001c0133035d004cc108401330289004cc086c013305f5004cc169c0a35008b80f88022e04fe083c8033c007c00cf0a2b0033c12bc00cf052d0033c004c00cf049f0033c126c00cf04970033c124c00cf048f0033c21c400cf09b70033c253c00cf08970033c12cc00cf0a3f0033c1b1c00cf03e30033c0b2c00cf06c10033c0be400cf00510033c10fc00cf043d0033c110400cf06d10033c1c5c00cf09850033c128c00cf03970033c1cbc00cf06df0033c044400cf003d0033c021400cf07b10033c201c00cf00ab0033c059c00cf00670045c167c011709eb0045c122c0117008300534021603f209108033c007c00cf03e30033c28ac00cf04af0033c14b400cf00130033c127c00cf049b0033c125c00cf04930033c123c00cf08710033c26dc00cf094f0033c225c00cf04b30033c00f400cf00510033c129400cf03b10033c202c00cf076d0033c0be400cf09450033c0e9400cf014f0033c040400cf0ae10033c185c00cf034d0033c1d2400cf018f01d6400f6147e003d8028800f6094a003d81d8800f6003e003d8515800f6095e003d83b6800f60026003d824f800f60936003d8360800f60a5a003d824b800f60926003d8247800f610e2003d821f800f6087a003d8220800f60da2003d838b800f6136e003d84a7800f605fe003d8449800f60576003d8041800f6074a003d8053800f60e92003d80a7800f60202003d80b98185a0013001f0004c0f8c001300130004c28ac001304af0004c1b540013049f0004c126c001306c10004c14b4001304970004c124c0013048f0004c21c40013043f0004c10f4001304410004c1b44001309b70004c253c0013003d0004c0bfc0013029f0004c0ac4001302b30004c0e8c0013039d0004c133c001305390004c002400cf08970033c12cc00cf03e50033c020c00cf00a70033c05cc00cf00530033c1cbc00cf014f0033c04040c2d) (ReplayFast.packedGroup 3 0x52d004ec125c013b0493004ec123c013b0871004ec163c013b043d004ec22ec013b09b7004ec253c013b044f004ec112c013b0735004ec14cc013b0045004ec1e24013b061f004ec289c013b02c9004ec0b7c0f050099800980266093e0099824d80266003e00998515802660d820099802880266092e0099824980266091e009983d88026607d2009980fd80266095e00998405802660606009982968026610e2009984c2802660946009984db80266130e009984a78026608820099821e8026608860099836680266087600998593802660b8e009981348026604e2009981758026604fa0099813f802660b7200998245802660a320099817f80266012e009982c780266163a0099801a80266140a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbd8296802f6092e00bd8249802f6091e00bd8438802f6136e00bd84a7802f60c3e00bd8309802f605d600bd81fb802f60bda00bd8376802f604b600bd8096802f608ee00bd81d6802f605e600bd814a802f6128a00bd81d2802f60fd600a6804ec004c013b049f004ec126c013b001f004ec28ac013b06c1004ec00d4013b04af004ec202c013b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbd8360802f6095e00bd8259802f6010200bd8171802f60e5e00bd801e802f604ce00bd8230802f600a200bd8252802f60df200bd841d802f6060600bd8180802f605f2) (ReplayFast.packedGroup 0 0x2f6002600bd824f802f6093600bd800f802f61456))))))
def a11 : List (Nat × Nat) := [(3,0x55407983040c0019), (4,0x70836819a0c105d027813a099), (18,0x55407e03cc1c20cf06082740c0038), (30,0x8083f01e60e10608124082038), (51,0x5001fc0fc0798304082038), (66,0x38a10007c03841a80d0066830413a098), (69,0x8003841b80cf064831418209f), (76,0xaa80fc079838419e0cc0608270132038), (78,0x7022aa03cc1820b8027812403e01d), (94,0x23c0fc079838419e0cd060828009c03c01c007c03400e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48f0021c21c4008705190021c163c008700510021c0094008703a10021c001c008705610021c0c0c008703010021c1b04008709870021c253c0087043d0021c110c008703dd0021c0c14008700810021c00d4008705750021c239c008704110021c1dec008706cd0021c10ec008707b50021c0b240087003d0021c0154008707890021c02bc008700610021c05ac0085005580288015607420055821a8015600260055824f8015609360055824b80156092600558247801560a320055800f801561456005583608015601020055836680156007a005582818015605e2005581f28015607ba0055821f80156087a00558220801560da200558267801560df200558257801561076005581818015605f200558226801560896005581758015600aa006782538019e09ea006782c88019e0bfa006781798019e0a22006781ce8019e13760076802ac04bc00ab012d02b3400f60026003d824f800f60936003d800f800f61456003d8360800f607ca003d81ee800f6087e003d821e800f60882003d8368800f6099e003d8028800f60742003d84db800f6129e003d817f800f6053e003d8158800f6014e003d81d1800f6073a003d80b98014a006b0013001ac127c006b049b001ac007c006b0a2b001ac1b04006b0081001ac0f94006b03dd001ac0144006b03a1001ac12bc006b083b001ac0b3c006b0035001ec1454007b0529001ec0bfc007b03a3001ec2814007b012f001ec04b40acd0025800980096093e0025824d80096092e0025824980096091e00258003800960ac20025800f8009614560025825780096101600258181800960d82002582968009610e2002584c380096129e002582268009608920025821e800960886002580fd80096004a003d821a800f60a3e003d8159800f614a2003d82ea800f60d9a003d821d800f60aea003d8174800f604e2003d81f4800f6007a0055828c80156010e00558038801560b1e00558040801561616005583638015605d60055813481b72007b0013001ec127c007b049b001ec007c007b0a2b001ec1b04007b0497001ec124c007b048f001ec2944007b0575001ec0fa4007b052d001ec21c4007b051f001ec1b34007b0017001ec0acc007b044d001ec1124007b0435001ec1754007b02e9001ec1544007b02f1001ec12bc007b080b001ec0c0c007b09b7001ec261c007b094f001ec24c4007b0ae5001ec01bc007b06bf001ec1b1c007b04b7001ec0f5c007b007d001ec065c007b0041001ec02a4007b005d001ec180c007b00a7001ec283c007b03cd001ec27fc007b07d301b44009600260025824f8009609360025824b8009609260025824780096000e002582b080096003e0025851580096095e002583b6800961076002583608009600a20025821f80096087a00258220800960da20025838b80096130a0025825180096094a002581d8800960df20025801e80096004a005581cd80156096e0055802a8019e12620067835f8019e00fa006780378019e091600678033801d613d600758492801d6124e007580be801d6033e06248037c0aa4031d0055800f8015614560055825780156096e0055851f8015600260055829680156093e0055824d80156092e0055824980156091e005584388015600a2005581cd80156109200558405801560e160055801e80156094a0055837c8015607620055821e801561176005583b680156107600558181801560d820055817c80156136e005584a7801560a32005582a0801560a66005580408015613f60055805380156128a00558336801560d7a005584f78015613a20055830f80156166a005585bc81afa007b0051001ec1294007b06f9001ec0ec4007b0013001ec007c007b0a2b001ec12bc007b080b001ec10f4007b08bb001ec1db4007b0303001ec127c007b049b001ec1b04007b052d001ec125c007b0493001ec123c007b0871001ec253c007b0b63001ec0f5c007b03dd001ec1af4007b06bf001ec12cc007b0703001ec27bc007b0931001ec2124007b0519001ec024c007b0b79001ec14cc007b09d1030f4009600260025824f8009609360025824b8009609260025824780096000e002582b08009603f60025821180096003e0025851580096095e00258405800960d82002582968009610e20025802880096130a0025825180096136e002584c380096087e0025822280096004a003d83d8800f60132003d8171800f608c2003d8133800f60e5e003d804e800f6069a003d846f800f61262003d813f800f6128e003d835f800f60916003d81df800f60122003d80be800f6007a0055816680156006e005582d5801560b520055825e801560aca005580ec8015604520055812c801560d6600558235801560d7a0055803a8015604c6005583818015602c600558026818e2007b0985001ec128c007b0051001ec122c007b001f001ec004c007b049f001ec126c007b0497001ec1afc007b017d001ec28ac007b06c1001ec0244007b03bf001ec0fa4007b04a5001ec1be4007b03b1001ec12bc007b080b001ec1db4007b083b001ec0be4007b052d001ec124c007b048f001ec21c4007b09b7001ec253c007b003d002ac12cc00ab00f1002ac1cd400ab0925002ac249c00ab0199002ac01bc00ab007b002ac189400ab0793002ac1acc00ab0079002ac0bfc00ab03a5002ac159400ab0055005ec2414017b070b04d8400f60026003d824f800f60936003d800f800f61456003d8360800f607d2003d821f800f6087a003d8220800f60da2003d838b800f6129e003d801e802f600ce00bd84f5802f60bda00bd8056802f6031200bd834c802f605d200bd81e781812013b0013004ec007c013b0a2b004ec12bc013b02e3004ec1cbc013b049f004ec126c013b06c1004ec0fa4013b0051004ec1294013b06f9004ec202c013b02f9004ec14b4013b0497004ec124c013b048f004ec21c4013b09b7004ec253c013b058f004ec00d4013b009d005ec12cc017b0081005ec02f4017f00af005fc019c017f00a7005fc167c1289) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x358012800d6099e0035837c800d600a2003581d0800d6086a00358009800d6093e0035824d800d6092e00358249800d6091e00358003800d60ac200358211800d6003e00358515800d6095e00358405800d6060600358360800d605f200358296800d610e2003584db800d6089a00358222800d60a32003582c7800d600c200358040800d6006a004380218019e0aea006784738019e0a82006782718019e0822006783bd8019e053e006782728019e119e0067851a8019e09e2006783668019e0456006781798019e133a006781698019e0d7a006783658019e003207e08030c10fc00c3043d0030c110400c306d10030c009400c304cf0030c014400c303a10030c004c00c3049f0030c126c00c304970030c124c00c3048f0030c001c00c305610030c007c00c30a2b0030c12bc00c308bb0030c1b0400c304b30030c005400c302ff0030c0a7c00c302b10030c0e8c00c3039d0030c245c00c300970030c267c00ab0013002ac007c00ab0a2b002ac12bc00ab052d002ac127c00ab049b002ac125c00ab0493002ac123c00ab0871002ac212400ab06f9002ac261c00ab0659002ac1c9c00ab080b002ac1b5400ab083b002ac0c0400ab06c1002ac26dc00ab044b002ac0bdc00ab04f3002ac24cc00ab08cb002ac276c0e5d0015800f800561456001582578005606060015800a81452008700130021c007c00870a2b0021c12bc0087080b0021c14b40087049f0021c126c008704970021c124c0087) (ReplayFast.packedGroup 0 0x35821f800d6087a00358220800d60da2))))
def a12 : List (Nat × Nat) := [(10,0x4001fa0f30700304132040), (18,0x5540798384182060), (26,0x554079830413c060), (30,0x8083cc1c00c1030013408203e), (42,0x38195501fa0f306082000fe071037017809e03e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x303000ec1134003b0449000ec1454003b0503000ec1754003b0511000ec0bc4003b02e9000ec1e74003b0633000ec1b24003b010f000ec252c0ac1000780098001e093e0007824d8001e003e000785158001e0d82000782968001e092e000782498001e091e000784388001e00a2000784db8001e129e000782268001e0892000780038007613c2001d84f180076086a001d828f800760aa2001d81598007614a2001d83668007605e2001d82ea800760aea001d800b8007605d2001d81f480076003a003d81ee800f60082003d8023800f6007a005584c080156037a0055859c811ca007b0051001ec001c007b09e1001ec2674007b003d002ac017c00a90041800e8010600260041824f8010609360041824b8010609260041824780106000e004184f18010600a2004184f08010605660041800f80106145600418360801060106004180ae82d82007b0013001ec127c007b049b001ec125c007b003d0020c1afc0083001f0020c28ac008306c10020c124c0083048f0020c001c008309e30020c0144008309e10020c2944008305750020c0fa40083052d0020c21c40083051f0020c1b34008300170020c10d4008305510020c0bc4008309870020c12bc008303030020c10f4008304430020c10ec008309b70020c2674008306cb0020c1c8c008307d10020c16ec008302d30020c1b24008306e7040a400f6003a003d8009800f6093e003d824d800f6003e003d8515800f60d82003d824b800f60926003d8247800f6000e003d84f1800f600a2003d84f0800f614a2003d82ba800f607d2003d828f800f60d9a003d8257800f61016003d8296800f610e2003d84db800f6129e003d803e800f6007a004184c080106133a004180238010600aa0041802080176015a005d842f80176141e005d83b2801760cda0b60802ac004c00ab049f002ac126c00ab001f002ac28ac00ab06c1002ac125c00ab0493002ac123c00ab0007002ac278c00ab0051002ac278400ab0a51002ac15d400ab03e9002ac10d400ab044d002ac112400ab02b3002ac175400ab02e9002ac14b400ab0871002ac147c00ab06cd002ac005c00ab0987002ac12bc00ab0303002ac10f400ab0443002ac10ec00ab094f002ac018c00ab07cf002ac180c00ab0561002ac238c00ab02c7002ac108c00ab0271002ac13c400ab08f903314011e003a004780098011e093e0047824d8011e003e004785158011e0d820047824b8011e0926004782478011e000e004784f18011e00a2004784f08011e14a2004782ba8011e07d20047821a8011e089a004782248011e0566004782ea8011e05d2004782968011e10e20047828f8011e0d9a0047800b8011e129e004783638011e03220047857c8011e0a320047805681f3a007b0013001ec127c007b049b001ec007c007b0a2b001ec1b04007b001d001ec01f4007b03d7001ec125c007b0493001ec123c007b0007001ec278c007b0051001ec2784007b0a51001ec15d4007b03e9001ec10d4007b044d001ec1124007b02b3001ec1754007b02e9001ec14b4007b0871001ec147c007b06cd001ec005c007b0551001ec0bc4007b09b7001ec253c007b01bd001ec11cc007b00ad001ec2ce4007b07cf001ec1b1c007b0191028c4007600a2001d80038007613c2001d821a80076089a001d8224800760026001d824f800760936001d824b800760926001d82478007613c6001d8159800760baa001d81748007614a2001d82ba800760aa2001d8178800760a3e001d836680076003e001d851580076095e001d82968007610e2001d84db80076096e001d8259800761092001d801280076003a003d84c0800f6006a003d8179800f613360916801ac1154006b0155030d40076003e001d851580076095e001d8259800760026001d824f800760936001d836080076092e001d824980076091e001d80038007613c6001d80288007613c2001d8528800760aea001d81f480076086a001d8226800760892001d8159800760baa001d8174800760aa2001d8178800760a3e001d8366800760a5a001d843880076136e001d84a780076133a001d836580076003a0035842f800d600820035802e800d600c6003583e88011a003b001f000ec28ac003b04af000ec12cc003b0013000ec127c003b049b000ec125c003b0493000ec123c003b0007000ec278c003b0051000ec2784003b02b3000ec202c003b052d000ec21c4003b001d001ac1d94006b0519001ac08a4006b0211001ac07c40d610025800b80096136e002584a78009602ca002580ba8009610be002580728189a000f00130003c007c000f0a2b0003c12bc000f06d50003c127c000f049b0003c1b04000f04970003c124c000f048f0003c0144000f043f0003c10f4000f04410003c1b44000f00070012c1584004b0025001ac0e84006b04cf001ac00d4007b0931001ec1afc007b0043001ec0bfc007b029f001ec0ac4007b03a3001ec0e74007b0539001ec00f400ab0091002ac12cc00ab093d002a400f6087e003d821e800f60882003d8368800f6004a003d8267800f60026003d800f800f61456003d8257800f60daa003d8028800f60742003d824f800f60936003d824b800f60926003d8247800f6000e003d82b0800f6006a003d8021800f6053e003d81d1800f60562003d81ce800f60a72003d817f800f61262003d835f800f607ae003d837c800f60d82003d8296800f610e2003d84db800f6129e003d8225800f607ca003d852f800f6007a00618053801860e5e006180b9801861196006180808185a0087001f0021c28ac008704af0021c24c4008701ed0021c10d4008704230021c0c0c008702f90021c004c0087049f0021c126c008704970021c124c0087048f0021c261c0087044d0021c1124008704450021c10f4008704430021c1604008705150021c140c0087043b0021c0b3c008704110021c2b14008704f10021c234c008701df0021c179c008701d30021c1494008705110021c00fc0087021b0021c072c008702890021c19940bc5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x29f001ec2d84007b003d0020c0bc4008305d90020c0ba40083045d0020c18cc008309a50020c042c008300530397400f6136e003d800f800f6000e003d84a7800f610ee003d80cf800f602e6003d80dd800f60026003d8296800f6093e003d824d800f6092e003d8249800f6091e003d8438800f61456003d8257800f6009e003d841d800f60602003d8360800f60f3a003d830a800f60182003d8364800f602b6003d84d2800f616da003d843e800f6159608b2800ec26dc003b001f000ec001c003b094f000ec21dc003b0143000ec06ec003b02f5000ec10d4003b0013000ec14b4003b049f000ec126c003b0497000ec124c003b048f000ec21c4003b0a2b000ec12bc003b004f000ec0bb4003b) (ReplayFast.packedGroup 2 0x3b001f000ec001c003b01bb000ec0144003b09e1000ec10d4003b0013000ec14b4003b049f000ec126c003b0497000ec124c003b048f000ec21c4003b0a2b000ec12bc003b004f000ec20ec003b09b7000ec253c003b044d000ec1124003b0877000ec050c003b0173000ec0074007b))))
def a13 : List (Nat × Nat) := [(3,0x3cc182060), (14,0x15541e60c1038810407c03c), (18,0x2e20f306781b00b8050027813403a011), (26,0x17003c81c40dc06c028013c09a030), (33,0x4001fa0f3070030413e099)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c5002ac0e9400ab053d002ac21d400ab0b2b002ac165406b9005380098014e093e0053824d8014e092e005382498014e091e005382ba8014e130e0053828c8014e11ca0053846f8014e045a005381418014e03be05a88023c004c008f052d0023c127c008f049b0023c125c008f04930023c123c008f08710023c007c008f0a2b0023c12bc008f00070023c013c008f06c10023c0144008f09b70023c253c008f03e50023c06fc008f045d0023c050c008f08770023c0b7c008f007f0023c0204008f003d0023c0dcc008f047b028c400be003a002f8009800be0a5a002f824f800be0936002f824b800be0926002f8247800be10e2002f800f800be1456002f8257800be000e002f8027800be1016002f8180800be00a2002f84db800be129e002f80178011e0966004780df8011e008e0053828c8014e045a005384d78014e08f60053801e8014e10f60053835e8014e074a005381798014e0e060053858a81baa008f00130023c127c008f049b0023c007c008f0a2b0023c1b04008f03e50023c0074008f052d0023c125c008f04930023c123c008f08710023c12bc008f00070023c013c008f080b0023c26dc008f094f0023c163c008f00810023c182c008f00a9043b400be003a002f8009800be0a5a002f824f800be0936002f824b800be0926002f8247800be10e2002f800f800be1456002f8257800be000e002f8027800be1016002f8180800be0d82002f84db800be129e002f8227800be0896002f8385800be0e12002f8022800be005e0047828c8011e0f12004780208011e05920047835f8011e08360047811380872005f09b70017c004c005f052d0017c127c005f049b0017c125c005f04930017c123c005f08710017c007c005f0a2b0017c12bc005f00070017c013c005f094f0017c0074005f03010017c1c24005f00450017c0194005f002f0023c202c008f070b0023c0144008f022d0023c00f4008f059d0023c21ec008f03a50023c0bfc008f02f30023c2c540dd50041838580106011e00418513801060de60041801d80106005605648017c004c005f001f0017c28ac005f04af0017c202c005f052d0017c127c005f049b0017c125c005f04930017c123c005f08710017c0074005f070b0017c001c005f083b0017c1b04005f094f0017c19b4005f09af0017c26b4005f09ab0017c1af4005f05190017c1afc005f02df0017c1b94005f07c30017c00bc1395001d8009800760a5a001d824f800760936001d824b800760926001d82478007610e2001d800f800761456001d825780076000e001d80278007605da001d8181800760d82001d802880076136e001d84f080076003a004184c0801060562004184ce801060ce60041828a801060d9600418366801060032004180208011e096e004785618011e0ac2004780238014e16c2005383368014e0bfa005384d78014e135a0053835e8014e05d60053828c8014e161206be8023c007c008f00070023c004c008f049f0023c126c008f04970023c124c008f048f0023c0bb4008f00510023c2784008f001d0023c2604008f02b10023c1454008f0a2b0023c12bc008f03030023c0104008f0ac30023c1584008f010f0023c12cc008f04b70023c14b4008f08710023c19cc008f06cd0023c2674008f06cb0023c0064008f04350023c1134008f04490023c1754008f02e90023c140c008f02f10023c013c008f09b70023c253c008f01ab0023c049c008f06330023c1bac008f01450023c03940c4d0041800980106093e0041824d80106003e00418515801060d820041824b801060926004180288010613c20041824780106003a004184c080106133a004183658010607ce0041800380106136e004184a780106037e004180208011e01d60047843b8011e16c20047803f8011e0cda06bc8020c14b4008300130020c127c0083049b0020c125c008304930020c123c008308710020c0144008309e10020c0074008309810020c19cc008306cd0020c2674008306cb0020c00640083001f0020c28ac008306c10020c0f9c008304350020c1134008304490020c0ac4008305d50020c0ba4008305030020c0bc4008304af0020c001c0083004f0020c26dc0083094f0020c02a4008300b10020c037c008301430020c182c008307d10020c16ec008306270020c1174008306c90020c2054008300e30020c2a7c0d8d001d800980076093e001d824d80076003e001d8515800760d82001d80208007607ca001c8020c0bd4008300510020c2784008300070020c004c0083001f0020c28ac008304af0020c1b540083052d0020c127c0083049b0020c125c008304930020c123c008308710020c12dc008304b30020c0104008f00470029c0a7c00a705f90029c00f400a706bd0029c08b400a702270029c29ec00a705190029c273c0d7d004780208011e003e004785158011e095e004782598011e000e004780dd8011e05ea004780098011e0a5a0047824f8011e09360047824b8011e0926004782478011e10e2004780278011e0daa0047841d8011e0602004783608011e136e004784a78011e16c20047848b8011e024e004785718011e0e5e004784008011e1266004783478011e157e004780bd81bb20083001f0020c28ac008304af0020c12cc008304b70020c001c008301bb0020c0144008309e10020c004c0083052d0020c127c0083049b0020c125c008304930020c123c008308710020c013c008306c10020c253c008302df0020c00f400830b610020c025c008300910020c049c008300950020c1464008306bf0020c2db4008309310020c1b24008305610020c0544163d003d814f81672003b0051000ec2784003b0007000ec0bb4003b0013000ec127c003b049b000ec007c003b0a2b000ec1b04003b0497000ec124c003b048f000ec112c003b043f000ec10f4003b001d001ec0b7c007b0083001ec01f4007b007f001ec0204007b0b61001ec1afc007b06bd001ec25dc007b029f001ec14a4007b08c9001ec106c007b0207001ec0b3c11e5) (ReplayFast.packedGroup 3 0xd8257800361016000d818080036093e000d824d800360d82000d829680036092e000d824980036091e000d843880036130e000d84a780036005e000d800b8003601ae000d8006800660e360019825e80066008e001982598006600a60019800c8013605be004d811580136044e004d835e801360d7e004d80268015607ae005581df801560082005580158015600e6006c800cc004c0033049f000cc126c00330497000cc124c0033052d000cc123c00330871000cc00bc00330019002ac1b2c00ab001f002ac28ac00ab04af002ac0c0400ab00d9002ac005c00ab02c3002ac0b8c00ab0007002ac013c00ab02ed002ac014400ab09b7002ac253c00ab0441002ac10f400ab09ab002ac00f400ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f000cc28ac003304af000cc001c0033004f000cc0bb40033080b000cc1b0400330051000cc26dc00330987000cc253c003302df000cc08e40033022b000cc08b400330227000cc1af400330519000cc1afc00330703000cc2b3c00330561000cc1a6c00330515000cc1ec40033078f000cc01141461000d800e800360026000d800f800361456) (ReplayFast.packedGroup 1 0xcc007400330013000cc14b40033049f000cc126c00330497000cc124c0033048f000cc21c40033))))
def a14 : List (Nat × Nat) := [(6,0x1fe0f306783040bc04d), (12,0x3fc1e60d806082fc0bc049), (14,0x15541e60c1), (30,0x1fe0fd079833c1820be), (32,0xaa811e02f013c076037010007c022004)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d800e800f6000e003d8176800f61016003d817c800f6130e003d8220800f60d66003d8035800f60912003d8164800f6080e003d8562800f60cc2089c8006c004c001b049f0006c126c001b04970006c124c001b048f0006c00bc001b05610006c108c001b02d10006c238c001b001f0006c28ac001b06c10006c02ac001b00010006c0efc001b04af0006c1624001b09870006c0034007b06c7001ec237c007b0019001ec02d4007b00a9001ec0f74007b001d001ec14b4007b0871001ec001c007b004f001ec0bb4007b080b001ec0be4007b09b7001ec253c007b043f001ec10f4007b017d001ec01ac007b02c9001ec22a4007b02bf001ec2474007b05cf02db400be003e002f8515800be095e002f8055800be0002002f82c4800be05a2002f800c800be033e002f80c4800be02e6002f80a1800be001a002f8003800be037e002f81ee800be003a002f8393800be0026002f8296800be093e002f824d800be092e002f8249800be091e002f8438800be009e002f841d800be0d82002f8028800be129e002f8226800be0892002f817b800be021e002f856e800be0c6e002f8319800be05d2002f81fc800be0dda002f826d800be0df2002f831f800be094a002f80be800be086a002f823c800be0baa002f8178800be05260a128000c0074000300070000c004c0003001f0000c28ac000304af0000c202c0003052d0000c127c0003049b0000c125c000304930000c123c000308710000c261c0003094f0000c113c0003044b0000c1afc0003041b0000c0894000307b30000c274c000307830000c1584000304890000c0b2400030001042d4006600060019800980066093e0019824d80066003e00198515800660d820019829680066092e0019824980066091e0019843880066089e001982258006605be001980418006600fa0019803f800660102001981a7800660d7e001985b68006612ee0019820d80066043a001983d9800660d920019816a800660592001985bd81582001b00030006c0074001b001f0006c28ac001b04af0006c0c0c001b03010006c004c001b049f0006c126c001b06c10006c14b4001b04970006c124c001b048f0006c21c4001b09b70006c253c001b03050006c1504001b000d000cc02a40033002f000cc225c0033007d000cc158400330931035f400360006000d800f800361456000d8257800360606000d818080036060a000d82a08003605a2000d822080036000e000d817680036087e000d82aa80036037e000d800980036093e000d824d800360d82000d81f2800360a5a000d824b800360926000d82478003610e2000d8027800361076000d84db80036130e000d84a78003601d6000d843b80036094e000d803e8003600fe000d837c800360d7e000d85b6800360d7a000d83b88003614fe000d83d9800360d92000d84708003611a6000d82b08003616e6000d808780036169e08c28001c0074000700130001c14b40007049f0001c126c000704970001c124c0007048f0001c21c40007001f0001c28ac000704af0001c001c0007004f0001c202c000706c10001c26dc000709870001c253c0007044f0001c112c0007000d0001c1b1c000704b70001c0f94000700190001c00f4000708770001c01f40007007f0001c0204000706bf0001c2db4000706bd0001c14640007041b0001c087400070a7f0001c1b24000707b30001c0b24000704890001c1584000706fb0001c000c008b0031042d400f6003e003d8515800f6095e003d8006800f6096e003d8009800f60d8e003d800e800f6093e003d824d800f60d82003d8296800f6092e003d8249800f6091e003d8438800f6136e003d84a7800f60152003d844b800f60ac2003d8017800f600fa003d8040800f60d7e003d83b781462005f00130017c127c005f049b0017c125c005f04930017c123c005f052d0017c21c4005f09b70017c253c005f001f0017c28ac005f04af0017c0074005f06c70017c02a4005f08970017c1584005f00070017c013c005f09870017c0c04005f079b0017c1c24005f00b70017c02d4005f06c10017c12dc005f03e50017c202c005f09f90017c1464005f07b30017c1afc005f03bf0017c2204005f05650017c1d3c005f03b503eb4006600260019824f8006609360019800f8006614560019836080066095e0019800680066096e001981f2800660d8e0019800e80066000e00198180800660a5a0019824b800660926001982478006610e2001984db80066129e0019816f80066045a0019843b8006613f205188006c0074001b00070006c004c001b001f0006c28ac001b04af0006c202c001b06d50006c10f4001b08bb0006c127c001b049b0006c1b04001b052d0006c125c001b04930006c123c001b08710006c0034003302eb000cc14c4003305fd000cc0bcc00330299000cc1af400330703000cc0064005f02df0017c08b4005f02270017c1464005f06bf0017c13a4005f01290017c227c005f09cd0017c12cc005f00b302bc4006600260019800f800661456001982578006610160019829680066093e0019824d80066092e0019824980066091e0019843880066003a001980068006605d6001982988006605320019835e800660e0600198179800660bfa0019800380066107600198180800660d820019802880066136e001984a780066007a001982ce80066094a001981d28006605fe0019837c800660ee2001982598006607ba001981f28006600fe0019823980066018e001983f581cba001b00130006c14b4001b049f0006c126c001b04970006c124c001b048f0006c21c4001b001f0006c28ac001b04af0006c001c001b004f0006c0bb4001b076d0006c1b04001b02f90006c0144001b09b70006c253c001b04470006c10fc001b04450006c10f4001b000d000cc1b340033072f000cc11840033010b000cc173c003300190017c26ac005f003d0017c0e94005f04a50017c2b8c005f04590017c0ec4005f02f30017c050c005f07790017c21ec005f04b30017c15e40a31) (ReplayFast.packedGroup 3 0x1430006c02dc001b00b50006c02ac001b00130006c127c001b049b0006c007c001b0a2b0006c1b04001b03e50006c0f74001b00030006c14b4001b04970006c124c001b048f0006c21c4001b04af0006c001c001b004f0006c0bb4001b076d0006c20ec001b00510006c26dc001b094f0006c111c001b04450006c0b44001b00010006c0efc001b002f0006c1584001b08e30006c0034007b03ad001ec129c007b0043001ec0ec4007b06f9001ec0ac4007b0243001ec0e9c007b003d0022c05fc008b01810022c131c008b06ed0022c12fc008b0ab70022c2024008b0187022f400f60846003d8009800f6093e003d824d800f6003e003d8515800f60d82003d81df800f6095e003d82c4800f60006))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd800f800361456000d83608003607ca000d800180036003a000d829680036092e000d824980036091e000d843880036095e000d800380036009e000d840580036087a000d845d80036136e000d84a7800360152000d8057800360032000d8006800be0a32002f82c7800be1442002f843e800be16ea002f808781582001b00190006c05cc001b) (ReplayFast.packedGroup 0 0x360026000d824f800360936))))
def a15 : List (Nat × Nat) := [(0,0x2300f3060827c082036), (1,0x3fc1e60c1), (6,0xa083cc182041)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1382258004e088a001383648004e00260015835f8005603b6001584518005608da066a8009c0f84002700010009c28ac002703810009c154c002704a10009c1274002704d30009c12bc002704b50009c05040027013b0009c1624002703bf0009c012c00270013000ac01b4002b0091000ac0234002b0393000ac11ec0d79000d84c3800360002000d851580036095e000d825a8003611be000d81a9800360aa6000d825080036093a000d8269800360926000d82478003610da000d8246800360d86000d824d80036093e000d84df800361062000d81c0800360962000d8181800360316000d80a080036027a000d809d800360266000d84db80036129e000d816e80036083a000d8213800360d7e000d836480036077e000d84538003612f2000d83a580036138a000d80f580036148a000d847e80036001a00158009800560096001580348005600da001580be80056011a001581c98005608f606bc8009c0004002705530009c12840027049d0009c134c002704930009c26dc002703b50009c0ee4002705c90009c1a7c002701510009c1b2c0027021901c6400360002000d8361800360936000d824f800360aa6000d825080036093a000d8269800360926000d824780036137e000d84db80036130e000d8244800360aca000d80e18003600b6000d82da800360586000d80eb8003606c2000d81f380036077a062e8001c0004000706c30001c126c0007049f0001c154c000704a10001c1274000704d30001c124c0007048f0001c26fc000704af0001c20c4000703810001c12c40007013f0001c04e4000709870001c253c000705190001c13bc000707890001c0b24000700070001c1afc0007041d00014001e0f12000785138001e00560007801d81592000704af0001c154c000700010001c1b0c000708310001c261c0007049b0001c127c000704a10001c1274000704d30001c124c0007048f0001c26fc000704b10001c1464000704ef0001c20e4000704b50001c26dc0007044f0001c112c000706bf0001c1e0c000709610001c228c0007046d0001c0b7c000705e50001c0b540007036d0001c167c00070a7b031c40006129e00018227800060896000182968000600260001824f8000609360001824b800060926000182478000610e20001800f80006145600018257800060d820001840580006003a000180008000e0966000383858000e001a000382b08000e08460003800c8000e005e0003828c8000e0006000780188001e0272000780998001e16ea000783c48001e00820007816f8001e059207828001c004c0007049f0001c126c000704970001c124c0007048f0001c0034000705610001c0004000700030003c001c002b02ed000ac007c002b0051000ac0bfc002b01ab000ac0054075900318017800c6003200318009800c6093e0031824d800c6092e00318249800c6091e00318006800c60ac200318296800c610e20031800f800c6145600318257800c6000e00318027800c6130e003184a7800c608820031822e800c60c6e00318174800c602160031823f800c60e5e00318230800c6023a003182ba800c611ce00318219800c608220031848681dda005f00190017c004c005f049f0017c126c005f04970017c124c005f048f0017c0034005f05610017c108c005f052d0017c21c4005f001f0017c28ac005f04af0017c001c005f004f0017c253c005f02d10017c238c005f002f0018c00c4007b045d001ec18dc007b02e9001ec0b9c007b010b001ec1cbc007b011d001ec15d4007b0875001ec1044007b0483001ec077c11e100318009800c6093e0031824d800c6092e00318249800c6091e00318006800c60ac200318000800c6000e00318176800c6034200318018800f6007a0043815880052007b002f001ec004c007b049f001ec126c007b0497001ec007c007b0a2b001ec12bc007b0493001ec123c007b000d001ec1584007b0931001ec1afc007b0019001ec0004007b04b3001ec000c007b076d001ec1b04007b0051001ec2614007b04a3001ec1294007b048b001ec0ec4007b0091001ec05f4007b09270312400c6002600318296800c6093e0031824d800c6092e00318249800c6091e00318438800c6003e00318515800c6095e00318003800c6009e003184db800c6003a003184a7800c6000200318259800c6130e00318180800c60266003183cd800c6057e003180a3800c6003200318405800c60e1600318001800c605f20031848b800c617060031839c81cba005f00130017c127c005f049b0017c125c005f04930017c123c005f000d0017c1584005f00030017c001c005f02ed0017c007c005f00510017c0bfc005f01ab0017c010c07590019800f8006614560019825780066000200198259800660006001980038006605da001980098006610760019849e800660ee20019825381be2001b001f0006c28ac001b04af0006c0004001b04b30006c0074001b00130006c14b4001b049f0006c126c001b04970006c124c001b048f0006c21c4001b00070006c013c001b09b70006c253c001b010f0006c225c001b01330006c0034003301ab000cc049c0c6d000d8296800360026000d824f800360936000d824b800360926000d82478003610e2000d84db80036129e000d800f800361456000d825780036003a000d8000800360966000d844b800360266000d800380036021e000d800180036009e000d841d8003600a2000d8226800360892000d81d680036094e000d821a800360df2000d83b8800360c6e000d822d8003605fe000d817481752000300130000c14b40003049f0000c126c000304970000c124c0003048f0000c21c40003001f0000c28ac000304af0000c001c0003004f0000c0c04000306c10000c26dc0003094f0000c0f94000301bf0000c0034000308770000c01f40003007f0000c0204000306bf0000c2db4000305190000c1ecc000306c90000c000400330561000cc2acc00330031000cc04d40033010f000cc1cbc00330a8f000cc035c0c65) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x10006c05e4001b06c30006c0054001b038d0006c0d4c001b05530006c1284001b049d0006c134c001b04930006c123c001b086d0006c1234001b049b0006c127c001b09bf0006c28ac001b04af0006c20c4001b03810006c12d4001b03030006c04cc001b01370006c261c001b094f0006c0034001f00130007c1224001f05650007c0764001f00190007c1d2c001f01eb0007c29cc001f01c30007c271c001f05cb0007c15d4001f0a4b0007c0d84001f02c70007c003c003b0037030340066130e001982a9800660002001983618006610620019824d80066093e0019825080066093a001982698006609260019824780066137e001982448006603b200198258800660602001984db80066129e0019841a80066110a0019838480066057e0019844880066090a03368009c0004002706c30009c126c0027049f0009c154c002704a10009c1274002704d30009c124c0027048f0009c26fc00270a2b0009c12bc002704b10009c04cc002709b70009c253c00270013000cc0c4c003309f5000cc229c003306fd000cc1b2c003306c9000cc1e9c08fd001380008004e1456001382578004e096a001381818004e03d6001384e48004a002b049b000ac127c002b0509000ac154c002b0a2b000ac12bc002b0839000ac0004002b04b1000ac25ec1371001380008004e1456001382578004e096a001382a98004e0d86001380f58004e11fa0013815e8004e09420013824e8004e09a6001382498004e089e) (ReplayFast.packedGroup 0 0x1b))))
def a16 : List (Nat × Nat) := [(0,0x1e60c1), (1,0x5841e60ba04f02640bc040), (3,0x55408f0178076037010007c01c004), (6,0x5841e609f04c82000f2040), (10,0xcba17007982000f2071)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f50017c1d2c005f0a450017c253c005f01370017c0e04005f075d0017c20c4005f05650017c2074005f01350017c1104005f043f0017c10f4005f002f0018c0b84006307bb0018c2104006304cd0018c1b1400630a5d0018c0e2c006301ef0018c09fc006302770346400be0002002f8014800be095e002f8258800be02f2002f809b800be136e002f84a7800be0aa6002f823f800be0e62002f8283800be152a002f81c6800be0e2a038a8014c00340053013d0014c04e4005301370014c0004005305530014c12840053049d0014c261c00530a370014c287c00530a2b0014c0e3c005306c30014c134c005303250014c126c005304930014c127c0053048f0014c26fc0053000f0014c12c4005308310014c20740053057f0014c004c005302310014c258c00530a470014c15d4005303610014c00a4005f03910017c10c4005f0a430017c13e4005f02cd0017c0784005f02d70017c2834097900298000800a6143e00298361800a609360029824f800a60aa60029851b800a61456002981c7800a6001a00298192800a6001e0029840e800a609620029825a800a6027200298418800a60afe00298009800a608f6002981c9800a60a3a00298250800a6093a00298269800a6092600298247800a60462002984b1800a60aea002981dd800a6148e002981b0800a614ae0029835f800a607aa0029800f800a61072002981a9800a60632002980d0800a6026a0029809b800a6129e00298220800a6087e0029821e800a616de002983e2800a6031a00298398800a60d8a00298324800a6005204cc8009c000400270a1f0009c1b0c0027049b0009c127c002705530009c12840027049d0009c134c002704930009c123c002709bf0009c28ac0027038f0009c28dc002709870009c14640027098f0009c13bc0027002b0009c0ddc0027022f0009c107c09d5000f80008003e0d86000f824d8003e093e000f82a98003e0942000f824e8003e09a6000f82498003e091e000f84df8003e0272000f809a8003e130e000f84a78003e089a000f82548003e0956000f83b08003e101a000f81ea8003e083e000f81898003e14b2000f828c8003e0046000f853c8003e0ec6000f825e8003e12ba096a8006c050c001b00010006c154c001b04a10006c1274001b000d0007c003c0027038f0009c134c0027042b0009c124c002700130017c2904005f002f0018c12ac006307610018c203400630a590018c2584006303130018c15240063076b0018c1d7c10dd002f8000800be0aa6002f8250800be093a002f8269800be1482002f81a9800be0926002f8247800be10da002f8246800be0d86002f824d800be093e002f84df800be02f2002f8099800be0272002f84c3800be0606002f8258800be096a002f82bf800be005e00318118800c6003e00318523800c606c2003184fa800c60e9600318522800c603d60031847e800c611da00318109800c6041e00318130800c6071a00318364800c6106e0031857482b22005f057f0017c0004005f06c30017c154c005f081d0017c20c4005f04b50017c12c4005f04a10017c1274005f04d30017c2904005f049b0017c127c005f04930017c123c005f09bf0017c261c005f05190017c263c005f04ef0017c00ac005f03770017c08bc005f09610017c2664005f0a070017c1d7c005f09950017c105c14e9002b84df800ae130e002b84a7800ae089a002b8513800ae059a002b8521800ae085e002b82ba800ae0066002b8367800ae097a002b816f800ae0406082e8009c0004002705530009c12840027049d0009c050c0027000d0009c003c002704d30009c124c0027048f0009c1b0c0027049b0009c127c002704af0009c12c40027081d0009c004c005705190015c263c0005001380008004e095e0013825a8004e0286001380068004e001e001381c08004e071e001382158004e0aa6001382508004e093a001382698004e027e00138009800ae003e002b800e800ae0122002b8046800ae0726002b823d81af2003f02d1000fc154c003f0001000fc1b0c003f0839000fc12c4003f049b000fc127c003f0509000fc1284003f049d000fc134c003f0493000fc123c003f043d000fc110c003f02f3000fc14d4003f0959000fc25ec003f0393000fc1af4003f038d000fc0a84003f0237056f400760002001d8361800760aa6001d825780076103a001d825a800760962001d81c0800760936001d824f800760942001d824e8007609a6001d809f800760342001d800c800760d7a001d823d800760726001d828e800760e26001d831280076030a09c4800cc154c00330001000cc1b0c00330839000cc20c4003304b1000cc126c0033049f000cc12840033049d000cc134c00330493000cc123c003309bf000cc14240033080504e64004e0aa6001380008004e0d860013841c8004e1062001382588004e09360013824f8004e09420013824e8004e09a6001382498004e091e001384df8004e0a12001384db8004e089e001382258004e06ee001383b78004e0cfa001380ed8004e1146001382368004e07260013816f8004e05aa001381b68004e0a6a00138402818e2001f00010007c26dc001f094f0007c2704001f0a1f0007c1194001f07810007c0e1c001f02df0007c1a84001f00810007c0df4001f067d01a54003602f2000d8099800360286000d8000800360aa6000d825080036093a000d84db80036129e000d822080036087e000d821e800361456000d8257800360962000d825a80036001a000f81ee8003e0146000f851f8003e147a000f81f28003e07de000f82688003e0d82000f81a88003e066a000f82498003e0936000f800a8003e1296000f82478003e093e000f84778003e0d92000f84df8003e10da000f84c48003e114e000f82468003e04f6000f83a58003e03e609008006c0004001b0a2b0006c12bc001b04b10006c154c001b04a10006c1274001b06c30006c134c001b049b0006c2074001b04930006c127c001b048f0006c0034001f05190007c263c0005) (ReplayFast.packedGroup 3 0x3db0051400c6000200318014800c6095e00318258800c609360031824f800c60a12003182a9800c610720031837c800c6096a0031823d800c6094e0031829a800c6103a0031828e800c60f3e00318181800c602f200318099800c6034200318250800c6093a003184c3800c609a6003181c0800c6092600318247800c6137e00318436800c613ea00318246800c60e9600318522800c6005e003181c7800c6002a00318499800c6071a0031816f800c615420031814b823d2005f00010017c00a4005f04af0017c12d4005f03030017c126c005f049f0017c1424005f079f0017c154c005f04a10017c1274005f04d30017c124c005f048f0017c21b4005f048d0017c04cc005f04b10017c26fc005f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f824d800be093e002f8250800be093a002f8269800be0926002f8247800be137e002f82b2800be0776002f816c800be0a12002f841c800be0962002f809f800be026a002f84db800be0062002f81b6800be0e9a002f84ac800be005e003d8402800f6071e003d830e800f607c6003d81db800f6077206088019c0004006709b70019c253c0067) (ReplayFast.packedGroup 1 0x2f84a7800be026e002f8000800be0052002f80a1800be07e2002f8019800be0702002f83ae800be095e002f82a9800be1062))))
def a17 : List (Nat × Nat) := [(6,0xb083cc132080), (7,0x7102c20f907982bc080019), (9,0x11e07982ec13c09802a013c074004), (12,0xe284b81e606e02000f806e02f), (14,0x16107982e813e080037010007c037), (15,0x38a0f9079827c0de040), (20,0xb083cc176080), (21,0x6af2e804781e60bb05781780a803a01b807c01c004), (23,0x65d0b083f41e609f04000b403a019), (25,0x2800f30400104078019)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7001cc13ec00730377001cc26640725002f824d800be093e002f8000800be0aa6002f8250800be093a002f8269800be0926002f8247800be137e002f8284800be1072002f8418800be096a002f8258800be129e002f829a800be01ce002f8074800be0726002f823d800be1332002f828c800be000e06be8010c126c0043049f0010c1424004306f90010c154c004300290010c12bc004308390010c2074004308310010c0004004304b50010c12c4004301390010c12840043049d0010c00f4004304d30010c0e04004300390010c1af4004300210017c0cdc005f002f0021c01140087047b0021c14d4094d00218000800860aa60021825080086093a0021801e8008609a60021801c800860d7a0021801480086095e002181c0800860042004381b08010e00860049824d80126093e00498284801260f3e0049824980126091e0049843680126091a004984df80126107200498418801260962004980bc80126026e004984c380126008e004983a58012604160049802580126097a004980e8801260402004980248013614da004d84bd80e32009703bb0025c00040097094f0025c1134009700370025c1f24009706410025c1ad4009703890025c0ba4009702c30025c0a4411a10049810580126086e0049800080126136e004980e8801260402004982d28012614da00498178801260522004981c68012608aa0388801cc126c0073049f001cc14240073079f001cc000400730553001cc12840073049d001cc00f4007304d3001cc124c0073048f001cc21b40073048d001cc26fc00730021001cc0d8400730029001cc0e04007304af001cc20e4007304b5001cc12c400730303001cc261c00730959001cc011400730575001cc011c0073074b001cc236c00730a45001c4011e0776004780008011e0962004780998011e026e004784db8011e129e004782a98011e110a004783e681cca00730043001cc10dc00730001001cc154c007304a1001cc1274007304d3001cc124c0073049b001cc127c00730135001cc009c007302e3001cc0a4400730a61001cc1cc400730551001cc1b2400730a6504874009e07760027824d8009e093e002780008009e0aa6002782508009e093a002782698009e0926002782478009e137e0027840e8009e10620027809a8009e026e002784c38009e129e002782208009e087e0027821e8009e0712002784208009e0f92002783528009e097a002782b28009e0072002780e88009e0d8a002782668009e004e00478023801260d920049810a80126039205c28023c26dc008f094f0023c012415fd0045824d80116093e00458284801160f3e00458000801160aa60045825080116093a0045801e8011609a60045824980116091e0045843680116091a004584df801160042004581b0801160052004581c08011605f60045837c80116095e0045840e8011610620045825a801160962004581818011602f200458099801160272004584db80116129e0045834480116005e004581c4801160e3e004583a580116132e0045810c80116042a004581c6801160d920045841b801160c2e0045846280116029609c48021c126c0087049f0021c14240087079f0021c0004008705530021c12840087049d0021c134c008704930021c123c0087086d0021c1234008709bf0021c0bec008706f90021c2074008708310021c12d4008704b10021c0c0c0087013b0021c04cc008701390021c26dc008709870021c253c008703c30021c0f24008703e90021c0cdc008706890021c00bc008703890021c2104008708df0021c1c7c0087074b0021c2914008701d50021c265c008701e70021c16d40087020b0021c0854008702bf0021c07140087036d0021c1b240087062b0021c01240911003d824d800f6093e003d8284800f60df2003d8000800f60052003d8257800f6096a003d8258800f60606003d80bc800f60286003d84db800f6130e003d84a7800f60aa6003d8220800f6087e003d821e800f60886003d8232800f60f02003d8019800f60972003d81e5800f6147a003d81f2800f6002a003d8477800f60aee003d852a800f613ee003d8147800f6121e003d8253800f612ca003d8410800f61022003d8044800f605de003d82af828e2004300290010c050c004300010010c26dc0043094f0010c0084007b0031001ec0f6c007b03ed0051400c605b20031824d800c6093e00318284800c60aa600318257800c610720031840e800c6106200318000800c6096a00318258800c6027e0031809c800c609420031824e800c6136e00318269800c607020031819b800c6092600318247800c6137e00318017800c60062003d81c9800f608f6003d84a4800f606da003d83a6800f6100a003d84ac800f60c22003d8046800f614ee03768018c126c0063049f0018c14240063079f0018c0004006305530018c12840063049d0018c134c006304930018c123c0063086d0018c1234006304af0018c04cc006304b10018c26fc006309f50018c1d2c006301390018c20c40063081d0018c0e040063002f0018c079c006304b50018c0c0c006309970018c2914006309870018c236c006304390018c0f9c0063013d0018c04ec006309b70018c2504006305b50018c0afc006301cf0018c24fc006306c90018c1efc006303df0018c0ef40063062d0018c0e240063062b0018c0ffc0063058b0018c015c1389002f8000800be0aa6002f8250800be093a002f8269800be0926002f8247800be137e002f8284800be0df2002f84c3800be129e002f828c800be131e002f8277800be000e002f83c4800be06ee002f84ab800be12c2002f830f800be1292002f804b8129a0043049b0010c127c004300290010c12bc004305530010c2074004308310010c0004004304b10010c04e4004301430010c04dc004304a10010c1274004309870010c253c004303f10010c00cc004304d30010c0e04004304930010c1d740043048f0010c26fc004305650010c00bc004305190010c263c004304ef0010c00840f11) (ReplayFast.packedGroup 3 0x8310002c12d4000b04b10002c04cc000b01a10002c04e4000b01350002c26dc000b09870002c253c000b044b0002c235c000b002f0002c00e4000b03470002c11ec000b04a70002c1474000b0af50002c121c000b02df0002c0ddc000b09910002c29f4000b0a770002c1b24000b08d30002c1224000b027f0002c229c000b03df0002c00140087003d0021c1d2c008705750021c1b6c008703bb0021c0b240c11003d80ef81c3200730139001cc00a4007304af001cc000400730381001cc00bc0073049b001cc127c00730553001cc12840073049d001cc134c00730493001cc123c007309bf001cc207400730831001cc12d4007304b1001cc068400730987001cc253c0073098f001cc13bc0073))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2785228009e0776002781f58009e026e002784a78009e08fe002783988009e08c2002783e28009e004e03608002c126c000b049f0002c1424000b079f0002c0004000b05530002c1284000b049d0002c134c000b04930002c123c000b086d0002c1234000b09bf0002c00a4000b03810002c1be4000b00210002c1294000b04af0002c2074000b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2781818009e09360027824f8009e0a12002783cf8009e0aa6002782508009e093a002782698009e0926002782478009e10da002782468009e137e002780238009e0e96) (ReplayFast.packedGroup 0 0x2780008009e096a))))))
def a18 : List (Nat × Nat) := [(2,0x19742c20f30578200080019), (16,0xcba16107e83cc100019), (19,0x32e87142c20f304701f409004001d80bc03a019), (24,0x65d0b083f41e60ba02000b4038019), (30,0x3841bc0be04f827411c08b), (35,0x65d2aa07142c20f301d8074032011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d833f8007608c2001d81c0800761602001d800e800a606da00298253800a612b200298402800a6012a07e28013c0034004f00010013c0d84004f03530013c154c004f04a10013c1274004f04d30013c124c004f048f0013c21b4004f048d0013c1b0c004f049b0013c127c004f09bf0013c26dc004f094f0013c04cc004f04b10013c1424004f06f90013c006c004f04b90013c0014004f02ff0013c1bdc004f06c90013c229c004f074b0013c12d4004f03030013c04dc004f09870013c112c004f04490013c10f4004f02e30013c2104004f08bf0013c22f4004f07150013c177c004f05610013c243c004f02550013c2a54004f0aef0013c29040061001b80008006e096a001b82588006e001a001b81a98006e0aa6001b82508006e093a001b82698006e0926001b82478006e10da001b82468006e0d86001b824d8006e093e001b82848006e0df2001b84df8006e000a001b817f8006e027a001b80998006e136e001b82268006e1456001b81c08006e004e001b81c68006e170a001b800e8006e0722001b82538006e0af6001b80d58006e06c2001b81c58006e07ce001b84fa8006e14a6001b83d18006e0e96001b82ba8006e0712001b800d800a60052002d8178800b61006002d82dd800b60d92002d854f81d320053000d0014c0004005300050014c0bfc0053057b0014c0d84005303e70014c154c005304a10014c1274005304d30014c04f4005301370014c26dc0053094f0014c1134005305930014c17fc005302e90014c1d34005306030014c2a2c103d002782a98009e0002002780068009e0d860027841c8009e09620027824d8009e093e002782848009e000a0027817f8009e02f2002784db8009e089a002782248009e036a002780dd8009e12f60027841b8009e02aa002781c88009e07160027830d8009e05e2002782eb8009e10320027821b8009e0712002780ab80d82003b0001000ec0034003b06c3000ec154c003b0831000ec12d4003b04b1000ec126c003b049f000ec1284003b049d000ec134c003b0493000ec123c003b09bf000ec0014003b02ff000ec04e4003b0987000ec253c003b044d000ec112c003b059f000ec0a54003b090f000ec176c003b0965000ec0a0c003b0519000ec2584003b04ef000ec001c0d7d000d8002800360286000d8000800360882000d821f80036087a000d84e0800360f02000d825a80036001a001d824d80076093e001d8284800760df2001d825c80076037e001d80d680076037a001d848780076094e001d82cf823ba001b00010006c050c001b09c10006c12c4001b07810006c287c001b00050006c04fc001b01390006c26dc001b044f0006c112c001b04410006c10fc001b043d0006c125c001b06c10006c124c001b048f0006c0034003b0561000ec0074004f02dd0013c0f74004f04810013c0f44004f009f0013c12e4004f0a1b0013c15ac004f06f90013c1424004f080b0013c0084004f05190013c19f4004f01db0013c1dbc004f02330013c228c004f03ab0013c13fc004f02d50013c058c004f0805031c400860a120021840580086087a0021845d8008600020021825880086130e002184a7800860a6600218277800860f1200218374800860c3e002183768008600760021801681592003b0497000ec124c003b048f000ec0034003b0561000ec287c003b06c1000ec0f94003b0001000ec050c003b09c1000ec12d4003b0005000ec0bfc003b09b7000ec253c003b00a5000ec1bd4003b02df000ec01f4003b0081000ec1674003b06bf000ec19f4069d000d824b800360926000d824780036143e000d83608003607ca000d8000800360286000d84e080036096a000d8258800360f02000d80028003605fe000d809980036087e000d821e800360882000d8368800360e2e000d84db80036129e000d81ed80036014a000d837a8003605be000d803f800360b3a000d835e80036094e000d81d58003613fe000d85b0800360df2000d80de800360a12000d83d780036112e0a0a8002c050c000b00010002c0034000b00290002c0074000b00050010c1b0c004306c10010c0f940065001d8257800760002001d84db80076129e001d8192800760646001d83c08007607ca001d82738028a000b01430002c0084000b0005000ec28fc00650005824d80016093e0005801480016095e000582a980016103a00058418800160002000582588001602720005825080016093a000584a78001609a6000581c08001609260005824780016137e000580028007606da001d840280076003a0027828c8009e131e002780498009e0f12002784ab8187a003b0553000ec00a4003b04af000ec20e4003b0001000ec12c4003b049b000ec127c003b0509000ec0014003b036d000ec2564003b0381000ec1284003b049d000ec134c003b06f9000ec0084003b04a5000ec12d4003b01a1000ec009c003b0337000ec00dc003b0039000ec1afc003b008d000e400e6130e00398000800e6096a0039846f800e609360039824f800e60aa600398250800e6093a00398269800e6092600398247800e6137e00398418800e6096200398402800e6107200398284800e612b20039809f800e60266003984db800e6129e003982c4800e6005e003981d9800e6097a003980ef800e61156003980f3800e606260039839982212006f02eb001bc0a0c006f07110253400be136e002f84c3800be0896002f8244800be0aca002f802c800be0c3a002f8308800be05aa002f816f8280a004f09870013c0004004f04b50013c237c004f049b0013c127c004f05090013c1e7c004f05530013c1284004f049d0013c134c004f04930013c123c004f086d0013c1234004f09bf0013c2074004f08310013c04d4004f01370013c253c004f04410013c10fc004f043d0013c0eec004f00470013c1c64004f074b0013c1b14004f04cd0013c009c005f02e10017c1eec005f01070017c2104005f05650017c20cc005f075d0017c00dc005f06c90017c0d84005f0a9b0017c23a40715) (ReplayFast.packedGroup 4 0x460002001182a98004609420011824e80046001a00118269800460926001183618004609360011824f800460a120011837c8004600360011825c80046000a0011817f800460dee001183648004610620011824780046137e0011809e800460276001184db800460896001182248004606c2001181de80046003a0011825280046004e00118171800461512001184208004600220029845e800a60be6002982b2800a60ac20029820f800a60faa06be8013c0004004f000d0013c0d4c004f05530013c1284004f049d0013c134c004f04930013c123c004f086d0013c1234004f06c30013c126c004f049f0013c26fc004f09b70013c253c004f01330013c12c4004f05090013c1be4004f001b0013c12e4004f00050013c0bfc004f06f70013c1b24004f08a70013c1d2c004f08390013c20c4004f04b50013c0c0c004f013f0013c04ec004f03890013c1cc4004f04610013c2c04004f036d0013c2564004f08050013c29a4004f07e30013c0ddc004f02df0013c107c0ee9001d8006800760002001d81b08007606a6001d82a9800760942001d824e8007609a6001d824980076091e001d843680076091a001d8361800760936001d824f80076137e001d84db80076129e001d8099800760962001d8284800760df2001d800d800760972001d80028007605fe001d837b800760d92001d8453800760e96001d841c800761062001d825a800760606001d809f80076089a001d8013800760712))
def a19 : List (Nat × Nat) := [(2,0x5841e6080), (6,0x5841e6041), (8,0x1c50b083cc1e20ac), (13,0xe285841e6079), (16,0x7022aa071423c0f302a00f807601f), (23,0x2aa04b81e60b704f81b8076036017803800c004)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81d0005c12d4001709b70005c253c001705190005c024c0017098f0005c2cf4001707010005c1d2c0017000b0007c167c001f027d0007c0e34001f05f70007c20dc001f05750007c1f2c001f016b03c74002e0002000b82a98002e0942000b824e8002e000a000b83c08002e09a6000b82498002e091e000b828c8002e1482000b81c08002e0896000b82248002e0bba000b81738002e0be6000b823f8002e0d86000b824d8002e093e000b82848002e0df2000b82278002e094e000b82f28002e0016000f81648003e004607828006c0004001b00050006c1e04001b06c30006c126c001b049f0006c1424001b06f90006c1294001b04b50006c154c001b044b0006c1124001b05f30006c2104001b02670006c1284001b049d0006c134c001b04930006c123c001b02f90006c14ec001b05610006c1774001b02e70006c15a4001b02ef0006c20e4001b04b10006c0c0c001b09b70006c261c001b08d70006c1dac001b04a70006c2654001b05350006c0034001f06f70007c083c001f038d0007c2354001f098d0007c20dc001f01a50007c07dc001f05190007c1f2c001f05750007c059c001f01a30007c1edc001f0af50007c0b7c0a95000d800080036000a000d83c0800360d86000d82a9800360896000d8224800360be6000d842080036096a000d8181800361602050c8005c0004001700050005c1e04001706c30005c126c0017049f0005c154c0017081d0005c12c40017051d0005c12840017049d0005c134c001704930005c123c001709bf0005c20c4001709870005c253c001700970005c13bc001707890005c1f7c0017019b0005c002c001b06910006c1b24001b06f701c6400160002000582a98001609420005824e80016129e00058226800160896000582248001609560005825780016146e0005850f800161456000583618001609a6000581c780016093600058249800160ec20005820f80016093e0005824780016101a000581898001614b200058284800160a32000582a48001612c20005837c800160cae000584cc80016094e000584ea800160eaa000583af800160db2000582a880016055a000582ad800160ac2000581378001605e2000582ea8001614a6000581c48001608fe00058174800160ea6000584b580016002e0005807c800160ac6000581dd800160172080e8001c0004000705530001c12840007049d0001c0014000702ff0001c0034000706c30001c134c0007049b0001c124c0007049f0001c1424000706f90001c000c001f04ab0007c12bc001f080d0007c28dc001f0a2b0007c12e4001f000f0008c107c002303250008c29640023054304b04000e0002000380068000e06a6000382a98000e09420003824e8000e09a6000382498000e091e000384368000e091a000383618000e09360003824f8000e0a120003837c8000e137e000380028000e05fe0003809f8000e02f2000380998000e136e000384a78000e089a000382258000e0892000381818000e09620003825a8000e10720003800d8000e0972000380088000e071a000384bd8000e106e00038001800760712001d8420800760be6001d820980076083e001d8215800760d7e001d82b0800760e3e001d83a580076148a001d800e8009e07220027833a8009e0baa002782888009e05e20027830d8009e05de002782ef8009e04de0027812a8009e121e002782828009e0a9e002780ea8009e05be002784288009e0032036c800ec0004003b000d000ec1b0c003b0553000ec000c003b0841000ec0044003b038d000ec126c003b049f000ec1424003b06f9000ec006c003b04b9000ec12d4003b0005000ec0bfc003b0441000ec10f4003b02fb000ec06e4003b01a5000ec0e2c003b0393000ec09bc0fe1000380008000e0962000382a98000e001a000383618000e0022000381c68000e106e0003841c8000e09360003824f8000e0a12000384bd8000e0df20003800d8000e0972000382508000e093a000382698000e0926000380028000e02f2000384db8000e05c6000383988000e0006001d80ac800760f96001d85168007602a6001d821481b22000704610001c0004000704b10001c154c0007000d0001c1b0c000700110001c0e34000708370001c20e40007049b0001c127c000705090001c25ec000706f90001c006c000704b90001c12d4000703030001c0d4c000704a10001c1274000704d30001c124c0007048f0001c21b40007048d0001c26fc000700050001c0bfc000701790001c04cc000709b70001c261c0007044d0001c112c000704490001c10fc0007043d0001c0e440007055b0001c1604000704130001c10dc0007050d0001c15a4000705dd0001c0d84000702ef0001c27d40007061b0001c1d2c000702f10001c236c00070a450001c164c000708190001c09740007090f0001c1734000708dd0001c2594000701eb000140046000200118006800460d860011824d80046093e00118284800460df20011800d800460972001182a98004610620011825a800460962001181818004606a60011825080046093a00118269800460926001182478004610da0011824680046137e001180028004605fe0011809f800460266001184db80046130e001184a7800460dee0011836480046114e001183a58004611b60011800880076138e001d800e8009e1082002785808009e0d020027833d8009e06da002785208009e052a002780e68009e0afa002784028009e0702002782538009e057a0027804a8009e0aca0027802c82802003b0001000ec0034003b06c3000ec126c003b049f000ec1424003b06f9000ec0014003b02ff000ec0044003b057b000ec1294003b0353000ec154c003b04a1000ec1274003b04d3000ec124c003b048f000ec21b4003b048d000ec26fc003b09b7000ec253c003b0133000ec12c4003b001b000ec12e4003b06f7000ec1b24003b08a7000ec1d2c003b0219000ec12d4003b0303000ec261c003b043d000ec110c003b0715000ec2c64003b090f000ec069c094d) (ReplayFast.packedGroup 3 0x21902864003e0aa6000f80028003e0002000f83618003e1072000f82588003e0936000f824f8003e0a12000f84ac8003e0942000f824e8003e09a6000f825a8003e136e000f82ce8003e0b3e000f816f8003e046a000f81c68003e0d7e000f841b8003e0032000f80b881f2a001700010005c0014001707810005c154c001704a10005c1274001704d30005c003400170a410005c0e04001706c30005c126c0017049f0005c124c0017048f0005c26fc001708310005c12c40017036d0005c2014001708390005c1424001709590005c1be4001704a50005c0be40017053b0005c1584001705690005c0bbc0017044b0005c1124001705f30005c21040017047f0005c0d4c0017086d0005c12340017))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2670008c15a4002302ef0008c0be40023053b0008c126c0023049f0008c1424002306f90008c0c0c002309870008c113c0023044d0008c110c002305810008c12940023000d0008c0db40023000b0008c237c0023027f0008c003c002309950008c07bc002305f70008c17b400230a3b0008c0974002304190008c2374002306950008c198c0023) (ReplayFast.packedGroup 1 0x2300010008c0014002304b50008c1e04002306c30008c154c0023044b0008c1124002305f30008c21040023))))
def a20 : List (Nat × Nat) := [(1,0x2c20f3), (2,0x3880f3), (5,0x4001f80f9079838417009e), (6,0x4001f80f907983841700af), (7,0x10007f83cc1c209f03e81a008002f), (8,0x2000f907983841780b8)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45a8007c0014001f00010007c1b0c001f05530007c12c4001f08210007c2594001f03030007c000c001f044d0007c1124001f05810007c0a34001f04130007c164c001f02e904af40036000a000d83c080036003e000d8000800360d86000d82a9800360962000d824d80036093e000d800580036121e000d84108003612ca000d8284800360df2000d825080036093a000d826980036096a000d800180036136e000d84a780036089a000d8225800360892000d80068003e0be6000f82b48003e0bba000f84af8003e08fe000f81778003e05ce000f81748003e10f2000f83498003e0b26000f82a78003e0726000f81788003e05be000f823d8003e046a000f83b38003e06da000f835f8003e02e200188006c0014001b07810006c007c001b00010006c1b0c001b05530006c12c4001b049b0006c127c001b000b0006c243c001b08210006c2594001b05090006c1be4001b04a10006c1274001b04d30006c12d4001b00030006c26dc001b094f0006c1134001b04490006c104c001b041f0006c19d4001b05d50006c1afc001b02f10006c0ba4001b045b0006c1174001b02e70006c153c001b01af0006c1bc4001b02df0006c0e4c001b02ef0006c11ec001b061b0006c0db4001b0171000c4002e0002000b82a98002e0942000b824e8002e000a000b83c08002e09a6000b82498002e091e000b83618002e096a000b82588002e0606000b84db8002e089a000b82248002e0016000d820980036001a000f81a38003e003e000f8007800460cea001182c0800460baa001185298004605e2001181c480046108200118174800460aea0011838a8004604de001181c68004611420011837880046106e001181898004605de001180128186a001f00010007c0014001f04b50007c1e04001f000d0007c0d1c001f027f0007c007c001f05530007c1284001f049d0007c134c001f04930007c002c001f04290007c1b24001f048f0007c10ac001f05610007c107c001f06bf0007c1b0c001f049b0007c127c001f05090007c1be4001f03030007c1294001f000f0008c0e3400230011000bc1dac002f04a7000bc2654002f01a5000bc2914002f01ef000bc2284002f05ed000bc09bc002f047f000bc2104002f0aaf000bc2aec002f020b01b040046000a00118000800460962001182a9800460d860011841b8004609360011824f8004609420011824e8004609a60011824980046091e001184df800461062001184db8004606da0011852080046100a001181c08004607d60011859180046011a001184e2800460032001180a58004602e207ca8007c0004001f00050007c12d4001f07810007c0034001f03470007c09fc001f09870007c237c001f000b0007c10a4001f042b0007c107c001f04150007c104c001f05530007c1284001f049d0007c134c001f06c30007c0c0c001f07150007c167c001f08410007c2654001f07690007c2c04001f01ef0007c2904001f05ef0496400360002000d82a9800360942000d824e80036000a000d83c08003609a6000d8249800360016000d8214800360d92000d8247800360856000d82b080036083e000d835f800360d86000d824d80036093e000d8284800360df2000d84df800361072000d840e800361062000d825a800360962000d818180036136e000d84c380036129e000d84c78003609de000d80068003e094a000f800780046071a0011838a800460b3e0011842080046094e001184ca8004616020011829a80046161e036c8007c008c001f00050007c154c001f00010007c1e04001f06c30007c20c4001f09870007c126c001f049f0007c1284001f049d0007c134c001f04930007c123c001f09bf0007c12c4001f04ef0007c2074001f098f0007c1424001f06f90007c20e4001f04b50007c26dc001f094f0007c25ec001f0b0f0007c1af4001f076b0007c129c001f01a50007c026c001f0af50007c066c0c41000d8002800360aa6000d8000800360f02000d8361800361062000d84c3800360936000d824f800360942000d824e8003609a6000d824980036091e000d84df800360962000d827780036103a000d84c7800360016000d8215800360ac2000d820f800360d7e000d8209800360a12000d841c800360606000d8226800360892000d82c08003614a6000d8420800360aea000d838a8003604de000d856c80036071a000d8378800360d72000d84bd80036106e000d817780036146e000d80158003602d60ac88005c0004001700050005c1e04001706c30005c126c0017049f0005c154c001704a10005c1274001704d30005c124c0017048f0005c26fc001705090005c20e40017081d0005c20c4001702f90005c12c4001709b70005c261c0017094f0005c11340017044b0005c1124001705f30005c15a40017053b0005c11fc001708410005c0bbc001705610005c00440017000d0005c14640017000b0007c263c001f04ef0007c10c4001f0a530007c1e84001f08190007c0e04001f05750007c0e34001f02f10007c2b64001f097b0007c1d9c001f03770007c05ac001f04eb0007c0b7c0f1d000d8008800360002000d800280036096a000d83c0800360d86000d82a9800360896000d8224800360be6000d84208003604ce000d82b48003605de000d823f800360936000d824f800360942000d824e8003609a6000d824980036091e000d84df800360962000d84db80036089a000d800f8003604fe000d80068003e04ee000f83d08003e1032000f821b8003e0bda000f81c68003e05e2000f81b08003e03de000f83b38003e0626000f80b2827d2001b00010006c0014001b04b50006c09fc001b09870006c237c001b00110006c1e04001b06c30006c154c001b044b0006c1124001b05f30006c2104001b02670006c15a4001b02ef0006c126c001b049f0006c1424001b06f90006c1284001b049d0006c134c001b03030006c1294001b000d0007c0db4001f0a410007c003c002f0995000bc07bc002f05f7000bc1784002f09c7000bc23ac0a19) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x17824e8005e09a6001782498005e091e001780018005e129e001784af8005e08b6001782158005e021a05608008c0014002300010008c1e04002306c30008c154c002304b10008c126c0023049f0008c002c0023090f0008c2084002309650008c000c0023094f0008c112c002304490008c0b84002302870008c1cc4002305df0008c046c002302e7022d40036000a000d8000800360f02000d8361800360aa6000d8258800360936000d824f800360016000d8487800361042000d84b2800360606000d800180036130e000d84a780036089a000d8225800360892000d821e80036001a001181c680046001e0011842080046117e001182f9800460bbe001182098004605ce001182ea8004605d2) (ReplayFast.packedGroup 2 0xdc001400370001000dc1e04003706c3000dc154c003704b1000dc208400370965000dc126c0037049f000dc207400370003000dc253c00370441000dc10fc0037043d000dc005c00370121000dc045c00370637000dc1b140037010502664005e000a001780008005e0f02001783618005e0aa6001782588005e1042001784b28005e0942))))
def a21 : List (Nat × Nat) := [(5,0x8003e41e60e1), (6,0x10007e83e41e609f), (7,0x4001fa0f307883340c2040), (8,0x2000f907983c419207d), (11,0xf907981840b8049), (13,0xf907981f40c2049)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1382848004e0df2001381568004e094a001382588004e05460013848b8004e05fe001381808004e136e001383c28004e153a0a6e8008c002c002300010008c0014002307810008c1b0c0023049b0008c127c002305530008c2074002304b10008c25940023051d0008c0e2c002302a301c94003605d2000d823f800360016000d817f800360002000d8002800360f02000d8361800360936000d824f800360a12000d837c80036096a000d8258800360602000d84db80036001a001181c5800460546001181568004604ea0011815a80046094e001184ca80046122e0011825280046071a0011853180046146600118007800460f0a0011854e829ba001f00010007c154c001f04a10007c1274001f00050007c1e04001f04d30007c124c001f048f0007c1464001f000b0007c0bfc001f06c30007c2074001f08310007c12c4001f016b0007c068c001f04fb0007c004c0d71000d800080036000a000d83c0800360d86000d82a9800361082000d823f800360016000d817f8003606a6000d825080036093a000d8269800360926000d82478003610da000d8246800360936000d824f800360a12000d837c80036137e000d840e8003605f2000d8258800360602000d800180036136e000d84a7800360882000d821f80036087a000d831b800360036000d8327800360196000d8082800360722000d819280036099a000d82a3800360556000d836280036094e000d848b80036071a000d808c800360c2e000d819b8003613b2000d852781d2a001700010005c0014001707810005c1b0c0017049b0005c127c001705530005c12840017049d0005c134c001704930005c123c001709bf0005c1424001708390005c20c4001704b10005c26dc001709870005c253c0017044d0005c002c001b090f0006c2594001b08210006c0044001b03910006c0034001f05190007c2584001f04ef0007c1afc001f001d0007c11fc001f08410007c1dcc001f00170007c19fc001f000f000fc0bbc003f02e9000fc0e04003f038d000fc164c003f0007000fc25ec003f02f1000fc05ac0c35001d8000800760aa6001d825080076093a001d8002800760f02001d8269800760016001d8008800760722001d80068007612c2001d835f800760926001d8247800760a32001d8361800760962001d824d80076093e001d8487800761042001d84b2800760a12001d841c800760606001d800180076136e001d84c380076129e001d8226800760896001d822480076087a001d8230800760be6001d8209800760856001d833a800760baa001d82b08007605e2001d8174800760a0a001d80118007608b6001d84aa8007605ce001d80b5800760de2001d817780076117e001d81c68007612f6061a8008c0014002300010008c1e04002306c30008c154c002304b10008c126c0023049f0008c002c0023090f0008c2084002309650008c000c0023094f0008c006c0023047f0008c1cc400230011000ec046c003b038d000ec06e408b9) (ReplayFast.packedGroup 3 0x1784108005e071a0017815a80e2a002700010009c0014002707810009c1b0c002705530009c21040027047f0009c00440027000b0009c0bfc0027049b0009c127c002705090009c1be4002704a10009c1274002704d30009c124c0027048f0009c12d4002704b10009c0c04002700030009c261c0027094f0009c145c0027038b0009c0a8c002702ad0009c0ad4002704a70009c2654002709170009c1294002708db0009c28cc002705610009c004c002f0169000bc068c002f000f000bc2bd4002f027f000bc1ca4002f01ef000bc0b7c002f0575000bc16a4002f03f3000bc0eec002f02cd03024004e000a001383c08004e0002001380058004e056a001381c68004e0d860013824d8004e093e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf808f8003e001e0013819b8004e038e07a48006c005c001b00110006c00340025001780058005e0002001780028005e0f02001783618005e0962001782a98005e106e) (ReplayFast.packedGroup 0 0x3e122e000f82528003e071a000f829f8003e14c6))))
def a22 : List (Nat × Nat) := [(5,0x4001f20f3), (6,0x3e41e60c8), (7,0x1dac38a0fe07e03e41e60f007083701b00cf064830012208003f81b00bc05d0278134080030), (8,0x3e41e605f), (11,0x3e41e6051)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1486 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1486 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1486 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1486 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1486 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1486 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1486 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1486 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1486 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1486 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1486 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1486 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1486 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1486 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1486 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1486 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1486 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1486 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1486 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1486 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1486 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1486 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1486 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1486 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1486 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1486 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1486 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1486 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1486 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1486 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1486 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1486 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1486 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1486 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1486 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1486 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1486 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1486 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1486 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1486 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1486 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1486 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1486 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1486 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1486 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1486 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1486 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1486 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1486 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1486 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1486 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1486 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1486 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1486 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1486 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1486 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1486 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1486 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1486 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1486 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1486 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1486 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1486 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1486 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1486 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1486 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1486 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1486 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1486 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1486 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1486 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1486 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1486 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1486 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1486 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1486 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1486 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1486 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1486 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1486 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1486 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1486 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1486 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1486 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1486 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1486 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1486 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1486 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1486 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1486 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1486 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1486 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1486 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1486 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1486 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1486 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1486 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1486 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1486 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1486 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1486 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1486 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1486 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1486 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1486 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1486 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1486 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1486 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1486 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1486 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1486 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1486 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1486 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1486 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1486 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1486 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1486 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1486 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1486 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1486 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1486 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1486 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1486 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1486 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1486 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1486 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1486 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1486 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1486 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1486 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1486 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1486 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1486 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1486 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1486 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 14, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1486 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8654) : outRef i%2≠0 → outRef i/2<1486 ∧ newAt (outRef i/2)=i := by
  by_cases he0_68 : i<4352
  · by_cases he0_34 : i<2176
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
      · by_cases he17_25 : i<1600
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
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
        · by_cases he25_29 : i<1856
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
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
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
    · by_cases he34_51 : i<3264
      · by_cases he34_42 : i<2688
        · by_cases he34_38 : i<2432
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
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
          · by_cases he38_40 : i<2560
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
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
        · by_cases he42_46 : i<2944
          · by_cases he42_44 : i<2816
            · by_cases he42_43 : i<2752
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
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
      · by_cases he51_59 : i<3776
        · by_cases he51_55 : i<3520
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
        · by_cases he59_63 : i<4032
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
  · by_cases he68_102 : i<6528
    · by_cases he68_85 : i<5440
      · by_cases he68_76 : i<4864
        · by_cases he68_72 : i<4608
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
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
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
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
        · by_cases he76_80 : i<5120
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
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
          · by_cases he80_82 : i<5248
            · by_cases he80_81 : i<5184
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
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
      · by_cases he85_93 : i<5952
        · by_cases he85_89 : i<5696
          · by_cases he85_87 : i<5568
            · by_cases he85_86 : i<5504
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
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
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
        · by_cases he93_97 : i<6208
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
    · by_cases he102_119 : i<7616
      · by_cases he102_110 : i<7040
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
              · by_cases he117_118 : i<7552
                · have h := routePg117 ⟨i-7488,by omega⟩
                  rw [show 7488+(i-7488)=i by omega] at h
                  exact h
                · have h := routePg118 ⟨i-7552,by omega⟩
                  rw [show 7552+(i-7552)=i by omega] at h
                  exact h
      · by_cases he119_127 : i<8128
        · by_cases he119_123 : i<7872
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
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
          · by_cases he123_125 : i<8000
            · by_cases he123_124 : i<7936
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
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
        · by_cases he127_131 : i<8384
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
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8654 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8654 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8654 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8654 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8654 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8654 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8654 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8654 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8654 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8654 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8654 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8654 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8654 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8654 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8654 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8654 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8654 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8654 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8654 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8654 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8654 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8654 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8654 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 14, newAt (1472+i.val)<8654 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1486) : newAt i<8654 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
