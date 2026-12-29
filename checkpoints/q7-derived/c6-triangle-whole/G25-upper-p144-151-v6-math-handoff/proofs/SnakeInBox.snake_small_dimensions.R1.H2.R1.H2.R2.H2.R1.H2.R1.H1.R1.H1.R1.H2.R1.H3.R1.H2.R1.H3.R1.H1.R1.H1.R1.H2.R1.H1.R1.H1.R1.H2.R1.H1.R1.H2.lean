import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x980a5ed97502a83f801b73f601b53f58fd518ec69598065ec974cd2d13765eb9748b3d0c94b380c8cb350c8829d0a6c92506a4919069c915069828313342860f3028013802fe0bf44d013284c906081810be02f703bc0ec0f603d20f440e8039c2ee0ba42940a8828e037017505c8171 else 0x97ca5d936b0de44d5559f4d1159834fcd4f34f5426355d29434f944f54c4d4e4a2d425990a63798a2613981a5d84438b182d211362d0e641989e61297c08e323909323f9892a51489313f94fe31c910b31c4473298d6626984660497be5d613ae625984260397ba5d544b5129449a60f) else (if page < 3 then 0x35e4d6735d191b35de67331a4c6f31897ed31a190231b593d5fa25ca2b54ae62b5178f2b798ff2b84ae0646178d1dd47695e2076c1dad7e35e0c7711dbd8775e197855f7d7de13cd7a80fbd7a497ed7ab5e242b15c6c2af5c617175d0c12d5c8c1285c72654993664398e26299852607 else 0x98be60d978154b553555a651154c556555e651e6a89a7e662994662e986a60c64cd93064d146b518546a51b59219a7a688998664798f662d63398d3633d2a64af18a1678d2b967f51f467151f167ed0f143f179943d50f467090f8677e66098b25dd64aa66a35a0d656228d78359988d)) else (if page < 6 then (if page < 5 then 0x87b1c50713a1e07be203f833decc7b2e00b845dedb809e0b97739f9477360977509f8f70f5fd07f19c3870ddfc270d9cce7729cbe792de436e2dd1f736dcd96e05c137045c1070316a366696a4666da396675a3a68f66aa9a86664992a64098c261c98399689aa66a0998e659992663f else 0x60fd83c923248b92f1d63739a46d715dc545cc97315ce97395cde46e91ae14c59c16635bad6f75b961845b996f45bd56e85bd96f85bea1318bba1238d9e3c484b235e559956b55a1fb34fe540f500947551e14727f49f4a890df148aa1f2b8b85f387c4629c79761bb89e1d5789d1c52) else (if page < 7 then 0x2ba893a22e477e13f43f50d102b7070c132915a4579166454916245c909e55f966256096665938f763e98fae54b96423708dca3798dc637c8cce5098bee4fd8c0a5008b162c18b522d09632258898214293d60f383f2103937a51b951606b81c64a97d91f6393ae4a393d9e3d60e983b else 0x1fc47e41f1460317c85f117bc5e4178c5e117705d517505d317185b7169458815d055f1578544150c52c1431678918970d69f1a7a69a9a66694da4f68f9a1c682da0167d99e767399a765a595564d590963557b55d4960356b14c14eb138b4b1d1f644f50fe3fc4f933ab4d7d31c0b4e))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x5db175c5d6d7585d5575453554cf53353d84f413c7496d2454899225482d1a5469119545f0ef23bc0ed53398cde3368cd432f8cb132bccae3278c8d3228bf22f7cbd22f40bcb2f28bb82eb4b9e2e38b742d64a0827e89f827c49ef27989da27389a5269099520b0828204c7fa1fe47f8 else 0x50848b73e488ab56ac8b13e314c022c0f8b52c13a53e1411d3e0411c3dfcef43b68ecb3b288a804248a204208a01ef47b01ebc3270bfc2fb0bb42e806e818405d017003c00ed03a80e503647da0cc0314068411b03980cf9bba6ea661d98365f597c65e98175f557d05f157b75de5776) else (if page < 11 then 0x67259076721a4c6915a42690513b67f99fa67919e167799c63e3d9c36704f2567fd9e56788f23671d9c46700b4c2d257b12d2d9422d2993c24d8937645c8b6640c8b5640172763f88292081946207d920646881e641990163f40cc5678c5b4768c575468ab752d8acb437d4242b050db else 0x95fe1c2920247f95de47e960257595c65467f7dfdb924653094b248f7e8247c91ee51991ea517946a5166db2406839a2b183862ac8ef63a9816224c891a35a7e09f9787023a58d0e34086f5bc386d9ba87e45ba57e39d477489d20745dc3e7049c0f6f11b826e01c186e0db756415908)) else (if page < 14 then (if page < 13 then 0x90c561b00023ba5462358506da7969c66e79b7e6de9b766db9b6a6d99b626d79b5a6d59b4da6d00f01138135c022c4228d4e0e4b12334afe236926d9285f83036c369233ce3c69509943eb096652915c74c9dfad59be4475e1251e948257995e25a2963e284963649487d658287d2492 else 0x93a4c23051da823859a599099554444d2b04c5544c66b8eb123e589775c12c035512c16e111ec9b856626260d694b8145e52108ce8909bbd94a079300387aa1e98021007c01d222087f21f541649811a842296735451998638986e2ff99dd63e98f95f6da38052177e6989a5c698d676) else (if page < 15 then 0x6a81c04880a4957a01e827a0628b7671aaa6aa628a769596363505ac01f188f1ddcb89950c24051115290e026eb51a4f6129d946451f21564abe01602163f0264634855b14ab6db90d091dd4ea8b2a479275631412397f21b40b0e57d19ad9b91f9f5cecbff285ca126626239789c036 else (if page < 16 then 0x4cc13294ca843c12701f5074034f0870835085436b2168373076de358caa38a8e41c9075ee2d77ef650175fe5619001e7b7255c9e8769d1172bc15f8e8a087907a5558ffe4249005fef0b4c260649a1cf8cae5028c8e10d0ee5cb271f5c6b75adc5a85e9c81907e421908de0577e5e14 else 0x52f4bb39131bfa89c1b498d4dcfd8ed1bf26c718ba8f8813775948a32880687050883352a0935527531e526c85138d018f18443320c58f5c479964c33b821604e5238529576b57495925624bd41230e3962ece4438dc2563cf0f590e9825909543ae52814a152a81d157215ca111845d))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0x50612625e0101265c59365ef17bd090831b0cf8d262bed8da868946522f21b00df4b1a597808e5c04f505600fa92950f9c08d155709715583ce00f952582de3f409082255121217c86a91e2329062e2ab6f8903f81e230474ddd3552a55557281d3443b42318f25e0f592d6680b283b5 else 0x804474e20b5baa10259da09507bc3cce6e9085066e50cc6d58e499ab30fc6e9626807d635835983bcf3103cc82e691e6ec66a18db0fb5886076992911be1af553c8dc85dc8d31179550072a01f85e426c0c0ca676f798dc639996d66656745dfd86f5f717dd46a908c61c193b59d5516) else (if page < 20 then 0x4bf9d890491ed38381af0761e12009100f57d9caff5708b07655c3190cb544771c1a350391e893ec19ac125488b35c48ed09fa6e53cc882f38b88f33d7954e676d5810788208392d5414250fe93fa155c09e91371814eb00de515409ad622665827c62146bd63a074866d027b70d1d81 else 0x52506212105548552884f04457ef35bcd6b29dd66e4290c6b2bc82632879a6c894c54b159853325f09637ead25e42253e4938a30e3cd147f1104874237cf9809c10ca19f878735751b9365623f0d8866107dc3120d201411194d3b21a4dfc21a04440bb10de0404f602b1d46c6bb9f2d)) else (if page < 23 then (if page < 22 then 0x593c42a4c053044051b9338650d54aad0d63e64ff20484d6d7871ee886694ba66cd2c26d384cf29c047042e842c4cb4dd12c54a903074c28555884602646790b0424b36200f22c44b3f045c145470c71b4428c3008f52df0c14b14239c1b01ab58052954f493d203950c1966c519955b else 0x6729f856bbe157692239d12e50d407ec43985847d91835c5e42a025f38a8d637d5630a4dadc8f10da524856e4963ee215d23a19cf95f15ed948d5ee8f21bdc57ace1d528936e191148810004065998392642db690688ae57e10a607fca14d44f9eec71e4dc3223448894891423590645) else (if page < 24 then 0x38e812e72b215a66a442786d4c256f28d5c21013168ff445194a5f744ff657a7e2646177fdb7116f88c538c8f8884ca43036e4d61563e36c79d8dba7db5a2e0c608d564b854d57a4bfd5f4460625011a628618d92854d133000ec83b24c746a395a58f7a1388539a187da620069d5325 else (if page < 25 then 0x1eb9aec6b99a8372265275c0a1d5022d5c545c548f3fb165880b234c61c90fa29ed8d82b18c976979f463e50c722180901121c8db217585d8205ba436dd8637bb49fd2f9180f464dba2128d1ea1a69f811cbd44651014633c103bd56121580e64674853c0459154a1c8fc9a378c95454 else 0x689dcaa53ada285338d0c1e110b66d8473f5a68e5e4a646ae04fe25034dc1206fb0e5b881db4c71fd0cc84f622f7678aa41d45cb11c09d4e86f9ea86a6dfaa30f8ae71848cd0791c91e54480567bf10883735ab66b911a72590b6925f49ee6ba4f30780dcb86b95be76baa3626fa9ae7)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0x8d941520fe867690710c734a4a390e7814f08ec31c29f438a34d01890438ae9216caeb2bc62aa9051b126d5c195516c4196b50c024248ab40a2c8d621407280bd410c3e803097ebd4e12b8e1a5913588036f4a3282d5e8a5a3968d7d496f27839d500c20a51432145f4701980698644e else 0x8fce3f14d70d413540a613555f88350930e07d229164286c96d764191a44512745186c04c58dd4c01ca3769822856a0abf9b89519019d38f13fc4fe140878902d9b1b11ec04c02c8a471c5c4752a30855023cd8c4bbc86c29fca1d37545112b0c6c10e80d9b07fcd4c50c943666f0693) else (if page < 29 then 0x3519a2c7c40d4488c84407de04d41d8e303554cfae29219b912d42c64c752d65798d978f3138a4e0a2925ae56c15bb85af52ec5ce1db4221852c9343ee434a4d799a61cd9bcb5cd613b500532c4b787607c5d52f1a74ac53c894681929a3668d19ba66ec75203ec21849392e62504144 else 0x17d06921c28a66390c5eb8a5a2958741f9968756a057182a56a19f1920c06a5313cd2e1920aec34e456f3cb86f53bf462a1a9c6c718bc6a9698063028e8d193bbc6c44be821e37a23644dc14a6455910d526866f83495ad08010dc74ed2838abe0ed83b853740660fa88e901a3ea9fa8)) else (if page < 32 then (if page < 31 then 0x80d8d161e01ae16b75b516d79b5c9671d8f765152b967a0bc00ac0318cfdf6a944e49a8bfa2fd6cc9a1e8b0a4fa6901a3f688256e93be4fb949a13e943e56d2c8568f03d875a2d9cb7936620838989fb06bd43614eb66ef36662994565b44348dc338a5d15a015d9f234910182b89a32 else 0x5308bf63b52f773c09333ab84526a9067f5bb022e5a462b94be16b44be46ab21b4e970899e346ec1be87910f466a1d8086cf5efe619199284ea33d60b12f27320604781e3697f8d1cd25f99b715e86b2319e442407142718adb59969e5a08dfa45b6d55825607dc948a95adf3930e4a) else (if page < 33 then 0xc2c2c006486349174158665059d11ad991402478567a8d259b486074074ff97235baf88ac57f163993f91188c140c4b630b3413c9b44ff665f92563cd494a454cc5a25186ed3e1897a06710f98055244497d15543d90b117f0d7b10fcd5680a454c8aec06668f15d044cc31303dd49c else (if page < 34 then 0xe9436f6f3d81b3db12fb024a15e7d396c45b156b85afd6ba8f99d0c5af63156155c80616e4395b0a441085ce52020631310cc6ea04c074f613cd946b795df57a96c9512d81661357fc6ce0dd77d320ab4dcd35282a9ab34d99c775a05eb94d6986b78e13688f2927c35b06082db06eb else 0x26f24bb215261c4b4d4bb9407))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x9eba7ae9eb8ab317e16d42d327ae380196019306fa2ec524f4ce8da8485464009647901ba67ae6bf67ae01790289eb8fd414e27ae91667ae5db596a1e01cce9eb86b86be85a81841bda4e09ae171ae7ae1d6800116e415763396601b4013e050d1ff65ac35e3e8cc928f1054e63a5a2d else 0x2a5043d29b972c4f9524e59a9a55109c64e11327ae68105ca9eb949d4dfd8cf94d8e659eba7ae9eba7ae376c6226380b389eb8f7c9eb91a49eb8902102c5aa5b927ae9eba7ae9eba7ae6a41aa61d4112b9eba7ae299e7ae0904ab56b9c6c245327ae08e8e95195c21256b86b09eba7ae) else (if page < 3 then 0x9eb885b9eba7ae9eba7ae9eba7ae80c21979eba7ae9eb99933999fbf318a7ae6899f829eba7ae9eb897e9eb8e8a9eb92bd65167ae9eba7ae4499ee24d78dff1230c777cc4a7d9eb82d09eb8ef54d6949c5dd06480b613459eb97299eb8148024c13732f4f4963c2004013df9912413c7 else 0x9eba7ae9eba7ae9eba7ae19967ae9eba7ae7ff67ae37d1cf39eba7ae6f727ae66227ae9eba4149eba7ae9eb963f36013499eba7ae37367ae9eba3e89eb87429eb812837567ae9eba7ae9eba7ae9eb825f9eb8b259eb96129eba7ae9eb9ddd9eb80dc9eba7ae12164f53831ab25bc5900)) else (if page < 6 then (if page < 5 then 0x9eba7ae9eba33e4d48379498045b497e7ae07887309eba7ae0b2e7ae1d64d50815e7ae0741c4519bd3936f0d7d172e9b9563848a062a4ea670f9e2523567ae9eba7ae9eb8d5178a81399eb93329eba7ae212e7ae9eba7ae1d8df8f9eba7ae9eba7ae9eb874f9eba7ae35367ae9eba7ae else 0x9eb888e8b8e2ed91f1dc96aeda01357e7ae5dc27ae9eba7ae9eba7ae9eba7ae9eba2ee9eba7ae75327ae9eba7ae9eba7ae6ac67ae9eba7ae6e41f859eb9b569eba7ae9eb899d4e427ae0daa33d57467ae9eba7ae71ec6f79eb9bb023c99094cbdafb68498967e584e35a1e42e68419fa) else (if page < 7 then 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eb960a900e7ae3699bf537aa7ae8aae7ae9eb9f339eb8dd4 else 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae else 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae) else (if page < 11 then 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae else 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae)) else (if page < 14 then (if page < 13 then 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae else 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae) else (if page < 15 then 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae else (if page < 16 then 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae else 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae else 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae) else (if page < 20 then 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae else 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae)) else (if page < 23 then (if page < 22 then 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae else 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae) else (if page < 24 then 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae else (if page < 25 then 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae else 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae else 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae) else (if page < 29 then 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae else 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae)) else (if page < 32 then (if page < 31 then 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae else 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae) else (if page < 33 then 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae else (if page < 34 then 0x9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae9eba7ae else 0x27ae9eba7ae9eba7ae9eba7ae))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x25211d94846652111d20290128027380dc05e027dc05e027003e701b80a404fb80a404e007ce02f014809f701780a404f080740320118403e01d008c7c23b1f08cc7c223840be02100fdf00f806c01f1d08cc742236c07601f00df601f00d802ed80ec03a01bec03a01b005f601f00e806fe01d00d802ec806402a009c805c02a009ae03700f805f700f805c00f5c06e01900bee01900b801f700f806402ff00c805c00f4402200d004d1010804401f4402200f004d1008803c01b100780340133c05e01f007cf00f803c0177807c01e00b9e02f008803e7807c02200fbc03e011007de011007801fe011007801ef008803c017f008803c0173405a00d002cd00e803400b3405a011006cd00e804401b6807402200db402200d002f402200d002da01d006802fa011006802f1014804401324052019004d2019008802720110048016900c802400f48044012007c8044012007,0xa960a800a6a0a540a2609f809cb099d09700942091508e808bb08a5088f0879084b081d080707f107c307960768073b070e06e206b40688065a062d05ff05d205a50579054b051d04ef04c1049504670439040c03de03b003830356032a02fd02d102a302750247021901ec01bf01930166013a010d00df00b200860059002c0000) else (0x282119a084468008002080f80780380180082800c0040010407c03c01c008304102041018e0820408203dc102080fc0638204101f80f7f80fc05e01ffe03f01d807ff01d80bc03ffc07e03b01bff02080fc03ffc08203f017c101f80bc03ffc08203f01bff02080fc0770407e03b00fc101f80ec05f0407e03b01bcec25f3b096cec2533b08fcec23b3b088ce817407a01f00f00760320154e817407a01f00f007603200d5d81ec07601bbb03d80ec0577603b015806e6e12f9b84a66e11f9b84666c07601f00e006e032013005a6c0b601f00e006e032013005adc0ee03700bdb81dc06e027b701b809c02f6e07701f80dedc07e03700bdb80fc06e027b701c80dc04fc4062029008f101880b4053880b4052011c405e02d008cbc25b2f094cbc23f2f08ecbc2332f088ef01780ac01f2d094cb423f2d08ecb42332d088eb01d80bc057ac07602d015f602f01680ae5211f,0xa8e0a780a6209fe099a096b093c090d08de08b008820855082707f907cb079d076f0741071306e506b706a1068b0675065f0649063305cf056b053c050d04de04c804b2049c0486042203be038f03600331030202d302a402750247021901ec01bf01a90193017d01670151013b010d00f700e100cb00b5009f0071004300160000)) else (if page < 3 then (0xfe06102f807f0817c09e01fc205f02b807ff81840be057c205f02d807eba147fa05d02a8077e81840ba01dc205d0268077e81840ba04dc205d02a8077e81840ba055c205d02d8077e81840ba05bc205d02d8136b210ff20590248067c81840b2019c20590248067c81840b2049c205902a8067c81840b2055f205902b8067081640ae019f206102c815f081640ae049e2061028804788144092011e206102881278814409a011c20510268047881840a204de205102681278814409e011c20510278047881840a204fe205102781270814409e049e205102781370814409e04da204f023803ef814409e04ba204d0228036e814409a04ba5846f5816c09e04be206902881274812408a009d205902481168812408a009d20510248116c8144092045d2051024811f140ca045002e2815409a045c5024811400b8a06502481168213ba084de8212fa084b682129a0847e8211d,0xa940a660a380a0a09dc09ae0998096a093c090e08e008b208840856082807fa07e407b60788075a072c06fe06d006a206740646061805ea05bc058e05600532050404d604a8047a044c041e03f003c2039403660338030a02dc02c60298026a023c020e01e001b201840156012700f800c9009a0084006e00580042002c00160000) else (0x5f42537d08edf4223ec0d605b01dff03d816c077fc0f606b01dff03d81ac0b7f40f605b01dfd03d81ac077fc0fa07b01dff03e81ec0b7790b8de42c3790a0de426f79094de423f7908ec081e40ea059f20770348166040f207702cff03b819c06fe40ee05701bf903b819c06ffc0f207701bff03c81dc0af710b0dc429f710a0dc425f71096dc4253c40da069028c081c40de051e206f0348147881bc09e02ffe07103780bff81c40de04ffe071037819f881bc0d602ffe07103781afe81c40da02dfa0710368197881b40d602dfa07103681afc81a4092029f207103480a7c81c40d2049f206903280a7881a40ca029f20710348197c81a40ce029f2071034819ec2141b084a6c2111c205f02e8166be145fe05f027807ef815c09e01ffe05f02b813ff817c0b601fbe05b027807ff817c0b604f,0x9a3098d097709610933090508d708a9087b084d081f07f107db07c507af07990783076d0757072806fa06cb069d066f0641061305e505cf05b905a3058d057705610533050404d604a8047a044c041e03f003c2039403660338030a02dc02ae02800252022401f601c8019a0184016e0158012a011400e600b8008a005c002e0000))) else (if page < 6 then (if page < 5 then (0x39c16e0af053db82bc14e087b7054829c10f6e0af054829f841820a1048f08304142099e1060828413bc20a104e82470414209d048e0828413a099e1060828413f820a104f82470414209f04ce0828413e09ddd04e825411bba0a104e82568413a095046ed82ec13e09bbb04f826c117b20a104c82575c16e097043eb82dc13e097d705b826412fae09904b821edc132097043db827c1320979f04c825c10fa20b1048822744162091046d8824411a089d1067824411f9e09f048823f3413a08d042e6827411a08bd90648264113920a904c822724152089042e482a4112087c904c822410f52099044821e64122089043c081e40e20418103c81c40c30207d0388106040fa071030c081f40f20718103f81c40c30207f03c81c6040fe07d038dfc2e37f0b0dfc2837f097dfc25b7f094dfc23f7f08ec081fc0f605fbe85c6fa161be8506fa13bbe84befa12d,0xa620a330a0409d509a609770948091908ea08bb088c085d082e07ff07d007a107720743071406e506b606870658062905fa05cb059c056d053e050f04e004b104820453042403f503c6039703680339030a02db02ac027d024e021f01f001c101920163014d01370121010b00f500df00c900b30084006e00580042002c00160000) else (0x1dc0de068033c18c08e02777037819e0ca063023809dde0d1067831f7c1a20cf063f7834419e0cbeb067832c117a20c90628227a41a20c9062eb833c18e087cf064831c10fca0c504281175418a085022f2835418a045d5066831408baa0c90628117941aa0c9062f283341920c580030417c0bc05c02c01410006082f81780b80580102000c105f02f01700a00204041820a1020c041820b1020e082c41420418083041620a1c105c8284083820b905881070417a0b1020e082fc142041c105f82c4083820bf05c81070417e0bd020ff830417e09fff06082fc15f820bf057827ffc1820bf05bff830417e0bbc105f82ec13f820bf05d82dfec17609b01dfd82fc17603bbf05d82ac077ec0be05c02dc1640a604b5f02e016e0b2053025806dec0be05c02dc1640a601b7b02f81700b7059025806dee0b704b80dfdc16e0a701bdb829c12e037b7059829c12fe20c10588247c41820b1054e082c4152091f106082c415b820b10568247c41820b1057e082c415e091b105782a4123820b105782b7bc15e0a7047f682c415a0a5eb05d82b4157760ad055822eec15e0ad055f382dc14e087,0xd250ccf0c790c4a0c1b0bec0bbd0b8e0b5f0b300b010ad20aa30a740a450a1609e709b80961090a08b308830853082407f407c5079607670738070906da06ab067c064d061e05ef05c0059105620533050404d5047f042903d3037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0x4c80665c02f2a01591008c7803e3401b1600b89004c3801e1400b0107c83c41830107e83c41830107e83e41830107f83841830107f83c41830107f83f4183fe0f706f82fe020ff07b837e020ff07b83be020ff07d837e020ff07d83bff41f60f5076ff83ec1b60bbff07d83ac177fe0fd07d82effc1fa0fb06dff83f41f60ebf7073835c16ffe0f706b82dffc1ee0e705bfc83dc1ae0b7ff07c83dc16fe20ed06882c7c41da0e9068ff83bc19e0afff077839c19ffe0f107782bffc1e20ef067fe83b419a0aded072833415bfa0f107682b7c41da0eb056fe83c41da0ebf10748324153e20e907382a7fc1be0cf04fff83841be0cffd06e833413bfa0dd06a8277f41c20dd04efe83841ba0cdfd07083741abfa0e106e836fe41b20c904cf083641ae099e106c835c193e20d10678247841a20cf048f883841a20cff1068833c193fe0ef06f833fb81bc0d0067832818c08ede068033c1940c6047013bb81a00cf065031811c04e,0xb3b0b260b110afc0ae70ad20abd0aa80a930a7e0a690a390a0909d909a909790949091a08ea08ba088a085a082b07fc07cd079e076f0740071106e206b306840655062605f705c80599056a053b050c04dd04ae047f0450042103f203c3039403650336030702d802a9027a024b021c01ed01be018f01600131010200ac00560000) else (0x1fc0ac03f00b0027f00a803c00a00279c09c0270070027fc0fc04801f80f8010fe07002400fc0600087e038012007c0300043801200730300043c019c0900380138021c00ce048018009c010fc06602400f804c00870033012006002600438019009003001200219c0c80480138090010cc064024009804800870030012006002000433817409002700e8021c00ae048018005c010e005402400c00280087002400c002300870027812006000f00433813c0900270078021c009c0480180038010ce04e024009c01c00870026012006000c00438012006000980433c18a0c10278114083c506271408901040ff81ffec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ce067e5032f081877c0bfba05dd902cea8157440a39604bc7023df80fef407b72039b3019d880c6bc05f5a02dab015d480a69c04f4a025a1010cf807e7403b3601b,0xa3d0a0109c50989094008f708ae0872082907e00797074e070506bc0673062a05e10598054f051304ca0481043803ef03a6036a0321030b02f502df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0xf007003200e00600247e033019007c0260123e01980c803c0130091e00cc06401c0098048e006603200c004c02467033019004e0260123381980ba02701300759c0c805d013809003acc06402e809804801d7c033816c07802700dbe01980b603c013006d980c805b0130090036fe07c02b80fc07801778038015c07003000bb381900ae027012005d980c8057013009002ec805d02b809003a0177f03f015807e03e00b3f81f00ac03f01e0059e00e005601c00c002ccc06402b00980480167f02b80fc02e011fc02b80f002e011fe02a00f8028011e7033013c04e026007b3819009e027012003dfc0c004f01f808001ece060027809c04000f7002d813c06001b007b8015c09e03000b803d980ae04f013005c01ec8057027809002e00f6402b013c048016007b8015009e03000a003d900a804f012005001ef004e01cc0e001cf006702700e004e00e67033013804e0260073f019009c03e01200399c0c804e013809001ccc064027009804800e6702e813804e01d00733816c09c02700d80399c0ae04e013805c01cc8056027009002c00e67027009c02300e67027813804e00f0073c01300730380063e019c09803c0138031e00ce04c01c009c018f006602600e004c00c67033013004e02600633819009802701200319c0c004c0138080018ce05d026009c03a00c6402b013004801600630015809802000b0031900a804c0120050018fe07e01f80f8013fe07801f80e0013e00640180090013fe05701f805c013fc05701f005c013f805701e005c013,0x11a4115b111210c9108010370fee0fa50f5c0f130eca0e810e380def0da60d5d0d140ccb0c820c390bf00ba70b6b0b2f0af30aaa0a610a1809cf0986093d08f408ab0862081907d00794074b070206b90670062705de0595054c050304c7047e044203f903b00367031e02d5028c024301fa01b10168012c00f000b40078003c0000) else (0x4101c80dfa8057a8096500af501efa015f404bd4073c80579012fa039ec06e033ca02d012da025002e5014809690128016d01480973011d60239c0472808ea807402bd00a8016a806402b900a8017a01900aec0277009d40275806c0175803c017b007802f600d005f80340171c04e007b803c00f7004801fc0120078a00d002ca00d002d401a0058a009002e802400b1804e3005cc0173003c6005b002f002f40396f16381ff03f01c007e03e0183f81c007e0398183f81e00e003f01c00c1f80f007001f00e0060f807803800f00700307f03f019c07e03e013bf01f00cc03e01e0099fc0f006601f80e004cf007003300e00600267803381980700270133f01f00c803e01e0091fc0f006401f80e0048,0x88b086a08560842082f081b080807f507e107ce07bb07a80788076707470726070606e606d306c006ad069a0679065a0639061a05fb05e905d705c505a50585056605470529050804e904ca04ac048b046b044c042b040d03fa03e703d503c303b0039f038f0377035f031602da0291024801ff01b6016d012400db009200490000)) else (if page < 11 then (0x1f40ea065f207502af903a8197e81e40ebec0e7dc0e7d40e7bc0d602bf606f035ef03681afb81bc0cfdc0d2067de069033f503681974819404bd40d2065da069032eb011f3035f3033eb033e5011f3032eb032e7032fb02d806ed812c037ec0b604bbe05b00dfb02f816ee816c0377c0ba05bae04700bd902b805ef81640af740aa015ea05d02ad902a8057a81640ab640aa045ba05902af3009db009f302dd7009f302bdb02bd5009f302adb02ad702ad10188064026012008a004fa04101ec101e8076080f405be80ec03b0407a03be4052019f204101cc101c8066080e4053e4072037e406e019e406e029,0x7610740071f06fe06dd06c906b506a10680065f063e061d05fc05db05ba0599057805570543052f051b050704f304df04cb04b70496047504540433041203f103d003af038e036d034c032b030a02e902c802a70293027f026b02570243022f021b020701f301df0188016701460125010500e400c400a300820061004000200000) else (0xf7074839f9418a0a5f50728317b41ca0c5f50768397a41ca0c5eb073f583979c1cbf60dd06dfb835c12fae0c704bfb835c18fee0df06bfb83641afb20d7063ea831412bea0d5062ee835418bea0d906aec835418bba0d906aed83575c1abc80d4066032018a084fd06082f70417a09dc105e82b6f417609dbd05d82b70417a0bbf906082e704172099c105c82a6e416e0a9c105c82dfd01780b805902901294a095b9052de82e6e4167760b7059f282b414b5a0a5042d682a414baa095042ea826412b32095042ce826412b9609b045e582341175608d045c782341178e097043d3822410f2e089043e2829410b8a089042d2822410b160878b042c38217a81940abf40ea055,0x830080e07ec07ca07a807860764074f073a0725070306e106bf069d067b06590637061505f305d105af058d056b0556054104f804d604b404920470044e042c040a03e803c603a4038203390324030f02fa02e502c302a1027f025d023b021901f701d501b30191016f014d012b010900e700c500a30081006c0057004200210000))) else (if page < 14 then (if page < 13 then (0x71419c0c0e28138081c5060013b880bae200eb880b6e200dbb583f80fddac1f807ce046dbd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1b4c57fed20fe07e01f80f955010c08400300123804501e008003a01a002c001c20c105f02f0160099e606b032018e0869d01e807c03c01d80a8035f80ed0738330159820be05e02e0102031e283941931e02780f804001f00d005a3c05902b80f804001f00d4780bc05b01f00ec04001f00b5c0100071036018409e030017f1419a0c9f406082ec16e0a404a60804401e009002de01f00ec04001f00e805802800c8f017807c02000f806802d6004001840bc05c0280082020f106081f80f8078b905b81000500189701b807c03001780a804d820b104f026005802800f0062f007903b01d00e205801c5f80fe07a03b01b80bc03eb802000e206c0340140061bc0be050027c134096e106082f81780b80580103841bc0dc06c0340183c50268127d41ca0d5fd07a8357f41ea0e5f907a8397f41f20f5fb07783afb41d60abfb07683afdc1ce0c7ef073829fdc1de0e7e9073829fa41ce0c7,0xcd70cb40c910c6e0c580c420c2c0c160bf10bcc0bb40b9c0b840b6c0b540b3c0b240b0c0af40adc0ac40aac0a6d0a2e09d70980094408ed08b10868084507ee0797073306cf06ac0663062705b80561050a04c00484042d03ca0373031c02c5027c022601dd01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x1fc0e006f83681ac0ce8e01840aa03b00f8076aa0214014006c806082e411208604258010006102f017009204501076b08083040f8078e2030417f7c04001f40f407103280ee5e07f03701b00d604a01d80abab1c0c0e206f03200bee008003881b80d004d0185f810007f03d01c40ce03e01bf5638181a80cc064fc07203781a80cc06402700b804536037819c07c03801b80c802dd58e06071037819009f7809d04d026412208ceac71707281c40de02fbf02000fe07d037017807601feac71707503980e206f017e683241480990460217ab1c0c1c8071036819805bbb0d5fe20c105f02f01700a002075638183900fe06f032013f761b0c0be04f00fc001f40f407403881b80d806801e00c2f008003e81e40be05701bfd03d01e40ec07103601600780388003f81e80ec05e01f008003e01a00b7883b01ce0d006782c0153b80cd05e0274134085fe07c03dc1cc0d6e406a03301900b405602a0088025c80b405602a008802400a0030012de07202d01580a8012ae81c80b405602a004abe022009002800c004ac808802400a003001296022009002800c004be81d007803801900900292903a00f007003201200523a07401e00e006402400a6362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a801465e31a8300081978c6a0ba01d70237683800c1b68d5e0d606a01580a9ac0d0e0ce0275a82bf8270039cb0e2e0e60336da35883500a9b60d5e0d402a6b03438330099d58e820f00385540450218014006d1065d0640123b483f81f007e03c76907e03e00f8078ed60f803c71419c040,0x121d11d4118a1158110f10ab106c10490ff20f8e0f420eeb0e870e480dd90d750d290ce00c940c300bd70b8e0b350b1d0ac70a6e0a2f09b2095b08ec086f081907d00794072506b6066c062205d8058e054404ed0496043f040d03db03a903770345031302e102950263023101ff01cd019b0169013700f800c60087004800230000)) else (if page < 15 then (0x1900a804c0240112084c6053025811c088043fc03a41cc0e406402a3c01c00d10670330191c00d10670330190090f007003441980c804878034419c0cc0640243f01da0ea0720330159d80bc05682a814808ccc056027011a08a0426602b012008d0450213c01da0ea0720330159d80c105682a4119ac41aa07f030817f8a0f00700354120051e2835415c0900170042aa007c02200f0026b106a81840be04ff006603200c2051008f141aa0a804e00a0039da8db60da8c01840ae03701000640117e04001fc0f406102b80f806f7e04001fc0ec06102d80f80771c01d807c03a019006740381de010007903a01c40ce0378003e81d00d603b01800b4049fc0f206102800dc03e019bc02000f2071033816006fc505b80dff41c20de06e03401820a0e806ed03881bc0c802f80030417c0b004e8266aa00bc03e00f0024001fa0fa07a033418a0bccc064830011204c02000a0031c4059f1417603bbc02000fa07903b01a0071fa0f5066032018a084eac7030b802000e206402781340600298003fc1c20d5068033c18bc00cc06402e80c003a8003f41e80f106e02b6000e106f03541a00c5cc06402e813003a00c4001e20ee07283141612e01f00dc06002f01500a401dc5032813680079038810407601f008ce817403e01d80e405401ae2010407fd00dda06a0330193811ac7901980c80628257880c5022da604e0072d30260031c507c033019009803c00638a0fc070033019007c0307883b416e0af054f702f815e0aa053023aaa002800c004,0x117d113410eb10a2105910100fc70f7e0f350eec0ea30e5a0e110dd50d960d4c0d020cc30c840c3b0bf10bcc0b750b110aad0a630a4b09f40991093c08e508c2086c082007d60797074006dd06c706a4064d06040584052d04e4049a0450040703bd0359033602df028802650226020e01d201af018a0165010e00b7007b00320000) else (if page < 16 then (0x2e008003881b80d80680185c010007103701a00a0030b802000e206e03601400611e01f008003e01a00b003a5c06e01f00c005e02a0074400a0030010004401c0088800c004001100700300111002800c004001100700323005801c00800320140044600b0038010006402c0148c00e004001900b00500111c01e008003a01a00a00323805c01e008003a01a00a4700b803c010007402800c8801400600200088030011dc0c105d82bc15a08e8003dc1e20ec07382c3e41ec0e506c03241710007c83d81e80c905c6c030416e09f04c82237017809d04d0250119e00ef075039819c0aef606f03601ae0c604b4001c20de06e03601a1b80bc050027412808c8083f81f80f80780382000fd07a03b01b80bcf005882b81580a80487402e01520a60520223a01700b00548290111ec0ee074039c18c0a6ca055026811c08c045f403401920c606202228c066027012008e0068003e41ec0f407402e3e81bc0dc06d8328135fe0fa07b03b81bc0be8003fc1f40f6077037bf41f40f407603701790007f83e81ec0ee05f4001fa0fa07a0370179c00d906b0350190098a5016809c04c025802a5006801800a404c008bc02000f20760340163b817c0b005782a814d0007883b81d80e80584001e20ee07603a01a1e20ee07603a01a00b0fe06f83681ac0ce04f4b00d803001680a8019d00d80680324188088d805c026412c0940446802c01400910470223401600a00488238119600a004882381180888003841bc0d80680283601700a004c82501110007f83d81dc0de05f4001fe0fa077037817d0007f83e81ec0de05f6f02f814009f04b023af814009f04d025811dbc0be050027c13408e,0x132612cf1278122111ca1173111c10c5106e10170fc00f690f120ebb0e640e0d0dc40d7a0d310ce70c9e0c550c0c0bc30b790b300ae60a9c0a530a0a09c10978092f08e6089c0852080907c00776072d06e306990650060605bc0572052904df0495044c040303b90370032702de0295024c020201b9016f012500db009200490000) else (0xd505b02a0082039d505b027006c01cfd07c83a01b00c1e605702a014e086ea05d02b81580abe405602a014a084f807b83981ac0b6da04f027013608afc07d83a81b40bad605b026012e086d404e026012a084e2033c09f0007f83f41e80dc05dc700fa07202b008804001d00d004801800a00368032018a0c1050026012e0910470232e810007a02080f8076030010006802b1e02f00f806e02000f80680331e03f813c07c02000f8068023c80b4056011007402a00a003460092038010006402c014bc02000f207603881940717804001e40e805701c005ef008003c81d00be05701c5c010007103601a009e030bc02000f207602e815407118030815c06e02000c8052c008003081700ae05001046006e02000c80500220078e018409a01d00d00500232e03700f806002f013002e3805c01e008003a014005cb00e206c01d80bc05a024be01f40f4074038818405b00070830417c0bb04c8102bc07e02f81680ac04e00f4600b003800c805802800887013805c010007802800d6e03801bc0d406602700baf008003c81d80e805801c5600f006002c81580a8048bf02000fe07a03b01b807d7c04001f40f407403600f2f808003e81e80e805c01e5700f805d02d015009801c9701b807c030017809801d6004001840bc0580280082c008003081780b805802858010006102f01700b0020b002000c205c02c01400412803400e005202601200225006801c00c00520260124b00d803c01800b40540249600f006002d01500900192803400e006002901200225003801800a404c0240044b00d803c01800b404800cbc01e40ec07403401600717804001e40e806802c00e2f008003c81d80e806801c4400a00200088038018008bf02000fe076037017807d7e04001fc0f406e02f00fa3c05e01f008003e0160074780bc03e010007c03400e,0x150814cc14901454141813dc13a01364132812ec12b0127412511207116f10f2107510110fad0f4b0ef40e9d0e460def0d980d410cea0c930c3c0be50b8e0b370ae00a890a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then (0x18d016c036c680ae0176860640122fd02b015002c01471607203800c8060db20e006d01800b5a1c19c0cc027013358033819804e02670235784600c205a01b8080032008e200c005e029010007c03200b9d01ac0b603e01e00ec017c40bf047810007f02b808003f1e030815c07c037010007c035c08d5e05a02b0153f01e00ea07202f01600ad0550292f007903b01d00e205801bc600b00370100074032016e203641aa0c105247007802000e806803200ce284e80f403e01e00ec06e01a80030417c0b00500102aa047807c03700f80680320110027101820419401c40ce03701800a40497c04001f40d806102a80f25c04f01f00c005e02a0137d03c818409204500e80665007103280e00600290134600b0037010007c032008be02000fa07903601ac0772801b80c005a0290130022f808003e81d00e206b01dca009203801800a404c0248e00f004001d00d004400b7804001e40ec07402480e25e04a015006801c00c005de40ec06e034019c08c0269481d80bc05802b811802d2903a01700b00550220052fa07a03701b00d604a0154700b803b010007c03a0148e01f40b603b0100074029fe0f1070835419e0c5f107703b01d00e10584a00d0030014803c00fc407f83c41820b8056e40314150090044821b301900b605400d8051aa0c505e028013a09ae203f41e20c105c02c2ec1600ad0520244117a00b0050026c12208bbc02000f207303400e2f807f03e81c40ca03be706482dc1520a40445d828013a094048822ef007d03c81840920298c016008201d00c8023fc1fa0ee06f0304177bc0c105b827c13208e80030417609f04c8102000c105d82bc1520408d016803c01c00d802a5803b01780b405200c,0x13991374134f132a12eb12ac126d122e11ef117c111810c1105d0ff90fba0f4a0ef30e9c0e5f0e080da40d5a0ce70cc40c6d0c160bbf0b6a0b130abc0a650a0e09b70960090908b2085b080407ad075606ff06a80651060805bf0575052b04e204990450040603bd0374032a02e00297024e020401ba0171012800de0094004a0000) else (0x1c407c832415209d04cdc010007d03881b809a030008d54009ec032417009904b0216aa04400a004d018008003201100776a35781f40e206d0334a0070030014808c0111802c00e0040019009f40376808f9f1bb63003801000640260088c015409203801000640237e04001fc0dc06b02f00ec06f55022005002680bc052020008c001f20f60708354171da8d5e06a0330192c008003f81840b60580100076c008003e81840b004d0100047a01bb40fe06f032013eaa00bc02200f0026af07001800b405602a5802780c005202000c805002200cf906a833419209ded46af011c400a0030010004401c005e046af009f0235781cfb51c0fb51abc0e406a03301935881680ac054be02000fa074026811407800de046af03f817c0a804f88013c0600200088030011c08d5e07903081680b31e030816c07c03b010007c01dfe0fd06a83041760b70525f010007d03881ac0b803b8f01840b603e01d808003e016ff07083701b00d00504780bc03e01d808003e01d00b4780fe06101f008003e01a0075f010007f03e81b00b803bf006002000e80680280110070030011c4080030413a099fd07083781b00d00504a00e206501c00c00520088e00f004001d00d005002200be204780fe05b010007c033ab838a085dd805a02b015358835c0b4054e800e003501980c8060e280e003063706001032f8320091a2419c04ed120cc0266ae0660132fc02b00597e0150028d5c0ce0276db06d016b2e030008197017403a,0x110d10c3105f10470ffe0f8b0f3f0ef50eab0e860e6e0e240dcd0d690d030cb90c7a0c160bb20b660b270adb0a6c0a300a0b09b4098f096a0952090608d40870082407cd0781071d06c70670060c05c3055f04fb04a4042903ec03a3034c02e80291026c023a020801bc01970172014d0128010300de00b90094006f004a00250000)) else (if page < 20 then (0xb802000e206e036012408a030dc060827413208c9601b008a03c01800b400b0006082f81700b004e8246000e106082f81700b004eee03301780ac05002741280900426e02f014009d04c8232000e106082f01700b0057827e3006102a80e004001900446007002000c8058022005e203e4123ac438812904001fc0a802000f806b811abc38817e04001fc0dc05e02a00fbd01c40d603e01d80c005a02400d75638187102fc08003f81c40c805e8e00ec05a02000e80640172c01d80c005a02400e802efc08003f81c40ce05e01f00df6017009d04c8244111ac41e00709600f006002d015002400bb80bc04e82681280919701c40d603e01d80c005e026d6206a03301925c07103700f806e02f014803be81c40ca03c01c00c806002901300535881fc0be05400ff1010007f03d01c40ce03e014805aaa00a403200a004f57358eb1011eb1009d8010007103081700b604f01071026c06702b80e005e0169601f40e203b01780b4049d58e0617c04001f40e206602e00efab1c0c0fa071036819af808003e81e80c205501e5001c00c004001900b005002200e004554088014006002f0100074022008e201fc0fa020be02000fa07102d81340772e03881b807c03701780a80538d015c0a801b809f1b174415c0a801b809fab1c0c2f807f03e81c40de03baa802700680280138d015c0ac01d80aebf0240021c80e006d03501980c804c016008ba00f007003201800b405402400a00331a030416202e0164001fc0f407103380f806e03001480231a871016007303001035883800c155005201100500275783800fe05f02a013eaa04400a004901800b404001f008f0235781fc0c205f02a75638185c010007d03881b80c80490180047ab1c0c0fe0710378192aa006402200a004fc839c17c0b7059025810fb60cd05d827412808c,0x14e41480144413ed1396133f12cf1286122211cb1174115110de105e0fef0f7c0f250ece0e6a0e210dfc0da50d5c0cf80cc60c620be60ba70b360af70adf0ac70aaf0a4b09f4099d092a08de0887080b07980768071106ad066e062205bc057d053e051904aa042e03ef03720326030102c20276020301b7012a00de009f00490000) else (0x5e00f207403881840920388f018409e03e00f80580231802c00dc04001f00c8052f808003e81b00c205b01ddf010007d03a01840b603b8c01600ae0370100064029800b405402000e806800b7c03e81e80e2061026eaf07001fc0be05400ff0235781840be05400fc600c205501b807c033fe0fd06082dc1600409401a006e02f01680a6f808003e81e80aa01d8e01f40aa02000e806a5003701780b40520088e017008201d00d00679f83f81f807e03e7e839419a0c9054dd204e0240038010ba409e048007802174813009000c0042e9027813001e00c5d204e0260038018f906a8280132096aaa0fe05701f805d5541fc0a803f00a3801aa0b603000dbf41f40f10708337880e106082c381808fab1c0c2f817803e81e40ec07101d80e38807601c00c005e026010007c02c00ee806801e00e00640300148098048014ec06801f00dc06403001480980480168003e81e80e206501e00e00600290135e025008003c81d80d00300148022f012805b82000f206501b80c00532c08e00c005a02a0100074034011fc079039017c0b40590270064025c00cd05f02e015c09c030010003f7c09602000fa07a03880ec05e02dba04001e808203b01b80c0054020e283fc1d00e705f02dc1600a9e204901c00a404802000880323005802b80dc05202000c80462007103080c004001100700225c03e01d80c005e026008802e2007103080c003e0110070033901680ac02200c80540140068f017807c03b010007c03a00ee2038010007103000c005e01f8003e81d00b603b0100074029f40e8071030817809a03c0104700c205b01d808003a0148f017807602000f805801d1e01f008003e016006802ef008003e81e40ce037014ca007003001480980220059601c40d603b01800b40497804001f40f205701b8066f008003f81e40e806801bec03201700a805002641280900424001c20c105f02e015a091,0x15bf1568151114ba1463140c13b51361131712cb127f123511ec11a21158110e10c4107a103b0fff0fc00f810f420f030ec40e880e490e0a0dce0d920d620d4a0cca0c4c0bd00b540ad70a6609f50984091508a5083407c4076006fe069a063605d2056e050c04a8044403e1037f032802d1027a022301cc0175011e00c700570000))) else (if page < 23 then (if page < 22 then (0x8003841820be05c02740819c08003701840bc04f0248114060020008803ae008003881940a00450185c0100071037019408a030bf45d1076030415402c0146803141600910470216c008003081540a004501076a35785c010007d03881b80a0030014f4007001c40de06403000bfab1c0c2e008003e81c40dc05001800a65006502280e006002901363405b02b8150027940114070030014809800bbb00c205f02a007f641ae0be050027c11d0006082f81700ad0500247a01cc0b805b02c015c0a90526a82d813004101cf6a35781fc0e206f03273e38a81c40de02f8003e41e00e4066032018a0b805402133819009e02400bc02200fe046af2aa07100c203001780a403e019e046af0e204780c205a02a008003e00eeac7032aa071010007d038817005a029a082000e206e0248114060020008803bab1c0c2e00e403e81e40e206e02800c28208003881b80c205e0268114060020b704001fc0d603c01d80dc06002f00d5e02300b704001e40d005801b8080033c08d5e5540e204bc0c202f00f80778817c08e02000fa061012808003bd58e0617c03f81f40e807103300ef811abc23006102d00dc03e01900a55409700f806e02f01500a4022004e046af08c01840b4037014806402355025003801800a404c024008802b8817808c02000f20610100064011c408003c41a004101780b4052020e0060029013008003a0110070016000fa07a03a01b007c03b015006b5887102fc08003f815003e01be204b0238030016808003a005aa812801800a404c019005001af812c04001f40d603b01800b65c06e02780f806e02f01480465c07103380f806e03001780aaf811c04001f40b603b01000778817d03400c005202000c8023e81d00e206e03081340780308e00f003e01d00a00440173a03f81ac07c03b016806a6c0b602080ec06e02600b4a006e03001480900320079601b006002d0120074023e00ce03801a80cc06402758010006102a814003a0199401a006e03001780a40492802480dc06002f01480923805c01d808003e01d00647007602000e805002200bff07883041780b70580102f008003f81e40e805801bdf010007f03e81d00d803b,0x18d8188117ea1793173c16e3169a164315c3156a14ea1493145413fd13be1375131e12bb127f123311f41176112010a010200fa00f220ea20e240da70d290cb60c450bd20b5f0aec0a790a060995092408b6084607e0077c071606b2064e05ea0586052204c00469041203bb0364030d02b70260020901b2015b010400ae00570000) else (0xe283f01980c803e0197d01820b805902b4152094d806403041500a004c8250120084ff07083781aa0c10506b1039c001fa0f907b036017197025c0ba05702b00dc03e018003ae008003c81c40dc05001800a6f00f807002000f806402c0140070022f017007c03b010007c03a0140074001c20de06a83141411e02f00f804001f009c001840bc04901c0064028011d0060824411c08c0444b00fa06b01780b4053f40e206e03401400600290130022c008003081700b004f010702357817c0a804f00fff83c41d80cf0608247fc1e20ec068033c1820b0c680ae0540104063ae0c905c028013e09904447807c02000f804c01dab838a0d5e204001820a0d6065d0e283301913605b01d807c03b01c00dc04d0007083781b80c906282826c0b603b00f806e02600b6b032e87140cbab838a0e5d505b02b808203fcbe1c506aef82d815c04101fff83f41e80dc06082ef58197438a085ba05b02b808203fd6216004001e40c205402781240417804001f40f206802c00e31a02b8158041018c001840bc04d01e0074032011bf05e010007f03c81d00ce05e01f00e22007102800a403e019008803a2007102800a4040019008803a000c105f02b41520408e017004001d00d003358197438a0558003f41d80e4066032018a0bc0424600b00380100064028007d6207902d0164033e80bc05b82c815a0a904a4600f205501b808003e019f80700364190098ff07e830417c0b805802832e02e815c0ac015fc83c41820be05e02e0140091e806082a41480910445c4100079034016008203e0180082dc10007903280f006e03201800a40292e01f00ec06002f016809801dac0cba1c506ae5c05f02e413403a01700b358817c0a804f00fc600b00490208074032011,0x140413ba136412f412ab1293124911d6117210f61087103d0ff30f900f470efd0e8e0e370deb0da20d4c0d0d0cb70c6d0c480c180bd90b750b1e0ac70a950a700a340a0f09d3098a0958091c08a90852081307b0073206ce066a062005d605a4053304dc049d044703f003b4035e031f02bc027302020185012100ef009600570000)) else (if page < 24 then (0x35885801f008003081780b405001071409a005f107282e01600a90447101e20c105070303901a80cc06488014009a030016808002200ee406282b01500a5cb813a05d01cc07c03c00f80770416c0b005702a410bc401f807e3004901b808003e01900a75638187142e008003f81c40d004d0184001fa0f407583701791e02f00dc05e02000f806401dfc0f807b83a41adee0d70608280132094f605f02dc14c09601b6b032e87141cbfa0ed07282f01700b204a7603a01ca0dc06c0354189c406f027c1340960477101c80d4066031410974823809e04e02400c205501d80423005802a80e004001900b58010006102f01540a0020b802000e206502800c004bc405f827f880ff05ff903081780b005002080f80780300105f810007f03d01b809e04100ff5638185f010007d03d01d00e206601e7f83e41e80d806082df8a0d506082b014009d0485000f206102080f80780300106c030416e09f04c825358840418207e03847807602f010007c02c00b8f01840bc03e01d807c03a016ba00c105002501100790308166e804001820be05c02b4038010c680b604f010407f5541fc09c03f0072aa83c01980700265d00480042e9030414201e00e0062aa83f015807c0165d004c0063b5169c0b405602a55507f02600fc018ba009e00f5d004e0072e8169c045748b52022ba45a704f008803d7609f04d8218109c507e033019009c02080f7fc1fa0f40708370177c20d5060827fe41c20c105f02f01600a0cba1c507f03540e206fd8060828013209604a7c83c01c80e106a832018a0c10546b10e203f81f00f003edc010007103701940a0030,0x12a2122f120c11c31193115410f010b4104e10050fe20f8b0f0b0ec10e5d0e210dd80d8f0d5d0d070cb10c670c1d0baa0b530afc0aa50a820a5f09e3097f08ff08b6085f07fb07b20773071c06b8065205ec05ad056e052f050a04be047f045a041b03dc03b70392036d0348030902cd0276022d01fe01a8015c011300a300570000) else (if page < 25 then (0xafc5550096782bc11e084af048823c109140860426c028013209604476b08003fc1f40f807703981bc0d6cbe0c1020f141ec0be05c02dc1640a6d625d004f021009e00f0025f810007f03d01b80ae03eba05b02b013c04101f80b2f008003c81940b004501c5e0100079033816004f820be05c02bc15a0a00207f83f41820b004f8266000ff07d03e01bc0d605f02db8a0ff07c813ba01bb40e206a03480a78811e030816c03e019e203f81820b003f01e00b405602a5e010007903a01840ae03700cf101fc0c105801f80c202900f6af0e203f81820b003f01e3880c10580246fd17441580a8012dd208e0278138098030816c07602000f75635787101820b003e81e40c205600f8074029c409b01a40ce03e01c005a5c07101f00bc0540260074001f40e806102d80f807602000f805a3804d01d808003e01d00a7f83e418204ee283e817c0bc05d82a81358a0bc05d028013c09d04a02171a02e816c0ae05602000f404101d80c004197438a0ce066032009dfe0f907883041760a0048f1419c0cc064026009c018e283381980c804e0138039c507803381980c8038013b8a0ce066032015804e0166283041740ae056824410b8d025c0c105d826812c03e01d00d806002f00776a35781c80e206d03300b7811abcaa811e08e018407c03b00f8074023fa0f905d82e01640a404a7803801900ac02880b00237e03f81e80f206102f00f806f7e04001fc0f407902780f806f7803e81e40ec06102c00de740ba03d00f807803b011c001f40e807103580ec06002d0065f010007d03881940b803ce203f81f80f807003041411c030816c07602000e80338808003c81a00c20300148090032011e203041600a0aa811002800c00400170088020009fa0f907b03a01831c02680ec04001d00d0066000fd072837018a0bce060f00387e83c41dc0e806802c35885040fa0790308168082037,0x1590156b153c150d14eb14af143c141713c01367131012ba1263121911c3117a111610e6109a10500fdf0f7b0f170ebe0e8e0e4f0dcf0d350cde0c870c0a0bb30b840b2d0aca0a3d09f1099b094408ed0896083f07e9074f06f60669061305bd055904f5049e044703d70380032902d20254022401b10175011e00d400af00660000) else (0x2aa83e01e007803874030415a0a904466032017406501d73f07c03c00f0070d505d013009003ae820f804f01e003d0107c83c4023d58e0655409604a00e206a03300f007002d014f101e20cf06082bc1097e0aa81c405602a007c0300178047b483f01f00810308107b587101fc0fc01071007e02fc6812c05702b0076030012007402374005a025009002800dc407e83c41820a99d01ac0b603e01e00ec05401fbf05540e2024404a005ff06b033c17c0b604f826811c086ed61c407883041780b00106682f01600ad05502a7c419e0be05802bc14c084c105b827c1320940445e025008003c819c06e030014f101fe0e1060827f880f105682a6ec1600af0568290119c40bc04601000790340184040019b802000e206c0340184060011e806c033c19a0c90620222aa04b025003b01c00b4052026008f101f40bc0578274117c80c506082c415e0a5d506282e01520a004c8247901980c806282e01400990440213601aa0b7050026412dac42c00f804001840bc05001000775883f41a80d006782800f205900cc001f40e806c026808003a014008dd008e030414207d02d80ec03d6e0af054824411f7401820a104f00dc038017ee06282f81760b005782b4075740130037011005c014004e805d82e015a0a90520246aa83f015007c0147e03e41e00c102080c0041a00cf058028012208c0427101dc0b005782381095541fc0ac03f00b2e8030414201c00c5d0060828403c01cba00c105080780315541900980240062bc13e08f04257e011fb83801a80be050027c12c08ec505482441140899f048823c109d80bb05802b4118086cf04f823c1090007f83f41ea0cf05f02df3415a08d04367824411e084,0x1372133312f712bb127c1240120111d1113710ed107a102e0fef0fcc0f590f0d0ed00e6c0e200db00d570d0e0cb80c6f0c0b0bce0b9e0b550ae40a800a2a09b7096d092408ce085e081507a2072f06bf0659061d05c40561050804b20473041d03c7037d033e02ff02c002810242021301fb0198015c012d00e400b5005e002f0000))))) else (if page < 30 then (if page < 28 then (if page < 27 then (0x4001fe0fd07703901bc0be05bd540e204b825002f014804400d4006002d00e806803201100740010406e02f01680a40320118003fc1fa0ee07203781a80bee202000fe071035817805e029e205f823c08003f816c04001ffa05b01f00ec05402000e8066000fa07a02a80f004001d00655408e00ec03a01a00c804400dc408e81a00600290100064011c403700c005e02000f80640170007902480c00520240100067a80c005a02a010007403400ce204d80f205701c009803f2801b80c0052024007801e30037014808003e019002de010007903b01d00c20198e01f40c202000e8068029c4077033c1820af05680663806102a80f004001d00d7141fe0eb05f02ec1640ad8003fc1fa0e406a033c17dfe0e406082bc15209104278833c1820be05782a8109c408f008003e01d008801ef008003f81e40c205501bc400a0041016807402200ede05d82dc14009f0470212e8035418a0c105d827c0392c03e81c407802d01500a65007102480c005a02900cd540e2047803e01900880263c07f03080ec03e01d00b4600be05701b8080032014b801e40e206c03080a4023c408f008003e019007002f0014809804001900b0016000f207603280c0052026e2047803e019008802ffc1b60bb050027c12d9c0cc06402e809c03ad5e0e003c81680b2019ec05d82c015e0ad0527f83f41e80ec06d83075783f80c205f02a013f8814002080f00600208e017007601f00e80675418a0bb050027c13bb80ad0500274128091be01f40f206c02e0106f807d03c81b00b6041fd07083781920c1048fd03041760b705501076c1820b704f826411d9a0bb05802b414808b8e00ec03a019008802e3806102d80ec03a019e204b80e206b01780a6f007d03c81840ae037e204b80e206701780b7a083c01c007003073f07f03e00fc078fd07c83ac1b80c1,0x14ff149b143513d31370130c12a8124411e2117f111910b510510fee0f8c0f350ede0e870e300dd90d820d2b0cd40c7d0c270bd10b7a0b230acc0a760a1d09c6096f091608bf0868081107ba0766071006c6067d063405e8059f0556050a04c00476042d03e4039a0350030702be0275022c01e20198014e010400ba007b003c0000) else (0x4001fa0fa07283141790007e83e81aa0c505e5f80540240082031d621c508002f01700b605702b014009603c81d80c205b02080f807603000feb106082fc16c0ac03c81840b405402080ec03f978afc14105d02d815808003c81a00b004501f00e004001f00ce5c05d02d815c0ac054026010004101f00f003fca0c505e02e0164094cb80ba05b02b8150098040010407c03c018007ee007903881b80c20490184401e00e0066032008a030010004401c008ec07282f01740b005702b72e87141ca0559701b808203e017809803e011e406782f816e0b005782135707142000ff07e833c17d1c02e013407602000f80740237481380980480054021b80bc05d827412808c045e5d0e2839419c04ecba1c5067013800bda813807d03081740ac054b802000e20650278114061d00b00548298111d80b005682a811974023009c04c00e004001600465e05d02b008203da002000c204101f00f0060019ed4741357df010007d03c817c0b603c01dd5408f0178076037010007c01c004bc04d816c08003c81d00ae03e01c00dc06555413809000e004802155413009000c00480216a0aaa0900090042fc08003f81f40dc06002d015009c03b01b8078025ac4aa814e06702100dc054028013c09a01f0027141ec0f407203041760b805b82bc158094042702357844410006e030815009e04d022808001d5500bc03e01c007c0320140088038014004e046af2aa04780c205401b80bc04001f002702357955038811c08c018407802900e8066aa04b825006501f00ec06e03001780a402374023c0c105082780bc03b01b807c01de40e206c03081780a003001480800337808c02000f2074024811404001900a55402800f007003000f80740320110024001840bc04d022810407c02d01480832e02e815c0ac04f027012007a02080c2c208003e81d00c204d022808003a014bc046016e08003c816006e0250100066000b804101f00f006001d00d0067c81c40dc06102f01400920300105d206082e01600a104f810002a010e2850416c07902b810407603700cf1025c11e03b80c005e02000f8046f811c04001f40d804d01000740197408003d010407603701780b40414009e037018007c0320140088022fc08003f81e40dc06101b807efc08003f81e40bc05b01d80defc08003f81f40dc06701d80df5887102f817803e81e40e20648f01fc09e03b010007c03a011,0x1b4f1b051abb1a7c198718ed181f1785173c16a2164b15c0156a153814d4147e142513c11375131f12e012a1124811f111b51179111310d41070104b0fe70f740ee90e9d0e510e120d6d0cd30c3b0ba10b140a8709fa096d08ed087107f3077306f6067605f8057a050a049b042803b7034602d5026501f60192012e00ca00640000)) else (if page < 29 then (0x5f80fe07a03c818407c03700feb10e2038010207c03871015a0a9048cd816c07902b80ec07003700ff101600af054c7807c03b010007c03a0160077d03d01bc0dc06c03581940c404d025357033813c011007dc01c00ce06402000e206e0340104023c4080030417c0bc05c02c38181f40f606603200ef8812e03700c005e02d013702357955038812f03080f005201d00ceb10e204bc0fa0790388193ab1ac43880f804001f40e807103200f806002f007554094046006e030014809804001900b002b5899742e00cc06402000f2071037019009e030c6814105b02b8150084037013c07c03801865e31b02e815c09e02080ff2f18d8bf20ba05b02000f404101800a8041fe0fd07a03b01820bbcb80c005702b006397838a100066032017c0bc05702b00e2031fd07603941740b005702b77683e01e00e004081079f83f01f00f004081070415a0a9020e5e05d02d81200330087c02d813004101cfc03801200810388104021c00ce06601c40a204e008dd008c02f014009a04c023007002000c8058011fe0e106082f01760b80580282e8027813003700be5e09b02e816c09e04c01d807c03801b809a800f806002f015009804001100700331b02b815809002080c7b59d58e821c404081fc0c32c03601ac09a03b01800b4023e20c506082d815c0a9042c001fe0fd07883901c20cd062830408b0007f83f41dc0e4070830413fce0be05c02dc16409601b756358871010007d03c81c40dc06d02800c2000fa07403881a00c204d01e00c31a1550388100078830416203e008f101820a9048df810007f03b01c40d603e01dd540e204b80e206e01f00bc05202601000740237804001fc0f205501b8067a003800c0023d6217807c02000e8071035019006f1802a80e006e029010007c032011ed46ed07801c3b51abc1e0070d621c40a081f40f20710326b10e205c40fa07903881934487101f80f807803300dc06401800463803b010007c03a011002c60070037010007c0320140047101f80c105802b80f80610174001fc0f407103701b00bc05001f00c32f15fc142040011007003155038812808c00e00600290100064014006,0x188b182717db17ab1747171716b3163615f71579152214d6147f13ff13a612ff127211d8114b10f21065101c0fdd0f500efa0eae0e620e330de70dab0d550cff0c650c020bc30b360aba0a6e0a1509b1095b08dd087908230796072606b30683061f0585052e04fc0489041803e603b4035b03020282022b01c7016300e6008d0000) else (0x6af0e2030416007003501980c80108003e81d00d804d01d808003e01d008f101e00cd06082c015e0ad03080a0023abc38811e08083040c2059010007c033ac438810106081840b405902b0083f01da0be05b82c015e0ad05502400f80710308144021c407e83041600af056f101d80c105802bc15bdc0be05d82c015e0ad0537101d80c105802b4152095ed46ed08083f018207c03c01c80e1d58e0617c04001f40f40790388198083ac42fc10006a82000fe07903881b80bc03ebf05d0074030414804900c80274019e0c806283041600a8048823010c0848003e41e20ee06802a4123bb0027c403f81e40e203001600a404601d008f1027407f02d80a803b7403880ff06082840f2061011807f8807d03c81c80d4066032018404802000f80640231e030815c07c03700f80740353a03e816c07c03b015007f8813a060828412007d02d80f8046010e203fc1820af011f101fe0f0070030414208001700a4046011ba01c409b030414207902b80f80700238e00f005a02000e80680320119600f006002d01180740232e01f00c005e02300f8047880c103081580a80230100074032011ed41c409603040fc075038008c03a011ed61c406081f80f1c406081fc0c2054011808003a019008f100fe06102d80a804001d00cf1010007f02d80a804001fe2030415c07e03c00b80471e02d813c07c03b010007c02374038814006001040612801b80c005e02900a80235887102800c002080f80700208003fc1f40e106b82f816f8d8ba21c407882b8082031d6217804001f40f206802e81680718d8ba21c407880b80597e8ba212c05602a009a03c01800aaf008003c81d80b005501c58010007d03881840aa02000c8047880fc07202c015e0ad05202778803d8c00e006e01f00c8050022008bc01fc0f207101e80dc053b80bc05d82b413a094045df810007f03d01e40e203e01b80bf8810007e83e41ee0c105e02b78810007e83e41d00c104ef102000fd07c83dc18209dba40c1050824003c01c0085fa2e8830416202c0147102000ff07e83d01bc0d404ef101820af054df806082c4058028fe07a03b01c40c203e01800bc054026d80608274132096,0x18c7185417d7175916d9166615b5156b152114cb14741401138112f4128e120411ad1195111710cd105a0fb50f510efa0e7c0e3f0db40d340cd00c790c220ba40b240ae50a670a0309ac095508f108a5084e07e80791073806c50679060605af053e04da04c40460040903b3034202de0287023001d7018b012700f700b8003c0000))) else (if page < 32 then (if page < 31 then (0x1c4070827c1337401fe0df06a007b880f90708300023dc0e405f02ec1600af0470213b81c80c105f02bc15a08e04272033c1820be05782a4109c80cf05f02ec1600af04272033c1820be05782b4109c407e83e41e3ac0cd05d828013a08cdf06e03581780a004e82338185f82f807f03e81c40bc03e01df101fe0f9078f1019e0c1056827c13be007203801680ac054009002800c004d5e07203501980c80220050018009740b6059ef83501700a004d8264129fe0e106f8353fc1f00ef0748390191fe0ef07202bfc41de0e4057ea033c1820be04f8274109d042020c103f01c80e1da0e606682b7c41de0e4067f5703976a3a081cbb51cfc1e00720387f83c41de0e4ff06f835019ffe0ef072033ff41c20dd06b6f835019e09fda06b0353a81cc0e4e204e80da06b01f006b7683f01e00e004081800834007803001000740340170088017880710188046e807101fe0c104e80780397e838817007f830415408003881b80c205f02d816405802800e7102c013a04001e80c205b02800f8054020e203fc1d60bc057826be41d40e9054f101fe0f906f02c415e09f04b7101fe0e405e02c015e0aa04f0274120084aa81100388184060029010007c02200ce200cfb41cffb587101fe0fd05680c4058020e203fc1ce0b005782b78807101880b3880b805802bc15a09f0426b10b001e40e206102c01500a002000ff101ec0be054825810fc407f83341600af056f101820310165540e204b823c071017808003e00a00268832e82e01600ad05482280f2071034eb10e2040418208003e81e40e2061028008003f7e8ba21c407e830416002c01476a2d381840b405900cf030e20304160070,0x132912f912ba127d121a11b71161110b10b51085103c0fe60f730f430ef90e7c0e090de70d910d620d190cea0cbb0c650c190bea0bbb0ba30b7e0b3f0b100ae10ab20a830a540a320a1009c6096d08fe08ce087507a7071c06d206a3063f05b40534051e050604a00456042603cf034f030502bb028b020b018b00f1008b003f0000) else (0x1550388110038818404001d008803800dac438817c08f04601c20c003c810407c02000f806402dac438817c0bc01f40f206102a7f83e41e00c105f02c01400410186c030414009904a02341157401b00c1050027812803700be082ec16e0b0010c001fc0f207402b813c07c02000f806401d900a804c025c112084ba01f00ec06002f016808003a01a008ea83041640b10520107c818408203e01e00c004001d00c80235418209f04c0180083fa0f407883701820adf907803541820a802080c3c01c00d506082a0102041f906a83041520410184b00d604101800b404801d008d5408e03041760a004f825811c08402080b403a014c102080871b035416c0ae05602a013803e01c00c806001c00b00238a0e406082ec1600af056823b5c18a0b8050026410b8a09d048823410d9e0c5058028012208feac70304001c40dc05002280f807603001780b4052024d0064030414009d04c024411c0860426870e2833819806a033013b5019e0c105b828013e084e807303041700b605702a4148091d601c5067033019004ecba1c506a830413e060e106f830413fe80e406a03301900c505e02e0165f00ee07483901b40d006783301900a8047023409dc40a00200082030e406a034019e0c50548280122089d625d22aa8240021c20c105b827c12c08e8003fc1c80d4067830416fc4080038018209e04e02635885c010007903881b80c805001800b6e803781b00c105f02dc03c018d620fe03881bc0c97e838817f06082b014009001480900211c030816c07602d00e8047811abc38817c0bc02000fa079030815003bc407f83f419e0cd060df80e20304058028e061c40bf05e01c008003f81e40e807103481900c004001d80df57155038811c07882c007602000e8068032011e406782f81600af0568213880ff07e83e7880ff07e83c6000fd07c837c1a80bc05c7101fe0f9060c001e20e406a033c18a0c10548212aa03901bc0d4068033c18a0af042013aaa03b81c80de06a034019e0c5047021009dd40c905c02dc1520a60520223880f105782b7b81c80be05b82c015e08e0427102020fe07803800fa020ed61c408083040f0020,0x188d180d175916f31683162d15c7158b150114b8143b13f21376132d12e4128e123811ef118b10e410c2100e0faa0f610f250edc0e280dab0d520cfc0c8c0c400bf40bc50b550ab10a740a0409c5097c092508ce084e07e807a9072906d2064505fb05bc04ee045403fe03ce039e0347031702a6022601990136010600a3004c0000)) else (if page < 33 then (0x1740aa81c406080c005e029010007803a011005f4031a15f8aa81c4070030415a06001800bc05202000f8044015bb0aa81c406080c00520240100064022007aa81c409780c005202000e8064023c40bc8306e800ec05a02500e806c00dbb43880f106082a40c1abcba41c409704b01c0090038818006002f01680438812e08f01ec06002f010007c01dac43880f006082640c17e8ba21c406081f00f002c0145a82aa83f01820a103e0078030012d6207903881a80d3ac438810107e03040e2061028008003fac4ba05558f00f805e02000f804c0237e8ba21c407880b00518d83880c105880b8058028dd06d030413a0990445b82a414009f04c8217880fd06082b41537e83880c105880b0050010bf01c406080a0021c40bf02000fe07902e816f880ff07e837019e0c1ed61c409b03040c20590130080032016c6c5d10e2030405c028ba01c4060825003c01caa802300555408801c40c203000e806402200a00376a3579740aabac43880c103800b8058028dda1c406082c00e0060bf61c406081c005dcf8047da8cba57f0e2027409804802000700318d8ba20c105880b80597c03e81e80f206101e00778810106082840fc07d036819805a01c00c70231b071018209001700b0042011c6c5d106082c415002e012dd006082dc12808800f00625006801b80c0052011003eaf0e203f41820ae04801c40d4069014f101fa0c10578274133c407e83801820ad038018005dc4078830415a02ec6c5d10e203f418202e0166af07c01c40d406903300a7ab1c0caa81c40bc81c406002d014f030e2030415e0900380043ab1c0c38817e03f81c40c806100fc780c203e00f806802c00ebf02000fe07303080f803fc4064830415e09f04cdd20e2030415e09f0480070021dac3880f106082b6bf071023c02f015808003e00e0026b10e202040f2071e205f810007f03c81c40d603eb802000e206b03400c00572c01d80c005a029008802ee804701820a101d8080030011002de010007903b01840aa038,0x16f11657158914fc14891466140d13c1131a12a9125d11f71184114510c510a010490ffd0fa40f5b0f120ed50e7c0e3d0de60d9c0d1c0cd00c840c5f0bdf0bad0b540b080ac90ab10a3109e5098e09030890083707de0787070706bd0659061c05c3056a04f7049e042b03d4037d033302cd028e021b01dc0178012100ca00570000) else (if page < 34 then (0x2e8027013008002e010407c0300100032000b804101f00e006002000e80500198a0bc05d02c015c0ad042f1410204ecb80ba05702b00f406c02080f80780320124001f20e706a832018a0c102080c2e815501c20c1050814007803801800640220048003f41e20e106f032418a0a0fd07883841bc0cc0628304123cfc1fc0fc07c0204083dac1f80f804081077687141f80f80700330190081020eed07f03f01c0081020eed07f03c01c0081020c001fa0f907883a41770007e83d01b40cc06582f0115bb41fc0f80700204083c508003f41e20e406a033c1920b08003f41f00f107203841a80cf066031414004ef807003501900b805002641280888003f41f20ee07203781b80cf06683141780b80274001fa0f9077839019a0c5060f3f07f03e01e0081020f142000fd078838419c0cd060dfa2e882b015003801b80c004c02000f8064028008c680b605702b015009e04e0260120020c6855408003fc1e20e1060804401e0048003fc1e20ec0680314161c508804001fa0e1067033019004e02480b402200ed6216007c02000c205e0268080023c5067033019004e002f5638185c01de0e4064830410007102680c0023c5057824409d97017409e04e020008203e01c00c806002a0107702f81760b705802bc11c084e283301900ba04f01fc08203fcb80ba04f010407fe80ee07203141820b0057828412808e04201075885f82f00fe078038010007903200f806fabc38a0f807803a81cc0e006603201740b605602a00f004ee2833815e09102771419c0cc064015409ddc0de06082c015e0a004f82135883f810007903881900c205e02a014009a0300107883841980c80628304123fa0f107283801a80cc0628304139c502700c70415c07102080c6000fd07283801a80cc06282f0139a00cf064030413a0980488238116084c6c0ae05602a0082031d0062830416009f0488222000f8078839019e0cc06403141820b0056824410804e020c001820be05682641237e81580a8048010406397438a0d5067013a000ff07e03e01c80be05d02d81600af0475fa2e882b0150041018f141fe0fd06f0304177c403880c405fac40c205f02a007f8817803e81e40c8061010007c03201600a0046e807101c201e00e7101820a00380180040011,0x19de195e18e1188b186817db176a16d0166c160915bd157e150b14bf1473142913c51379130812701200115b10f710ab10470fa00f200ea00e490da40d310ce70c4d0c1d0b830b200abc0a7d09e609590898085b081107ae070706b10641061e05e2057104f404a804520393034902fd02be023301e7019d016d012e009600570000) else (0x38a0ff07e83c01c20dc066831414004eff07e83e01e00e106e033818a0c105f820009c0410187f83f41c20d5062830417e0a0e283fc1fa0f0070833c09d74013c09c02d806f5885c01980c806082b815808c04001e40e206e0320140082030ff070835c1820be05b8280132036,0x36602e8023701d4017d013e00700000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2183 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9970 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x20000000000000000000000000000000000000000000000000a001000210002020000000010000000000000000000040000000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9971 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9971 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9971 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9971 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9971 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9971 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9971 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9971 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9971 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9971 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9971 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9971 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9971 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9971 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9971 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9971 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9971 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9971 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9971 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9971 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9971 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9971 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9971 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9971 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9971 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9971 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9971 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9971 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9971 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9971 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9971 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9971 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9971 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9971 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 7, refAt (2176+i.val)<9971 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2183) : refAt i<9971 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_17 : i<1088
  · by_cases he0_8 : i<512
    · by_cases he0_4 : i<256
      · by_cases he0_2 : i<128
        · by_cases he0_1 : i<64
          · have h := seedPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases he2_3 : i<192
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases he6_7 : i<448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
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
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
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
  · by_cases he17_26 : i<1664
    · by_cases he17_21 : i<1344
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
          · by_cases he24_25 : i<1600
            · have h := seedPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := seedPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
    · by_cases he26_30 : i<1920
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
      · by_cases he30_32 : i<2048
        · by_cases he30_31 : i<1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases he32_33 : i<2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases he33_34 : i<2176
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9971, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2183) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9971, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2183
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa590089c294402270bfd0089c2e5c022706590089c1a5c02270c7f0089c25dc0227075f0089c2564022704230089c1a9c02270f5707164006621460019887c800660cf60019833e800661fb2001982428006601f60019807f80066020200198639800660cc60019832f800660cb6001980af800660342001980898006608e6001981f08006608260019800c80946099a10fc80d0c1f9c03430d9900d0c2c9403430ddd00d0c006408310113833d8044e0cfa011387ec8044e0796011381e48044e0702011380288044e00aa011384828044e0d26011382988044e022601a1822780686083201a18160806860c4201a181be82f4202bf08f100afc1a6402bf066500afc198402bf065d00afc196402bf0ba900afc006421fd0121833e80486215a012187e1804861a5a0121861980486186a0121848d8048600aa0a5e8001c428c000710f90001c19ec0007067d0001c3f64000704850001c03ec000701010001c1734000703cb0001c16fc00070fd30001c0c4c0007078f0001c000c024310ad0090c3f0c02430d2d0090c30cc024305cf0090c246c02430dff0090c0154024303c30090c21840fcd000381d18000e0626000381e58000e0cf6000382df8000e1fa6000388518000e21f20003833e8000e1fb2000382428000e01f6000380858000e01fa000386398000e0cc60003832f8000e0cb60003868b8000e05e2000381798000e0f1a0003863b8000e16aa000382da8000e06f6000381be8000e04a2000381298000e18f2000381b98000e02420003821a8000e0846000381fd8000e084a000385cd8000e14b2000382168000e0856000385fe8000e172e0003854b8000e0d2e000381c58000e18fe000383e38000e0ebe000383808000e0d460003800181fd2024300fb0090c0404024310fd0090c1f9c0243012100afc014402bf047300afc006407c10121822780486003203d6808fc13fc023f050b008fc1424023f046d008fc107c023f02bb008fc09d42201006f8883801be0cf6006f81b0801be18be006f82e6801be21f2006f8851801be0cfa006f8639801be0cc6006f832f801be0cb6006f87ec801be0796006f81e4801be180e006f8885801be0e82006f8169801be04d6006f8139801be04ea006f813b801be00de011f831d8047e05ca011f87ad8047e1aee011f88458047e0772011f87ab8047e1cb6011f82428047e023e0121807d804860a16012182848107a023f0429008fc0484023f03e7008fc047c07e1012180848048601fe0121808080486120e012183698048612da012180908057e023e015f867c8057e083a015f80af82c02024309110090c105c024306890090c1134024304710090c118c02430ad50090c1d3c024307f70090c2dcc024303750090c0e3c0243033306e74047e01fe011f808e8047e0342011f80908047e023e043184468107a085304290218c10c4086f043702c2c108c0b0b0a5902c2c00a415990485828a812160a1e042c808ec03fc023b01c7008ec1ff4023b0149008ec0464023b011d0242c2954090b088d01e9401be0cf6006f83a0801be04ee006f813a801be04e6006f8135801be0796006f833e801be2146006f887c801be18be006f8883801be2216006f82e6801be06c2006f8603801be18e6006f8331801be0cbe006f832d801be1fb2006f81e4801be161e006f8845801be0b0a006f8171801be1aee006f81dc801be1eae006f872d801be007e006f8332801be1bae006f834c801be11e6006f8389801be138a006f84ec801be1292006f8341801be0a16006f8037812160cb20485832e812160d3e048582878121601f60485808081216038e048588608121614aa048581e98121614ae048580288302200df0b9b0037c2ea400df0b9d0037c2e8c00df10630037c145400df014506d1400fe18e6003f8331800fe1cb6003f8483800fe1fb2003f8330800fe1202003f832e800fe11fa003f8287800fe0cb2003f85cd800fe1752003f85ce800fe1746003f8266800fe00a2003f8014800fe0a12003f87f6800fe01f6003f8485800fe0202003f8081800fe0212003f8086800fe038e003f8725800fe1a1e003f8705800fe1886003f873a800fe1d8a003f83fb800fe1bca003f85f8800fe1212003f8242800fe007e006f8043801be00de0587857c83d820b0b10f902c2c428c0b0b067b02c2c19f40b0b0fd902c2c0f2c0b0b0fc302c2c30e40b0b0d2d02c2c30cc0b0b0c3502c2c1dcc0b0b066102c2c42dc0b0b050f02c2c13340b0b050902c2c1c940b0b07d102c2c19740b0b00fb02c2c173c0b0b03a702c2c19640b0b010102c2c03fc0b0b058502c3c161c16930b1f05a4c2ea41693106305a4c343c0d150b0f887c82c3e21460b0f833d82c3e0cfa0b0f87ec82c3e07960b0f81e482c3e07560b0f87ad82c3e0bba0b0f817182c3e21220b0f85c782c3e1f860b0f886182c3e1a5a0b0f861982c3e186a0b0f833082c3e216e0b0f828782c3e099a0b0f828482c3e0cba0b0f807d82c3e0cb20b0f808082c3e17520b0f883182c3e173a0b0f868782c3e0ebe0db083a0c0f2c0e83067b03a0c19f40e8310a303a0c43e40e830c5f03a0c441c0e83110b03a0c17340e83036103a0c301c0e8303c903a0c44340e8307410587c3d6c161f0fbf0587c1774161f02e30587c175c161f10910587c2e3c161f07cb0587c2f9c161f0d2d0587c24cc161f06610587c42dc161f07690587c143c161f07730587c1974161f0e4b0587c2b84161f10af0587c4254161f06590587c16e4161f0def05ce41d06221a074181e581d060cf60741833e81d0621460741887c81d0618be0741888381d062216074182e681d0606c20741860381d0607920741884581d061692074185b581d060e820b0f86bb82c3e1f860b0f861c82c3e18620b0f869682c3e0b9e0b0f81d182c3e0ee60b0f81dc82c3e1eae0b0f87ac82c3e0e260b0f84e282c3e0cc20b0f82c782c3e0b1a0b0f861682c3e0cba0b0f847e82c3e161e0fcd861783f3612120fcd806d83f3609be0fcc8886c44340795) (ReplayFast.packedGroup 3 0x3807d8000e0202000380e38000e0006001981648006604d60019813a8006604ee00198090800660c8a001986bb800660772001987ab80066007e00198332800660d3200198479800660e26001984e28006613b2001988608006614aa001981e98006614ae0019869080f82000710a30001c43e40007067b0001c19f400070fd90001c441c0007006f0001c0c74000703190001c3d6c0007108b0001c121400070c5f0001c3cfc0007011f0001c03ec000700fd0001c0404000703170001c0c6c000703a90001c0d8400070c730001c198c0007065f0001c196c00070003000cc048400330645000cc345c00330311000cc1e3c003303a3000cc0064022704350089c0fec022704250089c2e6c0227))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x108b000cc0d840033067d000cc31cc00330663000cc42dc00330e5b000cc376400330f5706bb4000e0cf60003833e8000e18be000388838000e00de0003879f8000e023e0003818e8000e0632000387ad8000e2116000382428000e0636000381d48000e06c20003887c8000e2146000386398000e0cc60003832f8000e0cb6000387ec8000e0792) (ReplayFast.packedGroup 0 0x33039d000cc19ec0033))))
def a0 : List (Nat × Nat) := [(1,0x7141fe0fd078038409c03e), (12,0x1c507f83f41bc0d4067027809c03f), (55,0x7141fe0fd07803841b804e), (142,0x17482820ce04e026012008003881b80d004e0248114082030), (175,0xd600ce0660270130090040017009c04101f00c004001d), (208,0x5d208e033819809c04c024010005c027010407c03c018008003a01a)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26b83a1809ae17be026b81be809ae04a6026b85a6809ae0e26026b84c9809ae1292026b8341809ae177a026b8081809ae020e026b813580bc60cb202f1862780bc60d4a02f1832e80bc60d4e02f1840c80bc60106069e8135c173404d70b9d0135c200c04d706330135c0ddc04d703810135c0c0404d70fbb0135c1f5c04d710e10135c2e6c04d705890135c2ed404d70ee30135c1a7c04d70ba90135c00a411f9025384808094e16260253887b8094e0196025382768094e021a00fa8090c19ec0243067d0090c31cc024306630090c396c02430dcb0090c43e4024310a30090c3f64024303c90090c0e64024305b90090c16fc024300fb0090c0414024302510090c2e7402430df30090c2d34024307130090c270c024309930090c2524024301210341409460cbe0251832c809460d4602518627809460d4e0251854681aa202430ba30090c2e7402430b990090c05740243065706fa4047e065e011f833e8047e0cf6011f86398047e0796011f82ed8047e0bba011f859d8047e1b96011f81b08047e0b9a011f86fe8047e0786011f81e48047e05d2011f82eb8047e05c6011f82ef8047e0656011f879c8047e0762011f819a8047e0006011f862f8047e21f2011f88518047e0cc6011f832f8047e1fb2011f81668047e05a6011f81498047e0536011f814e8047e1406011f85df8047e17e6011f83bf8047e0b6e011f81cb8047e1ebe011f86bf8047e064a011f872d8047e1b3e011f85a68047e0e26011f84c98047e1292011f83418047e0a16011f85de8047e021a011f80f28047e00de011f832e8047e0d4e011f834f8047e0196011f80418047e010e011f83528047e13a2011f85d9831a200df06590037c242400df0ba90037c2e8c00df0b9b0037c00241fd1003f81b0800fe0b9a003f85ac800fe058e003f86a9800fe0bba003f82ed81f2a0007067b0001c0d8400070c5f0001c19f4000703cb0001c0f2400070003001fc00fc00df03350037c0c2c00df00db0037c38bc00dd00db82fc8036e0bea07a08037c0c8c00df08ab0037c0cd400df03610037c35dc00df02c9086d400fe0006003f833d800fe06c2003f862f800fe0b9a003f887c800fe2146003f833e800fe1fb2003f8639800fe0796003f81e4800fe21a2003f801f801be1eb6006f87df801be0bba006f82ed801be05c6006f8173801be2122006f85c7801be0f96006f85f3801be0e4e006f87e1801be2186006f8696801be214e006f879c801be0cc2006f885b801be076e006f86e5801be185e006f8389801be0762006f832e801be1292006f832c801be0d06006f85d4801be173a006f8831801be0a16006f83af801be01f6006f807e801be020e006f8863801be08ea006f847d801be1c660fc8801fc19ec007f0361001fc000c007f10d1001fc01bc007f0121001fc30e4007f067d001fc317c007f067b001fc0d84007f0003001fc4344007f006f001fc0484007f0fc3001fc1c4c007f0949001fc1a0c007f050b001fc430c007f003f006dc0f2c01b710ef006dc422c01b705cd006dc43e401b710a3006dc3f6401b70661006dc240401b7065d006dc143c01b70659006dc2ea401b700db008fc418c023f02bb008fc432c023f011f0128c0d3404a30f3b0128c03ec04a303470128c042404a3078b0128c0ee404a303370128c3d1404a30b730128c17e404a3029706f44048600060121833d8048606c20121833e804860796012183228048621e2012187a28048605920d76806dc428c01b7003f006dc43e401b7067b006dc19f401b70fd9006dc422c01b70901006dc143c01b70661006dc23fc01b704ff006dc03ec01b7010d006dc042c01b70103006dc0f2c01b70361006dc000c01b710d1006dc43bc01b7065d006dc196401b70ba9006dc317c01b710ad006dc3f0c01b710c3006dc1c4c01b71063006dc252401b710cb006dc1a0c01b700db0090c048404a302510129c2e7404a70e790129c370c04a709450129c151c04a70545046c409461202025183308094606c2025182e6809461fb2025181608094618c60251808f80946052e025181498094607860c3a8090c317c02430fc30090c1c4c024309490090c1a0c024310630090c270c024310c30090c42b4024310a30090c43e40243067b0090c19f402430fd90090c143c024304ff0090c03ec0243010d0090c040c024300ff0090c03f4024304e90090c422c024303610090c1734024303cb0090c30d402430d930090c2514024301130090c2e74024302c10090c047c024303c30090c28ac024300c90090c1314024303810090c261402430ca90090c1fcc0243037507204047e1bfe011f87a281e2202270059046a4036e214600db887c8036e0cf600db833e8036e1fb200db82878036e09fe00db807d8036e020600db81358036e04e600db813a8036e173a00db86198036e1c7a0e748037c0f2c00df067b0037c0d8400df00030037c434400df10ef0037c422c00df0c5f0037c428c00df067d0037c31cc00df03c90037c177400df05db0037c0b8c00df02e70037c2de400df07250037c424400df07270037c3f0c00df10c30037c3d1400df02c90037c09d400df03a30037c198400df0dcb0037c35fc00df0c350037c197400df0e470037c196400df0ba90037c418c21e5003f833d800fe2116003f8001800fe06c2003f833e800fe007e006f885b801be21220018801fc19ec007f10d1001fc1734007f067d001fc0f2c007f026b001fc43c4007f0c39001fc34b4007f0661001fc0364007f00db001fc23fc007f08fd001fc16e4007f029304f84000e0cf6000381b08000e0cfa000381e58000e0792000388838000e00de0003818c8000e06360003879f8000e1eb6000388458000e0006003f800c800fe007e011383228044e05d6011386ec8044e1a5a011383308044e01b20113806d8044e11fe0113847e8044e04aa0113864983eca007f039d001fc3d6c007f0d77001fc3d5c007f0b37001fc1d0c007f0ead001fc0d1c007f0255001fc2f7c007f034b001fc181c1e71) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x32b008fc3ce4023f032f008fc0cd4023f05cd008fc177c023f05dd008fc176c023f0b3b008fc047c024302c70090c0b14024302bb0090c300c02430f5f0090c0c9c02430bf302db4047e0796011f833d8047e0cfa011f801f8047e065e011f86398047e0bb6011f82ee8047e1676011f86e58047e06c2011f82e68047e1bfa011f81e18047e0792011f81748047e05c6011f82ef8047e0ba6011f81958047e1e72011f81db8047e066a011f80018047e18be011f887c8047e2146011f83318047e0cbe011f87ec8047e023e0121860180486076601218193804860c0201218301804860bfe012185f98048619aa012183c580486075601218192804861cb601218090809ae0b6e026b81cb809ae1ebe) (ReplayFast.packedGroup 2 0x47e066a011f833d8047e06c2011f82e68047e0cfa011f81e58047e007e011f81958047e1e72011f808f804861e86012187d8804861aa601218845804861ebe0121816380486058a0121886e804861806012187de804860bfe012181aa81ed2023f03cb008fc19ec023f067d008fc00fc023f))))
def a1 : List (Nat × Nat) := [(1,0x1c507f83f41c204e), (31,0x1fe0fd07883b01c80d00678314182041), (55,0x2fc02a013809804801e40c204101f00f0060020), (109,0x2000f107703941a00c5), (137,0xaa811e02d80f807603700f8064022004), (143,0x1c507f83f41e20e4068033c19804e), (296,0x6362e884a016c0ae05602a00d0030), (297,0x65c05d02b815808003d01b008203e01e00c8060020)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc73008fc198c023f0fd9008fc0e8c023f0775008fc090c023f10bf008fc2b84023f0249008fc0a64023f0247008fc21dc023f0e5b008fc372c023f105b008fc2c5c023f00dd008fc0d1c023f078b008fc0ee4023f02f7008fc0bec023f07d3008fc095c023f0c79008fc21e4023f07c1008fc31c4023f0381008fc0e5c023f00c9008fc379c023f0bdd008fc1a4c023f09d9008fc264c023f0757008fc1a0c023f1103008fc071c177900c9833080326120200c9832e803260192011f84848047e021a011f8283803ea01bb067d006ec19ec01bb0c73006ec372c01bb0663006ec396c01bb0645006ec17c401bb05ef006ec43e401bb10a3006ec3f6401bb03c9006ec42c401bb0e47006ec03ec01bb0195006ec071c01bb00d9006ec2f7401bb0661006ec30ec120100d981d7803661fb200d9838980366138a00d984ec80366132600d9888180366093200d98579803660c6200d9840f803660dba00d988438036602b204408065c000c0197067b0065c0d8401970c5f0065c1734019710f90065c428c0197067d0065c31cc019706630065c197c0197065b0065c3f64019703cb0065c0f24019703350065c032c01b30645006cc0b9c01b302eb006cc17e401b305fb006cc37fc01b30c07006cc1c8401b300db006cc429401b30f43006cc2d6c01b30e57006cc349c01b303c3006cc0ea401b302cd006cc0b4c01b302c7006cc0a5c01b30293006cc0e8c01b30f53006cc1e2c01b30f3b006cc372c01b30e5b006cc0efc01b305eb006cc178c01b30347006cc3a0401b300dd006cc391c01b30de7006cc2f7401b300fb006cc246c01b30713006cc264c01b30195006cc252401b30121006cc207c01b30683006cc37e401b3015d05294032e0cf600cb81b08032e0b9a00cb81e58032e01b200cb80658047e0572011f81a78047e1bfa0d52806cc047c01b30309006cc19ec01b30361006cc173401b3067d006cc0f2c01b303c9006cc0b1c01b3033f006cc354c01b302e905904032e079600cb808f8032e061200cb83888032e061e00cb81d18032e066a00cb80018032e0cf600cb81b08032e18be00cb82e68032e21f200cb88518032e0cfa00cb86398032e0cc600cb832f8032e0cb600cb87ec8032e079200cb8065803661aa600d982e8803660ba600d981d2803660bba00d982ed803660bae00d98174803661bfa00d983e58036617ce00d9839380366078600d981db80366067a00d9879c803661b9600d9806c8094e0b72025386f18094e1afe025385148094e068a025381d58094e064a0253817c8094e17e60253872d8094e0f86025382db8094e0716025381408094e053e025381cb8094e1146025383cb8094e04a6026b85a6809ae0e26026b84c9809ae1292026b8341809ae0a16026b85e3809ae177a026b80ac809ae02ba026b8082809ae020e026b864a809ae0e46026b852a809ae081a026b86618104201b30309006cc0cd401b30003006cc19ec01b30361006cc317c01b305cd006cc43e401b310a3006cc19f401b300dd006cc2d3401b300d90135c321c04d703250135c1e2c04d706090135c0bf404d710e10135c167404d70589066d403761fb200dd833080376120200dd861d8037611fe00dd86a780376071e0a2a806cc19f401b3067b006cc31cc01b30dcb006cc0c3c01b30309006cc0e8c01b310f9006cc428c01b30663006cc3f6401b30713006cc264c01b30949006cc1a0c01b3050b006cc048401b3026b006cc03ec01b300d9006ec037405e306a90178c19641739026b833e809ae0cf6026b8639809ae1b96026b81d1809ae21f2026b8851809ae0cc6026b832f809ae1fb2026b81e4809ae021a026b80ca809ae04d602f1863580bc6121602f1835280bc60d5202f185ce80bc611b202f1884380bc600b20bfe8135c041c04d7030f0135c0e8c04d70c730135c198c04d70fd90135c27ec04d7026b0178c196405e306a90178c396405e30d8d0178c0e3c05e30d4f0353409ae032a026b8081809ae173a026b85d4809ae20c6026b806e809ae210e026b83af809ae12760bfe8090c1c4c024309490090c1a0c02430dcb0090c1a7c0243065d0090c2ebc024306590090c242c02430bbd0090c2e7402430ba90090c418c024300fd0090c0654024310870090c2634024310c502374032e079600cb83888032e000600cb833d8032e06c200cb862f8032e0b9a00cb88518032e0cfa00cb87ec8032e18e600cb81ce8032e058a00cb81648032e057e00cb81608032e057600cb87af8032e024200cb82db8032e1f7a00cb81c48032e0b1e00cb82ed8032e1bfa00cb85908032e17ce00cb83938032e078600cb81db8032e1e7200cb86e58032e177e00cb86cf8032e076200cb85a68032e0e2600cb84c98032e129200cb83418032e177a00cb80838032e05e200cb8065809ae19f6026b834f809ae13a2026b832e809ae0cb2026b8485809ae1752026b87ee82e6a01970c730065c372c0197039d0065c3f6401970bbd0065c0434019701070065c0e940197026b006540bc6214602f1833d80bc60cfa02f1863980bc60cc602f1835380bc60ec202f1832c80bc6121602f1854982e6a04d706630135c13a404d70e490135c1aa404d7087d0135c2a4c121500cb86398032e1b9600cb81ce8032e0cc600cb832f8032e0196026b8064809ae0106026b8352809ae173a026b8882837da0243067b0090c0aec024302c10090c0afc0243067d0090c0b24024302c50090c0e74024300030090c317c024305cd0090c43e4024310a30090c31cc024306630090c197c0243065b0090c3f64024303cb0090c0f24024303bd0090c185c0243072f0090c0db40243058d0090c30f402430e310090c43ec024310d90090c433402430dcb0090c391c024306610090c1a7c024300fb0090c2d34024301010090c040c0243010b0090c0654024301e50090c1c4c024309930090c2bcc024309490090c1a0c0243006f0090c1a9c024306a90090c13a402430dc10090c251402430c4d0090c24ec0243073b0090c00a41f69) (ReplayFast.packedGroup 4 0x1b30c73006cc372c01b30361006cc3d0c01b30f3b006cc0b4c01b30253006cc3d4c01b30d53006cc0ebc01b30663006cc3f6401b30713006cc276401b30993006cc252401b30683006cc051c01b300d90135c090c04d7026b014bc0ee4052f033b014bc17a4052f05e1014bc396c052f07c9014bc3a04052f0bbd014bc0e34052f0195014bc071c052f0631014bc207c052f0af3014bc3eb4052f1087014bc32d40c5100d984ec80366132600d980a38036618e600d986e5803660cc600d987ec8036618fa00d9872d80366177a00d980ca80366038e00d9806c80a5e0b2e076a80a3c052c028f0147014bc050407c9026b84c9809ae13b2026b8639809ae1b96026b81b0809ae0b9a026b8331809ae1fb2026b8121809ae0606026b81dc809ae0676026b8870809ae0b36026b872d809ae177a026b80ca809ae038e026b86f6809ae01b2026b80a5809ae028203e48129c173404a70c810129c092404a703030129c438404a7059d0129c166c04a706df084e40926190202498177809260bd2024982f0809261d020fca8121c1e2c048705e7017f40486038e012186f6804860d1201218487804860dd60121856480486034601218843810ea023f067b008fc19f4023f02d3008fc0b34023f0f3b008fc0f2c023f03c9008fc0bac023f0f53008fc0ea4023f0645008fc0ebc023f05f1008fc17bc023f0f43008fc317c023f10f9008fc428c023f))
def a2 : List (Nat × Nat) := [(100,0x32e02e815008003d010407c03c01900c004001a), (101,0x7141fe0fd078833c19804e), (108,0xd620ff07e83e01e80f007003681a80d006783301900c105f02e81620ac04e821010005c0270114082030), (110,0x1abc38a0f807803941c00cc05d02d815c0ac054027813008c03d01700a004e), (143,0x1abc38a10007f83c01ca0e006e83681a80d1067833017c0ba05882740f404e), (144,0x35899742820cc06402a013c08003c81c40dc06102a0114060020), (163,0x1980c804801c40c2051), (289,0x2000ff07703781ae0d006782f811c04e), (292,0x1ae0d0067832018e0c10500274122084), (297,0x8003f41e80de06d035c1a00cf06603201820a004e824410804e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10f9000dc428c0037067d000dc31cc00370663000dc3f64003703cb000dc0f2400370d53000dc378400370645000dc0bac003705f9000dc17ec0037109f000dc349c00370f53000dc3cec0037001b0090c1cf402430121014bc0a34052f0e5b014bc3944052f0dcb014bc03ec052f050b014bc14240e11028d885f80a360676028d863e80a360eea02428090c19ec024303610090c1cf4024305cd0090c0f2c02430c070090c0ea402430dff0090c0f0c024306450090c000c02430c5f0090c43e40243067d0090c31cc024306630090c197c0243065b0090c3f64024300fd0090c03fc0243010d0090c0654024301210146c09ac051b0b9d0146c294c051b06590146c1974051b06610146c2f74051b07130146c264c051b074d0146c1d6c051b081f0146c057419e9026b8369809ae0796026b82fa809ae0c8a026b82fe809ae21f2026b8851809ae0cf6026b833e809ae1fb2026b81e4809ae05e2026b8330809ae1202026b885b809ae0cba026b8287809ae1836026b832c809ae1732026b85d1809ae0cae026b8129809ae0d3a026b8602809ae04d6028d80a280a36029204768135c142404d70fd90135c0a5c04d7029f0135c002404d7090b0135c392c1211025383ad8094e05de0253840f8094e1292025380ae81a0a024301950090c19ec024303610090c1cf4024305cd0090c0f2c02430c070090c0ea402430dff0090c0f0c024305f90090c1914024300030090c43e40243067d0090c31cc024306630090c3f64024303c90090c047c02430b9d0090c2ea4024310bf0090c27e402430e5b0090c3944024305b90090c16f402430dcb0090c37cc02430de70090c2f74024309d90090c264c02431087006c4047e032a011f80868047e0796011f82fc8047e0c8a011f887c8047e0cf6011f833e8047e18e6011f83318047e0cbe011f832d8047e1fb2011f81e48047e0cb2011f832e8047e0cc2011f834f8047e1bce011f85ee8047e0a1e011f84ec8047e1326011f848d8047e01b2011f80bb8047e0a8e011f852b8047e217e011f872d8047e1ca2011f83538047e0c96011f804181a9201b30631006cc1bdc01b30141006cc243c0d11001b81e58006e0cf6001b81b08006e1aa6001b82fc8006e0bf6001b86938006e1e76001b81e48006e05d6001b82e68006e0006001b884f8006e1ea6001b86038006e0752001b86ff8006e0786001b83228006e1bc2001b87a18006e0196001b887c8006e0cfa001b86398006e0cc6001b832f8006e0cb6001b87ec8006e05a6001b808f8006e04a6001b800d80366072200d9872580366051a00d9872d8036601b2012180ca804860242026b85d4809ae14ae026b832c809ae0cba026b8330809ae1bce026b85ee809ae13b2026b84c9809ae210e026b80a3818c2024301950090c03f4024303a90090c1914024305f10090c17bc02430c5f0090c43e4024310a30090c19ec0243067d0090c31cc024306630090c3f64024303c90090c09ac024306590090c40dc0243065d0090c198402430de70090c2f74024302f10090c1c4c024309c50090c2764024309930090c12640243074d0090c1b6402430121067a409ae0cf6026b833e809ae05a6026b81d4809ae0c8a026b8851809ae1fb2026b81e4809ae173a026b8178809ae0cc2026b832e809ae1332026b813580bce1d0a02f3801480bce174602f38004837aa05e306450178c43e405e3067b0178c19f405e30fd90178c379c05e30bdd0178c264c05e310870178c1d6c0c6100d9887c80366214600d9833e803660cf600d981788036601b20ba88178c31cc05e306630178c197c05e30fd90178c196405e30e8b0178c197405e305070178c1a7c05e3050f007d403660cf600d981e580366079200d98175803661ea600d98369803660c8a00d9862f803660cfa00d985ce8036605e200d983ad8036205e3069d0178c1ca405e309490178c301405e3071b0341403660cf600d981e580366079200d98175803661ea600d985ce80366075200d9862f8036621f200d9833e803661fb200d9806c80bc60c6202f1857980bc605de02f1884380bc6129202f1860280bc617ba02f1834180bc60e360900806cc19ec01b303cb006cc0f2401b302eb006cc3d4c01b30b9d006cc19f401b302d3006cc3cec01b30645006cc3d0c01b30c5f006cc43e401b310a3006cc3f6401b30c73006cc064401b301e7006cc036405e30de70178c2f7405e306930178c276405e310630178c1d5c05e306830178c142c05e3071b0178c2ef405e3069f0178c13dc05e3065d0178c266405e30a7f0178c3a1405e309650237403661fb200d9833080366120200d98135803660a1e00d986e482e8a0037067b000dc0d8400370f43000dc354c00370645000dc0f2c003703c9000dc0bac003705fb000dc173400370003000dc427c003705f9000dc349c00370f3b000dc19f4003702d3000dc032c00370de1000dc301c00370dff000dc0f0c0037011f000dc094c00370f53000dc0ea4003706d3000dc17d4003705fd000dc317c003710f9000dc428c00370fd9000dc31cc00370dcb000dc036400370bdd000dc198400370901000dc42dc0037065d000dc19640037090b000dc2e7400370ba9000dc006c05e306830178c252405e3069d0178c1d6c05e302ef0178c065405e301910178c372405e3026b038440bbe0c6202ef8579829b20037065d000dc196400370fd9000dc142c003700fb000dc03f4003700ff000dc043400370195000dc306c00370b99000dc195c0037001b0177c1a7405df0c050177c09ac05df0ba30177c0a7c05df01450177c052408ed029f832c80a7e052e029f825680a7e1dca029f823b80a7e080e029f85fa80a7e18fe075e814bc37ac052f096b014bc1f8c052f04bd014bc0094052f0c7f014bc12cc0e01026b882d809ae0b3e026b81b8809ae17c2026b86f5809ae0f16026b8014809ae067608fc800dc0ea40037075b000dc207c00370159000dc0574003708fb000dc2e8c0037068f000dc416c0037001b0135c0dc40fc5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xdd82e68037621f200dd8851803761fb200dd863980376079600dd81e4803760bde00dd82fe803760c8a00dd85a18037605d600dd82fc803760bea00dd82fd803761bfe00dd860380376213e00dd8728803761be200dd856f803761a4e00dd81e180376075200dd86e5803760b3e00dd8131803761e7600dd87238037601ba011f807d8047e0746011f807e8047e01fe011f80868047e032a011f86508047e0242011f808f809ae04d6029783ad80a5e18460297822280a5e087a029786bc8111a023f011f05d44048616860121833d804860cfa01218639804860cc60121832f804860cb60121852a8048604d60a52800dc3d0c003700cb000dc000c0037067b000dc0d8400370c5f000dc17340037) (ReplayFast.packedGroup 2 0x4c7010b0131c03f404c707f50131c253c04c707f10131c1c0404c709a30131c12dc152d012180a5804860286041a808fc3984023f00430554403760cf600dd800d80376057600dd87af80376058200dd815f803760cfa00dd816480376058a00dd816380376073a00dd806580376000600dd81b08037618be))))
def a3 : List (Nat × Nat) := [(13,0x1c507f83f41a80cf06602f817404e), (108,0x19742c00cc06402000e206102f017008a020), (110,0x1c507f83f41ca0d4067833017404e), (143,0xaa812808c00dc060029013008003200a), (144,0x3c01980980308144030011), (297,0xd5e16007c03c01980c804001840b8045010007c032011), (305,0x2aa050416c05002080ec06e030010004401c00a), (326,0x38a10007f83c01c00de06b833c1980c805f02bc10804e), (375,0xe046af0b002000c205c028011404001f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6387f28018e180a006387f18018e0d06006380d18018e0a2a0063832c8018e17360063807a8018e01e2006382758018e0792006381718018e00c601b58338806d605ae01b58164806d6059e01b58139806d6036a0323877380c8e17620323810e839ba063b0681018ec19fc063b0513018ec242c063b0e4b018ec2424063b0713018ec0f2c063b05dd018ec176c063b0517018ec2524063b066f018ec3f94063b0c05018ec3f8c063b0683018ec068c063b0515018ec1964063b0b9b018ec03d4063b050f018ec03c4063b04eb018ec0f24063b02e3018ec0b94063b08f3018ec34b4063b071d018ec2cec063b0fa9018ec018c063b0671018ec1bac063b02d7018ec08741dcd01898340806260a2e01898287806260a2a018981e4806260796018981718062605ca018982ed806260bba0189833f80626074a018980c480c760e26031d84a480c760cde031d818e80c8e1a5a032386a280c8e1676032385ce80c8e13960670818ec0e94063b075d018ec2c0c063b0fe705ce40626075601898340806260a2a018985cd806260a1e018981e4806260796018981718062605ca0189833f8062616a2018981d280626160e018987e1806261202018986a280626173a018980be8062616ba018980c5806260306018980c480c761292031d84ab80c760ce2031d813982de200c7067f0031c1a0400c705130031c242c00c70e4b0031c0f2c00c705dd0031c176c00c7031b0031c3f9400c70fe30031c242400c706590031c143c00c705150031c13d400c7039b0031c3f6400c703c90031c0ba400c705d70031c0b8c00c702e50031c177c00c70b510031c0e9400c7089f0031c1f3c00c70d1d0031c0e0400c703750031c2dec00c70ba90031c1dcc00c70ba30031c002400c7031d0031c2c1c00c70fc30031c018c064709010191c2554064703ab0191c14ec06470d250191c3514064709270191c255c0647018305ce40c760cfe031d834080c7601ea031d827980c761fb2031d838980c76138a031d84ec80c761292031d851380c760d06031d833880c7611f6031d80d180c76102a031d803d80c760382031d849f80c7617d208f28031c1a0400c7050f0031c145400c7067f0031c3f6400c703c90031c0f2c00c702e30031c0b9400c70b070031c3f0c00c709010031c24fc00c70d450031c018c063b0b9d018ec00ac1001031b834080c6e0a2e031b828780c6e0a2a031b828980c6e0736031b85a880c6e0da6031b84b680c6e1e3a031b833f80c6e1fb2031b81e580c6e0bae031b81e480c6e05c6031b817280c6e0bb6031b82ef80c6e074a031b833780c6e16fe031b832a80c6e1292031b86e380c6e0e26031b858380c6e1f86031b833080c6e1202031b84a080c6e12b6031b832e80c6e0cb2031b848580c6e1a8a031b872580c6e1d2e031b85ce80c6e1212031b818d80c76113e031d83e780c761a3a031d81c080c7606ea031d87fb80c761752031d842e80c761746031d803180c760012093e818dc145c0637066f018dc2524063700f5018dc1454063704f5018dc3f64063703c9018dc0b5c063702c9018dc0b3c06370273018dc326c06370bb1018dc1c1c06370009018dc2d9c0637002b018dc04ec063707f5018dc36cc08f90319828780c660a2a031985c880c6617360319859d80c660cb20319834f81972062f0c61018bc3ce4062f0873018bc183c0f15030f838980c3e1292030f85c880c3e0cde030f807d80c3e1802030f810383462060b0f4d0182c0c3c060b05bd0182c3ce4060b03270182c1b0c060b0c030182c1dc4060b05a70182c2df4060b0ca707af40bd60be602f582c480bd605ea0305832680c12062706cd0189c05f40d3900bd8274802f600a200bd805b802f6017a06428188c0afc1ee1030b82f980c2e065a030b83bd81e8a06030b350180c079c111d02fd833180bf60cba02fd835380bf60d3e02fd8019803aa05f70bef07c74088e0a4e022382958088e129a022384ab8088e04460c04817cc2f7405f30b3907ba40b66168602d9848f83dd204eb04c7013ac132c0fd100f781e3803de072a00f7807b8235a01df00170077c1fc401df0d490077c0e5411ad00698330801a60cba0069832c801a6078e0069857f801a6173600698015801a600d200ef8077809d617460275813a80b66107a02d9846b80b6605b202f9848080be6072a02f982e480be61b0202f9848580be600c602f9800b81fc201df00690077c00ac01df018b0077c198401df065d0077c0f1c01df00ed0077c242401df0b270077c242c01df00170077c0aac01df09010077c170c01df08850077c191c01df08fd0077c35ec01df07f10077c03bc05f30381017cc018c05f30095017cc200c05f30be5017cc0df4185502ab803480aae1b0202ab803381d3a01db04cd0076c01a401db002b0076c062c01db06610076c143401db02ab0076c240401db0d810076c014401db05110076c03b405f30067017cc018c05f30c09017cc248c05f30651017cc2ca405f30bab06d840aae001202ab828680aae099a02ab803480aae005602ab832e80aae0cb202ab82e180aae0c8e02ab86c580aae136602ab83fa80aae11fe02ab826480aae06fa02ab803d80aae0b5a02ab815580be612e602f981c580be6173202f9840980be6156202f9832b80be609e602f9863f8368a05ef034f03c440bce091202f3830d8120205e304870178c186c08fd02eb81e580bae079202eb87ec80bae079a02eb88518328a05a705fd0169c17d40f8900eb807582db2058f07130163c2764058f09490163c2fec058f06830163c3d341dc102bd871180af6079602bd814c80af60b7a02bd812080af6213202bd813480af61e7a02bd857a80af61f6e02bd864680af61f8e02bd82f780af60bfa02bd82fa80af6113202bd87e280af6057a0780814fc09bc053f0fd1014fc3f3c0f21011581e5804560792011582a9804560aaa0115808a81aea052f053105e8409ae005207f28086c043404d7010b0135c136404d70c1b0135c38ec04d703c30135c0efc0f69) (ReplayFast.packedGroup 3 0xd1c8031c196400c7037f0031c062400c706810031c19fc00c705130031c242c00c70e4b0031c242400c705170031c03d400c7050f0031c13cc00c7039b0031c3f6400c703c90031c0f2c00c702e90031c0b8c00c702e50031c176c00c705dd0031c0e9400c707130031c271400c710630031c252400c7066f0031c3f9400c70fe30031c301400c706830031c359c00c708fb0031c0c7400c700630099c0d84026708670099c1f2c02670cfb0099c33dc026703b70099c1b840267072d0099c2ff40267013300dac369c036b01c900dac36dc036b0fe705ce4018e0d020063833f8018e0a26006384858018e1c96006384848018e0e26006381e58018e0bba006382ed8018e0a2e006384a48018e0cde))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4eb0031c3f6400c703c90031c0b9c00c702e30031c0b9400c705d10031c0dfc00c701890031c018c036b0b0700dac3f0c036b066100dac2404036b0d4500dac2e74036b000900dac00ac036b0b6f00dac0df4036b0e3d00dac23fc036b05b900dac0ad4036b05ad00dac38ac036b02a700dac3ce4036b0d5500dac0c6c036b0d01035f404ce04de) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x67f0031c0f2c00c705df0031c176c00c706810031c144c00c7090b0031c145400c70b9b0031c04cc00c70ba90031c392c00c709090031c143c00c700f10031c13d400c7) (ReplayFast.packedGroup 0 0x31c196400c7))))))
def a4 : List (Nat × Nat) := [(49,0x17e038a0d506700f4060019), (52,0x19701e00e1066030417c0b804081fc0a004f022810003e011), (94,0x2d809e03e01d80e006e026010007c03a016), (117,0x5e02e00ec05e02000f807402800e), (118,0x32e03c01980c105f02e010207f028013c08a02900f8074032011), (119,0x4402000c105f02800a002d010007402200e), (123,0xc105f0280102031), (134,0x32f05042000ff07703781740b604f026007c03c01d80e006e023), (138,0xe281940b405602a0048014006), (153,0x1b80c10568274128091), (273,0x1abc1e00e004081fc0a8013), (309,0x8800c005e02000f8044018008), (314,0x23803c010007402600c), (331,0x4600aa04501c0080032016), (335,0x6783141820b004e8244110086), (341,0x3f813c07601f00e806402200c), (350,0x3501a00cf06082a413e091), (355,0x1ac42000d006782e01600a904882200f0070), (361,0x1ca0c505c02c0152088), (364,0x1ab838a0cf06082f815e0a9), (373,0x7141f80f9078033c182041), (376,0x7141e00e006603200e0060), (377,0x7141fc0f006603200fc070), (378,0xee07583781ac0d0067832011c08b), (379,0x4001fe0fd077037817c0bb), (380,0x358197438a0cf06082f815e0a9), (381,0x4001e20e406a033c18a0c105b02c015c0a9), (382,0x1978bf20ba05701780b804f010007c03a014), (384,0xd6208003e81e40c20540278124052020), (386,0x7a03c41d40e406783301820b605802a4128091), (389,0x2000f807883b81d60e406402c015a0a8), (391,0x35887141f80cc0640270100079036018408203e01c00dc060020), (392,0x3fc1c80cf06082bc15a084), (393,0xe046c3070017c09e01f), (395,0x10007f83e01cc0e406f035817c0b6), (396,0x197838a0ff07a03701980c8060827008203d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb83768110a039b036300e6c0e74039b0f4100e6c198c039b077100e6c1924039b060b00e6c1834039b0c7500e6c353c039b032500e6c2cf4039b0d15072d4062606ca072a80c3c142c030f051700c3c346c030f0207007d403f60cde00fd8341803f621d600fd8285803f60af200fd807d803f601fa018781038061e128607f08033c0f2400cf03cb0033c0b8c00cf04270033c392c0eb1004f82668013e1b62004f80278019e15360067803382002021f043f0087c392c087500df81e48037e079600df81728037e05c600df80788037e138a00df83898037e05ce00df81e28037e0d9e00de8078c0f2c01e303c90078c1c7401e3010f0078c243c0d1100df81d28037e0e2600df84a48037e0ce200df80c08037e0d0200df82858037e00c600df833f8037e1fb200df81e58037e01e200df84ec8037e01be0187807d8061e0432018784028061e100e018781e18061e039a018784a28061e03d6018783378061e06d2018782e6837f20303018700c0c0604128900e180e780386183e00e18403803860a8a00e180c38251201bf0681006fc142c01bf03c1006fc2cfc01bf0663006fc0f2401bf03cb006fc0ba401bf02e7006fc0b8c01bf02e5006fc177401bf05df006fc19fc01bf05d1006fc0e7401bf00df0070c039c01c300e50070c038403130189013cc09cc04f30b9d013cc196404f300f5013cc1a9c04f306a9013cc3d5404f30293013cc16e404f30639013cc42ec04f30db5013cc2fcc04f30caf013cc2f8c04f30705013cc22a404f3077703cf409ce073a0273859f809ce0cc6027381e4809ce079602738174809ce05ce02738171809ce05ca02738340809ce0cfe027385a8809ce074a027382e9809ce0ba2027387e0809ce171a02738692809ce0dfe02738137809ce052602738649809ce1eaa0f788137c175c04df05df0137c2d0404df06a70137c2eec04df06590137c2e8c04df0d450137c07cc04df0ba90137c09a404df0c8b06a3407ce099a01f38597807ce16ce046080efc324c1ef1018983408062601ca0189806f806260792018981e58062605d2018981738062605c601898172806260bba018982ef806260cfe0189859f806260ba6018982e88062621720189834f80626171a0189847e806260dfe018987aa8062605260189864980626216a10aa8078c1c4c01e309490078c19c401e3050b0078c0f0401e30fd90078c0f2401e303cb0078c0b8c01e302e50078c2d4401e303a50078c04ec01e301c70078c070c01e301cb0078c03ec01e3039d0078c037c01e300e70078c039401e300e10078c03c4031310b900c4c33ec03130fc100c4c34940313013900c4c365c031310a9067b403c6138a00f18389803c6167e00f18331803c60cbe00f181e4803c6079600f18174803c605ce00f182ee803c60bbe00f182e8803c601e20189832c806260d4e01898354806260b720189831c8062601ea0189865f806261b6a018981c48062617e601898352806260d7e0189813c80626076201898302806260daa018983d280626071e0818807ac196401eb06a7007ac0f2c01eb0391007ac40dc01eb0065007ac1afc01eb06050655403c616a200f181e5803c6074a00f185ce803c61f8200f186a2803c61a4a00f1809c832da00cb03910032c0f2c00cb06590032c40dc00cb06a70032c1aa400cb0fd50032c32ac00cb05b90032c16b400cb028b01544018e167e006383318018e0cbe006381e48018e0796006381748018e05ce006381718018e05ca006382ed8018e0bba006383408018e0cfe006381cd8018e09d6006382798018e09ea0063827b8018e01e2006382898018e0a2a006382878018e01ea0063828b8018e00c60065832e801960cc20065834f80196160e0065861c801960e26006584a4801960cde0065859d801960ce2006580e48019600ca01898725806261fca018980c48077e180a01df83518077e171201df80d18077e027601df80e08077e03d201df840d8077e071601df874c8077e101601df83548077e077e01df82dc8077e056a01df82d680aa20317018b00efc200403bf080300efc2f1403bf053d00efc15341289013b86e98397a00cb07130032c252400cb03cb0032c176c00cb05dd0032c2cec00cb06710032c2cfc00cb06630032c197c00cb0fd90032c0f2400cb02e90032c0b9c00cb05d70032c0b8c00cb02e50032c177c00cb03a50032c1a9400cb01b50032c2e6c00cb0d450032c31bc00cb0b9d0032c062c00cb013b0032c09bc00cb09d50032c224400cb07cf0032c0e0400cb0ff70032c0194174501c98337807260bae01c98341807260dea01c987ef8072610f601c982e08072621c60ad680dac0f2c036b03c900dac2ff4036b0111022b401960316006584e2801960e26006581e4801961002006587f88019600ca01b580ef806d6042201b584a2806d6165a01b586d2806d608ae01b5838e806d60d9e01b584e8806d603e60bc4809dc418c02770b9b009dc3f64027705db009dc1774027705df009dc27d402770ba9009dc0b5c02770273009dc326c0277002b009dc2f9c02770993009dc2d9c02770f39009dc04ec036b045700dac43d4036b097700dac0644218901898031806260cba0189833080626160e01898389806261292018981e5806260bb60189833f80626167e01898340806260a1e0189834f806260bba0189828b806260cde0189859d806260ce2018981e48062605c6018981728062618720189828a806261a8a018985ce806260316018982e9806260ba2018983ce8062617360189807a806261fb2018982eb806260bbe018981d2806261c96018987f2806260266018987f180626180a018983b98062617520189834180626027a018985c4806260c3a018980158062613260189857e806260d1201898487806260e3a10a88031c1a0400c705150031c144c00c703c90031c0f2c00c702e90031c175c00c702e30031c176c00c705df0031c19fc00c706590031c242c00c70b9b0031c392c00c701330031c018c03130c9b00c4c2dec1745) (ReplayFast.packedGroup 3 0xf57013cc31ec04f30291013cc3ddc04f30f85013cc3de404f30ff9013cc423c04f305cd013cc1f2c04f30be703b440866073a021981e58086603d6021983408086606ca0219813b80866171a0219859f808660cc6021981e48086605ce021982ee808660bbe021985a0808661cb6021982dc808660b860219831c808661c7e021985008086605320bf280f5c0c34031101cd84a4807360e9a01cd862080736078a01cd8602807361ea201cd814e8073616b601cd884b8073203cf057900f3c271403cf071300f3c03c403cf01e700f5c186c03d70a1500f5c2a7403d7108700f5c1bb4088101e784e28079e0e2601e784878079e0d1201e7853f8079e02b201e780f48079e03ce01eb8789807ae1bda))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x21982ed808660bba021987ab80866057e0219863d808660522021986a8808661eee021987c2808661ef2021985c280866211e021982e6808660f96021985f381da201e703cb0079c07ac01e706810079c0d9401e702770079c0f2401e702e50079c0b8c01e710a70079c0ba401e702e70079c176c01e705dd0079c0e7401e700f3010cc086404f3) (ReplayFast.packedGroup 0 0x21981b2808660796021981e48086605ca0219817180866214e021981748086605ce))))
def a5 : List (Nat × Nat) := [(39,0x2aa017807c03c01c008003e01d00c804401c004), (49,0x1c506a833807a030), (50,0x31b174438a0f6072030417c0bb05680e806c02e), (51,0x1c506a830413804802080b005001c), (111,0xd6265d0e2835419c08003f81e409e030), (112,0xd6217e04001fc0f206e02a013c07c037), (120,0x65d0e28330190065), (121,0x7141fe0e106a830412203f), (122,0xc6c5d10e283f81f00e406b030417c0bb05680e806c02e), (126,0x76b07e03e00a004d022810407c03c018008002200e), (135,0x64030413c04802080b005001e), (157,0x35899742e00cc06402000f2071037013c08a030), (192,0x6b103f817c0a804f), (195,0x8003e81e40d805c02080f8060020), (196,0x3fc1c20d5068033c18a0c1), (197,0xd6217e08f02000fe06e02c815009e04101f008003e00e), (218,0x38a0cc06402b0058005), (228,0x76b07203541980c8062830417608403e01e0082030), (230,0xe0665e07f83f01c80d606783301900c50608244108072038013808203f), (239,0x77039017c0bb05802bc13e084), (243,0x6b132e87141980c805702780fa07903881840a805001e00e0060020), (245,0x3fc1c20d50678314182091), (249,0x66032015c08003081780780380170074032011), (268,0x7141fe0e106a830415e091), (311,0x18d81bc0d5066032018a0c105d82b813e08404001840bc04101f80f007002e), (313,0xcba1c507f03c41aa0ce05d827c10004f01f80f007002e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2770123c24cc048f03a30123c03cc048f03650123c0f24048f02e50123c0b8c048f10a70123c2e34048f0b510123c1b4c048f096d0123c0b9c048f05df0123c2cfc048f05d30123c0e44048f0e4b0123c0a54048f01330123c2b84048f0b850123c0c64048f05b30123c16bc048f03990123c16e4048f0e4d0123c226c048f0d550123c0a9c048f08710123c238c048f0b070123c3f0c048f0b050123c0e3c048f06610123c2d5c048f0ae90123c03ec048f01090466408b60432022d81e5808b603d6022d8340808b61fb2022d82eb808b60bb6022d813b808b61266022d81d1808b601e6022d81b2808b60792022d8172808b605c6022d8853808b605ce022d82ee808b60bbe022d859f808b6048e022d8725808b60b92022d8099808b6170a022d818c808b60516022d8389808b6138a022d84ec808b61292022d8850808b60d06022d8285808b6045a02a9815380aa601f602a983e580aa6000602a980e380aa6076e02a986e980aa60dc207fa8145c2cfc051703cb0145c07ac051706810145c1774051705db0145c0f24051702e50145c0b8c051705df0145c091c051701330145c0c64051702e70145c429c05170e4b0145c2e14051705c90145c086405170fd90145c09dc05170b790145c0eac051700f30145c0d9405170b8d0145c2d44051706d30145c25b405170b070145c3f0c051706610145c24040517065d0145c2d5c051708fd0145c1964051709090145c2e7405170b9b0145c141c051700330145c014405170a1b0145c040c051700d10145c03ec05170e4d0145c37f4051711090145c0f0c05170ae10145c2364051705b9047f4091e0432024781e58091e03d6024783408091e1fb2024782eb8091e0bb60247813b8091e1266024781d18091e16f2024780798091e06ca024781e48091e05ca024781718091e214e024785c68091e16a2024783698091e12da024781738091e0bba0247859f8091e0ba2024786e58091e0552024781458091e072a024781658091e05320247812380ad61fc602b5813c80ad617e602b587b580ad61c9a02b587f580ad6054e02b581cb80ad6160e02b5833080ad6162602b5832e80ad6217a02b5828382422055303cb0154c07ac055306810154c2cfc05530dcb0154c086405530fd90154c175c055305db0154c09dc055309330154c0e8c05530b790154c0eac055300f30154c0d94055303c90154c0b94055302e30154c429c05530b8d0154c2d44055306d30154c25b4055302e70154c1774055305df0154c0aec0553035f0154c0b0c055302c50154c442405530f5f0154c258c055305b70154c393405530bf30154c0a9c05530cbd0154c2c1c05530fc30154c2b74055306610154c24040553065d0154c2cc4055308fd0154c23fc055306590154c03ec05530e3d0154c2e74055301030154c00cc1421028b81e580a2e03d6028b834080a2e167e028b86e580a2e0432028b87ec80a2e0bae028b82ed80a2e04ee028b849980a2e0746028b85bc80a2e0756028b807980a2e06ca028b81e480a2e05ca028b817180a2e214e028b85c680a2e16a2028b836980a2e12da028b817380a2e0bba028b814580aa60b7202a985e080aa613ee02a9858a80aa61c9a02a9815380aa6160e02a987e180aa60cc202a9848080aa6162602a9832e80aa6166202a9847e80aa60cb202a985ce80aa6173602a9801980aa600a202a9850d80aa6020602a9806880aa60e3200fa8153c3f64054f07130153c2714054f09d90153c2524054f10a10153c19bc054f06830153c142c054f00fb0153c071c054f01e50153c081c054f0acb0153c0a4c054f056f0153c155c1dd1028b81e580a2e03d6028b834080a2e167e028b86e580a2e0432028b87ec80a2e0bae028b82ed80a2e04ee028b849980a2e0746028b807980a2e0792028b817280a2e05c6028b885380a2e171a028b85a880a2e0da6028b84b680a2e054e028b82d880a2e0b96028b82e680a2e051602a9865e80aa615ba02a9815480ad6160e02b5861c80ad601e202b5838980ad6138a02b584ec80ad6129202b5885080ad60dc202b5833780ad61ff202b5811480ad60d0602b5807d80ad6038e013a8154c3f64055306610154c240405530b130154c2cc4055308ff0154c3fe4055304e90154c39342179028b834080a2e167e028b86e580a2e1fb2028b81b280a2e16a2028b836980a2e12da028b833180a2e0792028b81e580a2e05ce028b817180a2e05ca028b85c280a2e2136028b843f80a2e1c9a028b807d80a2e0212028b80e380a2e03ca028b814580aa6076a02a9814980aa6160e02a987e180aa60cc202a9858980aa611fa02a9857482332054f06810153c2cfc054f0dcb0153c3f64054f03cb0153c175c054f05db0153c24cc054f03a30153c0d94054f0b510153c1b4c054f096d0153c198c054f03c90153c0b9c054f02e30153c0b94054f05dd0153c193c054f0b8b0153c0b74054f0add0153c16f4054f109b0153c09e4054f0e4d0153c03ec054f01090153c071c054f01e50153c0a2c054f03b50153c0a4c054f0b070153c3f0c054f06610153c2c4c054f08fd0153c2ba411990293838980a4e138a029384ec80a4e12920293857d80a4e0d060293833780a4e13a2029382bc80a4e20ce0293856580a4e0ad6080a8145c081c051701e50145c071c0517010b0145c2d44051706d30145c25b4051706810145c3934051703c90145c0f2c051702e70145c174c05170f390145c21bc051703b10145c0a2c052703bf0149c1ec4052703b90149c0a4c054f07130153c2764054f09490153c2bec054f07fb0153c19bc054f01a704e840a4e0792029381e580a4e05d20293817180a4e05ca0293858380a4e1f860293833083972051703c90145c0f2c051702e70145c0b8c0517028b0149c2c1c052706610149c2404052708ff0149c2ba41695028b838980a2e138a028b84ec80a2e1292028b857d80a2e0d06028b833780a2e13a2028b82bc80a2e1482028b856580a2e0362028b845d8117a04f307cb013cc2f9c0ed1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2298389808a613b2022984a4808a61ca602298337808a600c602298651808a6045202a68084c170c021307330084c1a0402130fd90084c2d44021306d30084c25b4021303cb0084c175c021303c90084c0b8c021302e50084c177c02130b070084c3f0c021306610084c197402130b310084c23f4021306590084c018c02130ca30084c2e7402130e4d0084c00cc021301030084c03ec021303990084c141c021302dd0084c0a6412110103832e8040e0cb2010385ce8040e02060109808480a2e1002028b840180a2e0702028b81be80a2e1fea0c2a8123c08b4048f02b90123c0f2c048f05db0123c1774048f0b3b0123c170c048f07330123c0864048f01eb0123c1a04048f0fd90123c175c048f) (ReplayFast.packedGroup 2 0x10981e480426079601098173804260bae010981718042605ca010982ed804260bba0109859f80426171a010988538042604ee010981b28042603d6010980798042616f201098499804260d02010981d5804260746010987ec80426043201098116804260b860109859d80426057201098123804260212))))
def a6 : List (Nat × Nat) := [(129,0x18d02820d806082ec14009e04a017807c03a01800bc04000e), (132,0x38a0ff0708354182091), (316,0x10007e83d01e00e406e03301780ac), (329,0x6b10bc05c01f80f8078039010006a0280114070030), (339,0x6b107e03e01e00e406082b8100050022810407c03c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d85cd80076148e001d8028800760d1e001d860480076003a01db802e8076e0d5601db831a8076e17d601db853d8076e0a6601db80ed809761a760830812bc133c04af0387012bc040404af00ff012bc27b404af0e09012bc2ea404af04ab012bc09c404af074f05cd4092e05da024b811981df2048b0b9b0122c310c1739024183308090612060241832e8090611fa02418484809061566090a811ec171c047b059f03eb408be0b8e09f280eac3d0403ab0f4300eac0d4c03ab034503db404961b8e012583698049612b601258092807560a9201d584a38075603aa062480f2c0a0418e10195811e8376a02df067500b7c19dc02df034900b7c0ac402df02b300b7c1f5c02df06c100b7c08f402df0c7900b7c095c02df02810156405b60c2e016d818f81eba00c3081f0030c01841045015b81d68056e04560e7c80acc19e402b3067500acc2f2c02b3024100acc1e0402b3078500acc097402b30255079d405360792014d8579805360796014d831880536104a014d81d480536074e014d80b1805360c36014d80ac8053602b6014d80a6805b60916016d8341805b60e12016d86ea805b60b7e016d84ed805b613fa016d811783f4202c7082500b1c18c402c708fb00b1c058c02db068f00b6c11f402db016505ff4058e11f6016383348058e02da016380b1805be0cde016f8241805be1292093c809cc2f1c02730631009cc0564027308fb009cc04d402730433009cc05b4085d01358318804d6196e013580b781a3a020b05c10588403ee02e200fb8266803ee0af200fb80ae803ee119600fb85af803ee0d1200fb86ce8243a016f0269005bc347c016f02b7005bc170c016f0fe7005bc3f64016f070f005bc2d44016f06d3005bc2cfc016f0663005bc0ba4016f02e7005bc0b8c016f05db005bc1774016f0b8d005bc174c016f05d1005bc02dc01f702bf007dc0eac01f706ff007dc2cec01f70319007dc0aec01f70f45007dc0d8c01f70c37007dc0a2c01f701df007dc086401f710e9007dc0e6401f705b9007dc426c01f702b5007dc2d0401f500b782ef802de0bba00b7814c802de05ce00b785f9802de0c7200b78387802de167e00b78331802de05d200b78645802de05c600b78134802de1a3e00b782eb802de0bb600b78148802de053a00b781ca802de056e00b782e1802de171a00b782e8802de0d0200b78031802de0ef200b787ec802de059a00b7816a802de1fc200b787f1802de1fd600b785a0802de10fe00b7813c802de072e00b7807d802de020200b78082802de03ca00b78125802de048a00b785b2802de06e200b780d2802de016e013581be804d6170e013587f3804d6026a01398085804e6054e01398583804e60cc20139832e804e611fa01398485804e614c20908809ac1a04026b0c2f009ac091c026b0c35009ac30cc026304cd07ed4042e0262010b809a8042e02720478805bc2e34016f0681005bc3f84016f087f005bc3f64016f0063005bc2d04016f00fb005bc0654016f010b005bc3f8c016f0b3f005bc198c016f0fd7005bc02dc058309a90160c198405830b070160c30e405830fc10160c32dc0583013904ec4069610fe01a5835480696114201a5852480696121601a5826f806961b4201a5840a8069608d601a580d2811a2048b0c8b0122c09140583076d0160c32ec058305890160c096c0583086d03c140aee191602bb82e180aee058202bb813480aee057602c3816e80b0e057e02c3819280b0e06b202c383bc80b0e0f2602c383b680b0e04b602c382cc830fa057f0c8b015fc1e04057f0785015fc096c057f0b93015fc1db4057f059103c840aee191602bb816080aee04d202bb82de80aee0b7e02bb815c80aee0ef202bb819280aee0f0202bb83c280aee04b602bb87f780aee0eda0790815cc1e5405730793015cc1be40573058903b640ad6079602b582ed80ad60bba02b5859d80ad60b8602b5816080ad604d202b581e480ad605ce02b5817280ad60ba202b587a280ad606c602b5814e80ad6051602b5810c80ad60b7202b5815a80ae60ee202b9832480ae60c1602b9843981ec2056b03c9015ac0f2c056b02e7015ac0ba4056b02c1015ac3d14056b01df015ac0d8c056b0195015ac0414056b0b3f015ac198c056b02e3015ac0b94056b07a3015ac4324056b03b3015ac0e8c056b0251015ac18c4056b0825015ac3514056b0ba3015ac056c056b016f015ac057408f502a987a280aa60f1602a9818b80aa60c9207de8125c0f24049703cb0125c0ba4049702e30125c0b94049703ab0125c0aa404970c8b0125c347c049707850125c1e040497025b0125c2e4c0497076d0125c092c056b0591015ac218c056b0791015ac0a740ef102a981e480aa6079602a9817180aa605ca02a981d280aa6030602a9884880aa61f8602a9833080aa6132602a9832e80aa6210e02a9832c82e72030703c900c1c0f2c030702e300c1c0b9403070b5100c1c1b4c030710e900c1c0e940307029500c1c264c0307069d00c1c1c1c03070b0700c1c25240307066100c1c1a0c0307065d00c1c142c0307057900c1c214c0307065900c1c255c0307018305ce40a560eba029580be80a56160e029585ce80a560cc20295832e81962022303c90088c0f2c022302e30088c0b9402230bfd0088c0444052b10c3014ac08b4052b075d023b40a2e0572028b82e180a2e06c6028b814e80b7204ef0fd9013bc328c04ef05c105884091e0792024781e58091e05c6024781728091e2122024787e18091e0cc2024788318091e0cba06588116c0f2c045b03c90116c2ff4045b01110116c1a3c11f50229832e808a60cb2022985ce808a612160229847e808a61fb2022985f9808a612120229831c808a60a0e0229826f808a611fe02298574808a601f6022987fa808a6020a02298083808a6021602298081808a6103602298575808a615ce022985a3808a6016e022986b0808a6005e0229839d808a60aea022982b4808a609ba022987b0808a62086022985b1819ba043305bd010cc0a6405b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xcf85d48033e13d600cf81388033e173600cf82668033e11b600cf831a8033e00ba00cf8067803e6020200f9853d803e60c9600f9807c805860aee01618106805860a8a016185188119a003b066b000ec199c003b0663000ec1a9c003b0659000ec23f4003b06a1000ec13fc003b0661000ec1994003b0669000ec1b4c003b096d000ec3a74003b0677000ec0e1c003b0701000ec095c003b0eb3000ec03e4003b001d00b0c0de402c30f7b00b0c38dc02c30dfb00b0c333421a5001d838080076099e001d832c8007609fe001d8334800760da6001d84b680076075a001d878f800761d3a001d833b80076070e001d85d480076106e001d84f58007604e2001d866e8007602c2001d88768007621a6) (ReplayFast.packedGroup 2 0x67c1b4c019f096d0067c0e54019f0e770067c424c019f0f870067c434c019f0e130067c3c6c1c99001d84bd8007611fa001d874e800760cee001d81c3800760cd6001d8333800760cc6001d8350800760d4e001d827f800760cb2001d85ce800761746001d871e80076003a00cf802b8033e004200cf825e8033e0986))))
def a7 : List (Nat × Nat) := [(14,0x6b02aa07101fc0fa070830015c0a104f026009c03e01b80b801e006), (48,0x58010006102e01600a001f), (91,0x6a83381980c506082ec15809f04c024408a041), (103,0x35797e83880f8057824010207002080c4058020), (125,0x32e833019008003e81e40c204f022808003a019), (130,0x3e41e20c105f02f0140091), (133,0x1e00cc06401840a204f), (136,0x38a0e006a83380be005), (146,0x3b51abc2fc07f03901900bc05b027812c07c037), (152,0x55408e03041760a004f825811c08402080b403a019), (154,0xd0e16007c033010006102f014004001d), (156,0xb003f01f00cc064027010007903081780a004101f00f0060020), (166,0x1c50b003f01f00cc064030412208003081780a0020), (172,0x7101bc0d4067828013e091), (173,0xd621c404081f00f2061), (177,0x5801f80f8066032010006102f0140090020), (182,0x2000fd07d035417809d), (183,0xe203ec1ce0dc06b83341780bb05c02c813a094), (193,0x38a17807e03e01c00d504f017c09e041), (202,0x37019a0bc05d827412808b), (210,0x18d82500f807003541980c805b02b015008002f011408203e01b00c0040008), (234,0xff07383901b60d406782f81760b7), (242,0xe283d81ce0be05c02dc164087), (268,0x4001820be05e02a4140091), (276,0x1abcc680fc07a03901b00c506082ec15c0ac054028013c094040017808a04101f00f0074030), (278,0x6b00e28330190005), (279,0x1b80bb050027413208c), (286,0x1b80bb04e826813208c), (288,0xcb81c408003c41a00c005702b0150020), (290,0x2e8047013c09c02680ec040014), (291,0x5550e2835419c04e), (293,0x33c1920a604c825811c087), (315,0xfc07c830417c0bc0500244082030), (325,0x3fc1e20c105d82e0140091), (330,0x38a0d504f01840be04f), (340,0x10007f83f01f00f107203781ac0cc05f02d81600ac), (348,0x6803301900c105c82c01580a004e024411c084), (351,0x3781980be05d82c01580a004f8270122084)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7f00cec0834033b107f00cec2644033b0b9d00cec19cc033b050100cec3c7c033b0e9d00cec01f4033b009d00cec0674037b108100dec325c037b026700dec1334037b07eb00dec1ab4037b04e10654406e60e9a01b9834e806e61dbe01b9870d806e60da601b98334806e60cca01b98330806e60cba01b9832c806e6173201b9832b806e618fe01b98106806e620fe01b984c8806e60ce601b98036806e60a0201b9833b806e609fa01b9827d806e6156e01b9803f806e600fa01b9804e806e6033a01b98840806e6192e01b9883d806e60fd601b983f7806e61ada01b98022806e60a6601b9802a82472033b074d00cec1a74033b0edf00cec386c033b06d300cec19a4033b066500cec1984033b065d00cec1964033b0b9900cec195c033b0c7f00cec19cc033b006d00cec339c033b0e1f00cec1d34033b069d00cec1b4c033b066900cec1994033b066100cec1974033b0ce700cec0834033b038d00cec3b7c033b0e1b00cec1964033b0b9900cec195c033b0c7f00cec33b4033b091700cec19cc033b006d00cec1404033b067900cec170c033b067500cec16e4033b0f1f00cec3a74033b067700cec2bbc033b01b700cec2b64033b01b900cec0674037b08c900dec138c037b0f1d00dec241c037b007b00dec0274037b0a2100dec41f4037b099100dec2e74037b0f6500dec2e6c037b09b100dec0514037b014900dec06f404e3090d0138c23ec04e30271014cc0a64053b0497014ec08ec053b0a3d014ec2c2c053b03bd014ec340c053b0367014ec3a4c0fb5023b85ce808ee06f6023b8266808ee1746023b8816808ee04760bba814cc2e7405330673014cc140405331077014cc1bcc05330f1f014cc3a7405330675014cc3e4405330325014cc3e8405330685014cc15ec05330b0b014cc2034053304cd014cc0e9c1f550291833880a461f42066e8138c339c04e306730138c01b404e3020d0138c19dc04e30a210138c286404e3074d0138c386c04e3069d0138c1b4c04e30edf0138c19a404e306650138c198404e3065d0138c196404e30b990138c2e7404e306570138c31fc04e309910138c0a4404e30aef0138c15fc04e10291833480a460cca0291833080a460cba0291867380a46041a029181c680a4619da0291832c80a460ce60291803680a461c3e0291855280a461736029187b28241a04e306730138c01b404e3020d0138c140404e30f1f0138c3a7404e301ab0138c273404e3037b0138c09c42091028f833880a3e092a0f488141c19d4050705b90141c403c050708a50141c12541e910281824980a061f22048e8138c339c04e30e9d0138c19e404e306770138c19cc04e30eb10138c134c04e3009d0138c07fc04e30abb0138c03141059025f86028097e0d3a025f83698097e0cd2025f83328097e0cc2025f832e8097e0cb2025f822c8097e13b2025f83358097e0cce025f83318097e06f2025f833c8097e0b86025f833a8097e0b72025f83798097e11a6025f833b8097e08ca025f88188097e1332025f88128097e0506025f816d8097e1de2025f82488097e078e025f81db8097e1f06025f87c88097e1e1e025f82478097e121a025f82bc8097e04be0271813880a060b52028182d580a061e2a028185ce80a061e460281877e82e6a04e30d050138c126c04e30c050138c1a7404e306d30138c19a404e306650138c198404e309990138c119404e304590138c19e404e305c30138c1bcc04e306750138c16e404e308d30138c0b6c04e310250138c124404e30f830138c3c6404e310770138c19cc04e3065d0138c3e7c04e303c70138c3e4404e3048f0138c283404e306950138c3c3c04e3090d0138c3bc404e303b70138c140404e306590138c3c3404e302710140c0dd4050302810147c0ebc051f0a350147c3a7c051f007f0147c07fc051f0d8f05cd40a060af2028181db80a061e3e0281874e80a060cf20281833b80a060cea0281848c80a0611ee0281846280a060bee0281835780a0606f60638812fc341404bf049b012fc301404bf069d012fc1b4c04bf0669012fc199404bf0661012fc266404bf0465012fc116404bf0679012fc170c04bf06f3012fc19d404bf05b9012fc234c04bf02db012fc276404bf066b012fc199c04bf0663012fc0de404bf1031012fc409404bf0491012fc3e0c04bf0f19012fc41dc04bf0673012fc197404bf0f9f012fc0f1c04bf0f91012fc123c04bf0a0d012fc1a5404bf0579012fc3c3c04bf090d012fc3bc404bf03b7012fc319404bf0659012fc0e2404bf04f9012fc138c04bf0271012fc32cc04bf08f7012fc2e6c04bf05f7012fc097c0c710271832e809c6121602718232809c613320cca8035c19d400d705b90035c234c00d706790035c170c00d706f30035c1b4400d7006b0138c19dc04e306690138c3e6c04e306650138c0b4404e306610712409a61f3e0269832e809a60cc202698332809a60cd202698369809a620820269881e809a60cd602698347809a60cce02698331809a620ba02698353809a6207e02698743809a611f20269881183bea04bb06f3012ec19e404bb0675012ec24e404bb0361012ec0d3c04bb0f7d03c3402ee041a00bb8004802ee099a00bb812b802ee0ce600bb8280802ee156200bb833a802ee015a00bb8022802ee016a00bb8654802ee0176025d84f783b0a04af0e9d012bc19dc04af0053012bc003c125500bb8339802ee0a0200bb878f802ee00fa00bb805d8095e1416025784b98095e195200b88106c028c1e19005d85cd801761746005d8004801761a1a005d802e83732040f038307974029e0af200a785fb8029e180a00a780d38029e014e020780d181b2a03b7057d00edc19cc03b7050500edc264c03b7015500edc400403b7062700edc30741cf900ff8339803fe09fe00ff838b803fe1d5e00ff8103803fe01fe01db802083ff202c3028f073b404060cc201018469804061caa0101873d82d5a01f3096d007cc437c01f30e4f007cc3c7401f30f95007cc33ac01f310eb007cc25240d39) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x958369802560cd200958332802560cc20095832e802560cb2009585cc802560cae0095863f802560ce60095803680256041a00958280802560de60095833c802560cea009585058025612b2009580dc80256012a0129883c804a6174601298094804f6173a013d883f804f6192e013d8126804f61322013d855b804f60e02013d8840804f61362013d83f9804f60712013d81b7804f6027a014980a280526029201bd81ba806f6120e01bd8486806f611f601bd836b806f6190e01bd85c981e0a0253020d0094c06e40253009b0094c02640253074d0094c1a7402530edf0094c386c025306d30094c19a4025306650094c19840253065d0094c196402530b990094c195c02530c7f0094c19cc0253006d0094c140402530a0b0094c2564025303830094c339c0253038d0094c33b4025303930094c19d4025305b90094c1bcc025308d30094c19dc02530a2f0094c01440253107d0094c40340253090d0094c003c025308b90094c38e40253012906ef406e60e9a01b9834e806e61dbe01b9870d806e60da601b98334806e60cca01b98330806e60cba01b9832c806e6173201b9832b806e618fe01b98339806e600da01b98280806e6141601b984ac806e619ce01b9833b806e61b5601b986be806e6157601b98413806e6205601b98043806e60ace091880cec06e4033b074d00cec1a74033b0edf00cec386c033b06d300cec19a4033b066500cec1984033b065d00cec1964033b0b9900cec195c033b) (ReplayFast.packedGroup 0 0x9583a6802560d3a0095876f802561c36))))
def a8 : List (Nat × Nat) := [(46,0x1740138098030816c076038014808002c011), (53,0x1ab8aa81c408e03c418203e00e8068032011), (74,0x1d0038812807003040c002f014808003a011), (83,0x70307802000fa07a03c81c80dc06603200f0052011), (93,0x5d00e20304130061014809804001d00c805c02200e), (124,0xdda1c407c0380102041), (127,0xd621c408f0384180079020808003e019), (128,0xcb81c40570244082031), (176,0xe202bc152091), (206,0x3a007102520e0060818005e029010007803a011), (220,0xe801c409704a01c006001800bc052011), (237,0x1ac438817807001e40ec055), (259,0xba01c407f830413a01e), (262,0x1c406080c4052011), (285,0x17401920c105b807803a015), (299,0x1c4018008003a0140088038016008), (302,0x2e807101fe0fd07b030414801e), (303,0x1c4078038018207003000b8058011), (308,0xe203040e004c01700b0050011), (320,0xe203c01c00c103f01e00e0060), (321,0x3a087101e20e006082b40fc060), (327,0x74107f03800fc060), (328,0x1dac3880cf06683040fc07c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12783088049e0b9a0127886a8049e1f260127839c8049e1f160127886b8049e0786012786438049e0bda012784028049e172a012780c2823d201c7067d0071c19ec01c70fd90071c428c01c70ba90071c196401c7065d0071c198401c709930071c2f7401c70b390071c0f2c01c703cf0071c0f6c01c7066b0071c199c01c706630071c197c01c7065b0071c2e5c01c70dbb0071c199401c706690071c1b4c01c7069d0071c252401c7099f0071c195c01c70c5f0071c3d0401c70f430071c1a0c01c70f8d0071c3e2c01c70b0d0071c0f7c01c70c870071c038c1729007781e7801de07b6007784c9801de0cd600778333801de0cc60077832f801de0cb6007785cb801de1b76007785d4801de0cb20077832e801de0cc200778332801de0cd200778369801de0d3a007783a6801de07e6007787a5801de130e00778376801de051e007781ef801de1e860f8c801dc188c007708510721400e6046607968016c324c005b0bcb0016c19e4005b06750016c3d5c005b07030016c09fc005b027d0016c3ce4005b0b9307944009e0b4a002782d4816da00470ce70011c1c4c004709490011c19bc00470f310011c2ddc004709c50011c270c004709c10011c0ee4004703bb0011c3c7c004706790011c19dc004706750011c19cc004706830011c15e4004705050011c402c004702af0011c383c00470e650011c384400470e630011c262400470fb90011c0ddc004700290011c008c004f00270016c00b4007303b7001cc069c007309b7001cc38a400731067001cc3864007301d1001cc2a8c00730077001cc052c00730039001dc00dc0077003b0093c0774024f01e10093c078c024f10770093c0e3c024f00c30093c02e4024f08b70093c264c024f07a90093c2454024f037d0093c0e7c024f053f0093c197c024f08650093c420c024f06590093c1a8c024f06a50093c1974024f05c50093c169c024f076f0093c1a84024f06670093c244c024f0e0d0093c320c024f02350093c09ec0ef9002d8389800b61292002d8341800b60af2002d84e2800b62016002d8673800b61e62002d81dc800b6055e002d8731800b6005a012780138049e0046012780148049e06ee012787088049e1f72012787078049e12fa012787328049e0ce6012782828049e0776012785c18049e1386012784e08049e1d3a0127833b8049e0cea012783fd8049e0ffe012781d18049e02960127801b8049e0076012781d98049e20ce012780d18049e1326012780438049e13a6012784608049e03de012781c58049e0166012780fe8049e040a012784588049e0c96012783638049e0742012781c08049e0a96012781d38049e163a012783d58049e024e02ad835880ab6110602ad826980ab61ade02ad83f280ab6123602ad81d480ab6055a02b3852280ace20da02b38667818a2055b06750156c18b4055b0bc90156c1cd4055b02b10156c3d04055b03390156c0c1c055b03030156c1f44055b03570156c0d6c055b07b90156c0ab405670f3b0159c1654056706190159c1934056702e10159c39cc05670bd90159c1e64056705a30159c1cdc05670331020740ac6089202b187bf81052055f100b0157c19cc055f05050157c15e4055f0e9d0157c19dc055f019b0157c06ac055f06cb0157c1ffc055f01f10157c07a4055f020b0157c3aa4182d021b80d68086e19ce021b87988086e0e26021b84a48086e138a021b833b8086e0d06021b82bc8086e2016021b87078086e1cc6021b83fd8086e0ffe021b801b8086e1832106680e5c1d340397094900e5c38d40397021b00e5c072c055f0b81080c40a7617da029d833b80a7611fa029d84d080a76005207f68143c240c050f06650143c19a4050f03a50143c0a1c053b044b014ec19c4053b0949053640a1e02fe028783b280a1e173a0287833580a1e0cb20287833380a1e0d42065c8142c185c050b06150142c3cec050b0349079c4093e0e6a024f833c8093e0cee024f833a8093e055e024f81438093e050a024f879c8093e18f2024f81278260a05330735014cc37c417a9000d83f8800361012000d81ca80036001a0299873b82422047f023f04c040a260cf2028982e380a2600520289801080a26004a0289847e80a261982068a8138c2fb404e306770138c24d404e30e9d0138c19e404e30ad10138c1fe404e300c704da4096e0cf2025b82e38096e0cea025b85e48096e0e6a025b81a08096e055a025b82cf8096e062a025b812a8096e12fe025b83cb8096e0fba025b81198096e1e72025b843c8096e18f2025b81a88330204ab031504bc4059602d2016580b282392049b06670126c244c049b09530487408c617920231833c808c60cea023185ce808c61efa02318792808c60f6e0231812a808c606a60f3a80dec19fc037b02d50340406761d3a019d828b81a020293057900a4c089c02930e2700a4c2a74029301b10833404f610d202fe8094c0e1c02530b4f0094c19d4025305b90094c1bcc025307350094c19e4025306770094c3dfc025308890094c1e0c02530129009ec0acc027b013d00a4c0ab402930c8f00a4c1794029305a300a4c293c02930cb900a4c1754029305d900a4c334c029308dd00a4c162c0293035d00a4c19d40293067900a4c3fcc0293038700a4c170c02930c1500a4c1afc029307b300a4c17bc02930289043a404f60cf2013d8379804f60f06013d812d804f60cea013d8689804f61112013d82dc804f6027a0149879d805261eba01498571805260b42014983ec805260b260b92809ec19d4027b05a3009ec32e4027b0cd3009ec2374027b0593009ec162c18f101298379804a60f06012987bf804a60cf20129833a804a620b2012985c9804a61e2201298118804a6191e012982d18334a012b074d004ac1a74012b06d3004ac19a4012b0665004ac1984012b065d004ac339c012b020d004ac0e34012b0edf004ac386c012b0659004ac2e64012b0657004ac31fc012b0ced004ac19cc012b006d004ac19dc012b00950094c02740253019d0094c288420f9) (ReplayFast.packedGroup 3 0xe382c0829ba00ef03cf003bc0f6c00ef0993003bc19ac00ef0667003bc198c00ef065f003bc196c00ef0b97003bc36ec00ef013f003bc0fac00ef0123003bc04dc00ef0ba9003bc196400ef065d003bc198400ef0665003bc19a400ef06d3003bc1a7400ef0949003bc0e8c00ef03bb003bc267c00ef0657003bc0f2400ef03cb003bc19ec00ef067d003bc2ce400ef0763003bc2c8c00ef0b45003bc2f7400ef10a3003bc046400ef0691003bc01dc01c709ff0071c038c01cb03f70072c049c01cb00e70072c0394030b0b9500c2c0f7c030b0f3d07c64049e043a012787ec8049e1326012783358049e0cce012783318049e0cbe0127832d8049e161a012783418049e1946012782e08049e06ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1c30073c070401cf0e9d0073c19cc01cf01b70073c06bc01cf01b30073c408401cf104b0073c140419e100e581ca80396211200e5878b8039607be00e58052803961cee03dc8071c082c01c7021d0071c03a401c706d30071c1a7401c7092d0071c2a0401c70f690071c038c01cb05810072c15041b7100e381058038e043a00e3836d8038e1502) (ReplayFast.packedGroup 0 0x1cf))))
def a9 : List (Nat × Nat) := [(6,0x5f80e2044015e050010004401c00c), (17,0x6b10e203f01f00ef03880bc058011), (19,0x3d01aa0bc05c02c815a085), (22,0xe203fc1c80bc05782a813e084), (28,0x3601920b804c8258128087), (29,0x2e00e0067033010007103601a0060011), (59,0x7141c00cf04802000e206c0300144092010), (74,0xe801c407003040c002f014808003a011), (113,0xd5e17107002000fe07d03881b80d806002700ec06e012), (114,0x7101c00900388180062010), (115,0x3ab1c0cc6c5d12aa07102e20fd06081fc0e206f), (148,0x71018209f04c825811c021), (158,0x7101dc0de068033c18c08e), (164,0x6b103e81e40e206102680f006002f), (178,0xe046af03e81840ba056), (206,0x3380fa03d), (222,0xe2840419c0b1), (229,0x1d58e061c40b081fc0e206e030814006001f), (269,0xd621c407c01f40e206e03200bc05a011), (280,0xba01c407f83e41ec0ee06a02c415e01e), (287,0x1b60cd05d8274128085), (294,0xcbe0f906a8274098048), (295,0x7101f20e405682ac132084), (298,0x1f20c905c026412c085), (301,0x1c407f83e41cc0c905c0274132096), (312,0x3811abc38817c08f02000fa061010007c02c00e), (322,0x1fa0f707a83a81b40b7), (323,0x3f81aa0c004f01840be040), (324,0x6342aa07101f409d043007c02200f), (332,0xe203501980c505e02e0128084), (334,0x6340e204b815c0ac03700c003e011), (343,0x35887100fa07903881b80ca030), (344,0xe2038419c0c0027010003c018)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba9009fc264c027f066b009fc199c027f0663009fc197c027f0659009fc1974027f0661009fc1994027f0669009fc1b4c027f069d009fc2524027f100f009fc1a94027f03bb009fc406c027f03df009fc41cc027f03dd009fc19cc027f103f009fc2fe4027f02d1009fc0e54027f09a7009fc00bc027f009d009fc2984027f009b009fc339c027f0c4f009fc0e1c027f08d3009fc19e4027f0677009fc196c027f03db009fc267c027f0657009fc12d4027f0a95009fc12dc027f03d1009fc380c027f0e75009fc221c1729002f8673800be0ce6002f85d4800be0cb2002f832e800be0cc2002f8332800be0cd2002f8369800be20e6002f81ee800be0a02002f833b800be1326002f8335800be0cce002f8331800be0cbe002f834e800be1292002f8807800be0d4a002f8041800be17f2002f81c3800be079e002f81ed800be0cb6002f85cb800be1b76002f84cf800be0cae002f8734800be119a002f838f800be0772002f81f7800be005e013f803f804fe00fa013f8048804fe1102013f825e804fe027e0185839d806160e02018585ca8061609720185825a8061604ce018581328061614aa018586ee81faa027f0ba9009fc198c027f065f009fc1a94027f0387009fc234c027f0e9d009fc19cc027f065b009fc267c027f0aab009fc12bc027f09d7009fc3a34027f10cf0701400be0cee002f85d4800be1326002f8335800be0cce002f8331800be0cbe002f832c800be0cba002f8330800be0cca002f8334800be0da6002f834e800be1292002f8807800be0d4a002f8041800be20e6002f81ee800be189e002f85fc800be070e002f874e800be0ce6002f832d800be07b6002f84cf800be0cae002f8545800be14ce002f86b0800be0d12002f81d9800be0612002f83d0800be076e002f840c800be011a002f8045800be026e002f8260800be097a002f8017804fe172a013f8746804fe04ce013f846d82952026f0673009bc1404026f0387009bc234c026f0679009bc19dc026f03cf009bc0f6c026f0993009bc19ac026f0667009bc198c026f065f009bc196c026f0b97009bc36ec026f099f009bc195c026f0e01009bc1c04026f03d1009bc380c026f0887009bc29cc026f005105ca4038e1d3a00e3833b8038e0ce600e381e78038e07b600e384c98038e0cd600e383338038e0cc600e3832f8038e0cb600e385cb8038e1b7600e385d48038e0cb200e3832e8038e0cc200e383328038e0cd200e383698038e0d3a00e384a48038e038e00e380e08038e038600e380e28038e01c601378602804de024601378350804de201e0137881f804de20e60137880d804de0d4a01378627804de072a013781ee804de07be01378530804de010601378440804de19ce013784eb804de0e3e0137825e804de1ac207008091c197c024706590091c1974024706610091c1994024706690091c1b4c024701190091c3ee4024703950091c3aac02470e770091c3e1c21190119807c804661ede011987b38439a01c701c70071c2ea401c706590071c197401c706610071c199401c706690071c1b4c01c7069d0071c1d3401c703bb0071c039401c700e3008cc0a3c023301190091c0f8c02470fb90091c391402470f97079a4046617520119832c804660cba01198330804660cca01198334804660da60119834e804660e9a0119807180466051e011985e48046601ca011980e2804660386011980e0804660cf20119833a804660ce6011981e78046607b6011984c9804660cd601198333804660cc60119832f804660cb6011985cb804661b76011984a48046607e6011987a58046611a6011982dc804660b860119875f804660a0a0119809b80466078e011981128046605b601198337804660232012386738048e20e201238091804fe20aa013f8376804fe00da08c8809bc19cc026f00e3009bc2ea4026f0659009bc1974026f0661009bc1994026f0669009bc1b4c026f069d009bc2524026f0ebf009bc1414026f08d3009bc1d34026f028f009bc0394026f01e9009bc0714026f01c3009bc0704026f0675009bc0f3c026f03db009bc264c026f066b009bc199c026f0663009bc197c026f065b009bc2e5c026f0dbb009bc0fcc026f0f4b009bc039c026f066f009bc29a4026f0119009bc339c026f1071009bc048c026f1055009bc28d40dd900e783398039e0a0a00e781058039e03d200e7874e8039e0cee00e787a58039e0da600e7834e8039e0af200e785208039e0e9600e784608039e03a600e784dc8039e178600e785fb8039e03e200e780cd8039e12ae00e7829782cca01c700e50071c0eec01c7020b0071c087401c701c70071c19dc01c706730071c264c01c7066b0071c199c01c703f30071c3d2c01c70ba90071c196401c7065d0071c198401c706650071c19a401c706d30071c1a7401c703cf0071c0f1401c700e90071c049c01c706a10071c039c01c709a50071c3da401c701ed0071c087c01c706e90071c2afc01c709b70071c160401c7098f00714049e21ca0fb88073c2ea401cf06590073c197401cf06610073c199401cf06690073c1b4c01cf069d0073c252401cf066f0073c19cc01cf06770073c03a401cf00e50073c071401cf06750073c0f3c01cf03db0073c264c01cf066b0073c199c01cf06630073c197c01cf065b0073c2e5c01cf0dbb0073c0fcc01cf0f4b0073c039c024f01230093c1404024f05050093c02a4024f104b0093c39a420d5012380728048e038a012380e18048e0382012383398048e079e012381ed8048e1326012383358048e0cce012383318048e0cbe0123832d8048e172e012386dd8048e07e6012387a58048e17520123832c8048e0cba012383308048e0cca012383348048e0da60123834e8048e0232012381c98048e20e2012383528048e20ae012381ee8048e134e012384e78048e1a16012384228048e20520123840d8048e114e0123827081c02023301c3008cc070402330e9d008cc19dc02330673008cc40840233104b008cc137c02330a09008cc234419e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1b383a6806ce005e01b38682806ce01ca01b38379806ce0cf201b382e1806ce0cea01b382dc806ce1cda01b381e3806ce01c601b380d1806ce200e01b3850c806ce07be01b385f6806ce0ce601b38280806ce071a01b3883b806ce0cee01b381e7806ce07b601b384c9806ce0cd601b38333806ce0cc601b3832f806ce0cb601b385cb806ce1b7601b381c4806ce09f601b3826f806ce09c201b38627806ce101a01b38810806ce0e0201b38694806ce1a5601b381fa806ce00ae01b381db806ce03f20aae80c2c0e34030b0f4b00c2c0614036704e100d9c138c0367102f00d9c1c04036706ed06b4406160ce601858280806161d3a0185833b806161e960185846880616027e01858476806161a6e0185881b80616011e01858504833c2027f0673009fc2344027f0501009fc19dc027f09c7009fc3804027f0aa9009fc2494027f008b009fc01b4027f0bf7009fc2824206d002f8469800be0cee002f8339800be1326002f8335800be0cce002f8331800be0cbe002f832d800be1752002f832c800be0cba002f8330800be0cca002f8334800be0da6002f834e800be1292002f81ed800be133e002f81dd800be17f2002f8807800be20e6002f881f800be2036002f81c3800be05a2002f8352800be189e002f81ee800be134e002f81ca800be07be002f8041800be005e013f804b804fe0136013f804e804fe013e013f8440804fe027e0185809b8061613be0185825e806161d1a0185869b8380a027f) (ReplayFast.packedGroup 0 0x1b385d4806ce0cb201b3832e806ce0cc201b38332806ce0cd201b38369806ce0d3a))))
def a10 : List (Nat × Nat) := [(23,0x7101e20e006082400c0010), (113,0x38817107002400c0010), (115,0xd5e1c40b8838010007d03c81c80e2060), (140,0xdda1c40788380102041), (145,0x18d8ba21c40a003c41c0041), (147,0x37687102800fe0780380082030), (155,0xe204a0230100070030414209003000c005a02a0148040014006), (159,0x70331b1744aa81c4094030416207203880c00520240100064014006), (194,0x70331b1744aa81c4094030416207203880c005202000f806401c006), (217,0x3880e006082c0120079035818005202500f8064020006)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d834e801360e9a004d8017801361a0a004d84a4801360016004d87c0801360346004d8072801360ce6004d854f801360062004d80c28013600e207a88018c1b4c0063069d0018c252400630f810018c0f1c006306730018c010400630bed0018c41dc00630e9d0018c19dc006306750018c1d340063007d0018c020400630ac50018c34ac006309210018c18fc0063028f0018c37140063036103374002e0ce6000b80208002e06fe000b85f68002e070a000b81c68002e1752000b832c8002e0cba000b83308002e0cca000b83348002e0da6000b834e8002e0e9a000b80178002e1a0a000b80728002e0cf2000b82e18002e0cea000b82dc8002e0de6000b84698002e1e3e000b833b8002e079e000b81ed8002e1326000b83358002e0cce000b83318002e0cbe000b832d8002e172e000b86dd8002e1292000b816d8002e1f5e000b80d98002e0062000b803e8002e0102000b80488002e013a000b86af8002e0016004d834180136009a00d184e3803460e0200d1878580346118e00d180388034607be00d18817803461a5600d1851d8034600b200d18490803460c7e00d181df803460c8600d1814780346075600d181f7803460676078a8026c19cc009b00410026c2fb4009b038d0026c3a74009b08ed0026c34dc009b0a0f0026c40dc009b102f0026c130c102d000b80188002e00fa000b81bf8002e070a000b87d78002e0cea000b82dc8002e0ce6000b85d48002e0cb2000b832e8002e0cc2000b83328002e0cd2000b83698002e0d3a000b84a48002e1f22000b86748002e1d1e000b83088002e16ea000b83ed8002e074e000b81f48002e001608c68018c00c4009b0ba90026c1964009b065d0026c1984009b06650026c19a4009b06d30026c1a74009b09490026c1d34009b002f0026c3414009b037f0026c0e14009b0faf0026c06cc009b06790026c170c009b06f30026c234c009b06750026c16e4009b02db0026c0394009b06730026c264c009b066b0026c199c009b06630026c0fcc009b01c30026c19bc009b004d0068c1a0c01a30e8f0068c184401a307db0068c0fa401a30d410068c002c01a310370068c01b40f51004d8018801361752004d832c801360cba004d8330801360cca004d8334801360da6004d834e801361292004d83a680136005e004d86828013606fe004d81c2801361f5e004d80d9801360cf2004d82e1801360de6004d8469801360cea004d82dc8013605b6004d8339801360a02004d80728013620ee004d878f801361d3a004d81e78013607b6004d84c9801360cd6004d8333801360cc6004d832f801360cb6004d85cb801361b76004d81f980136038e004d85fb801361192004d8492801360af6004d8271801360166004d80368013600e2004d84e380136101e004d881b8013601a2004d825e801360986004d80268266a038f067300e3c0104038f050100e3c0e34038f007300e3c2344038f01d100e3c34d4038f102f00e3c1cec147d01c3883b8070e0cea01c383398070e129201c384d78070e1d7e01c381128070e19a201c3851a82fda00630ba90018c19640063065d0018c1984006306650018c19a4006306d30018c1a74006309490018c1d340063002f0018c34140063037f0018c0e1400630faf0018c06cc006306790018c170c006306f30018c234c006306750018c16e4006302db0018c0394006309930018c19ac006306670018c198c0063013f0018406ce076601b380d1806ce0d0601b387c8806ce1d220ce8809fc0e34027f0677009fc0244027f009d009fc342c027f1037009fc40bc1411003185d4800c60cb20031832e800c60cc200318332800c60cd200318369800c60d3a003183a6800c6005e00318682800c601ca00318339800c60062013f8038804fe000a07a88018c19e4006305c30018c1bcc006308d30018c19d4006305b90018c0b6c0063038d0018c0f3c006303db0018c264c0063066b0018c199c006306630018c197c0063065b0018c2e5c00630dbb0018c2ea4006300d10018c00c4027f04e1009fc1cec205d00318068800c60aae003182a8800c606fe003181c2800c61f5e0031833c800c60b8600318379800c611a60031833a800c60b720031816d800c617da003185d4800c60cb20031832e800c60cc200318332800c60cd200318369800c60d3a003183a6800c6005e00318682800c601ca0031833b800c60ce6003181e7800c607b6003184c9800c60cd600318333800c60cc60031832f800c60cb6003185cb800c61b76003184a4800c607e600318546800c6027e0031881b800c600ae00318018806ce141201b384f2806ce07de01b38047806ce078601b38735806ce03ea01b3842f806ce0cde01b38147806ce075601b38642806ce02da0e8880c2c19cc030b050100c2c0e34030b0ba900c2c1964030b065d00c2c1984030b066500c2c19a4030b06d300c2c1a74030b074d00c2c00bc030b0d0500c2c0394030b107700c2c038c030b067500c2c264c030b066b00c2c199c030b066300c2c2524030b03f300c2c0f1c030b0f8100c2c28d4030b0a1900c2c068c030b0cd100c2c2fdc030b100700c2c0614036700b300d9c206c0367102f00d94061617520185832c806160cba01858330806160cca01858334806160da60185834e806161292018587c080616078e0185883b806160e62018583d3806160cde018586958061606c20185875c80fda01a30bed0068c19cc01a305010068c2ea401a306590068c197401a306610068c199401a306690068c1b4c01a3069d0068c1d3401a3002f0068c341401a300e50068c19e401a305c30068c19d401a305b90068c41dc01a306f30068c3a7401a306770068c0f3c01a303db0068c264c01a3066b0068c199c01a306630068c197c01a3065b0068c2e5c01a30dbb0068c252401a303f30068c061401a30e6d0068c0f1c01a30f810068c28d401a301a30068c334401a30bf70068c06cc01a3081b0068c205401a300b30068c271c01a307a70068c34dc01a30d2b0068c034411d5) (ReplayFast.packedGroup 3 0x74d0018c00bc00630d050018c0394006306730018c1404006309250018c0fcc00630f4b0018c261c006300e90018c0f1c006306750018c19e400630ff30018c0e34006305b90018c1bcc006308d30018c264c0063066b0018c199c006306630018c197c006303df0018c40dc0063102f0018c3194006308c30018c3e9c006300b304174002e0ce6000b82808002e0cea000b80d18002e0f4e000b80598206a000b0ba90002c1964000b065d0002c1984000b06650002c19a4000b06d30002c1a74000b074d0002c00bc000b0d050002c2524000b000b0002c3e04000b01a30002c0134000b00050018c0614006301ff0018401361752004d832c801360cba004d8330801360cca004d8334801360da6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x31833b800c61292003181f9800c61e960031875f800c60dea00318074800c603da003184cb800c617ee003180188013600da004d8685801361026004d81018013609f60abe8018c19dc00630ba90018c19640063065d0018c1984006306650018c19a4006306d30018c1a74006309490018c3afc006303870018c2d3c006306f50018c07b40063) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x31832e800c60cc200318332800c60cd200318369800c60d3a003183a6800c6005e00318682800c601ca00318339800c60a0200318492800c6070e003185a7800c6078e) (ReplayFast.packedGroup 0 0x3185d4800c60cb2))))))
def a11 : List (Nat × Nat) := [(2,0x3880e006082400c0029010007c032010), (5,0x38817809402000f207102c00c0052024), (24,0x7102500e006082400f00600148084020008), (159,0xc6c5d10e204a41820b103881ac060029), (217,0x76b0e2040018209d03881a4052020), (225,0x1c0c38812806081f40e407103500c0052020)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa41000fc19bc003f0079000fc2864003f0033000fc0884003f03ef000fc0a3c003f104f000fc3214003f0291000fc0ea4003f0e57000fc0fac003f0769000fc007c011f0bdb0047c2a24011f026101ea401e6169e007981c3801e6133e0079832b801e611a60079833b801e6010a007982ae801e60cf2007985ca801e61d1a00798443801e609a600798539801e614aa007983f6801e600aa0d2a8029c1a9400a706590029c197400a706610029c199400a706690029c1b4c00a7069d0029c1d3400a7002f0029c341400a701a90029c039400a706770029c021400a703dd0029c313c00a70a090029c022c00a700910029c080400a700710029c2d3c00a703870029c014c00f3049d003cc127c026d007183a6801c6005e00718682801c601ca007184a4801c601c6007182ad801c61e96007182a8801c60cee007181e3801c6006200718462801c6034600718337801c60ffe007181b0801c6130e03f68029c19dc00a70a090029c027c00a70d0b0029c0f7c00a702010029c041c00a701a90029c3a7400a709930029c19ac00a706670029c198c00a7065f0029c196c00a70ba90029c196400a7065d0029c198400a706650029c19a400a706d30029c1a7400a709490029c0f6c00a7099f0029c195c00a70d230029c1a8400a700530038c0f5400e310110038c2e5400e300050038c0f4400e309290038c409c00e303c70038c3e0400e308c501fa4014e17520053832c8014e0cba005384c98014e0cd6005383338014e1d3a0053833b8014e1412005380838014e1a46005383508014e013e005386858014e07be005380488014e0ce6005382808014e079e005381ed8014e0cc60053832f8014e0cb6005385cb8014e1b76005383308014e133e0053832b8014e00f200538029801c600a200718380801c6172a0071854a801c600e2008f81e88023e117e008f880981a2200f30ba9003cc196400f3065d003cc264c00f3066b003cc199c00f30e9d003cc19dc00f30a09003cc041c00f30d23003cc1a8400f30201003cc035400f30091003cc023c00f3008d003cc021400f303f3003cc3d2c00f30661003cc199400f30669003cc1b4c00f3069d003cc0f3c00f303db003cc198c00f3065f003cc196c00f30b97003cc36ec00f3101d003cc19cc00f30501003cc19e400f30675003cc252400f3074d003cc267c00f30657003cc01cc00f3028f003cc3afc00f301a3003cc206c00f300ab003cc02cc00f30071003cc279400f30a41003cc1c0400f301f9003cc19bc00f309e1003cc004400f30361003cc0f4400f30b25003cc1fa400f30d65003cc221c00f30539003cc203c00f30b95003cc190412ad0073833b801ce0ce60073807482a62006303c70018c2ea4006306590018c1974006306610018c1994006306690018c1b4c0063069d0018c252400630f810018c061400630ba90018c19640063065d0018c1984006306650018c19a4006306d30018c1a74006309490018c3afc0063074d0018c00bc00630d050018c0394006300e30018c3a74006306790018c19dc006306750018c19cc006303cf0018c0f6c006309930018c19ac006306670018c198c0063065f0018c196c00630b970018c36ec006303f30018c3d2c00630f810018c1bd4006303870018c3fcc006300310039c01cc00f301af003cc069c00f30aed003cc1ffc00f300790096c071c025b0d0b0096c2864025b00870096c35d4025b0ac70096c085c025b02030096c1bbc025b05470096c2304025b012d00eec16041b7101c785d48071e0cb201c7832e8071e0cc201c783328071e0cd201c783698071e0d3a01c783a68071e005e01c786828071e035e01c7833b8071e03da01c783398071e01d201c780728071e0cea01c782dc8071e0de601c784698071e079e01c781ed8071e132601c783358071e0cce01c783318071e0cbe01c7832d8071e172e01c786dd8071e07e601c787a58071e07be01c7881b8071e18ca01c785678071e13ca01c783a48071e1f4e01c7829b8071e0a8601c786368255a00e706770039c07b400e706730039c140400e70e9d0039c3d2c00e7007300e3c153c038f089500e3c2324038f020100e3c01b4038f0cf1081b401ce0ce60073833b801ce01d2007381c6801ce1e96007385fb801ce130e007380398071e11a201c783748071e139201c782708071e205e01c7810b8071e096e01c7842281c02030b038700c2c2d3c030b03c700c2c19d4030b067900c2c3fcc030b0ba900c2c1964030b065d00c2c1984030b066500c2c19a4030b06d300c2c1a74030b074d00c2c00bc030b0d0500c2c0394030b067700c2c19cc030b099300c2c19ac030b066700c2c198c030b094900c2c0fcc030b0f4b00c2c084c030b01ff00c2c04fc030b00d100c2c3afc030b06f500c2c2694030b089500c2c361417ed00d181e3803460ce600d1828080346175200d1832c803460cba00d18330803460cca00d18334803460da600d1834e803460e9a00d18017803461a0a00d180728034620ee00d1878f803461d3a00d1833b803460cea00d181f980346034600d180688061603a2018580e78061603a6018585fb80616051e018582bd806161616018581b080616101a0185829a8061607ea018584ab8061603e206f08068c0fcc01a30ba90068c196401a3065d0068c198401a306650068c19a401a306d30068c1a7401a310770068c1d3401a3002f0068c341401a303c70068c013401a301a30068c19cc01a305010068c039401a306770068c252401a30f4b0068c34cc01a307310068c202c01a307a70068c2fdc01a3066f0068c15f401a303610068c0fdc01a300e90068c278c01a306e90068c151401a3053b04ab401360ce6004d8280801360cea004d80598013600e6004d842b82fda006303870018c2d3c006303c70018c2ea4006306590018c1974006306610018c1994006306690018c1b4c0063069d0018c1d340063002f0018c3414006300e50018c41dc006306750018c19cc006300310026c068c009b0a370026c02cc0f51) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7f7000fc02cc003f0075000fc00cc003f001f002fc1cec00bf0701002fc2e5400bf0e8d002fc278400bf088701e8400ce06ee003381da800ce0aba0033833b800ce0cea00338339800ce0d060033875f800ce1f2200338793800ce03ea0033854c800ce0c4a00338674800ce1816003381c0800ce07560033802f800ce054a003385eb82e52003f0675000fc19cc003f0677000fc1b4c003f069d000fc1d34003f002f000fc3414003f00e5000fc339c003f009f000fc274c003f00b3000fc02c4003f00a9000fc06c4003f0085000fc1fdc003f008b000fc0234003f0b4f000fc0e1c003f0949000fc19e4003f05c3000fc16e4003f1077000fc1bcc003f055b000fc3d2c003f03b5000fc1cd4003f) (ReplayFast.packedGroup 2 0x3f0b4f000fc0e1c003f06d3000fc1a74003f074d000fc00bc003f0d05000fc06c4003f0ce7000fc0394003f0949000fc1574003f0b97000fc0f3c003f0dbb000fc267c003f0657000fc234c003f0677000fc0214003f0679000fc19d4003f0673000fc0234003f0215000fc027c003f00d5000fc274c003f))))
def a12 : List (Nat × Nat) := [(15,0x357974838817c09684001c00c105602a412006b03000bc05a010), (24,0x1c4080838018209003c0180052010), (38,0xe061c40bc02000f207203881a8052027), (41,0x17e8ba21c407003041580a804801ac0c0010), (56,0x38187102f8101070030412006c0358180052010), (57,0x38813a03f81ac05a01a), (104,0xe205f82f810107003041200790350180052010)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6848047c29e4011f03b70047c06b4011f07670352402360de6008d833c802360b86008d833a802360b76008d8736802361f02008d83698023612da008d8469802361e8e008d867080236150a008d877580236135e0c528045c1974011706590045c027c011700970045c026401170e9d0045c19dc011706730045c3b24011704cd0045c339401170849083a400ce0cea003382dc800ce0e6a0033833c800ce0ce6003387c8800ce0caa003381b3800ce184a00338748800ce18160033843d800ce169e00338151800ce06860033846e800ce04b2003383e3800ce0f5a0033811b821aa0023009f0008c06a4002306770008c2104002304e50008c02140023079b0008c080c0023005f0008c06c400230ce70008c388c0023038d0008c0714002302170008c08ac002310090008c18f4002307fb0008c052c002301410008c414c002300330008c1974002306610008c00440117065b0045c197c011706630045c199c0117066b0045c24440117090f0045c1c4c0117029104a44004620ee0011804b80046013e001180d4800460cee00118420800460456001185a780046070e0011803c800460cca001180e2800460362001183fd8004602960011831e8004619ce0011810b8004620120011827c8004604060011802f8004601ae0011804d8004601320011846980046010a0011874e800460cf200118339800460022008b83388022e0cde008b852a8022e110e008b84948022e14ae008b852c8022e17a6008b866f8022e115e008b80288022e0752008b876a8022e209e008b84a281a6200f30675003cc19cc00f3015d06cd400460aba001185cb800460cca0011833480046169e001181c3800460352001180e280046036200118115800460ff6001180a580046133e001180a08004620ee0011804f800460cee001184208004609da0011827d8004614fe001182728004609f200118042800460f36001186738004601ae001180608004601360011804b80046013200118469800461d3a00118339800461292001184a6800461b7600118008801e6070a0079866f801e61b5e00798561801e6157a0079881c82f4a006703c70019c339c00670e230019c0e3400670033003cc402400f3065b003cc014c00f3065f003cc252400f30663003cc1c4c00f3066b0333401d606d60075814d80b6a00bf022705534010e0c2607ba8019c0dd4006704fb0019c13e4006704ed0019c0e24006701b10019c339c0067055d0019c2e5c006703c70019c2ea4006706590019c1974006706610019c1994006706690019c19d4006705b90019c41dc006703b50019c19e4006706770019c19cc00670a7f0019c00cc008700530021c25240087066d0021c1c4c0087094d0021c19ac00870dbb0021c199c008706890021c198c0087065f0021c1a8c0087005f0021c274c008700990021c025c008701c50021c18f4008707ff0021c1fec008703b30021c0e8c008701410021c010c00eb0699003ac1a3c00eb0893003ac1f1c00eb07c5003ac3ce400eb02a1003ac0b4400eb0a5b003ac0b7c00eb03f9003ac331400eb07bf003ac0e9c00eb08dd003ac178400eb0833003ac3cec00eb0f6d003ac074c00eb0d2f003ac2f4c0d35004381b88010e04720043811a8010e046e0043852a8010e0ca600438021801d602ba0838802fc13ec00bf0389002fc19d400bf05b9002fc41dc00bf0673002fc0e2c00bf00b3002fc3e2400bf0d5d002fc08e414a9005383388014e06c2066e8019c339c00670e9d0019c19dc006706750019c19cc006701cf0019c07d400670ac70019c3a0c006704cb0019c12fc006700750019c36ec0e01001f85d48007e0cb2001f832e8007e0cc2001f83328007e0cd2001f83698007e0722001f833b8007e1326001f834e8007e005e001f83358007e0e9a001f84a48007e1a0a001f83338007e01ca001f80d48007e0cc6001f832f8007e0cb6001f80298007e071a001f88258007e19ce001f800f800ce078e003380198017e1412005f88388017e09f6005f810b8017e0406005f84608017e0cde005f837a8017e06c2005f880480fda006703c70019c339c00670ba90019c19640067065d0019c1984006706650019c19a4006706d30019c1a740067074d0019c00bc00670d050019c0394006709490019c19dc006706750019c19cc006702150019c027c006702010019c274c006700b30019c38840067028f0019c3afc006703610019c231407e9001f80198007e0402001e8019c2d3c006703870019c339c00670e870019c1b4c0067069d0019c1d340067002f0019c3414006701a90019c0394006709490019c157400670b970019c0f3c00670dbb0019c19d4006705b90019c19dc006700850019c0ed4006707350019c19e400670a090019c1e6c006710710019c0e24006704ed0019c13e4006704e50019c025c006700d70019c00cc00bf0683002fc3afc00bf0f91002fc3c9c00bf0a99002fc33a400bf087b002fc12fc00bf0c25002fc0e9c00bf0701002fc096400bf0b1f052a400ce0da60033834e800ce0e9a00338017800ce1a0a00338072800ce20e20033806b800ce01820033804d800ce012e0033804c800ce0cee00338504800ce09ca0033827d800ce09f200338276800ce010a003380d4800ce0f36003385a7800ce070e003380d8800ce19ce003384c9800ce0cd600338333800ce1292003382ae800ce172e003381e7800ce1b7600338071800ce133e0033883b800ce0de600338469800ce076a0033874e800ce0cf200338339800ce00220033850c800ce19be0033839d800ce044a00338110800ce1b8600338337800ce051e003381d5800ce069e003383c3800ce1116003381df800ce0c0a003383ea800ce11c200338148800ce1a56003381f5800ce18860e028008c2d3c002303870008c339c0023099f0008c195c002308d30008c3c7c002306790008c19cc00230b950008c3a34002308870008c004400670a550019c1c04006700430019c01d400670b1f0019c02e4006701d90019c075c0ffd) (ReplayFast.packedGroup 3 0x6790044c170c011306750044c16e401130e6d0044c0f1c01130ff30044c1a8c011300890047c1f8c011f07f50047c0dd4011f008f0049c07f40127020b0049c0824012702050049c34340127081f0049c18c401270f2b0049c0e3c012700830049c024c1e5900898673802260cb20089832e802260cc200898332802260cee008980f8802260cd600898333802260cc60089832f802260112009f80668027e0322009f80fd8027e1e56009f84d68027e145a009f81c78027e0d1e009f866b81a9201330677004cc07dc0133065f004cc196c0133104b004cc41ac01330ce7004cc422401330083004cc341c01330c29004cc06dc01330e05004cc3aec0133014b004cc3ae41d19009787c88025e06c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8f87098023e2112008f833b8023e03e2008f86e38023e0da6008f84a48023e0e26008f81e38023e0ce6008f82818023e1d3a008f80a58023e0112008f80368023e1472008f839f8023e15e2008f85b08023e038a008f8685831720113014b0044c422401130ce70044c19dc011301f10044c19ac011306670044c198c0113065f0044c1bcc0113) (ReplayFast.packedGroup 0 0x23e0de6008f833c8023e0b86008f833a8023e0b72008f87368023e06c6))))
def a13 : List (Nat × Nat) := [(8,0x71025e0c105481e40e206b03080c005e02d), (15,0xe20380182090035818005a010), (25,0xed21c407c83a01c00c105482900fc07c), (33,0x2000f907b03a01ca0b8), (41,0x76b08083040fc07c), (47,0x17c09601f40e206b03080ec06002d), (58,0x7c83c41820be05e02e0152040), (60,0x1c40bc04601000790308094040019), (68,0x35817443880ff06082c00fa07103081700b602f0140064022008), (69,0x18d038812f05702b006002d0100074032011), (70,0x6af0e203041600a903c01c80e0020), (71,0x1da8d5e5d10e203fc1820b003e81840b805b0178064022008), (75,0x1da438810107f83040f8078), (76,0x76a35798d8ba21c4097030414209004001fc0f807803901c40c205e02d80a0040019)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe3803d8038e010200e386078038e0cee00e383398038e01ae00e387908038e06ea00e380718041e1c0e0107822e8041e0f9a010786658041e0782010782d48041e0b56010786298041e1f32010782468041e1ce2010780be836a201c706710071c252401c70bed0071c314401c70ba90071c020401c7007d0071c01fc01c706f30071c19e401c705c30071c19d401c705b90071c39b401c703c70071c3fcc01c70c0f0071c41dc01c706770071c0d9c01c700e30083c3bcc020f08fd0083c119c020f06610083c068c020f06650083c3324020f06690083c309c193500e383388038e129200e385f68038e18a200e385d48038e010200e3803e8038e00fe00e383798038e0cf200e382e18038e0cea00e382dc8038e1cda00e381e38038e1fe600e386078038e20ee00e3833b8038e121600e3822d8038e0cba00e380d18038e0cc200e386648038e0cca00e3864d8038e184e0668806bc31fc01af0c9d006bc293401af0ef302054035618a200d585d480356029600d580c980356077600d58379803560cf200d582e1803560cea00d582dc803561cda00d581e3803561fe600d586078035611a600d5830f80356173200d5825380356207600d58823803561d9a00d587c18035601aa00d7806b8038e08aa00e3852e8038e1de60c9c806bc2e6401af04db006bc314401af0ba9006bc052c01af0193006bc084c01af0081006bc1bcc01af0679006bc170c01af0675006bc16e401af0e6d006bc0f1c01af0ff3006bc303c01af0eb9006bc05fc01af08e9006bc2f3c01af0825006bc2e8401af0f81006bc3b7401af015d064d4035618a200d585d4803560de600d5833c803560b8600d5833a803560b7200d5873680356078e00d587f980356181e00d5864b80356193200d5862a80356151e0ebc8066c3c74019b06f30066c19e4019b05c30066c19d4019b05b90066c39b4019b0ff30066c234c019b061f0066c3e0c019b0a5d0066c0d9c0d0d00c1832f803060cb200c18352803061de206a6805cc197c01730c51005cc1bcc01730679005cc19d401730ba9005cc1964017306a5005cc4084017306a7005cc3bc401730eef005cc0fb40173027f07a740296014a0f16804dc1b4c01371077004dc19d401370679004dc3fcc013706f3004dc170c013705b9004dc39b4013703c7004dc2ad401370f81004dc25240137094b004dc02a401370713004dc19ac01370667004dc198c01370673004dc23bc01370677004dc25b401370f1d004dc025c01370c53004dc07dc01370503004dc27bc0137098b004dc03a401370dc7004dc303c01370c51004dc316c01370e09004dc010401370059004dc02040137009b005cc0844017304f9005cc1b14017309e7005cc02cc01730099005cc024c103900a98379802a60cf200a982e1802a60cea00a982dc802a61cda00a987f9802a61f0200a984b6802a61e8e00a9844e83baa012701af062e4023e0ce6008f833b8023e01d2008f82818023e0cea008f82668023e1a1a008f83f58023e041e008f805a81d4200b706f3002dc19e400b705c3002dc19d400b705b9002dc39b400b70ff3002dc41dc00b703c7002dc2ad400b70f81002dc252400b70713002dc19ac00b70667002dc198c00b70c51002dc016c011f0ba90047c02a4011f008f08254016e0cea005b833c8016e1fe6005b83798016e0b86005b82dc8016e1cda005b81e38016e20ee005b855a8016e1f02005b84a48016e0ce6005b84778016e0126005b84d78016e18a6005b81b18016e1c26005b86078016e0a06005b81bf8016e1d3a005b833b8016e0296005b87988016e0172005b88218016e1932005b81038016e1962005b802a8016e1b9a005b802d803061e660c0c805cc1bcc01730679005cc170c01730675005cc16e401730e6d005cc3fcc01731077005cc0f1c01730ab5005cc3e04017309af005cc314c01730363005cc384c01730f31005cc052c01730949005cc19cc01730755005cc059401730dc7005cc23bc017306d3005cc1c4c0173066b005cc199c01730663005cc197c01730e9d005cc19dc01730659005cc023c0173065d005cc412c017306a7005cc198401730665005cc02ac01730a79005cc082c01730209005cc080401730a9f005cc2bc4017309bf005cc3174017303b9005cc15c401730699005cc356401730d430352402ae076e00ab80d6802ae1de206a48054c19d4015306790054c3fcc015306f30054c170c015305b90054c39b4015303c70054c41dc01530ab50054c3e04015309490054c19cc015308ef0054c024c015309af0054c314c015303630054c384c015307550054c0594015307130054c19ac015306670054c198c0153065f0054c196c015309510054c2e5c01530dc70054c1b4c015305030054c25ac01530c0f0054c314401530e9d0054c19dc01530dbb0054c3a3401530dad0054c13340153007f0054c07f4015307eb0054c285c015309370054c02c4015304fb0054c31741039009383398024e0a060093833b8024e17da009387048024e00820093827e83112011f06f30047c19e4011f05c30047c19d4011f05b90047c39b4011f0ff30047c41dc011f03c70047c2ad4011f0f810047c26bc011f0c530047c0d8c011f0e130047c2524011f06730047c1d54011f01650047c23bc011f07130047c19ac011f06670047c198c011f065f0047c196c011f0c0f0047c3144011f05030047c19dc011f0ce70047c023c012700930054c027c01530e8d0054c3824015300410054c13f41889009f86868027e1ae2009f80fe8027e071e009f80418027e14f2009f81db82bda012706730049c140c012706750049c19e401270ff30049c25ac012706f30049c170c012705b90049c39b4012710770049c0f1c01270ab50049c3e04012709490049c1c4c0127066b0049c199c012706630049c197c0127065b0049c254401270b970049c314401270dbb0049c422401270dc70049c1b4c01270c0f0049c3a7401270ad30049c3a3401270e670049c36b401270d0b0049c31741ad5) (ReplayFast.packedGroup 3 0x3c7009bc3fcc026f0c0f009bc3a74026f0677009bc137c026f1005009bc04b4026f0657009bc2e64026f103b009bc3b1c026f00cd009bc326c026f01a30608404b600f6012d8083804b6004a012d80a5804b600fa012d803f804b6002a012d83f1804b61e42012d8004804b618fe012d813a8326a002b0017000ac0054025b00350096c326c025b07010096c25ac18fd010780a58041e143e010785948041e002e0c9a8036c2fb400db0f310036c027400db007b0036c020400db06730036c01b4020f00290083c311c020f094f08064038e077600e383798038e0cf200e382e18038e11a600e3833a8038e0b7200e3830f8038e1cda00e387f98038e1f0600e381c28038e18a200e385d48038e1e62))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x14187988050602960141803d8050601020141803e805060cea0141833c805061fe60141800480506165601418698805061abe014184b580506005201418012805060e020141806a805060cae0c7e809bc19cc026f0501009bc3144026f0ba9009bc3cc4026f0091009bc0eec026f06f3009bc19e4026f05c3009bc19d4026f05b9009bc39b4026f) (ReplayFast.packedGroup 0 0x1418339805060a0201418628805061752))))
def a14 : List (Nat × Nat) := [(10,0x5d02bf04601820a101c00b40400110078034014006), (45,0x6af0e204601820b003e8184032008), (54,0xafc1c409481c40a002f014808003e011), (71,0x38811804001fc0c205b0100074032008), (73,0x1d00dda07f03881bc0d2029), (77,0x1abcba21c408c030416007c030807c032008), (79,0xbf45d106082000fa06102d80f807602f014008003a019), (82,0xe201c4062029), (84,0x37687101820b003e01e00e4070), (85,0x5fa2e887101820b005781f40e206d), (92,0xc6c1c4077030416007c02600b8058010), (96,0x31b17443880ec06082c005c02c), (102,0x39f87101fc0f006082c00fc078), (106,0x2e8169c38812906082c00e206101800b8058029), (107,0xafc5550e203f81820b003f01f005c02c), (113,0xba057e0e204a41fc0c105801f80e206101700b005201f), (131,0x5d0088030414207103080c005a029010007c02200e), (150,0x2e815f82520c105081c40c203c01c00c005a029010007c02200a), (155,0x2e807102520fe06082c00fc07103080b405201f), (160,0x174038812906082c00e206101600a403e019)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7010071c370c01c70e750071c2a6c01c7000f0071c02d401c704fd0071c2a2401c7018f04194035e18a200d7832b8035e133e00d785f68035e00f600d780408035e00fe00d7833a8035e0cf200d787f98035e181e00d7833b8035e01c600d783858035e04da00d783868035e1c1600d786a68035e184e00d783af8035e1ffe0f00806ac314401ab0657006ac267c01ab014b006ac01b401ab0659006ac197401ab0661006ac199401ab0669006ac01ec01ab0081006ac01fc01ab06f3006ac19e401ab05c3006ac19d401ab05b9006ac39b401ab0ff3006ac303c01ab0677006ac0f1401ab0361006ac419401ab066b006ac199c01ab0663006ac035401af00e3006bc1c2c01af026d006bc1c3401af0e0b006bc353401af00d700a0c1d7c1ffd00d783398035e0a0a00d786288035e133e00d787988035e029600d786488035e17da00d7805f8035e038200d780408035e0de600d7833c8035e0b8600d7833a8035e0b7200d787368035e078e00d787f98035e1e3e00d7874e8035e18fe00d7806b80506099201418263805060a5a01418830805061a72014185b88050616160141853e805060ada0141837181b9201c706730071c141401c70c510071c267c01c700810071c01f401c706f30071c19e401c705c30071c19d401c705b90071c39b401c703c70071c3fcc01c710770071c3be401c70ab50071c25c401c70c7f069f4035618a200d5832b80356133e00d585f6803560da600d584b6803561e3a00d580408035600fa00d5803f803560de600d5833c803560b8600d5833a803560b7200d58736803561fe600d58607803560cee00d587c080356012e00d584a480356129a00d5863f80356184e00d583868035604da00d58385803561a6200d584c28016a00db007b0036c020400db007d0036c0eec00db06750036c19e400db0ff30036c303c00db0c510036c19cc00db0ba90036c052c00db0f310036c01b401ab00d50071c0e1401c70bed0071c038c02830c9b00a0c32b40283050300a0c316c02830a6b00a0c34c4028309ed00a0c041c0283013700a0c00a40283014100bec195c02fb0c7f00bec3b7c02fb0b6900bec25c402fb096d00bec05fc02fb015d00bec033402fb0f9100bec100402fb0e8701fe405060ce60141803e8050614d6014180408050618b6014182818050617da0141805f80506181e014185cc805062076014180a0805f602fa018583a3806161d960185833882e8202fb021300bec020402fb06f300bec19e402fb05c300bec19d402fb05b900bec39b402fb03c700bec3fcc02fb0f8100bec033402fb08e905d0405061f220141876c805061d9e0452809bc2fb4026f0385009bc1bcc026f0679009bc170c026f0675009bc16e4026f0e6d009bc3fcc026f0c0f009bc19dc026f0673009bc36a4026f0b53009bc05fc026f017b009bc31fc026f0657009bc2e64026f0ba1009bc3e04026f0ed903384041e0ebe010784c28288a01c700d50071c01b401c70c510071c2ea401c70f310071c01ec01c700810071c01fc01c703bb0071c19d401c706790071c3fcc01c706770071c382c01c70d4d0071c038c020f075f07ff4038e17da00e386288038e175200e3804e8038e012200e383798038e0cf200e382e18038e0cea00e382dc8038e1cda00e387f98038e11a600e3830f8038e1d3a00e388318038e0cd600e383338038e0cc600e3832f8038e01ae00e3832b8038e173200e387628038e1d8e00e387cf8038e0d4e00e387438038e1d9e00e3847c8038e1f0600e387798114201af0677006bc014401af0bed006bc020401af007f006bc1bcc01af0679006bc170c01af0675006bc16e401af0e6d006bc3fcc01af0e9d006bc31fc01af04c9006bc131c01af1061006bc09d401af0d3d006bc356c01af0017006bc035c01c70f9f0071c0d8401c706a70071c3a1c194900d580368035618a200d585d4803561e6200d580a580356032600d5803d8035600fa00d5803f803560de600d5833c803560b8600d5833a803560b7200d5873680356078e00d587f980356181e00d5874e803560cee00d5833980356192e00d5864c803560a0600d5826680356151e00d5868780356109200d5842680356208a00d5876180356173200d5832b8035618fe00d582658035612e200d587648035602ba00d587cf803561f0200d5832e80356208600d58330803560cd206648036c314400db0ba90036c3cc400db014b0036c064c00db007b0036c01f400db007f0036c1bcc00db06790036c170c00db06750036c16e400db0e6d0036c0f1c00db0ff30036c303c00db06770036c19cc00db05010036c01b401ab0c97006ac326401ab037f006ac002401ab0383006ac2a3c01ab0d0f006ac1f8c01ab0755006ac373401ab0013006ac3b0c1951006d8339801b60a02006d8628801b61752006d8798801b6017e006d8048801b600f6006d8109801b60102006d803e801b60776006d8379801b60cf2006d82e1801b60cea006d82dc801b61cda006d81e3801b61fe6006d8607801b611a6006d830f801b61d3a006d833b801b6070a006d80368035609be00d5880280356020e00d5809680356005200d5832b80356173200d5826c8035609b600d58763803561d9a00d5840b80356193600d5865680356026e00d5801a8035618b600d584638035614d600d588268035611d20ba08036c314400db0ba90036c01ec00db00810036c01fc00db06750036c19e400db0ff30036c303c00db06770036c050400db0c9b0036c400c00db0d4d0036c01b401ab075f07ff401b60cea006d833c801b61fe6006d8628801b61752006d80a5801b601aa006d832b801b600da00e3833b8038e181e00e380a08038e193600e380288038e010200e3803f8038e0de600e382e18038e0b7200e387368038e18fe00e382648038e098e00e3869e8038e108e00e386ad8038e00a600e38071805f62086017d81b0805f6121a017d8201805f61e1e0ba4806ac2fb401ab0c51006ac2ea401ab0f31006ac027401ab0b99006ac3b1401a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb530071c05fc01c704050071c19c401c70e870071c252401c70a4b0071c253401c7020d0071c19a401c70b0b0071c199401c706610071c197401c706590071c01b401c704090071c227401c710230071c102c01c703ff0071c421401c70a0d0071c356c01c704df0071c005401c7103304084035e18a200d7832b8035e133e00d780408035e00fa00d783798035e0cf200d782e18035e0cea00d782dc8035e1cda00d781e38035e1fe600d786078035e20ee00d7806b8038e0cd200e383328038e0cc200e3832e8038e0cb200e380718050619360141869880506130a0ab48071c19cc01c705050071c2fb401c700810071c01fc01c70e9d0071c19dc01c706750071c382c01c70d4d0071c1d7c01c7) (ReplayFast.packedGroup 2 0x71c314401c706570071c267c01c70bed0071c024401c700810071c01f401c7007f0071c1bcc01c706790071c170c01c706750071c16e401c70e6d0071c0f1c01c70ff30071c303c01c710770071c3c7c01c70e9d0071c19cc01c705050071c035c01c70c7f0071c132401c704c70071c128c01c704a50071c132c01c710610071c2da401c7))))
def a15 : List (Nat × Nat) := [(54,0x174038812906082c00e2061), (106,0x5a60e204a41fe0c105801c40c201f), (107,0x5a62aa07102520c105801e40c201f), (113,0x5a60e204a41fc0c105801e40c201f), (131,0x155022007103080c004001f00c8044014004), (155,0x1740aaa1c408f030416006102d015003e00e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0f00a0c31440283067700a0c19cc028306fd00a0c29ac02830dbf00a0c09b41b7900cd85d4803360cb200cd832e803360cc200cd8332803360cd200cd84cf803360cae00cd84a48033602fa00cd84a8803360e2600cd86dd803360cd600cd85cb803360cce00cd832d803360cc6065e8015c1bcc005706790015c170c005706750015c16e400570e6d0015c3fcc00570c510015c3e04005709490015c1c4c0057066b0015c199c005706630015c197c0057065b0015c00ac019b01410066c033402a3017d00a8c2ea402a30dbb00a8c196402a30b9700a8c197402a3095100a8c198402a306690332400ae0de6002b833c800ae0b86002b833a800ae0b72002b8736800ae1fe6002b87c0800ae1292002b8389800ae0cd6002b8333800ae0cc6002b832f800ae0cb6002b81c2800ae00fa002b803f800ae181e002b8628800ae11a6002b833b800ae0ce6002b80a8800ae005601a7802b8069e14d601a785e98069e04da0a548015c0544005706f30015c19e4005705c30015c19d4005705b90015c39b400570ff30015c3e04005703850015c020400570c0f0015c19dc005706730015c00ac034f01a700d7c19a4035f066500d7c1984035f065d00d7c1964035f006d00d7c36a4035f017f00d7c05ec035f01a900d7c2b94035f0c5900d7c0d8c1c2901a9803e806a600fe01a9833b806a60ce601a9837e806a614d60c9a80d3c00ac034f015100d3c1bcc034f067900d3c170c034f067500d3c16e4034f0e6d00d3c3fcc034f0f8100d3c2524034f071300d3c19ac034f066700d3c198c034f065f00d3c2fb4034f01ff00d3c0274034f008100d3c01f4034f007f00d3c0f1c034f0c0f00d3c3a74034f067700d3c19cc034f06d300d3c252c034f0c2700d3c2b44034f096d00d3c29ac034f01a700d4c3c7403530c9b00d4c05fc0353065900d4c314c0353036300d4c025c03530e1300d4c26d4035308cf00d4c3cc40353106f00d4c02ac0d4d01a785f68069e03fe01a780c98069e010201a783798069e0cf201a782e18069e0cea01a782dc8069e1cda01a781e38069e1fe601a7874e8069e0cee01a784008069e179e01a780638069e029601a784da802a2005706f30015c19e4005705c30015c19d4005705b90015c39b400570ff30015c3e04005709490015c1c4c0057066b0015c199c005706630015c2fb4005702130015c01f40057007f0015c0f1c00570c0f0015c19dc005706730015c0ddc005700290015c00ac034f002100d3c0094034f075f00d3c1bec034f063700d3c0644034f100300d3c1964034f065d00d3c1a9c034f066100d3c327c034f066500d3c0ee4034f066900d3c1a64034f094b00d3c0cec034f0f7300d3c33bc034f0c5300d3c0ebc034f0e1300d3c05fc034f096700d3c2774128d0191828180646099e0e9a802bc252400af0713002bc19ac00af0667002bc2fb400af0081002bc01f400af0677002bc19cc00af0ba9002bc267c00af0659002bc195c00af065d002bc2e8400af0661002bc239c00af0049002bc05ec00af0665002bc015c0323005100c8c200c0323066900c8c411c03230e0300c8c2af4032308ef00c8c133c032304b50380405460de60151833c805460b860151833a805460b7201518736805461fe6015187c080546129201518389805460cd601518333805460cc60151832f805460cb6015185f68054601020151803f80546181e01518628805460cee015183398054618b60151849d80546126a015180238054602a20191852a8064604da0191852c8064618260191850980646097a0191825781c0202a3037700a8c19d402a3067900a8c3fcc02a3008100a8c084c02a306f300a8c170c02a305b900a8c39b402a303c700a8c35cc02a30f8100a8c252402a3071300a8c19ac02a3066700a8c198c02a30bed00a8c01fc02a30c0f00a8c19dc02a30eb500a8c00a402a3002100a8c1d7c02a306fb00a8c400c02a3065900a8c197402a306a700a8c198402a30c9f00a8c199402a3066900a8c1a6402a3033b0629403360de600cd833c803360b8600cd833a803360b7200cd8736803361fe600cd87c08033617da00cd80c980336010200cd803f80336078e00cd833b803360ce600cd80a080336019a0151837e8054600a20151876a8054617420151849d8054602ce015186098054602ee0151801b818c2019b06f30066c19e4019b05c30066c19d4019b05b90066c39b4019b0ff30066c3e04019b01410066c05f4019b0c7f0066c2524019b07130066c19ac019b06670066c01f4019b0c0f0066c234c019b06730066c033402a3015100c8c29ac03230e0300c8c326c0323095100c8c19640323066900c8c1974032306650330403360de600cd833c803360b8600cd833a803360b7200cd8736803361fe600cd87c080336129200cd8389803360cd600cd83338033617da00cd806980336042600cd804080336078e00cd86078033611a600cd833b8033618b600cd86b980336127600cd870180336005200cd826d80336207600cd875b803361da600cd8767803360c5e00cc80a8c1bcc02a3067900a8c170c02a3067500a8c16e402a30e6d00a8c3fcc02a30f8100a8c050402a3017d00a8c31fc02a3094900a8c1c4c02a3066b00a8c199c02a3066300a8c2fb402a3019300a8c084c02a3008100a8c01f402a303c700a8c303c02a308d300a8c187c02a3067300a8c2e8402a308e900a8c012402a3017b00a8c200c02a3002900a8c064402a3036300a8c061402a3006d00a8c052c02a3104b00a8c209402a30ecd00a8c05441c050191833a806460cf2019187f980646181e0191833980646149a019185d6806461d0e01918136806461496019185cf806461e060a2480c2c0d8c030b0f91067f405f60a42017d8293805f60a560ba080a0c1bcc0283067900a0c170c0283067500a0c16e402830e6d00a0c3fcc02830f8100a0c2fb40283008100a0c195c02830c7f00a0c14840283052700a0c14ac02830edf00a0c2da40283017f00a0c31640283036300a0c03541c29) (ReplayFast.packedGroup 3 0x1a7803c8380a0283015100a0c19ac0283066700a0c198c0283065f00a0c196c02830c5100a0c033402830ba900a0c19640283065d00a0c19840283066500a0c19a40283067300a0c00ac0283050500a0c2fb4028300d300a0c02fc0283021300a0c0204028306f300a0c19e4028305c300a0c19d4028305b900a0c39b4028303c700a0c3fcc02830c0f00a0c36ec0283014100d3c2e5c034f04d900d3c290c034f0d6300d3c2394034f0d7300d3c3b4400a50151862880546019a015180158054603fe01518109805460de60151833c805460b860151833a805460b720151873680546078e015187f98054620ee015184e0805460282015187fd8054600a601518556827a20283007d00a0c01fc0283))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x141873680506078e014187f980506181e014186288050620ee01418469805061e3e0141874e805061752014184cf805060cb20141832e805060cc201418332805060cd2014180668050602a201418335805060cce014180a08069e098e01a782548069e0a4e01a782968069e16d201a787a58069e02fe01a780298069e0af201a786258069e0d5a) (ReplayFast.packedGroup 1 0x5060ce601418015805060a0a014185f68050601020141803e805060de60141833c805060b860141833a805060b72))))
def a16 : List (Nat × Nat) := [(21,0x7102520c105801e00c201f), (43,0x76a2aa07102520a104801840b4054020008003e010), (102,0x3b51554120010), (160,0x2aa87102520c1058018403e010), (190,0x1da8b4e013), (194,0x155438810107f83040f0070), (200,0x46006e01f00c8044010005), (212,0x2e807102520c105081840aa01f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x528012c0504004b00290012c05dc004b00010012c19d4004b06790012c3fcc004b05c30012c059c004b0cd90012c0354004b0c7f0012c00ac004b007f0012c1bcc004b05b90012c39b4004b0c0f0012c234c004b06770012c198c004b0025001bc19c4006f0053001bc06c4006f0e03001bc05c4115d002580a080096004a00378010800de005200378000800de0cea0037833c800de1fe6003782e1800de02ce0037866c800de01aa00378015800de0782003785f6800de04260037803f800de0de6003782dc800de1cda003781e3800de181e00378469800de0c3e0037883b800de0cee00378339800de078a003784d7800de02fe0037880a800de1cfe003786a5800de0f9a0037835b800de018a00378063800de006e00a380368028e20060f62801bc197c006f0193001bc0244006f007f001bc1bcc006f0679001bc170c006f0675001bc16e4006f0e6d001bc0f1c006f0ff3001bc3a74006f1021001bc412c006f0391001bc028c006f0a33001bc0e34006f04df001bc3a94006f0817001bc20a4006f00370318405de02820177806a805de0ce601778015805de0a0a017785f6805de042601778040805de0de60177833c805de0b860177833a805de0b7201778736805de078e017787f9805de20ee0177833b805de09fa017780d3805de02aa0177877b805de0cd601778333805de0cc6017780bb806be02fe01af880a806be1cfe01af86c4806be140a01af8596806be0d7201af8063806be03ea01af8497806be10ba01af8014806be106a01af8036806be0346104a80bbc19d402ef067900bbc3fcc02ef06f300bbc170c02ef05b900bbc39b402ef01a700bbc3bdc02ef066b00bbc199c02ef002b00bbc055402ef04fd00bbc000402ef016700bbc336402ef014100bbc035402ef0c7f00bbc19cc02ef050500bbc07fc02ef008100bbc0f1c02ef0c0f00bbc41dc02ef08d300bbc3a7402ef067700bbc19c402ef005300bbc05dc035f00b500d7c011c035f073100d7c06bc038b013700e2c1964038b065d00e2c1984038b066500e2c19a4038b093d00e2c290c038b0f0100e2c380c038b074b00e2c066c038b0e6b081a406be0cc601af8607806be11a601af874e806be005201af8010806be036201af8701806be035e01c582bb840d2036306f300d8c19e4036305c300d8c19d4036305b900d8c39b4036303c700d8c303c036308d300d8c187c03630ed900d8c3b34209501af842d8380a02ef016700bbc1bcc02ef067900bbc170c02ef067500bbc16e402ef0e6d00bbc014c02ef067100bbc3fcc02ef0ef700bbc19ac02ef066700bbc00ac02ef015500bbc000402ef014100bbc035402ef0c7f00bbc2fb402ef01ff00bbc020402ef007f00bbc303c02ef08d300bbc3a7402ef067700bbc05dc035f0e0300d7c382c035f0d4d00d7c39d4035f103500d7c0084035f0577035d4069e09fa01a780008069e0cea01a7833c8069e1fe601a782e18069e02ce01a7866c8069e028201a7806a8069e18fe01a7832b8069e0ce601a780158069e0a0a01a783798069e0b7201a787368069e078e01a786078069e20ee01a784698069e101a01a785418069e106601a782b48069e0ce201a780298069e0aea01a7805a8069e1e9601a780bb8069e173201a7832c8069e0cba01a783308069e0cca01a783348069e034e01af8010806be004a01af842d806be1c0601af8333806be0cd601af84ec806be02960f0680d3c2fb4034f01ff00d3c0204034f06f300d3c19e4034f05c300d3c19d4034f05b900d3c39b4034f03c700d3c3fcc034f0e9d00d3c19dc034f101700d3c09c4034f00c700d3c2f0c1e0101778015805de03fe01778040805de0de60177833c805de0b860177833a805de0b7201778736805de078e017787f9805de181e01778521805de13860177876c805de1d9e01778335805de0cb201778333805de0cba01778331805de0cc201778353805de0cca01778014805de04e206688000c059c000301410000c19cc0003002b0000c141400030bed0000c02fc000300810000c01f4000306f30000c19e4000305c30000c19d4000305b90000c39b4000303c70000c3fcc000310770000c316c000300410000c34c400030ab50000c0574000300790000c33240003000100bbc29ec02ef0c4900bbc13f402ef0c5700bbc2a0c02ef0d5d00bbc014c02ef057500bbc287402ef055500bbc15741dad016780a08059e01aa0167863f8059e0cae016780158059e01020167803e8059e0de60167833c8059e0b860167833a8059e0b72016787368059e078e016787f98059e181e0167883b8059e11a6016783398059e01c6016780b3805de02a20177862d805de02ba017785d0805de14f60177827e8315a02cf0bed00b3c064c02cf008100b3c01fc02cf067700b3c19cc02cf005100b3c3b5402cf0ba100b3c24ec02cf017700b3c059c034f0c1300d3c00dc0c61015184a4805460e2601518335805460cce0151864d805461c060151832c8054612a20151832e805460cd2015183328198201c709490071c1c4c01c7066b0071c199c01c7007d0071c01fc01c708d30071c19dc01c706730071c1bf401c70a6b0071c06a401c70e030071c196401c709510071c197401c706690071c19940cc100d580158035617da00d58040803560de600d5833c803560b8600d5833a803560b7200d58736803561fe600d5826480356098e00d58265803560a5a00d584e0803561dbe00d588308035616d200d585a98035614fa00d584b68035602fe00d581bb8035602a200d580be8035601c600d5806a8069e06c60f4680a8c19ac02a3066700a8c198c02a3065f00a8c19cc02a3050500a8c01f402a3007f00a8c1bcc02a3067900a8c170c02a3067500a8c16e402a30e6d00a8c0f1c02a30ff300a8c303c02a3107700a8c3c7c02a30e9d00a8c19c402a3005300a8c15e402a30d5b00a8c1ab402a3007900a8c326c02a3065900a8c412c02a3065d00a8c1a9c02a3038d00a8c198402a30c4f00a8c199402a307e100a8c0cec0d31) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe6d0012c0f1c004b0ff30012c19dc004b0d730012c014c004b0579053b400060002002580b38009602820025806a8009618fe002580158009617da0025810980096010200258379800960cf2002582e1800960cea002582dc800961cda002581e3800961fe6002586078009611a60025833b800960ce6002580bb80096006e00258335800960cce002580128028e014601a780298069e1cfe01a78063824ba014706730051c1414014701ff0051c01fc01470f1f0051c3a74014705790051c1ab4014704d70051c2b041c050037833a800de0cf2003787f9800de0b860037866c800de0de6003782dc800de1cda003781e3800de20ee00378339800de13b2003784a2800de0296003786a5800de1e0e) (ReplayFast.packedGroup 2 0x1801580006042600018040800060de60001833c800060b860001833a800060b720001873680006078e000187f98000620ee000183398000602ce0001801280006000200378474800de1a1200528012c00ac004b01ff0012c084c004b00810012c1bcc004b06790012c170c004b06750012c16e4004b))))
def a17 : List (Nat × Nat) := [(0,0x155438812906082c00c201f), (18,0x3b587102520c105801840b601f), (113,0x76a2bf87102520c105081840aa01f), (168,0x1da8afe0c10508100038018)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66b0010c199c004306630010c011c0043093b0010c0ddc00430c5b0010c07040043007f0010c303c00430c510010c41dc004308d30010c1d2c004301970010c13f400430a130010c380c0043099f0010c052c00430f310010c00a400430021006ac1ff401ab06a7006ac1bec01ab03b9064f4021e0af20a768042c14a4010b06730042c1414010b06f30042c19e4010b05c30042c19d4010b05b90042c39b4010b03c70042c41dc010b08d30042c19dc010b057b0042c215c010b0a770042c3d1c010b089d0042c2a1414b90059801280166129200598389801660cd600598333801660cc60059832f801660cee0059802c802160056008580008021601ae008580628021617320085832c802160cba00858330802160cca008583348021617da008580ff8021601a6008580e0802160de60085833c802160b860085833a802160b720085873680216078e00858628802161d3a0085866f80216010a0087879b8021e071e00878043803560ae200d58786803561d4e00d583528035614f200d58825803560d4e00d5806080356204200d58709803561a7200d5877a82dc2006f002b001bc0004006f00d7001bc0314006f0b99001bc1964006f065d001bc1984006f0665001bc19a4006f0037006ac19cc01ab0505006ac2fb401ab0213006ac1bcc01ab0679006ac170c01ab0675006ac16e401ab0e6d006ac0f1c01ab1077006ac19dc01ab00a3006ac239401ab017f006ac405401ab01cf006ac39fc01ab0f01006ac3d2c01ab01f5006ac277401ab0857037340316094e10468051c00dc0147002b0051c0004014700d70051c19cc014705050051c2fb4014701ff0051c0204014706f30051c19e4014705c30051c19d4014705b90051c39b4014703c70051c3fcc014710770051c3a74014706770051c028c018b05790062c0354018b0cd90062c19c4018b00c50071c045c01c707310071c225c01c7080d0071c074401c700b50071c3d2c01c700e300a0c01b40283065900a0c19740283066100a0c19940283066900a0c24f402830bc300a0c26e4028300c700a0c063c0c650117801b8045e01460117833a8045e0cf2011787f98045e0b860117806a8045e19b2011783388045e018a011784a28045e0056011782bc8045e00020117806b8045e03fe011783798045e0b72011787368045e078e011786078045e20ee0117874e8045e022e014186ae80506025e01418071805061e96014182bb8050608420141881a8050604da04388097c41dc025f06730097c3074025f066b0097c199c025f06630097c197c025f05790097c1414025f01ff0097c1bcc025f06790097c170c025f06750097c16e4025f0e6d0097c0f1c025f06770097c01b4025f01970097c215c025f01a30097c1964025f06a30097c1974025f06610097c1994025f06690097c24f4025f0e6b0097c29c4025f083f0097c1a3c025f06a50097c169c025f0d1107844045e006e011780518045e0cea0117833c8045e1fe6011782e18045e01aa0117866c8045e0ce2011780628045e128a011783358045e0cce011783318045e0056011782bc8045e00020117806b8045e12f6011780ff8045e013a011780408045e0de6011782dc8045e1cda011781e38045e0cee011783398045e0aea011780e88045e016a011787a58045e01c6011780368045e1182011780d18045e0336011788258045e0d7a011785db8045e09420f0a8071c247401c70f010071c1a3401c708e50071c25bc01c706690071c2e6401c706650071c196401c70661032e403160ce600c58015803160a0a00c585f68031603fe00c580c980316013a00c5803e8031600fe00c58379803160cf200c582e1803160cea00c582dc803161cda00c581e3803161fe600c586078031620ee00c5874e803160cee00c5837e8031614d600c588008031602aa00c580d480316136a00c584678031602d200c581df8031603a200c5805980316166600c5832c80316078600c580628038e03de00e382af8038e206600e384108038e103e00e385af8038e13a200e387868038e075600e380df8038e0cd600e383db8038e152200e383338038e077200e3819d8038e0cc600e3831581a9a01ab00a3006ac00dc01ab002b006ac000401ab00d7006ac19cc01ab0505006ac07fc01ab0193006ac01f401ab007f006ac1bcc01ab0679006ac170c01ab0675006ac16e401ab0e6d006ac0f1c01ab0ff3006ac303c01ab0c51006ac41dc01ab0e9d006ac19dc01ab0ba1006ac147c01ab06fd006ac29ac01ab1001006ac055401ab00e3006ac26d401ab08cf006ac05a401ab01d1006ac2ccc01ab0c91006ac267c01ab01ef006ac157c01ab1033006ac207c01ab095d006ac052c133900a3801b8028e005600a380008028e01ae00a383398028e0a0a00a383798028e0cf200a382e18028e0cea00a382dc8028e1cda00a381e38028e1fe600a386078028e18a200a3883b8028e11a600a380298028e129200a385d08028e0e2600a388008028e0afa00a380aa8028e035200a380718028e0cd600a384068028e0cb200a384cf8028e0cce00a3832e8028e0cc600a383308028e0cca00a383348028e0da600a384b68028e00ae00a388258028e034600a387098028e113a00a385428297200af009d002bc020400af0d91002bc02841e190049832c801260cba00498330801260cca0049833480126129200498389801260cd600498333801260cc6004988258012603460049826f801261d4e0e12801bc0004006f0673001bc00ac006f0505001bc2fb4006f0193001bc02fc006f0213001bc0204006f06f3001bc19e4006f05c3001bc19d4006f05b9001bc39b4006f03c7001bc3fcc006f0c0f001bc3144006f1077001bc234c006f0677001bc146c006f0523001bc23a4006f08e7001bc3424006f0d63001bc074c006f014f001bc0124006f017b001bc0144006f0053001bc319c006f08b5001bc1e9c006f0825001bc2084006f0803001bc015c006f012f001bc12ec006f0117001bc050c006f07bd001bc05d41051) (ReplayFast.packedGroup 3 0x21832c800860cba00218330800860cca00218334800860da6002184b68008603fe0021810980086010200218379800860cf2002182e1800860cea002182dc800861cda002181e3800861fe600218469800860cee00218294800861ae60021801280086010e00218010800a61e8e0029844e800a6150a0a5c8010c0164004300250010c00ac004300010010c035c004300c50010c2e64004306590010c1974004306610010c1994004306690010c07fc004306d30010c25b4004306750010c19e400430ff30010c0204004302130010c1bcc004305c30010c16e400430e6d0010c0f1c00430d730010c19cc00430bed0010c19dc004309350010c02d4004300850010c2584004309490010c1c4c0043))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2183568008610420021840f8008616be002183f2800861166002182b180086107600218258800860e1e0021808d800860256002180c681462000306f30000c19e4000305c30000c19d4000305b90000c39b4000303c70000c41dc000306730000c00ac000300010010c028c00430d4b001b400060056000180008008601ae00218062800861732) (ReplayFast.packedGroup 0 0x21828e800860a36002180c98008600fe0021878f800861d3a0021826a8008602d6))))
def a18 : List (Nat × Nat) := [(0,0x38812906082c00c201f), (16,0x1c409482000fc07403481840b005501c008003c01d), (36,0x3b517443880c103c81a405c025), (43,0xe204a4182077017808003e011), (67,0x5f010007d03c81840b603b), (98,0xaa8023), (151,0x35807102520c105801f40f207603881a40c205a)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0f0015c19dc005706730015c01b400570c970015c3264005700a90015c213400570d0d048e400960042002580008009603fe0025803e8009600fe00258379800960cf2002582e1800960cea002582dc800961cda002581e3800961fe600258607800961e3e0025874e800960cee00258339800960d5a00258012800ae0cd2002b8332800ae0cc2002b832e800ae0cb2002b8036800ae192e002b864c800ae109a002b8686800ae1582002b848e800ae12da002b870a800ae1e3a002b844e800ae19e606848012c2524004b07130012c19ac004b06670012c198c004b065f0012c196c004b00210012c0004004b01ff0012c01f4004b007f0012c1bcc004b06790012c170c004b06750012c16e4004b0e6d0012c0f1c004b0ff30012c303c004b06770012c19cc004b00250015c00a400570a770015c2b04005708e50015c2134174d002584a480096129600258369800960042002580e080096042600258379800960cf2002582e1800960cea002582dc800961cda002581e3800961fe60025833b800960ce60025807480096135e002584c5800960152002584f38009602960025879880096179a0ada8010c00040043009d0010c01f4004306f30010c19e4004305c30010c19d4004305b90010c39b400430ff30010c303c00430c510010c3c7c00430e9d0010c19cc004300210012c3e04004b09490012c1c4c004b066b0012c199c004b06630012c197c004b065b0012c00ac004b09af0012c00dc004b003d0012c3264004b0ba70012c3a34004b0025002cc196400b30503002cc27bc00b304d1002cc055c00b307ed002cc25a400b3065d002cc1ab400b30009002cc02c400b30661002cc412c00b306a3002cc41ac00b30665002cc1a2400b30329002cc028400b304e7002cc39a400b30669002cc2b6c1c25003d801b800f60cea003d833c800f61fe6003d8015800f6135e003d8379800f60b86003d82dc800f61cda003d8010800f61f02003d84a4800f60e26003d8335800f60cce003d8331800f60cbe003d832d800f60a3e003d8000800f600fe003d81e3800f6181e003d8628800f61e3e003d874e800f60cee003d8339800f61aae003d826a800f602d6003d83f2800f61086003d8061800f606ea003d801e80166192e0059832c801660cba00598330801660cca00598334801660da60059805480166008e005980a580166002e005987988016620d6005983528016600b20085828081ab200b3065d002cc198400b30665002cc19a400b30673002cc19dc00b300e9002cc252400b30713002cc19ac00b30667002cc198c00b3009d002cc070400b30679002cc0e2400b30bcd002cc2b6c00b309ab002cc332c0d4d0047852b8011e04ce0a54801ec1354007b0193001ec01f4007b0503001ec27bc007b0157001ec2a3c007b0b1f001ec12ac007b003d0023c03340e010037833a800de0cf2003787f9800de0056003784d7800de0ce60037833b800de01d200378379800de0b86003782dc800de1cda00378010800de1f02003784a4800de0e2600378335800de0cce00378331800de0cbe0037832d800de0a3e00378000800de032600378109800de00fa0037803f800de078e00378607800de18a20037874e800de09e20037827e800de0b0600378299800de0a6e0037840f800de006e0047832c8011e0cba004783308011e0cca004783348011e0da6004780548011e02960047856d8011e1d1a0047852b8011e1aae004781338011e018e0047852a8011e105e0047805a81fb2006f007d001bc01fc006f0ba9001bc325c006f0c99001bc27bc006f003d03f2400ae0de6002b833c800ae0b86002b833a800ae0b72002b8736800ae1fe6002b8010800ae1f02002b8290800ae0a3a002b828d800ae0002002b80c9800ae0122002b803e800ae00fe002b81e3800ae181e002b8628800ae0cee002b8339800ae005600378278800de09fa003782c0800de0a660037829b800de005200378410800de16be00378334800de107600378332800de0cc20037832e800de0cb2003785d4800de00da0037864b800de193200378543800de109200378760800de13de0037800381ad2005706f30015c19e4005705c30015c19d4005705b90015c39b400570ff30015c008400570f810015c2524005707130015c19ac005706670015c198c0057065f0015c196c005700010015c064c0057007d0015c0f1c00570c0f0015c3144005706730015c00ac006f0c99001bc2e9c006f0e8d001bc0094006f0659001bc140c006f09ef001bc25a4006f065d001bc0024006f0661001bc1a8c006f0665001bc1a24006f0329001bc19a4006f0e13001bc3a840051002b8010800ae0002002b80ff800ae00fa002b803f800ae0de6002b833c800ae0b86002b833a800ae0b72002b8736800ae078e002b87f9800ae181e002b8628800ae1d3a002b833b800ae0ce6002b86ab800ae09aa002b80b5800ae018e002b83f2800ae1056002b8014800ae0cd2002b8332800ae0cc2002b832e800ae0cb2002b85d4800ae192e002b800b800ae0a06002b84f7800ae00120f9e8014c1bcc005306790014c170c005306750014c16e400530e6d0014c1b4c00530c530014c25b400530097078e400960de60025833c800960b860025833a800960b7200258736800961fe600258010800961f02002584a4800960e2600258335800960cce00258331800960cbe0025832d8009600020025803e80096181e00258628800961e3e0025874e800960ce60025864c80096174e00258746800960a06002584f78009609a2002581b880096001200258356800960d46002581c481f12004300010010c07fc0043007d0010c1bcc004306790010c170c004306750010c16e400430e6d0010c0f1c00430ff30010c303c004310770010c19cc004305050010c400400430d4b0010c15f4004301550010c02d40043080d0010c2f44004300210012c2e9c004b065b0012c197c004b06630012c199c004b066b0012c1c4c004b0bb90012c2524004b019b0012c360c00a5) (ReplayFast.packedGroup 3 0x65f001bc196c006f0021001bc0004006f01ff001bc064c006f007d001bc1bcc006f0679001bc170c006f0675001bc16e4006f0e6d001bc0f1c006f0ff3001bc303c006f0677001bc19cc006f104b001bc1a9c006f00ab001bc29e4006f08e5001bc2ae4006f084b001bc05c4174d002b82b9800ae1292002b8010800ae0382002b8109800ae0de6002b833c800ae0b86002b833a800ae0b72002b8736800ae078e002b833b800ae0ce6002b8015800de0cb20037832e800de0cc200378332800de0cd200378369800de005200378054800de01d2003784c5800de1e62003784f3800de15b6003782b2800de0ac20cc68015c0084005700010015c01f40057007f0015c19d4005706790015c3fcc0057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d839a800f60cee003d8036800f60296003d8798800f60cb2003d832e800f60cc2003d8332800f60cd2003d8369800f6006e003d84dd800f60e7e003d8352800f615e2003d83fd800f60d46003d81db800f61dda0b1a801bc01b4006f0659001bc1974006f0661001bc1994006f0669001bc052c006f0713001bc19ac006f0667001bc198c006f) (ReplayFast.packedGroup 1 0xf61292003d8389800f60cd6003d8333800f60cc6003d832f800f60122003d80e0800f60de6003d833c800f60b86003d833a800f60b72003d8736800f6078e))))
def a19 : List (Nat × Nat) := [(16,0x38812906082c00c2055), (18,0x1da838812906082c00f007403080e0028011), (20,0x1abc3880c105801f80f8078), (21,0x1da838812906082c00f807803a8184028011), (27,0xe041c4094830416007d038818405c011), (30,0x76a3a007102520f406082c00fa0710320184048011), (35,0x17481820a10480078030010)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3584a5800d6007a00358014800d6015200358007800d601d2003584c5800d60766003584f3800d601260034801ec0004007b0c0f001ec325c007b0659001ec1974007b0661001ec1994007b0669001ec1b4c007b0949001ec1c4c007b066b001ec199c007b0663001ec197c007b065b001ec2e9c007b0009001ec0094007b04fd001ec0084007b01ff001ec064c007b06f3001ec19e4007b05c3001ec19d4007b05b9001ec39b4007b03c7001ec3fcc007b08d3001ec19dc007b09af001ec29dc007b0171001ec0164007b08e5001ec052c1095000f84a48003e0cb2000f832e8003e0cc2000f83328003e0cd2000f84a58003e0da6000f83898003e0cd6000f83338003e0cc6000f80108003e0382000f81098003e0de6000f833c8003e0b86000f833a8003e0b72000f87368003e078e000f833b8003e0ce6000f80148003e0152000f80748003e1316000f87988003e13ce000f84ee8003e198e000f80db8003e076e000f861480302001300250004c13f4001304f90004c131c001309490004c1c4c0013066b0004c199c001306630004c197c0013065b0004c0084001300010004c07fc001300910004c07040013007d0004c01fc001306f30004c19e4001305c30004c19d4001305b90004c39b4001303c70004c3fcc00130c0f0004c41dc001306770004c19cc001300090007c3324001f0a050007c2034001f0c970007c2e9c001f06590007c134c001f065d0007c1984001f06650007c19a4001f09510007c3e8c001f093d0007c2e5c001f00850007c3e94001f0c130007c0d8c001f03610007c3c34001f06a50007c0dd4001f000f001ec384c007b1069001ec331c007b0701001ec0edc007b036f064440026129200098389800260cd600098333800260cc60009832f800260cb600098010800260002000980ff80026042600098379800260cf2000982e1800260cea000982dc800261cda000981e380026181e0009883b8002611a60009833b800260ce6000981d9800260012003d864b800f6174e003d832c800f60cba003d8330800f60cca003d8334800f60da6003d86e3800f61f46003d801a800f60346003d80cf800f60332003d8709800f60e2a003d8542800f618aa003d8074800f61316003d80fa83082006b0949001ac1c4c006b066b001ac199c006b0663001ac197c006b065b001ac0004006b0c0f001ac325c006b0659001ac1974006b0661001ac1994006b0669001ac2544006b0b97001ac2e9c006b04d3001ac13e4006b04c7001ac0244006b007b001ac19d4006b0679001ac3fcc006b104b001ac00ac006b0017001ac3c34006b105f001ac3c14006b0e13001ac41a4006b095905114005e1d3a0017833b8005e0142001780418005e002e08168015c412c00570ce70015c197c005706a30015c0dc4005700350015c0e2c1ba10009827e8002609f2000980008002600fa00098379800260cf2000982e1800260cea000982dc800261cda000981e3800261fe6000986078002620ee0009833980026156a000986ae80026099a00098004800ae0166002b8057800ae006a0c988012c2524004b07130012c19ac004b06670012c198c004b065f0012c196c004b00210012c0004004b007d0012c01fc004b06f30012c19e4004b05c30012c19d4004b05b90012c39b4004b03c70012c3fcc004b0c0f0012c41dc004b0f1f0012c3a74004b06770012c19cc004b00250015c00ac007b003d004ec1ab4013b0573004ec15ec013b00a3004ec2ad4013b015d004ec3324013b084d004ec2124013b0009004ec001c013b0971004ec1fb4013b03b3004ec02b4013b00b1004ec00d4013b0c99004ec3434013b0ec3004ec2a1c0d75003581b8800d60cbe0035804e800d601220035874e800d60cee00358825800d60d460035867e800d60d4a00358050800d601060035840b800d6006a0b088051c3d24014709490051c1c4c0147066b0051c199c014706630051c197c0147065b0051c0084014700010051c02440147007b0051c084c0147007f0051c1bcc014706790051c170c014706750051c16e401470e6d0051c0f1c01470ff30051c303c014710770051c19dc014706730051c325c01470ba70051c196401470a130051c1974014706610051c1994014706690051c1b4c0147094d0051c25440147093d0051c239401470b970051c074c014707a70051c0ecc0147006d0051c0214014703630051c0d8401470e130051c41a4014701970051c068c0147014b0051c3cc4014707150051c412c014706a30051c2824014709b10051c1a9401470371067e402160cb20085832e802160cc200858332802160cd2008583698021612da0085832f802161d3a0085833b8021618aa0085852e802162096008587828021601420085804180216002e08168036c252400db06770036c19cc00db00e90036c262c00db07530036c279c00db01f50036c159c128d003d8389800f60cd6003d8333800f60cc6003d832f800f60cb6003d8010800f60002003d803e800f600fe003d8379800f60cf2003d82e1800f60cea003d82dc800f61cda003d81e3800f61fe6003d8607800f620ee003d833b800f60ce6003d827d800f600f2003d864b800f6174e003d832c800f61426003d832e800f60cc2003d8332800f60cd2003d849e800f611ca003d80e9820ca005700010015c07fc0057007d0015c01fc005706f30015c19e4005705c30015c19d4005705b90015c39b4005703c70015c3fcc00570c0f0015c41dc00570f1f0015c3a74005705790015c1ab4005700790015c2b04174d002580108009600020025803e8009600fe00258379800960cf2002582e1800960cea002582dc800961cda002587f980096181e00258469800960cee0025833980096004a002b827d800ae0ae6002b81de800ae1e92002b8015800f6135e003d82bf800f6007a006d802c801b60da6006d8334801b60cca006d8330801b60cba006d832c801b6192e006d8658801b6109a091c802cc25b400b30e15002cc3c7400b30cf3002cc2a140d0d) (ReplayFast.packedGroup 4 0x4c2524001300210004c0004001301ff0004c02fc001301c10004c01f4001306f30004c19e4001305c30004c19d4001305b90004c39b4001303c70004c3fcc00130c0f0004c234c001306770004c0094001304f90004c13f4001300090007c00d4001f04cd0007c3264001f06590007c1974001f06610007c1994001f06690007c1b4c001f0dc70007c00ac001f000f001bc26bc006f0a77001bc016c006f0059001bc2394006f004b001bc3cc4006f0037003dc331c00f709bd04ba400ae0cb2002b832e800ae0cc2002b8332800ae0cd2002b8389800ae0cd6002b8333800ae0cc6002b8010800ae03fe002b8109800ae00fa002b8379800ae0cf2002b82e1800ae0cea002b82dc800ae1cda002b81e3800ae0cee002b8339800ae0766002b801e800ae14ee002b802d800ae1572002a801ec1964007b065d001ec1984007b0665001ec19a4007b094b001ec1b4c007b0713001ec19ac007b0667001ec198c007b06f3001ec19e4007b05c3001ec19d4007b05b9001ec39b4007b03c7001ec19dc007b0673001ec00a4007b00a9001ec03a4007b098b001ec279c007b01b7001ec024c209500358004800d6004a003584a4800d6004200358000800d6042600358379800d60cf2003582e1800d60cea003582dc800d61cda003581e3800d6181e0035833b800d60ce60035864b800d60cb20035832e800d60cc200358332800d60cd200358369800d61b8e))
def a20 : List (Nat × Nat) := [(4,0x3b507102520c10580184070011), (11,0x71025802f016809003a011), (30,0x3a01c08ba21c40bf030416007c03c01a40c2054), (44,0x3b51bb42020c105e02dc16007e03c01c0080011), (54,0x3b51abc38817e04001fc0e406903201840ae054), (66,0xc6c5d10e204b01fc0c105801f80f8061012007803a011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98628800261e02000980008002601ca000984cf8002617520009852180026132600098335800260cce000983318002603fe000980698002604260009803e800261cda000981e3800261fe600098607800260cee000983398002617da0009850c80026163200098825800261c06000980688002600a20009879b801c2000f06f30003c19e4000f05c30003c234c000f06750003c16e4000f061f0003c3144000f00010003c0394000f0ba90003c39b4000f0ff30003c3e04000f09930003c19ac000f06670003c198c000f01ff0003c084c000f00810003c0f1c000f06770003c001c00130a190004c35cc0013104b0004c014c001300d10004c15e41181000783798001e0cf2000782e18001e0cea000782dc8001e1cda000787f98001e1f02000784698001e0c3e000780008001e1326000783358001e0cce000783318001e0cbe0007832d8001e04260007803f8001e078e000786078001e18a20007874e8001e0cee000781ec8001e1d1a000786ca8001e115a0007802a8001e00a60007882881f9a000306f30000c19e4000305c30000c19d4000305b90000c39b400030ff30000c0004000f09490003c00241f010001862880006000e000185d4800060cb20001832e800060cc200018332800060cd2000180108000600020025803e8009600fe0025833a800960cf2002587f980096181e002582dc8009611a60025833b800960ce600258389800960cd600258333800960cc60025832f800960cb6002587468009614ae00258023800961b2a0025868680096109a08e48004c001c001300210004c0004001301ff0004c084c001306f30004c19e4001305c30004c19d4001305b90004c39b4001303c70004c303c00130c510004c41dc001306770004c19cc001300090012c053c004b015d0012c011c004b065b0012c197c004b06630012c199c004b066b0012c2514004b0ffb0012c014c004b00e90012c073c0ea100098339800260a0a0009862880026000e000985d4800260cb20009832e800260cc200098332800260cd2000980c980026042600098379800260cf2000982e1800260cea000982dc800261cda000981e3800261fe60009883b800260cee00098004800961a12002580e98009600a600258419800960f4e00258074800960ea6002580bc800960af6002580fa80096100e00258412800960ace002580dd83bfa001300070004c0084001300010004c07fc001302130004c1bcc001306790004c170c001306750004c16e400130e6d0004c0f1c00130c0f0004c3144001310770004c19dc001306730004c0024004b0e8d0012c196c004b065f0012c198c004b06670012c19ac004b09450012c3fec004b00530012c03a4004b01cf03a840026000e00098010800260002000980ff80026032600098379800260cf2000982e1800260cea000982dc800261cda000981e3800261fe6000986078002618a20009883b80026001200258023800960cb60025832f800960cc600258333800960cd6002584a2800961ff6002584af8014a001306730004c141400130c510004c001c00130ba90004c19640013065d0004c1984001306650004c19a4001300210004c084c0013007d0004c01fc001306f30004c19e4001305c30004c19d4001305b90004c39b4001303c70004c3fcc001310770004c3c7c00130e9d0004c19dc001300790004c237c00130d0d0004c1334001300ad0004c02d4001308e50004c1ab400130c1d0004c3c04001305730004c15ec001300530004c1d140013100905fb4001e0042000780008001e00fa0007803f8001e0de60007833c8001e0b860007833a8001e0b72000787368001e078e000787f98001e181e0007883b8001e0cee000783398001e0012000787c08001e004a0007864b8001e1932000781bf8001e156a000780ae8001e11be000782668001e150e00078003800d6008a00358761832a2004b06730012c1bcc004b06790012c170c004b06750012c16e4004b0e6d0012c3fcc004b00090012c3e04004b05050012c0704004b03c70012c41dc004b06590012c1974004b06610012c1994004b06690012c0094006b0f01001ac052c006b0f31001ac00d4006f0053001bc15e4006f074b001bc00dc009708970025c331c00970f4b04db400de20ee00378379800de0cf2003782e1800de0cea003782dc800de1cda003781e3800de0ce600378780800de0af2003783a5800de03fe0037833b800de118200378010800de1ff60037853b800de033600378097800de0aea0bf6801ac3c04006b0659001ac1974006b0661001ac1994006b0669001ac19cc006b06f3001ac19e4006b05c3001ac19d4006b05b9001ac39b4006b0ff3001ac3e04006b0505001ac0f04006b0cd9001ac0704006b0213001ac0f1c006b08d3001ac187c006b1077001ac19dc006b03c5001ac03a4006b01cf001ac3884006b0857001ac42cc006b066b001ac199c006b0663001ac00ac006b0559001ac15dc006b0897001ac407c006b0e950825400ae1e96002b85fb800ae130e002b80cb81ff2004b06d30012c1bcc004b06790012c170c004b06750012c16e4004b0e6d0012c3fcc004b00090012c3e04004b0cd90012c0084004b01ff0012c064c004b02130012c0f1c004b10770012c19dc004b06730012c252c004b0f4b0012c003c004b00530012c03a4004b098b0012c073c004b0d870012c279c004b0c210012c24f4004b01f50012c2a0c004b07a70012c2094004b057b0012c159c004b014b0012c1a340e29000f833b8003e0ce6000f82bc8003e1a12000f853b82392001300010004c07fc001300910004c01fc001306f30004c19e4001305c30004c19d4001305b90004c39b4001303c70004c3fcc00130c0f0004c3a74001306770004c19cc001309490004c1c4c0013066b0004c199c001306630004c197c0013065b0004c0024001f04ed0007c13bc001f04f10007c140c001f05010007c1414001f0c970007c2e9c001f104b0007c005c001f106b0007c05c4001f0d5b0007c031c1055) (ReplayFast.packedGroup 3 0x6750010c16e400430e6d0010c0f1c004308d30010c187c004310770010c19dc004301cf0010c28140043085707ce400260a3e000987a58002602e609b88003c3c04000f06730003c1bcc000f06790003c170c000f06750003c16e4000f0e6d0003c3fcc000f0f810003c1414000f08d30003c187c000f00010003c264c000f066b0003c199c000f06630003c197c000f065b0003c01f4000f03c70003c303c000f0c510003c41dc000f0f1f0003c3a74000f0ba90003c1964000f065d0003c1984000f06650003c19a4000f00070004c255c0013057d0004c0024004303d90010c011c00430d950010c34ac00430d9b0356400260de60009833c800260b8600098469800260cea000982dc800260c3e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2582e1800960cea002582dc800961cda002587f9800961f02002582828009603fe002581e38009620ee0025874e800960cee0025828f800960afa002587a5800960e96002580108009600a6002584dc80096178600258735800960a5e002580cd8203200430f010010c19cc004305050010c0004004302130010c1bcc004306790010c170c0043) (ReplayFast.packedGroup 0 0x258780800960ce600258379800960cf2))))
def a21 : List (Nat × Nat) := [(0,0x1c40948304160061), (3,0x3b59c0c38812906082c00ac010), (4,0x7030be02000fa071033015407601d), (7,0xe046af0e205f02f008003e81e40c2054), (16,0x38187102520c105801fc0f2074), (18,0x1dace061c40948304160055), (21,0x1c0c2e008003f81e40e407103501900a0030)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21833b800860ce60021801080096006a0025864b8009606fe0025828180096099a0025868780096004a00378424800de00260037848e800de00aa0037876d800de117a0037826d800de195200378359800de11be0037842c820c2002704cd0009c25240027069d0009c1b4c002706690009c1994002706610009c1974002706590009c3b7c0027051f0009c3d2400270e1b0009c2e64002706570009c31fc002709850009c1c04002707ef0009c004c006f052f03f2400d612920035834e800d60da600358334800d60cca00358330800d60cba0035832c800d61dbe0035833b800d61ae600358705800d61a9a0035848e800d60a3e0035826a800d61e9200358543800d61c3600358380800d617320035832b831fa00430c510010c1bcc004306790010c170c004308d30010c19d4004305b90010c187c004300010010c001c004309490010c1a74004306d30010c19a4004306650010c19840043065d0010c196400430ba90010c3b7c004302130010c02040043007d0010c39b4004303c70010c3fcc00430c0f0010c3c7c00430e9d0010c19cc00430c990010c326c00430d730010c140c004300410010c34c40043091d0010c2f44004305330010c385c004304d10010c3e7c004306ad0010c212419c5000780008001e0426000780408001e00fa000783798001e0cf2000782e18001e0cea000782dc8001e1cda000781e38001e1fe6000786078001e11a60007830f8001e0ce6000787c08001e000e0021834e800860da600218334800860cca00218330800860cba0021832c80086006e002180298008600420035801a8011619320045864d801161ae60045858c82472006b06f3001ac19e4006b05c3001ac19d4006b05b9001ac39b4006b0037001ac014c006b0021001ac3fcc006b0f81001ac19cc006b01cf001ac234c006b061f001ac0004006b0007001ac1a74006b06d3001ac19a4006b0665001ac1984006b065d001ac1964006b0505001ac084c006b0081001ac0f1c006b0c0f001ac41dc006b0025001ac00d4008b0c970022c3a8c008b0d73048e400de0de60037833c800de0b8600378469800de0cea003782dc800de0c3e00378000800de000e0037834e800de0da600378334800de0cca00378330800de0cba0037832c800de0ce600378736800de1fe6003787c0800de0a0a00378040800de078e00378607800de20ee0037833b800de0af20037801b80116140e004583648011610aa0045864b801161936004585f6824c2006f06f3001bc19e4006f05c3001bc234c006f0675001bc16e4006f061f001bc0004006f0007001bc1a74006f01ff001bc01fc006f0e6d001bc0f1c006f0ff3001bc19dc006f00370022c2a84008b091d0022c298c008b00c70532400de0de60037833c800de0b8600378469800de0cea003782dc800de0c3e00378000800de000e0037834e800de0da600378334800de0cca00378330800de0cba0037832c800de1cda003787f9800de1f02003780ff800de01020037803e800de078e00378607800de1d3a0037833b800de0ce60037864c800de1936003785f6800de00820037858c800de123a003786e2818fa006b0021001ac1bcc006b0679001ac170c006b0675001ac16e4006b0e6d001ac3fcc006b0f81001ac19cc006b01cf001ac234c006b061f001ac0004006b0007001ac1a74006b06d3001ac19a4006b0665001ac1984006b065d001ac1964006b0505001ac084c006b0081001ac01fc006b03c7001ac303c006b1077001ac19dc006b0025001ac325c006b0d73001ac2474006b084f001ac14d4115d002581098009600fe0025874e800960cee00258339800961c3a0025826680096123a002588288009600aa07e68010c1bcc004306790010c170c004308d30010c19d4004305b90010c187c004300010010c001c0043069d0010c1b4c004306690010c1994004306610010c1974004306590010c39b400430ff30010c3e04004302130010c02040043007d0010c0f1c00430c0f0010c19cc004308e90010c325c00430c990010c133400430153053a4001e0ce6000783798001e0cf2000782e18001e0cea000782dc8001e1cda000787f98001e1f02000782828001e03fe000781098001e078e0007883b8001e0cee000787808001e000e002182928008603a6002187a58008610ae002185208008600a600218074800862012002184f18008617ee0021829d81d12000f00250003c3c04000f06f30003c19e4000f05c30003c19d4000f05b90003c39b4000f0ff30003c3e04000f00010003c0704000f02130003c01fc000f03c70003c234c000f061f0003c3a74000f06770003c19cc000f00070010c3cc400430021001ac13f4006b0573001ac0ef4006b0579001ac15ec006b0f4b001ac014c006b066f001ac261c006b00e9001ac073c006b1009001ac00ac006b082f001ac2fdc006b0145001ac0f0c006b00c7001ac07dc006b0197001ac255c006b07ff001ac19a4006b090d001ac0edc006b0665001ac1ecc006b0661001ac0ea4006b0321001ac1974006b07e7001ac196417350021878080086000e0021879880086004a002183a6800860ce600218379800860cf2002182e1800860cea002182dc800861cda002187f9800861f0200218282800860002002180ff80086078e00218469800860c3e0021883b800861d3a0021833b800860e9600218010800d6051e00358029800d611820035801a800de1cd6003785fb800de105a003784ca800de112e003780d6800de0cba003780d183e7a006b0673001ac1414006b0001001ac07fc006b01c1001ac0204006b06f3001ac19e4006b05c3001ac19d4006b05b9001ac39b4006b03c7001ac3fcc006b08d3001ac187c006b1077001ac19dc006b0857001ac06ac006b019b001ac1bc4006b03bf001ac02d4006b00af001ac1ffc006b0851001ac0f0c006b00c7001ac07c4006b03b9001ac1edc006b0957001ac0eac006b0669001ac241c006b0633001ac1994006b0325001ac1984006b0b9d001ac19740cb1) (ReplayFast.packedGroup 2 0x860b720021830f800860002002180038008612920021834e800860da600218334800860cca00218330800860cba0021832c8008617520021876f8008601a6002181098008601020021803e8008600fe0021873680086078e002187f980086181e0021883b800861d3a))
def a22 : List (Nat × Nat) := [(3,0x76b0e204a41820b0), (9,0xed411c08c03800c005501e00e004001d00c8044014006), (16,0xe204a41820be05e02ec16e0b004801fc0ac040), (26,0xed41c40bf04782380e004001fc0c0056010007c03a011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2183 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2183 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2183 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2183 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2183 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2183 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2183 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2183 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2183 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2183 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2183 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2183 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2183 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2183 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2183 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2183 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2183 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2183 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2183 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2183 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2183 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2183 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2183 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2183 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2183 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2183 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2183 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2183 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2183 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2183 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2183 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2183 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2183 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2183 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2183 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2183 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2183 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2183 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2183 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2183 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2183 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2183 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2183 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2183 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2183 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2183 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2183 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2183 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2183 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2183 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2183 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2183 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2183 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2183 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2183 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2183 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2183 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2183 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2183 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2183 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2183 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2183 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2183 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2183 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2183 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2183 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2183 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2183 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2183 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2183 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2183 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2183 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2183 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2183 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2183 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2183 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2183 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2183 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2183 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2183 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2183 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2183 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2183 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2183 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2183 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2183 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2183 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2183 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2183 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2183 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2183 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2183 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2183 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2183 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2183 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2183 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2183 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2183 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2183 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2183 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2183 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2183 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2183 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2183 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2183 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2183 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2183 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2183 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2183 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2183 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2183 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2183 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2183 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2183 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2183 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2183 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2183 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2183 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2183 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2183 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2183 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2183 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2183 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2183 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2183 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2183 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2183 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2183 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2183 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2183 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2183 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2183 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2183 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2183 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2183 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2183 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2183 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2183 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2183 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2183 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2183 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2183 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2183 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2183 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2183 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2183 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2183 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2183 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2183 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<2183 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<2183 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<2183 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<2183 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<2183 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<2183 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<2183 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<2183 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<2183 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 46, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<2183 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10158) : outRef i%2≠0 → outRef i/2<2183 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10158 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10158 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10158 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10158 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10158 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10158 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10158 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10158 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10158 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10158 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10158 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10158 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10158 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10158 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10158 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10158 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10158 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10158 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10158 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10158 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10158 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10158 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10158 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10158 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10158 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10158 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10158 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10158 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<10158 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<10158 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<10158 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<10158 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<10158 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<10158 → wantedMask (newAt (2112+i.val))=get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 7, newAt (2176+i.val)<10158 → wantedMask (newAt (2176+i.val))=get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2183) : newAt i<10158 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_17 : i<1088
  · by_cases he0_8 : i<512
    · by_cases he0_4 : i<256
      · by_cases he0_2 : i<128
        · by_cases he0_1 : i<64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases he2_3 : i<192
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases he6_7 : i<448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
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
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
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
  · by_cases he17_26 : i<1664
    · by_cases he17_21 : i<1344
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
          · by_cases he24_25 : i<1600
            · have h := newPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := newPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
    · by_cases he26_30 : i<1920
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
      · by_cases he30_32 : i<2048
        · by_cases he30_31 : i<1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases he32_33 : i<2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases he33_34 : i<2176
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
