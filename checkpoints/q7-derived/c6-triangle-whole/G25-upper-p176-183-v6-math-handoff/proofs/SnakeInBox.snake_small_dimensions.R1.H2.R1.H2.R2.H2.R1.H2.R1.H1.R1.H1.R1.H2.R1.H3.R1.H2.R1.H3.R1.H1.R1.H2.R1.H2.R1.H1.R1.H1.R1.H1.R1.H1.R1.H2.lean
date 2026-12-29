import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x6a91a9c6a4c1ae06b5aac6a99a9eadfab78adbab64ad5ab45ace2b273f50fd5407cfd758899195414f503d794f461094fbacdeb264d50cedad0ca005002b42ac914e447e048c4dc03cb4db83ca4db51fe08eab32ac84a40ac803bc3390ce233843b82928a3a08a45d90e4c391121037f else (if page < 2 then 0xaf1ebc6aef2b8ead36b3facbabc5aeeeb8dad32b3eacb5cec76d6bbaae32b73ad2eb3dacb1757731dd9d548151c70b951d511d33fae2ab49aceeb2a7340f843e64f837065c1b396ce683969b7a3964e66738db7531b4c7e6c6cc7972f9b106daab89ad205b716cc5b117c85f17081c0c else 0x98f6646992681a993e81d98f28a6a04a819a421809602a5925b356d090523e28fe640587861df82d23be8d5e3568e123838cd63988e5e33f8dde58c8716584928e09a926a098926209784f224d84d22d78b6a2d58b5224a894a24c892e19a8662139850213b84ea06981a206767dda0a)) else (if page < 5 then (if page < 4 then 0xaa66adca2f2a80a1ae86dab4e82ca0cea50ab7a7eaa8e67f8a8dead99dfa786a8166619982a479812613980e610980aa2c95669fa90b642690a642b8b39c3c7122267a70a1e987a21e5a82e157855a9c185529b8a6de0bba77a0b7a75e9d66ae5ac26b05abf99b5a7269f9a806a0da71 else 0x2c58ae52b58aa7248c92223c99cea6c9a927965e5578d5e317861e147801dcf76f9daa7679d867569d1073e5ced736dcc872a5c716e15b2765618d859a15404e112103e80e6c33f0c8329789d322845f512583d80d1824b06ce9a0a69aab1a69eab2abaeaa0a48a92ea48692daa5e930) else (if page < 6 then 0xe0c380090422e07e419a05741520ea0220054ec05afd1b056c05af06bb1ae46b89ad85f697d952a94a95255491522d47051bd3ce4f353c74e4d24c446d10c3bd4eda3b64ed33af0ea93a10e763674d9c364cd8e3618d853610d8035fcd7e3564d543544d4c34d4d292c94b242c88b1e else 0x918645e86c61ae867a19b865a0b581be06a81960127fb9fbc81c9fbd7eb9d7e7841e067811e034e0ddb34e0520c76611a46ac9ab144e513844dccfa33e1ce52975aab6aa9ceb24e0137630ce4d50e98275ee89c6635c9cc468567c59e519544610ff05e0001249c8eb23708db0f003be))) else (if page < 10 then (if page < 8 then 0xa810ffd3f28f27a7ce44f3a7108e9e9aa15a84eadaab62714a78eacd9b929d2a7469d0ab3aac2967659aa84a4b1a78aa7e92be9e091b69cea7369cca9eea68a991fa497e27da978695097de7d9a3fa5eb9f528fd951a77094f2769a23e44e91c26e7919a6e39b8a8e8a1f287580466d8 else (if page < 9 then 0x7a79e95949dd6287c5115882ebf570a552400180ba428e0829d9661d86208be43888d4231c01900796ef52f93f44aa181e752dc806ff0db22d25d7375c9ce0725dc966d9ddae76b5b08a5edbe57951e4aafeebf3afbebeeafb6becafaebeaafa6be700fc18962b605d8fbaa168aeaa36 else 0x93124c0838a5a78a220bf8adaa52a156129838e0ed83420be87ba0c4a16a858839e96b8a12285817e0fc9c862287a2ea9a794c5fc80b5c1f3679451affe3ce017116a5db80b962257ae79758be5fa27f032d8d14a10d3419e01b7fafe0f2636ccb4a74d613f8b150a700e5e71071e1ed)) else (if page < 12 then (if page < 11 then 0x8d0cc13252d89a29641909f390873ddea220eac99189ee060103a93f5e918b562b1b5815b804c422916c10fc2e60b884495e798fe640050214885681598580a1242a7100627f902dfce807638d880261a98624909a7aa5192ee97fa00661b92ca03b84266fb862a5a0890a57daa8e948 else 0x51a9bfd6da13f64aa9d4a73858205bc54c06c29c8148e1cdc71de909720d8aea47c4135e1c2456d4602f4aba7970f082ba2ef49775e4683fa7267ee8f926fca445fe887ee1f38ff63e8834636e0ae41da0d8045007665dd9bf6796860df75a2228f59602170a3d204b7cbea62a49cfa1) else (if page < 13 then 0x52f16af5ac236f452008b553c57d15505110f203ac63b051714a841a263054a41a98594c79756068dc128c6dd609eac30fafe5145251e3c8481537e7525c150391aea25108eaaff5b811025ad92531c2c0271c728911144251ac0063c5d5b71e048e705853d704445e14f8c7c7210e0c else 0x5b7d935603193680c593864cd89941a579fa102166407577e4b41c0810a5cac17d0223930d9d299b9385760aa7038280c011450657f3cc1c64e52128b34f24649991264a1d65312409531952ad30e1743146cc9b8f1cd9f67b2887276aa4a0bcc1932d5573c791caae2cd8dad3458a8b)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x7208fe57e78f79546c903240855114b507f42563a48514fe877a992c64a8dae3c14ef64a68b4b2badc766d94f0b36d10f343d0e6d79ad8cea48c96b7601e0b16a22430ab96473eb090540d1c4583052c541f8f7f907052059260c5836a83e626c4ee5e6e9e6a10546b761d93725881b6 else (if page < 16 then 0x7b6a89f7b708da7b6e27a797d01c91ea48f70e5e9467958e4030450463958f4a0ed8175e205723978579020184f46add1363316486fac55c6801184162972239598185e28fc1903e93a8e8a8574b0173742341af75726d74d6a8b84f911d703b16d11406ac867a040c047c09704b151a else 0x32327d3a578b825cfd16e4571ec331eea238cddc1087f544396c631c90799f067be3a15fa633c936193474b660a042857e06fc428831d2fb71a64b78df9e778d3e3af89d1e7b062d4f76a25e8d3fadf14600de8f79c9ae387d9efd7c4e12e89f23922c7cedb52ad3e53661cc980fa12d)) else (if page < 19 then (if page < 18 then 0x69864126fedcaa9251bfa06ca86f7c81a5e417de9aa560fc642016648441f08592e28c0aca3786345e85afd9d1aaaf5f58521c24292e0075042496f6ddd4e61070b6e3eb69ee2f10c5697e4c4d382c3e92eb9e747bfdf5560842d9a2917822fe450b5b049845e0cbed30f56c6320897b else 0x7b11f87a7be67ca0e9f85a289f7b7b4dece8b31f95a8a80347b36874974a7649a5e82f7b21f4da9027049d1ddd3a931e02aaeea419992a749976a5daae90337f4a6cb317c33788a695f456e894397da0162813533d695577d71929599de663445a755168a5872d16d688d20d4933e410) else (if page < 20 then 0x64ba04781d5eb46e2c419022604369624169691652622d6458379a4d7f61a506fe56465934f8ca5babe63206be595e451604b5e840ad59f49f85617799604080f608b8b5980f7abd53e7ab1eba6fb22a98d380947f722717ca9e8c7f2def69735d817ae69899ff580b365e02102ee34c else 0x8cb27dc3e756905a497a3a258f7e0c39f1d0b79f2703c21f54df11432515cb774f289342450663855f008ecc1b57615c1714fe1a92771bf458069cb33ec407807dba514b27b29f6d20f905e67e9061a46691da3568fa84569220e66902848a63e8426bc41b16f50fb764256e77b3d356))) else (if page < 24 then (if page < 22 then 0x645e28e5fddd5d408e33870acc10638d6be8a51f22a4ee193600a5f55ad08f472c1ab0230445c2ef1e0a241da538b1dca17461d395f49cab8e7dd407f79bd6743a4118fc043e62318ca7c99ed67b5df6ca25659e30164c2625db445406299a8e856f95e98d97909cb884a968f5ffa5a3 else (if page < 23 then 0xab1c10b8ca1d479cc1e828d09f90934251b7a9e36b0bc8fe28e05b0f8d7989667899ed6f45bd8026d92778f8b48065495c021dbde36c4b632561ede7f7d91f2d464ab9665a827cdd2e653e9eaa7c2cb2e0beded96e696cb6ecc98e69a9e6f7c257859695e52654e0306abe8a164ae0c2 else 0x8ded17a41050357da211b8f8c07061a0062811a08689be7cd89ba478868637d58f5b743951d458f7235c7ab9ae92c981b4806ca1163480400c45a2b41845778cfa0d75d3aa009a09d8b6949a8814c48e8683c510a07df1715423fc024c0c27c7df028e6c2436ab9f6e37f26bd8dc25c6)) else (if page < 26 then (if page < 25 then 0x1608f8622dc34e39183a98f583bd4458fd30220f54160435b22a289a016d56e42e6362710d9e055d63338d20ed48da58056879ea97e3c0ab74ea0a41619c424b4914a5319f046859fcd6871f3d35f557d67aa6837f92349940c61e7addf0e50f446711a18ee117de8e332d556560957e else 0x5584134a2390608eca8927c326725505045554da63325d71b557df0d8230387558193e64f162464c993d64b4b076b969003a361fc64e993b03e60226450b064ef53bc40f9f943198c8555bc8ae315cbe13df4c4a3078c982d9c5282da264d17983af83201d62dd495b2de64b51462897) else (if page < 27 then 0x3c50f13693a3fb4e92373370452e03ee37458f8f886980f42a26da642dd0a842d99016646e35b093a270420853a5dd177369325748d9d0375649c417c7959e7f25036044c542375d6ba7a8cf8515116b90d89a4f106164e2e4563f559d07c4b4632e556010e7c4017e3d3e37f038df15 else 0xb018e502e28dc3393da622640e5122c9b906e3ce523804e118f7d06d8a001948e981280470b5401be3407f9c2b602608ad7c600f10604c0a7c64e57900941a4450ead37588e715859248a0458738b1ef738a812054654134b4d5518dc9f8337900ee8d7e26d)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x758f2b41cec1c7b963818aa6252b072c1cb072c1cb072c1c600800100023940791a656820d2269998ee2c1593564dd68b68b22e003ecce998b10a114bc1117c80d767c3c5f95e2908845758ef85a0d7768f9a49604993669e97898e8172b8ed0bbb8ce19f514d4f463c61fe86884e57 else (if page < 2 then 0xb072c1c04c2c1c3d656462ee1a6ab072c1c7c59ec164e23e3555ac1cb0723e47fbdf17396192bb072c1cb070d6b7caec1c3d50d6ab070f223842c1c3974cf5b07158a42c93249961d478eb6c1c7cc68a7b072c1c8e62c1c7c51d48b071939b072c1c557ac1cb07162bb072c1cb072383 else 0xb072c1cb072c1c7c480de62692d90488138555d573b072344b071574b072c1cb070115b070f727cb2c1c3c66c1c3daac1cb07053c35b2c1cb0729ffb072c1cb072c1c0218104b070e007c0a4d05b0e37d64bec1c6046c1c850ac1cb0704f4b072c1c63ca3958b6ac1c1529e84b071788)) else (if page < 5 then (if page < 4 then 0xb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c else 0xb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c) else (if page < 6 then 0xb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c else 0xb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c))) else (if page < 10 then (if page < 8 then 0xb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c else (if page < 9 then 0xb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c else 0xb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c)) else (if page < 12 then (if page < 11 then 0xb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c else 0xb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c) else (if page < 13 then 0xb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c else 0xb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0xb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c else (if page < 16 then 0xb072c1cb072c1cb072778b072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c else 0xb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c)) else (if page < 19 then (if page < 18 then 0xb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c2dcac1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c else 0xb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c) else (if page < 20 then 0xb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c else 0xb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c))) else (if page < 24 then (if page < 22 then 0xb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c2eeac1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c else (if page < 23 then 0xb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c else 0xb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c)) else (if page < 26 then (if page < 25 then 0xb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c else 0xb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c) else (if page < 27 then 0xb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c else 0xb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1cb072c1c5922c1cb072c1cb072c1cb072c1cb072c1cb072c1c)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0xda051026811748144092045a20490238117140ca045002e2815408a005c5032815408b8a0550268117140aa049022d042774109bd0425f41096d042534108fd0423b4108cd0010004101f00f007003001050018004101f00f007003001050018008002080f807803801050018008002080f0070030010608204082031c1040810407ffc08203f017c101f80bc03f0407e03700fc101f80dc05ffc08203f01dc101f80ec05f3b08ecec2333a05d01e807c03c01d80c8055ec07602b00dcdc23f3605b00f8070037019009802d0406202f016cbc23f2f08cc101f80c405ff80bc056027da0310168037580ec05a02bec05a02b005eb01780b4057780b405600bec05e02d015e701b80bc04f780a404e0078f84763e119fc03e01b00bc742336c03e01b005db01d80740376c03e01d00df601f00e806fe01d00d802eb80dc03e017ae01f00c805fe01900b801e780bc03e00f9e02f007802e7807c01e00b9a02d00e80366807401a00b,0xb400b120ae40ab60a870a580a2909fa09cb09b5099f09890973095d09470931091b08b7085307ef078b075c072d06ff06d106a3067506470619060305ed0589055b054504e104b3049d04870459042c03fe03d003a303750348031b02ed02c002aa029402670251022301f501c7019a016e0140011200e600b8008a005c002e0000) else (if page < 2 then (0x2fe17dbf85e6fe161bf8506fe11fbf8476fe119be85e6fa161be8506fa11fbe8476fa119fe07d03d816ff81f40f606bbc8586f2141bc84bef211fbc8476f2119fe07903b80dff81e40ee057fe07903b819ff81bc09e02fde06702780bff81bc0ce04fde06b02780bfe81b409a02df206903380a6c2141b0847ec211db084670817c0ba059fe05f027807ff81840be01fc205f027807f0817c0ae04fc205f02d813fe817409a01dfa06102e80770817409a01dfa06102e8136e816c09a01dc205d02d8077e81840ba05bc205d02d8137c8164092019f206102c8067c81840b2049f205902b8067c81840b2057c205102781270814409e04da785069e11fa703380dc05e028013c09400ea703380dc05e028013c08c00ea703380dc05e027812808c00ecf037813c01f9e05f027803f3c0de05f027e781bc0a204f,0x9ce09b809a2098c09760960094a0934091e090808f208dc08c608b008820854083e0828081207fc07e607d007a207740746071806ea06bc068e06600632061c060605f005da05ac057e0550052204f404c60498046a043c040e03e003b203840356032802fa02cc029e02700242021401fe01e80184012000bc008d005e002f0000) else (0xff05f82bc13ffe0bf05b827ffc17e0bb04fff82fc1760afff06082fc13ffe0c105f82bf0417e0af04fff830417e0b7c105f82dc15f820bf05d82bffc1f60bf05ddf02f01760b20550268075f40bc05d82c815409a01d7d82ec15609bbe05c02dc1640a604b00dbd817c0b805b829812c036f106082c4123e20b10548247c41620ad048f882c415e091eb05d82ac117760af055822f9c16e0a7043f08304142091e10508264123820a104c82478414209d048e0828413a091a104e8264123c20a104f82470414209f048d0827c132091a104f8274123b60bb04f826eec13a09b045dd827c13a09bd705b827c12f6e09f04b821f5c16e09904bdb826412e087d704f826412f3e09904b821ec4142091044d8828412208dd10488234113620a1048823f3c15e091047e7827c12208faf04f824411f4209d04882373415a091046e6827412208dad04e824411b9a091046822e7412208d045d08264122089c90548244113920990488226a4132091044e48244112087a9048822410f32091044821e040f2061020c081f40f2041,0xc5c0c2d0bfe0bcf0ba00b710b420b130ae40ab50a860a570a0109ab097c092608d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 5 then (if page < 4 then (0x7f83f41f60dbff07e83ec1d7fe0f707382dffc1ee0e706bc041e20e9058c041e20ed058c041e20ed074f883bc19e0afff07883bc15ffe0f1077833e020fd07883b7c41da0cd056fe83c41da0cdf107683ac15be20ed0758337f41e20ed075f883a41920a9f1074839c153e20e90738327fc1be0cf04ff0837c19e09fff070837c19ffa0dd0668277f41c20dd04ef0837419a09dfd06e836c13bba0db0668277f41ba0db066ec835c192099e106c835c193e20e10688247c41a20c9048f8834419a091f1068833c123dc0de068033c1940c604767831c11e04fcf065831c09fda0cd06282377419a0cb062f5833c19608bdb067832c1179e0cd065822fac19e0cd065f4832418a089d90648314113d20d906483172418e0c5044f4832418e0c5d9064831c18bce0cf063821f9c1ae0cf063e7832418e087e7067832418fae0cf064831f9418a085022f2835418a045d5066831408baa0c90628116000c105f02f01700b00504041820a1020c041820b9020c041820bd020c041820bf020e082fc142041,0xc170be80bb90b8a0b5b0b2b0afb0acb0a9c0a6d0a3e0a0e09df09b009810952092308f408c5089608670838080907da07ab077c074d071e06ef06c0069106620633060405d5057f0550052104f204c3049404650436040703d803a9037a034b031c02ed02be028f02600231020201d301a40175014600ef00bf008f005f002f0000) else (0xcc064026009804800c7002b813006001700633015809802600b0031f809e04c01f003c018e0057018005c013cc057013005c013fc04e01f0038013cf062830409e045020f14189c5022404103fe07ffb03dfc81e7dc0efea075f1038f781bfb40dbd2069e7033f28197840c3be05fdd02eed816f640b3ae057d502ae881473409b92049bf01fde80f6c40635e02fab015d3809e7c03f3a01d9b00dcc80665c02f2a01591008c7803e3401b1600b89004c3801e1400b0107883841830107e83c41830107e83c41c30107f83c41830107f83c41c30107f83f41e3fa0fb07a8377fc1f60db05dff83ec1d60bbfd07d836c177fa0fb07582eff41f60eb06dff83f41f60bb,0x81407cb0782073906f006b40678063c05f305dd05c705b1059c05870572055d05480533051e050904f404df04ca04b504a0048b04760461044c04370422040d03f803e303ce03b903a4038f037a03650350033b0326031102fc02e702d202bd02a80293027e02690239020901d901a901790149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x9600d005d600d005c7013801e700b801e3802400f1404a0058a00d002c50048016600b9801ec00bda8eafb08d5ffc0fc06401f80f8048fe06401f80e6048fe06703200fc04e0247003381900600270123f81980c803f0130091f80cc06401f0098048e006603200c004c0247f032017407e02400ebf01900ba03e0120075fc0e005701f80c002efc07002b80f80600177f033015c07e02600bb801980ae030013005dc00c8057018009002ee005d02b80c003a0176602e815c04c01d00bbf81900ac03f0120059f80c805601f009002ccc06402b00980480167002b815806001700b38015c0a803000b8051900b602400d8047980ae02600b8047fc0e004f01f80c001efe06402780fc04800f7e032013c07c024007b3019009e026012003dfc0b604f01f806c01efc05702780f802e00f7002a013c060014007b3013c04c011807bf81c009c03f0180039f80e004e01f00c001cfc06702700f804e00e7f033013807e02600733819809c0270130039fc0c804e01f809001cfc06402700f804800e70032013806002400733819009c0270120039980c804e013009001cfe05702700fc02e00e7002b813806001700732015c09c02400b8039fc0ac04e01f805801ccc054027009802800e7002700c002300e7f033013007e0260063f019809803e0130031980980398130031fc0c804c01f8090018,0xfa80f870f670f460f260f050ee40ec30ea20e900e7e0e6d0e550e3d0df40db80d6f0d260cdd0c940c4b0c020bb90b700b270ade0a950a4c0a0309ba0971092808df0896084d081107d5078c074306fa06b10668061f05d6059a0551050804bf0476042d03e4039b0352030902c00277022e01e5019c0153011700ce008500490000) else (0x1aa09904ace826412b5608f045cd823c1175608d045cd82341171e08d045e3829c10f8e089043cb822410f1e089043e2829410b8a095042e2822410b160878b042c38217c81d40cbf40f2075f6073ee073ea073f606b015fb03781af681ac057a40ce027ee069033e502280976819408ba40ca045d6023ce023ca023f605b00ddd02d806fd81740b7dc0ae017ba055022d902a81179816ea804e8806402a01300900450027d02080f6080f403b0407a02d8203d01df902080e6500af501efa015cc04be80cfb01b80ced01480973011d6023c805400bd00c80573009ec0277009d40272c03600bac03600b,0x7550733071106ef06cd06ab0689066706450623060105df05bd059b05790564054f053a051904f804e404d004bc049b047a04590438041703f603d503b403a0038c037803570336031502f402d302b2029e028a0233021201f101d001af018e017b016701540141012e010e00ee00db00c800a9008a007700650053004100200000)))) else (if page < 10 then (if page < 8 then (0x1c50728326800c0040010407c03001050018008002080f007002f01058010006102e013c09a02000ff1419a0c9f406082ec16e0a404a71415809e04280b003d6004001840bc05c0280083ac1960abfb075832fb41d60cbfb07683afbc1da0ebe9073829fa41ce0c7f7074839f9418a0a5f50728317b41ca0c5e90728317ac1cfd60e5fb06d826f6c19609bfb06d832fdc1ae097f706b831fdc1be0d7d906b825f641ae0c7d50628257d41aa0c5dd06a8317641aa0c5db06bed83575c1abc80d4066032018a084fd05e8277f417a0adbd0568277f41820bdc105e82770417a0adfd05e82eef417609dbd05d82b70417a0bbc105c8267041720a9b905b8266e416e0a9c105c82dfd01780b80590290129ea095f5052d28256f414b720a5bd05cfa82ceec16e0b3ad0528216b41520a5,0x971094e08f70893082f080c07c307790722070006de06bc069a067806560634061205f005ce05ac058a05750560053e051c04fa04d804b6049404720450042e040c03ea03c803b3039e03890340031e02fc02da02b80296027402520230020e01ec01ca01a801860164014200f900e400cf00ba00a50090007b0066004400220000) else (if page < 9 then (0x1980ac04e023c11a084d006402c01500a004c0244118084fd06a82f01700b20520267ab1c0c0d40660325e027413409904882325c06e01f00c005e023c104e826813208cdd86afeac70307201fc0de064027f4038b81bc09e02f9802c011004802000d005001800955010804f00f803c009c00d006002c013c09c0488238118020b805802a414808f043f883b01ce0d006782c0153c00df06d035819c09eea06d033019608ae406a03301900b405602a00880250d03901a80cc0640115b40e405a02b01500251703901680ac05400946c04401200500180094501100480140060026362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a801465e31a82e8075c08dda0e00306da35783581a805602a6b0343833809d6a0afe09c00e5a82bf8260031cb0e060e403271637683900c9c08db20da02d6da35883500a9b60d5e0d402a6b03438330099d58e5a0ea03574038b83a80d5a20cba0c802471419c0c0e2830009ddac1fc07eed60fc03e70236deb0344e8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da62bfd54043021000c0048e011407802000e806800b7c03f81f40f407902e00f3981ac0c8063821bc419e0be05782a81230007e03841bc0da06c03501a00ccee05f02c015e0a60477141ca0cd,0xea90e600df00d9a0d5b0d120cc80c8c0c740c1b0bdc0b6d0b210aa40a5b0a0509bc0980091108c7087d083307e9079f076d073b070906d706a50673062705f505c30591055f052d04fb04c9049704650433040103cf03ac03890364033f0327030f02f702df02c702af0297027f0267024f021001b90162012600dd006c00230000) else (0xf807003641ac0d404c7c03641ac0d40640262e014009904b0250111f80dd06d035019809cde05f027c1340960476802c012208e0460223b81600af055029811d0007883b81d80e80687883b81d80e806802c3a01b00d00648318111b00b804c8258128088d805c02801320960446802c01400910470223401400910470230111a00b0050024411c08cd0058028012208c0444001e20ee07603401610007883b81d00d00586c02e014009904a0222000ff07b03b81bc0bebe050027c1340960476f028013e09a04b023b1814c096047022010f700b00548298148088f807483981c80c80547602f01600ad05202333015809c04682281090007e83e81d80dced610007d03d81dc0de03f57e07883341600ad0500238024010e2832410bac41aa06102f813f8a0e006a82700c001ceac70303e81b40cc02de80703f106782f815e0a6048f2035019006e029013804801400496013407803001680a8049c505b80deaa00bc03e00f00271417603bbc02000fa07903b01a0071900a804c022410c084fc064027009004101ef003301900ba03000ea000fd07a03c41b80ad9d02e80f403e01d80a8035c5066032013c09c00f0072000f1077039418a0b0eac70307201e40d4069014c001e20ee0760340153c50328137811ac6c0080030816009e049010007ed30270039698130018e283f01c00cc06401f00c1c80d40660314152091044f702f81600af055023b801bc0c005f027c13809a04c025804155001400600268033014009c0488238114088042554042802800d920b0050024411c08c,0x11f411ab1162111910d01087103e0ff50fab0f620f190ed00e870e3e0df50dac0d630d190ccf0c860c3c0bf30baa0b610b180acf0a860a3d0a0009a70934091108d20888083c082407db076c071506f206b30690063905f005a7055e051404bd0466041c03c303790356033e02da02b50290023901e3019a011d00eb007b00490000))) else (if page < 12 then (if page < 11 then (0x8003c41820be05e027c132091b002000c205e02781240400198c012407002000c80580297c04001f40f405502280f2f008003c81d00ae03800bc700fa061022808003a005ff07e83c41dc0d005802b6c008003081700ae0500105800fa061027813408201f8003f41e20ee074033c19b1c02e00f004001d00a002e3807b02d80f004001d00a6803241820a9050024411d9e0c9053025811c088043c700fa061010007402800c8003f41e80f106e03341797804001e40ec07402c00e2f808003e81e80e806c01e5f010007d03d01d00b803cb601f00e006d03501900992e03700f806002f013003a1804c00e004001a00a00258010006102e01600a00209601b007803001680a80492c01e00c005a02a01200325006801c00c00520240044a007003001480980480089601b007803001680900197804001e40e806802c00e2fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c02000f805801d1e02f00f804001f00d003a5c06e01f00bc0540260074b807c03001780a804c00e9701b807c03001780a801d0007e83c41dc0cf06682c23005801c008003201400447007802000e806802800ced06683141600a0048823a000f1076033c15e091d0062828012208e042e282f01600ad0550216000e106f033413a091dc05e02741340940467f030017e0b6057027b0017e0ba05b02b813dec0de06c035c18c0968003841bc0dc0680282000e106f03701b00d0f806002e416c0a804c4041fc0fc07c0380181fc0ef075039819c0aefe06002fc1740ae04f70030014209e04e02633815c09e047822810dd00b805802a4148088f607703a01ce0c60536502a813408e046022ff01800bd05d02b0139d80dc068033419408cfa06f03701b60ca04d4001fe0fa07b03b81bdfa0fa07a03b01b80bc,0x148c142813c4136d131612bf1268121211bb1164110d10b6105f10090fb30f5c0f050eae0e570e000da90d520cfb0ca40c4d0bf60b9f0b480af10a9a0a4309ec0995093e08e70890083907e2078b073406de0694064b060205b8056f052604dd0494044a040003b7036d032402db02920249020001b7016e012500dc009300490000) else (0x31b02d815c036017689067013b4483300997e015802cbf00a80146db07001836d83680b597017403ac680b601b63405700bb430320091ac41ac0d402b0152fd02b015002c0146d907003680c005ae046af02d01580a9fa0fa07c03d01e20e006e0300177c08d5e0d702d0152f808003e81e80f205c01e4001fa0f4070836c1771c01e008003a01a00c8032f008003c81d80aa04501c4d816c07601f00e006e032003c001e20ee07603a019e06a03301900c004ce2833410b2c02680f005e02d01500a72c15c0ac055d04076030016808003a00b8c01e40c204100e8064011f40f2061024811403a0198e013407802000e80680297804001e40ec07402480e2000f1072833c18a0b0ff07883841aa0cf062c001e20ee074034015b0007883b81920a9048fb03c41ce0cf064829a000fd07d035418a0bbf10708314182091042f602f015a0a90488233401820a904c82441190007883b819a0ad048f883341780ad0550247c419a0ad0488238111b80cd06082741340918c016008201d00c80222c05601b007802e0068d016807401c00d802a5803b01780b405200c8b015806c01800b801bc419a0ad05482779816c0ae054029fa81740ae05602afa81740ae055822b901580a80528213e01ee0e606b02dbf81f60ea06d02eb6817409e04e026f6813c09c04d822bf01f60ea06d02eb5816c09e04b821b5013809804a8213f01f00f50720352000ff07e83d01b80bbc0036010407603801780b4048020,0x10e610a71082105d103810130fee0fc90fa40f7f0f5a0f350ef60eb70e780e390dc90d8a0d330ce90c920c3b0bd70b4c0b290ad20aa30a4c09f509a0094908f208a8085f081507cb0782073806ef06a6065d061305ca0581053804ee04a4045a041003c6038a034e031202d6029a025e022201e601aa016e013200f600ba00700000)) else (if page < 13 then (0x2aa83f815c07e0177002d810a06001b70035416c06001b7e835413a09a048f03011eb12aa04781a805e02a00f804001f00e80380098008003f81d80dc05e02080f80780380186002000dc04101f00f007003001780a801d80080037010407c030017809804000eb602f016007c037013008003e0190074e825807a01f00ec06002d012002ee807803b01900bc04001f00b002efc08003f81f40d605e02780fa3c05702780f804001f00c803a3c05e01f00ec04001f00e803a000fa06102f014003a0190064001f40e805b01d808003a0149701b806e03001780a403e00eb002000fe06102c013c092020be02000fe07d03a01340777804001f40f206701b80a6f008003f81e40e806801bcb00d804501e00c005a005d6206102f815009fb80bc04e8268128091d6206a0330192000fe07e03c41d00d006703301600ae0565540148064014009eae6b1d62023d62013f107582ec15a0a4048e362e882b8150037013e3405702b007602bd620e00306af07001fc0be054027f203201680ac054026012008a0120026b032e8714098048aa80138c016007002000c804f9f1bb7ab1c0c0fa06d03301363806102680f004001d00a00333019006a03301900980488003081780b005001c008003201600a74037681fc0de064027f56381955025c06e03200f806002f0168038009abc1c006002d01580a9e20eb06e033c19a08ced46af011f02357804fb51c0efc08003f81cc09e03eed46af03901a80cc064d6205a02b0152f808003e81d009a04501e0037811abc0fe05f02a013e3c05b02780f807602000f803b811abc0c205f02a013efd17442580ac05401f409a03c01800323c06102d80f807602000f803b811abc0f205a02c806758835c0b4054d6216006a02000c2054027813404001d,0x145a141b13df13a31367134f12b5122b11a1112410a710360fc60f620efe0e9a0e370dd40d700d0c0cb50c5e0c070bb00b710b280af60a6b0a2c0a1409fc09e4099b094f091008eb089f082307e407cc0782076a071e06ba066405e7059b050104b5046c04470422040a03c00374034202de0292022e01e2016200fe00b200800000) else (0x7f835c17c0b805b82c8132036d505b02b808203ffa05f02ec15409a01d6f82d815c04101feb032e871410b8d8bf20b6057010407f740b6057010407f7c04001f40f40790268114079ac42c008003c81840a804f0248082f008003e81e40d005801c7883b81ca0d006282c3b81d20e705802bc15808e0456002000fe076037017808203e01e00e00417e0bc02000fe07903a019c0bc03e01c4b00a204d02280f006002d014eb032e87140c2051027c700b802000e8068019ac0cba1c502af14180051007c600b00380100064028007f80700364190098c8060827c12208f0260107fc1fa0c105f02e01600a0cb80ba05702b0057ac038a085032eb032e87141abac42c0080030815009e049022808003b55009e02f00780125806c01e00c005a02900658010006102f015408a020d006282c012208e042f02357858010007d030814009e02000ce3405b02b808203fc680b605702a004fee0e705f02c015e08ee046af0b002000c2058028011404001ffe05b02b813c04101fff038016c0ae030010407ffc0ba057027808203feac70307303900cc064c004001840bc04f024810407802f00cd5409701b807c02f01680a401c004c003c81d00d006102080f8078019dc06c01f00f006e02f01680a805300079033815c09e02f0148066f008003e81e40b005701bc780bc04101b807c03200e8f01fc09e02f010007c035e20cd05d82b4148091b5055507002700c001cbc01f40f207602c0107dc1e20e906b032416d1802c010403a01900b7f83c41d80e8070833e5003701780b40520089600c005a02a00e80163805c0208074034019bc01fc0fa07902480df9f83f81f807e03e5d204f026003c018aaa0e004c01800315fc1f809c03e0072e9027813801e00e5d204e0260038018,0x144313e013a4135b131f12ed12a112651201118e113710ee108b10010f830f1f0ed30e890e570e270dd00d940d3e0ce80ca90c770c450bc50b860b2f0ad80a8f0a0f09d00991094808c8087f082907e00794071706a4063405c50562050b04b4045d041403c8037e033502eb02a20258020e01c4017a013b00fc00bd007e003f0000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x35883e00c205a02c8153c81840bc058028010407c03c0180083c41dc0ec07403901a80cf06282c01097e04001fc0f406e027810403fd58e0606f032013c05f80080027810407c03c01c008003e013c0027810407c03c01c00c004001f009e0010407c03c01c00c005e023010003b5884780ac05402780f804001f00e803b58197438a16004001840bc05802780832e87142c00e004001780aa020e283841aa09f048eb0278130097044d000f206102080f80780300106b108083040fc070c680b604f010407f8d015c09e02080feaa83f813807e00e55507f02780fc01eaaa0e004f018003d5541c00a803000a2e8026003155415c0980170063b5169c0b405602a55507f03300fc04cba009e00f5d004e0072e8169c045748b52022ba45a704f008803d7609f04d8218109c507e033019009c02080f7fc1fa0f407083701770007d03c815c06e02000c80538a0fc06603200f8065d62073cb812e05d02b815806e01f00c001dfa0ec06d834019e0cd0464600f2061010006402c008bf00ac05401040636009602000c205e026811407803001680a40411e02f00f804001f009d00180079030810407c03c0104001c20d5067831414004fd0060824411c08c0444b00fa06b01780b40536004001840b80580278083811abc0be054027807ffc1e20ec06783041231e030813c07c02000f806801d8d015c0a802080c7c41a00c10500244118088d0066830416009d0488222000f107703b01920c50585f010007d032817008a03c8f00f804001f009803af008003e81e40d005701c6b032e87141980c88003c41ca0d006282c31a030417e0360176b032e87140cb0007f83d81dc0b6057010407f1802c012405202000c805358197438a005,0x13be137212f61279121511c9114c10cf10520fd20f520eec0eaf0e730e0f0dd00d910d520d130cd40c950c560c310bf20bb30b740b4f0b2a0b050ae00aa10a650a0e09c5096209180900088d083707e007a1070906bf065b060405bb0571051a04ce0485042103e2038c033602df0288023e01e701a8015e011f00ed008900320000) else (if page < 16 then (0x27c12208f0424001fe0e406a033c17c0b7cf048823c1095f8aaa012af048823c109a00cd05802a41400910474502181094006002000fe04101d80e0041ec0de06b833c19209904b7f839c1bc0d806b831812d9e0ca064831c15409a046021009fdc0de06b834019e0ca055026811c08c0426b10a081f40f206c0340150083ac42fc0d404001fc0fa06e032015009e03ed625d004f021009e00f0024780c205e02080f803e0160076b10bf03901a808003f81e40c805402780fb5885f81a808003f81e40dc06402f015007de20ec07383841a00c10587e836c17c0bb059027c0757804001e40ca05802280e25c06e01f00bc05402900758010006102f01600a001d97019c09e03e01800bc05200eeac70335817e438a12e05b02b80e404f01f00c005e02d009003800974023809e04e02600b804101ddfa2e882b0150025d5e0e003501980c8060fc05d027008203dc6c5d105702a0082031cba1c5067033019004e9700f806002f011803af008003c81cc0d0041cb863409602e815c0ac0360104078024c6812e06082ec13409601f00e806c030017803afc08003f81e80f204f01f00dec007d03081780b004100ee5e31a83e817c0aa05280eaf008003c81d80ca04501c7d03c81840bc04f02680b4041c507883b81ca0c00580246000fd072837018a0bc8003841b00cf04f8247f41e20ee07403401612803c819406e02f01680a75885040fa0790308168082037d6216007c02000c205e02d0140041c502680178181c80d40660327203141580a8052e5c09d02e80e603e01e00aa000ff07d03b81bc0b7e005f82c415806001676b09d04d82000ee06f02d814009f04701f808203e01e00ec06e026d5e55407001800a803700f806c02e004f605f02dc14c09601b6af08f03801a805402780f804001f00b003b58197438a0e5c005f81840aa0418e017008202000e8050019d58e06554097019009e03e01780b4052004eac7032aa04b80dc06402080f805e0290070013b51abcaa812e039019009e03e01d80c005e004ed46af037819009e02f,0x1776174716f016c1169c166d161715f51591153b14e5147513eb138512f8129f123b11ae112110cb1075101e0fc70f700f0c0e310dcb0d8c0d400d040cb80c6c0c220bd80b580abe0a5a0a0309aa095308f1089a0850080607bd07660700068d066a062b05ef0596054c0503042803a8035f02d202a00264020d018000e6004c0000) else (0x4700c205501e008003a01ae283fc1d60be05d82c815b0007f83f41c80d406782fa3806102680b404001d00cde010007f03c81600aa0379601f40d603001780b40492803c819c06002f0148093781760b7050027c11c084d5e0e003c81680b2019ff07e83c41d00cf066eb82ec16e09d04c82475783f80c205f02a013ff41e20ad05502441197c03e81e40c204d016ea83141760a004f82777015a0a004e8250123e20e106e0360182091be01f40f206c02e0106f807d03c81b00b6041e106e036019e09f048e6032017406501d7e833413a099048fe836c13e09d04cdd02d815c04101feaf07001cc0c10007083781b00d004ef5638195502fc11e072021010007f032015c09e03e010007c0092e03f813c07c03001780a801d74005a025009002800d0006102f01700a002000e8068019e20cf0578244118088bc04a010007903380dc060029d6065d0e283000c2051e284001f00e106a034019a0a004e8263901b80cf06603141760ad0500274123a00cc05802801380970488220109ac0cba1c506782c0140099048c001820bc05c02dc15e0a0048f883341600a004c824411dc80cc06403141700a004c8220109c50728270038005bf02000fe07902f013c06e02fcbe1c5020ef035c14009f04e0238114084a0030015c0a804c02000fe04101e00c0041e20ee06802f815e0a00488213ac1b60be05d822c075d00c505b82c015209104502133c19a0a00488230110084fe068033c1600a004c824411c07e02601234019e0c5058028012208cbb05b827413209104277034017c0b00578280122084c90488228113a00c905802b41400910477883341520a004f8246aa832013004800c555064027809001eaaa0e0057018005d5541c00ac03000b38013806a03301900c001cdb60da02bd6824411a086c50548244114089,0x14cf1478142113ca1373131c12c5126e121811cc1183113a10ee10a5105b10120fc90f800f360eec0ea30e670e2b0def0db30d810d370c690c050bb90b490b000a9c0a5009d2095508e5087f081b07c50755071806b4068f062c05a1053e04f50492043c03b2035c031302b00281022b01e201a30164012500e60090006b003c0000))) else (if page < 19 then (if page < 18 then (0xe060ff07883901920c105f82440830007883b81ce0c905802475807141ca0ce02765d0e283940abac0b6053826012f97438a0e5067013b2e871419c04e002f141ce0c705f02e016e0b28003c41c80cd06402f81600af04882138a0cd05d82bc15a091020eaf0b003f810006102c014009e04501077039c1bc0cf066831412208e0468212000ff07703901bc0d4067831c17d8007f03b018409e04101f00c005e020b0033c10006f030816009e020e2833413e091018f402c01520a60447883901a00c105802bc13e0910426362e882b8158041018df02e81560a004f827012c08eba011804e026007002000b00233413e09d048e5e05d02b008203dc8054029c13008904276a3a09abf2e87141c006a03301838b1ac0cba1c50726a033c1760b7050027c109c505702140980480174b80dc04f01f00c005e029003f142000f807083501a00cd06082741315500bc05c01f00f003e01d00c8038018004d6255408f02100a804f01f00dc04001f0025e023008003c81d00920450100064029d58e0617c07202000fa066032016c09bf00f106682b415209103c810406202fba01f00ec05e02d014808003a01a0064001840b004101c00dc06001f00e8066000c205e026811408203e01680a40410007f83f01f60e106c035019e0cc064c001fc0f204f01b80bc04001f00cf142820b603c815c08203b01b8067f81fa0fa07c03d01c00cd0600277c81d80e806102080f807803000cdf023808003e814409a0450100076f017007c03b010007c03a00e0067d03c812408a04101f00c003a019d005b827413209104702201099e0cd06583141400990488213b81bc0be05802bc14009f0424001fa0f107783ac17c0bb01d6002000d004101680a40400088003fc1fa0ee072037817c0b7d6214103e81e40c205502080e2a010007902480c005202000cde02e00f807601f00e806401da80b7057828013e08e04380dbe81e409a041016808003a014d6214103e81e40b805802080e2000f204901800a404802000cde010007d03c8124052019be05b82c815209904380daf008003c81d80e806100cc700fa0610100074034014,0x185817e5178e174f171d16e116a21663160c158e153714b7143a13c9134c12e812ab126f11ff11b3115010ea10bb107c1033100e0fc20f830f2d0ee30e7f0e010d740ce70c690be90b6c0aef0a7209f5097709070896082607b7074606d70668060505a2053f04db0478041403ae034b02e90286022401be015b010400ae00570000) else (0x1bc0d405f02ec14009f0470212000f107703501a00c506082a41090007e03841bc0da06a03401980c98003f41c20d4067832418a0a0fb07883b01c80e106803041610007883b81a80d006282c0152084ff07e83e81e20e406a02f816fc80b705782ac14e084ee07202f81760b00578238109dc0e406082f815e0ad04702138a0ee06682f816e0b0057823b9019e0be05d82c015e084e106e835819babc0e406a033019004400a0030013c41c80be05782a411c084ba05b02ce000e106f03501a00c90500276000f107703901a00cd05802a78a0f107083701b00d40680283c41de0e4057f7039017c0af054829c11c084d406782f814009f04e8213841be0d4067f5039016e0a9053f8839019e0cd05d82b4153d042020c103f01c80e1e20ef072033fab81cbfc1e20ef0727f837c1a80cfff06f835013ffa0e106e835b7c1a80cf04fed03581a9d40e607270235783000f2061027813408203e01e00833815c09e0478217f41cc0e405d82c015a0a48003e81e40d8068030813407803800cdf82e803a01820a40248064013d80c105802b414808c8003fc1f40ee06a033c17dabc2500fe07c01f80d406401800bc052024ff07583901ae0cf05f02ec16fabc1c007d02e81580a801de7e0fe07703901a00cd05802040fc070020df010007d03d01e409a03cbf45d109602b015004d01e00c00553605b01e40ae03b01c00dc03f8d02820b605702a010806e02780f8070030ff06a033c16e0a004f82132f18d81740ae04f010407f9701800ae05600c74019e0b005002741220860425d006a033c17c0a00420078039820ad05481072f02e816c0ae01980bae8027813003700bf0232e87140b4056e705f02e016e0b204b00db9418a0bc05802b4119b00b704e8264122088d6065d06d03501980a004f82741330007e83c41dc0e40648314160091,0x150914a6143513c4136012fd128c122911e0117d111a10b6106010310fbe0f680f460ee20e7e0e1a0deb0d880d320d030cc70c710c250bf60bde0baf0b800b510b220af30ad10aaf0a2209e60990091308ad0864080d0780071d06c4063705e0056d0509047c042603cd038e032b02c50296024a020b01cc0176012d00e400710000)) else (if page < 20 then (0x197017409e02080ff9418a0bc05802b4122086f807003501900b70578280132091047021fd01dc0e4062830417c0bc05c02c015e09404702138a0ce06603200aa04e8003c81840a004d01e008003a0190066b12aa035010007f0308114082038018008003e01d0070012f816c0b005782a815008e0434001e20e406483141820af0488238083e20e1066032018a0c1048fe83c41ca0e006a033018a0c104e71409c031d6208003f81f40f206e03201840a804101f00f31b02b81580a802080c74018a0c1058027c122088f1072035019a0c506082c015c0ad04f0244108041f807003501900c50608264122085f1072035018a0c105782a4122084020e5d0e2835419c04ebf45d105602a0082031ba20c10570104063ac40c205f02a007ffc1f40f6078837817dac4ba0555d5e5d02aa83800f205900cf6a3579740aabc507f03f01b40c105d82dc1350007f03c81d00ae04f01f008003e019007756381955025c0ae042019009e03e01d80c005e004c8054026012e08904279030810407c03c018008003a0190046a830413e0980300107f41e80f106e030415baa0c1056027c0c0041018f141c80da06b03301820af05682a013809904b824410c084c105802bc1540a804f826412e08e04362827412208d04371417c0b805b82c015209f048821f3c18a0b0050024411f978c6a0fa05f02f016409a01d7883901a80c5060828013a09104702132e87141fc0ce03780bfc41c80d406283041400990488238109fe0d4060828013e099047021358071419c0cc064013b781ba0d906a02f814009f0477203501a00cf06282c0140099048eaf09701c80dc06401f00c005e02d014808801c004ce06282c015c0a004f024410bc80d406803141600a004c824411de20e406a034418a0910426602c01580a004e026412208e0450213141600a0048823810bc506f83501820af050027c13809b04c8244109e20e106f03501920c105002772e871410a065de06a02f814009f04c8238109fa0fa07a03c41cc0c5060f883941a00ce06282c015d978c6a0fa05e02c815409a01d7141980c804e0154039c507e03e01a80bc05c02c810b55009e01f0078013c419a0b00578280132091,0x190118c2186c17e2173e16f4167715b6155314d5147f140f13ec1352130612b0120c119c111f10e01094105510160fcd0fa80f4f0f1d0eb90e2f0d880d3f0cc30c7a0c310bdb0b1c0a9f0a6309f209a9094308c6087a07fd079a074e06eb067b05d40571050104ab042e03e5034d02ea02b8025501ff01a9014300f9009500560000) else (0x68032018a0c105682a013a098048c001fe0fd07883901920c506082b758197438a0fe067017c03f9701ec0c104b00e806d9701be0d406082f013a03a01b5e010007903981600710007f83b81c80de05f02ec16fabc1fc05f02a013c03f55008a0170050026000f107603901a80c505802ac122084c680b6057027813809802f013c0700200044001e20ee07603901a80c50580244109c08d5e55404001e40c205e02a014009a02000e8064009e20d0057828013e0910465d105702b00d603b015d54011f6a2d3804f811abc0fa06102e815ba083f81c007e0307f839c1c80db06a033c17c0bb05bf142c00fc07c03301900c104882000c205e0280082c00fc07c033019008003081780a00480106870b003e019808003081780a002000eef033017c0bb05802b014009f04e0244109fe0f106082ec1700a0048eb00e28330190005cba1c506603200cbac40fe05f02a013f5885f823c08003f81b80b2054027810407c02000f803bb81d60de06b034019e0c8047022e3005502280e004001900b7141fe0fd078833c19804ec6c5d109402d815c0ac05401a00610007883b81ca0d0062dd004f02700b601b8002e010407c038018008003a0140066282f01740b005702b410bc5040813b811abcba010007e83841be0d4068032414009102a010407c02000f807401d0007f83f01f00ee07683901bc0db06602b2000f107703901a00c9062830415b8d01fe0ee074039c18c0b0057022004f0007e83c41dc0e406483141820918003f41e20e106f032418a0a0fd07883841bc0cc0628304123cfc1fc0fc07c0204083dac1f80f804081077687141f80f80700330190081020eed07f03e01c0081020f142000fd07883901a80cf06482c3b583f81f0081020fc03801a80c805c02801320940446b107c03801020418003f41e20e40678334161c508003f41e20e106703341830007f83c41d80d006282c38a0ce066032013207f02701238a0ce066032009c005e282bc12204ecb80ba04f027010004101f00e006403001500832e87142fc0e507002000fe07903700fb5c1900c705f02e016e0b205380dbb817c0bb05b82c015e08e04265c09d02e813c09c01f00f006402a,0x18ef187f180e17b51769170316b91655160915ca154c14bf1441138d133712eb12d312ae1262122311b3110e108310030f790f230ee40ea50e660db20d420ceb0c940c210bd70b980b1b0ac50aa209ad092208b1083107c0075c06f906ad066e05fb05af053e04ff048f045003f90395033e02da0290026001c6014600d600730000)))) else (if page < 24 then (if page < 22 then (0x18207f02080fff81ee0e006702f814009f04b023b141820bb05782b413e08401d6af2e815f8aaa06a03301938a0c003e81840bc04d02080f8070020e282ec16e09d04c82475881fc0de064027de023008003c81d809204501000675885f81c80d406681fc0f206402f015009e03ee406a033c19a0cb05f02dc108036ff07883b81c80e106a034019e0cd064031417c0980477883b81c80de068033c17c0af0488212000fd07a03981b80c505e7e83c41a00cf066827411808be283e817c0bc05d82c811603afd07083501a00c105e0276100fe07d03d81e40ee0368e017007802000e804f58197438a07203501980b4056d6207d03081740ac045e0614107201fc0fa07903901900bc05402080f8025978ba20d006082c015c0ac054028012208704001a008203e01e00e006000c8e016c09604100e8067ab1abc0e7e40ce03e01b80c0052024009ff83b81a80c105f02bc14009f04201078a0ec06082ec1600af056823b8a0e006603200c0055e283801980c803281838a0fe070033019007e0307142020f107783a81820bb05b82bc11c04101d6b00e283940abfe0f1066830413e091ff078830413e0910307141e20e406f03301900c104f824410bc507f83c41dc0de06783301900910276af0e283f81c00cc06402780bfe20ee072833c18a0b0048ea03301900c506082e815c0ad048e5c05d02b815809e04e00f806002000665d0e283f81f80f806603200dc05e02a013807c03cbf40ac04e010407b0007e83c41dc0e406a033418a0b00488213e01e20ee07483901900be05802bc11c0848003fc1f80f807202f81600af0470212000ff07e03e01c80be05802bc13e0848003fc1dc0de06a02f81760b7e283fc1fa0e006082f817609e04e5f805402000f20490180080033f00f706c8350190098be02000fa079035817008203cce066030409c04cd6217e06a02000fe07903201780a803e017f141820b7050027c13208efe070037c1aa0cecba1c509703f819c03e01800bc04c00ee283e81820bb05b826b3807bcfc2020f106081f80f9da8cba1c503f81ec0cc06402b7883a01c20d70648318111c80db06082f01760b805b826812c03a01b5f02f01760b2056827411603ae284001fa0e5070035017809c,0x1981195218e2187f182617a8175e171f16ae161415a414f31476141f13bc1358130212ac126211fc11b0110910140fca0fa50f430ec60e620e180dce0d770cdf0cad0c640c1b0b9d0b1f0ab90a6309f3097308cc088d0802077806fa067c061805a7054104f80494045803cb0374033802b8026e0259020d01a7015100c700640000) else (if page < 23 then (0x3b51ac0aaa1c5072eaf09701c80dc06402780f806002f01680a404401f0026f83401600a004f026012e091d5e5d02aa83800c1e20ee07383401980b005602a7201500a70508244112084c005f02dc13e099048c001fe0f1072035019e0c505802b4109ac0cba0fd06a033014009f04e8266000e106a033c1920a004ce802c013a09904882381090007e83841bc0d004c8246fd17442500ac05400e006002600479030817809e04902080f807803001072035019e0c5058028013a091e28138093a00cc06403141820b80548264123ac42f817807e038010007f03c815008203ced614107883901a80cd06082000fc07903081600a0041ed617807883901bc0dc06a033418208003f01f00f2058020eb032e8714160099048813b8a0ff067833412204eed46af2aa04b80dc06401f00c005e02d00700131b02d815c09e02080ffb583d01b80c105d81f80f9da8d5e5d22aa82600310004502080ec07002f016808000bac4cba1c508c03500c205a02a013007002000f8064029c08d5e5540a081780a804901f008003e01900700138a09f0276b12e9155413801cb5057e2aa84601c009c03c80e004001c00cd540a080f807603801800bc05a02000e80640298209d04c823c1099e0c50580280122085cbc1c507f02e815c08502080fe380ec068033419404101e008003a01a00cf3032018e097ea066032c137e20e506783141820bf020ea033c1960ae054029c13e09704255409b04b82500b6037011407c03801b80c005e029c681c505b02a0122084037013807c038017c001e20ee06a03141820b0050026412208e0426f03501820b704f8244109748aaa0ce04c01380312803281140700300148023c41c80c105f02dc15e08e04265d0e283380ca04ebe05c02dc1640ae054025811e036e283e01e20d506782a0140099047021809d1c030814409a04501e008003a014d5064030417e0a404f8107901980c80628304140099048821c109dc0de06082f815e09f0488212f008003c81a00aa04501c7141fe0fd07283801a80c104e5550e283f81980c803f6082bc10a03fe2835410b9741980c8062815408b0007f83b81c80de06a02f816f9781740b604f010407f820af04f8244118088,0x193618f7184317e017a1173e16e8169f162115ae1557150114aa143713bb1358133512c51238118410c3106a10200f860f3a0ee10e950e250d710cca0ca70c680bdb0b410b050abc0a5609cb099c096d091708a70800077306db0685063905e2057f054004d0044503d4037e0301029e024701e301970168014500f9009500490000) else (0x3c419e0a905002741232c03d81ac07803001680935885f82c00d404001fc0f2064030813c08a03e01065d0e283941c00c004001fc0f206e02080f8078020ee072030415e0ad04f8213a81d00e405c02dc1600a904478839c1920b705482475784b825812803901b80cc06402680f807803801800bc05a02900500138185f01f808003c81c80d806603200eebf00dc03e0170050013b01760b0056824410d6e0a004c8250122087d005802b4140099048823a000ff07883a01a00b0056f8833c1600ad050026412208ed506282e014009904b7f83901bc0d806a034019e0c604b02381179e0c505802b414009d048df806783141500a004e8264122041018f56358197438a0f606782980e006602d015809b7c04001f40f206b026810403babcaaa1c50700330190060c105b82bc152091e506282c0152099048e8033c1600a9050027412208e0425550660320098048aaa0cc04c013003197438a0cc0640017a018a0b805802a410b8d826c0b605702b015003e01c00c8058016e283f01980c8056010407b55013209104480180095500dc05e02280f806002f010007c01c00d004eed07c03901c00d406782f816e081020eaf0b003f810006102e014009e0450106b12aa071425c06e01f00c005e02d014803be01e20e006682e016e0b005702a414009e04c8247c41a00ad0500274122088ed617807f03e010007402c00df841b40d9064c001fe0e106c034018a0a0cba1c506603200d4066e284001fe0fd07d03c41d80e4070035019809c04201078a10007f83f41f40f807883901a80cd020eaf08f03800a804f02080ec03e01d0075e02c00f807002000f80640270207f020d3823811803701780b6058027812408a04100e806401d0007883b01a00c506082bf8a10007e83e01dc0e907203841a80d006783341620a80488212e8047813c09802b813c07c022010003a000fd078833c18a0ad048f6a3579970aa80c005702b00dc06402080f807002000700131b155015c09e027803c0090007e83c41c80e106a034018a0c105682441090007e83c41b20cc06483141820a004e02441090006082ec1700b004f82465c07f02780f806002f014801ff01980c806281f00aa0458003c41c80d006082bc13e084c685540a082b815806e01f00ec06e0300100077c41d40e405c02dc1600a905270837c1ba0d406802c013809b048c001fa0e106f034013e09d,0x1b3a1af11a9a19f3194c18f61893184a176216e21696164d160415ae155714f414ab142113cb134b12b1124d11f411b8116f10ff10c0108110420ff90f6c0f150ec90e2f0daf0d2f0ca20bfe0ba80b420b130abc0a7009be093308b30851082f077d0726065a05da058304c2046903d1033902e2027e022801c4012a00c700570000))) else (if page < 26 then (if page < 25 then (0x65d2aa071425c0e003701900c003e01800bc05a00ecba1c5070017c09e01fd5e5d00e284d823c11807002d815c09e04c013c08203e017007c025abcaa81c508f04601c008502780f807002000f806401c00acb81c506803001740b004f026012208e030010407c03801b80765811c01e00c005a024010007402800bc505d82dc15a0a9048cb0078030016809003600bbf45d10e284b02500ac05400f0070030011ff03d01b80bc04101f00f00700300105d209702700dc04f01f00c005e02900e006c01c004fe07a037013c08203e01e00e006001fcba5540e284b80dc03e01b80c005e02d0075540e284d823004101d80dc05e01f00c802b2e974038a01f00e806c0320170094001fe0e406a033c1760b7cba5d00e2816803e01900b8048014004ba017c04e026010007d03a013408a04101f00c208087c41c20cf056826412300078838419e0c5050027413204fcba1c5078838419e0a004c824410204f020eb10e2835018008003f81f40f205802080f8061ac0cba1c5078833c16e0a004e8264123e20cf06282a4140099048f141aa09e026012003dfe0fd070833c132091e106f03581a80be05d82dc1620ae056028013a09101d76b07c03841bc0d00500274102041e1067832416c0a004f026412208e0424001fe0f1072035019e0c505782b4109d58e065fa2aa04b81580a8032013c07c0300178038009c508003c41ca0e0068033c0fc060da06a0324140099043e342e805041a00b605702a014009d048823810803e01c00c005a00e8003841a00cf062828013a099027f6b358197438a14107e03e010003c01800b4053ac4c6a1c506002000f204101f00e006002f01680a404c024ed66b031a87142020f1070830008203e01b80c005f0007203841a80cf062828013a09104276b07c03841bc0cf04c8244102041f1067831414009104702179f83f81f00e106f034013e09d04081078a0fe070830015c0a004f8274132084d5e5d00e285f01c008003e81e40d4066030015808201ce284b81c00d5057028013e09d042018009e03e0186b10a081f40f205c02c0107c41c20de06a8314141e20ea05b82c0152091042ea83141520a004c8247601aa0b7050027c13374438a13609704a01f00c005f82b815009f040010406e0300168090030010d6065d0e283fc1fa0ee06f035c1a00cf050027c1380990470213c41c80d406783141520a004882131b174438a0f107003501a00cf050027c122081030013c08202dcbc6362e884b01740ae05602a00199702580ba05702b015000ccba1c50bf03f01f00d4066032010007f037019009e03ec6c5d109602b81580a801d80336014009f04c8244114084cbc6362e884e81740b605702b007c03c00d75638198d02820b605702a010806402780f8070030cb812e05d02d815c0ac054013c07c030e284b81c00d506602e815c084030013c07c030,0x208f1fe81f9c1ec11e001d321cb41c6b1c141b871b0b1a6419e8195b18ce185b1804178416ea16d6168d161c158f14f51475141f13d5138c12db126811eb116d10b910480fff0f240eb30e190d580cb10c330bc00b6a0aea0a6c09b8091308ba0871081b07d20789069405c605560488041503bc030802a2024c01bf011800980000) else (0x1c50a083001740b6057027813004101d00c31a07142820c005b02b813c09802a010407c0300027141be0d405f02f01760b805beb10b002000c2058028013c08a020cbc6350e283fc1fa0e406a033c1920be05d82dc140091ff07383901a80cf06382f81760b7de06a030417609f0488212000fe070835418a0c105065c0bf030410808003f81b80bc04101f00f007403801b00c358997438a17e0b003801a808003f81e40dc06402f00f80418d038a14106a03041760ae054027810806e027810407c0380187141c20cf06082440831e02f013c07c02f010007c035dac1fc0f806001b80bc04101e00df1a050419e0c005b02b813c098027811408203e01d00c3fc1a80c105d827c122084e2834017c0bb05c02dc1600a0048821f811abc23c05402780f804001f00c80380178d0ba014107f833c1800bf05d82b813004f022810407c03a0186350e283f81ca0ba02080ff8a0fe07282e816c04101fdf8072033c17c0af0470210082031bf21c507f03901740af055829c08203fcb80ba05b010407fc507f039417409e02080ff2f02e813c09802080fc03155438a0850260122000ff072035019e0be05ddd02aa04b025011c08c027013006102080fc06002e01680a403dac0cba1c506783301600a904882332f17e41740ae02080ff2e02e815c04101feaf07f038015c09c04001f80f206102a014009a04101f807c032004e283f01f00bc05c02c810b8d815c09e03f810407f8d815c09e04c010407e018c6c0ae056027808203f0167002b815809e030010407e02cba009e04e026010006102f016c0a003c0107f839019e0b705802bc109abcc681c50a083801820af04f0270130091030017808203e00cd540a0817809e04501f00f004001f00e806b811abc180080030817c09e04502080f8061abcc6814107002d813c098027811408203e00c804b579740aa811e08c038013c098027811408203700cd540a082100bc04f022810406e01f00ceaf070017c0a804f00ff02358197438a0c0040018409e04101e00bc033c08d6065d0e28580100061028013c0400198f018409e03e017808003e01ad6211c030811407c03b01c008003e01d00ceb108f04700c204501f00ec04001f00e803a3804d01d808003e01d00cc001fe0e406a033c17609fcba5d00e283800c004f017803e3803c015808003a019005eb032e87141c80cf0580244118088aa81c508e018409a03c0100074028006cba1c50a0835010006102f015009004101e00e003e01d00ce5d0e284601a806102d015009804801c008003e01900a4700c205b020807c03a019e283941780b80590270131974ba01c508f02700bc03e010007c03200ee284001fe0ee06f02f81760b7,0x1eb11e261d7f1d1b1ca81bf41b841b2e1ad71a1619551887183d17d9176616b2165c15de15511483142a13d3136012e012a1124a11f111b2115b108d101a0fce0f8f0eb40e5d0e110db80d5f0cfc0c6f0c190b4b0abe0a31098a08e308630817077d06f0068c05ff0572051b04c4045e0407039403140253019f014800f100640000)) else (if page < 27 then (0x6342e804d825c12808f033c16c0ae054013c08a03e01c00c005a029010007f1a15f826c12e094047819e0b605702a009e04501f00e006002d014808003fc507203341820ae0568278122084020fe83c41c20cf06282b4123abcc6c5d009b04b82500e106a033c1760ae05602a013e09104201e409e04501f00e006002ce283c41c20cf056827c138091e2850419e04f01f00f0076030017808003e01dcba1c508f02140ac04f01f008003e01d0075540e282f81760b7056821003e01d00d8013f01e20e106c03501980c90608270123c5070833c15c099048810406397438a0fe02f813c03fc20c506082bc122041e0665d0e285041e20e106002ec16e08003c819808203e01d00c005e01fe283fc1e20e106782ec16fe0091020c600f206101b807c03a019ba40e105082440380188c012406e02000f80740338d023c0ae04f027013004f01f00ec06e020c6c0d405b02b814008e042010407fca0c505782a4132091cb80ba05b02b0150080022810407c03c01c00c005401d00b0028011a00c10568280132091047702358197438a16004001e40c205e02c813c041c08cba5540e285841c00d403701500a004f01f00bc04001f00765c0e285041920c105702a014009e04882100dc04f02080f8078038cb81c507203301920c1057027813209104202000dc04f02080f8078038e407083501980c9062830413209104201078a0be05e02ec16e0aa04d4001c20d40678334132091cba5d00e285041c009e04e01800a804f01f00f00417e01800ac05402000c205e02e01400820308003841aa0cf062826412204fe406782f815e0ad0488212fc05001800ac0540200082030e10678314132091047021757974038a141070033019009e04e01800a804f01f00f0041abcba05540a0838013c09c030015009e04501f00f0040004e046b032e8714282080030813c07c02000f803ac0080030813c09a02000f8077fc1c80d4068033c19a0c605d82dc11c08401b7141fe0e406a033c1980be05d82dc13809904682136183f81c005f027807f8a11e07003541700a004c813c07c02000f803b8a0ff072034019e0cd05d82e016e0a6047021006d55038a0e0035018006e02f013802b8a0e4070830413e0910420106000c205e028013407802000e80640198d01820ae02080c75785801fc0cc06402000c2054028013c04001d00cf141c80d406782b814009102080c75798d02820e006002d813c098027811408203c01865d2e807142c00f80700278130080030814009e020be04b010007d03a013408a03c01800b4053c508003841a80cf064828013e098048e5c09d04b81740ae05602000dc04f0228104070030eac7032aa04b80dc06401f00c005e02d00f8013901a80cf06282c015a0a004882123004501c0080032016002eb10bf035010007f03c81900a803e017807f401920c1056828013a091e806ed31a04b815c06e032013c07c03b0180048009fe0fd07203841a80cf0628280122084,0x21ab20b61fc11f431eed1dc41d601cc81c3b1bae1b311acd1a811a38195018f918d71880183417dd175016dd169415b9156314c913fb1320123811ae1157110010590fcc0f680f120eac0e560d950cd40c3a0bd60b3f0a9a0a4e09b60911089e083a07bd077e06d7066605bf0518048d040f036802ce025e0207017a0124007d0000) else (0x6af32e955038a14108e04601c00d0067033418a0c105802b813009104202000f204f02080f80780380100074033abcaa81c50a0833015c09804882000f204101f0076aa071428207903081340780380100074033978cba5f92bf155038a14107203801a80ce060813c07c03c01800bc04001f00ee5d2aa07141c00cf06082b813009104001e408203e00ef1419e0c9060824408397438a16008e03e01c00cc06402000bc04801e008003a014d5e65c0e282b813009104001e408203e00eeaf32e05041c00c104f026012205f027811408203e00e804b8a0f106782440be04ee283c419e0cc048817c09dabc38a0c004882000f204101f0077579974ba05550e285041c00c004c020007803801000772e87142c00e00660320100079027808003bfc0f807883b81c00d006483001600a9048eb032e87142c008003c81840bc04f02600838a0f106783241600ad054824411dabcba014107002600f2045020807400ba00cf06282c015a0a905002475797e4aa81c507883801800b0054827c10808003c81b808203e01e00c005e02d00265e2fc95501e20e406282b415209104200bc05602700265d0e284702300e006802c012208e03c812008201d00d0066e8155023009c04c00e006e0290100028009e20cf056827c132091e283e01e20bb05c02c815a091042eaf0a083800f206a03301140820300148074032008aa80c004001b808203e01e00e006e03001780b401c004d5e65d2e8155438a160070030010002000c804bc41c80b705682a4122084cbc55409d04701800ba05b02b808203e01800b803a01900265d0e284601c00790208074032005d5e5d02bf15542300e003c80e0040019f107203141760ad0548244109abc38a0e104882000f204100ef141fe0f107083381820ae048e5e2e884b825812807f83501a00cf05702a014009f048821007c030016cb809e03e01800bc047abc38a0fe04f01bc09e02f00f65d2aa071423c08502780f804001f00ee5d0e285040780380100074032013cba1c50a082140cc03e01e00c005e02d014809001dc5070833c15c09f048810407fe20e1062830415209104765e32e97e4aa81c509703f81a80ce06082b807c030016803aaa04b025010007883b81a00b001e00e006002d01480778a0e1068030016e0ae056027c1380990488213579974aa81c509704b02500fe03c819009e03e01800bc05a02900ed5409701b809e03e01780b4052004d5e0fe037819009e02fd5e65c2e804e826c12e09403841a80cf06002b815009f048821010004f022810407c03801800b6aa0300100065022810407c03001680a7b5997027413609704a01c20d406782b81580a804f8244108080027811408203e01c00c3c41c20d406783141580a904f8270123fe0f1070834019e0c505802a4109abcc685d02aa07142820f107083401800bb05702600f204101f00c005a01f00ee342e8047019e0c005702b009e04101f00c003e01d00c8013c41c20cf06282a4132091ff078838419e0c504e026412208e,0x223f20d5202e1fa11e9f1deb1da11ce01c531b921b481af11a7e19ca193d18b3182617b5173516d215c3150f144e13c113781307126011ac111210bc0ffb0f880f080ea50e3f0ddb0cf30ca90c430bc30b500aa90a4509ef092e087a07e207070694064805120492037602f90289018700c600700000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1786 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11270 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank) i else 0x80000000000000000000200000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000200000000110000000000000100016022000140000102001102000000000080025100000122000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11271 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11271 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11271 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11271 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11271 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11271 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11271 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11271 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11271 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11271 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11271 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11271 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11271 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11271 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11271 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11271 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11271 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11271 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11271 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11271 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11271 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11271 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11271 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11271 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11271 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11271 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11271 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 58, refAt (1728+i.val)<11271 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1786) : refAt i<11271 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<11271, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1786) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11271, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1786
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa390044c17640113033b043740016061a00058194800160462000581918001618b6000580448001613ae000585bc8001613a2000584e7800160e9a0005803d80016016a00058380800160dc2000585d2800160c4e000580608001619660005864180016000a0c5e8044c0ca4011303230044c20ac0113041d0044c1064011304150044c316c0113005f0044c01940113006b0044c030c01130da50044c1fe4011304110044c01ec011304130044c113c01130dab0044c1d1401130c7d0044c002401130ce70044c1dac011306650044c00540113076f0044c37540c41007b85bc801ee13a2007b83a6801ee016a0dd48000c00ec00030de50000c107c00030d610000c37740003015f0000c36c4000303290000c09bc00030c5b0000c000400f70143003dc01ec011309d70044c2de4011309d10044c1e34011306f70044c1b34011306e10044c10cc011307ff0044c266c011309f50044c088c09c5007b86ee801ee0286007b8186801ee1ac2007b80af801ee1b62007b8194801ee0646007b8137801ee18b6007b802f801ee00c6007b8030801ee0186007b86ec801ee0482007b8261801ee0382007b83ff801ee13c6007b8271801ee1b92007b810f801ee0446007b82d3801ee1472007b819d821ba0003030d0000c107c000303290000c08c4000303230000c316c0003007b0000c275c00030b790000c2744000309cf0000c1d34000300b50000c1c04000306e10000c10cc000306270000c2e9400030cb30000c347c00030001062f401ee0652007b8191801ee1056007b820e801ee0832007b820a801ee04de007b8136801ee18b6007b802f801ee00ca007b8035801ee0186007b86d2801ee1bb2007b83fc801ee0482007b80c6801ee0822007b803d80226082600898227802261b56008983a28022618fa008980048022619ce008983b5802260cca0089800a8022619160620803dc1d2400f70b79003dc1d3400f70dab003dc34bc0571003b86f2800ee1ac2003b86ee800ee02be003b86d8800ee0652003b8191800ee1056003b820e800ee04de003b8136800ee18b6003b8262800ee00be003b84f4800ee13ae003b83aa800ee0ace003b8200800ee0ba2003b80df800ee031e003b8470800ee1af6003b84f2800ee0fea003b801d801ee0e02007b803c801ee1b6e007b824b801ee0c76007b805e801ee01e6007b830c801ee17f60426801dc358400770ddd001dc057c00770de5001dc0ca400770323001dc316c007704c5001dc017c007709d7001dc1d5400770567001dc1004007701bf001dc20ac0077041d001dc1744007708e1001dc35ec007709e5001dc1fd4007709e9001dc36c40077074d001dc31f40077026f001dc09b40077018f001dc0fdc00770243001dc0c3400770deb001dc08c400770b95001dc320c00770021001dc007c0077008f001dc03040077076b001dc00ec00f7007b0044c321c0113057d0644401ee18fa007b8186801ee08e2007b8191801ee04da007b862d801ee0c76007b8223801ee109e007b8165801ee05a6007b8383801ee1292007b82bd801ee013e007b8237801ee001a007b85d081882007709e9001dc36c400770c7d001dc316c00770231001dc1d5400770c83001dc03040077076b001dc03ac007700db001dc023c00770039001dc007c00770021001dc37740077039d001dc0c3400770d61001dc057c00770329001dc09bc0077026d001dc00ec00f709ad003dc0bdc00f70487003dc103c00f70c91003dc15ac00f70011003dc041c00f7053d003dc093c00f705d9003dc08d400f70223003dc0bfc00f708df003dc134400f70719003dc023400f70089003dc077400f7038d003dc0e4400f70189003dc01ec058b0ae70162c18d4058b0b5d016241fd6042607f584a3825720acf09e902b3c35840acf0ddd02b3c057c0acf0db102b3c20ac0acf041d02b3c1fd40acf014302b3c2b4c0acf04c302b3c07040acf07ff02b3c159c1027081304f242b4e061a0ad3819482b4e06460ad3813782b4e04da0ad3862d82b4e160e0ad3838682b4e1bb20ad3831d82b4e017e0ad3805e82b4e01c20ad382e482b4e013a0ad3834b82b4e0db20ad3853782b4e191a0ad382b582b4e0bf60ad3805282b4e085a0ad3830982b4e066e0af083fac37740feb09d703fac27a40feb063303fac36c40feb023103fac20ac0feb041d03fac09bc0feb026d03fac316c0feb074d03fac31f40feb07f50569c130c15a7018d0569c365c15a70ad305a4c320c1693000905a4c11a4169307a105a4c1c041693007905a4c36dc169302cd05a4c0b3c169300bd05a4c03cc17f50ad3818682b4e06520ad3819182b4e18b60ad3801082b4e003e0ad3806082b4e0ed60ad3846b82b4e0b8a0ad3800a82b4e18c60ad3843781a5a11af030d046bc107c11af0c5b046bc10cc11af063b046bc321c169102f783aa80bde061a02f7811880bde064602f7862d80bde001602f7836c80bde11ae02f7843780bde05ee0ad38569802221b2f0d6106cbc07041b2f03ff06cbc20ac1b2f041d06cbc09bc1b2f021306cbc251c1b2f05bb06cbc28bc13c907f583a681fd618fa07f5811881fd6179207f586ec81fd6172a07f580608320a098b0db10262c3774098b0de50262c37ac098b0df10262c0fdc098b04c503fac2d840feb05fd02164131604de04c58136813161be204c580c7813161ac204c580df813160ba204c582008131600d604c580348131600ce04c586d8813161bba04c586f2813161bd604c5841581316083a04c5820c81316082a04c58530813160e8e04c583198131602be04c5819481316064604c581138131618b604c586f9813160eaa04c5821f81316082604c584eb81316089e04c586f6813160d1204c580a181316157e04c583ff8131613c604c583fa81316098a0d97810f8365e08960d9782268365e16460d9686f9c35841be70df106f9c06fc1be705d106f9c01841be7006306f9c36c41be70ddd06f9c37941be70deb06f9c057c1be7032906f9c0c8c1be7026f06f9c316c1be5) (ReplayFast.packedGroup 3 0x610002c030c000b00050044c090c011303f70044c063c011306350044c10b40113080d0044c18ec011305fd0044c321c01130de10044c1dac19110005818680016083e000586d8800160652000581328001604da000586b08001618b60005800280226013a008980448023e1bd2008f854c8023e0156008f858c8154a01130b610044c1f0c01130de106f3400160c76000585ea800161bd204428000c0c340003003b0000c379400030d610000c37740003015f0000c36c4000303290000c0c8c0003026f0000c316c000300010002c090c000b03f70002c06fc000b00050044c050c011308e10044c1b54011309e30044c017c011304e30044c087c011300630044c0184011302230044c169c0113))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x58197800160612000583218001615ba000582e2800161102000583c6800160d9a000586ea80016049e000585e58001604a20005805d800160c720b588000c00ec00030de50000c377400030db10000c0ca4000303230000c09bc0003026d0000c358400030c5b0000c0c34000300010002c2d14000b09e90002c2d84000b005f0002c018c000b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x58343800160eca0005806f800160186000580358001600c60005841580016083a0005820c80016082a000585a6800161b56000583a380016087e000583fc80016060a) (ReplayFast.packedGroup 0 0x581948001618b6))))))
def a0 : List (Nat × Nat) := [(0,0x1abc38a0ae04c024410007902080f803a019), (2,0x6af32e955438a0f1070030413008003c813c08203e01800bc03a018), (29,0x1abcaa81c5057026012208003c810407c01d), (61,0x6af32e9740aaa1c50b0038013c08003c813c098020), (1018,0x7f83c41c80d006683041600a9), (1131,0xcba1c508e04601c00d4066015009804101c007c03a019), (1385,0x32e955038a0e00660320100079027810403a019), (1739,0xe283fc1920c10570244082031)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10002c282c000b0d610002c3774000b015f0002c36c4000b03290002c08c4000b03230002c09bc000b026d0002c316c000b041b0002c105c000b04130002c1d54000b0005000dc2de4003709cf000dc006c008b04010022c1744008b01bf0022c063c008b09590022c2774008b08dd0022c1d34008b00b50022c2e94008b07f90022c1044008b07490022c0c44008b03130022c0224008b00610022c0114011f005f0047c2804011f08ed0398402260ba2008983fb8022607ee0089811c802260176008986af80226057600898384825aa0037041b000dc105c00370413000dc36c4003709cf000dc2de400370ddd000dc358400370c5b000dc006c011300890047c05b4011f00bf0047c02f401ad001b820d8006e082e001b82098006e1b62001b84e78006e16f2001b85058006e0472001b86b08006e1bba001b80af8006e0462001b81918006e18b6001b83a68006e016a001b85d28006e0ff2001b82088006e0e92001b819f8006e0622001b81898006e0682001b81a18006e0cee001b800d8023e07fe008f82618023e01d6008f84ac8023e0fee008f845a8023e1412008f8384825ba00370417000dc104c00370db1000dc273c00370b79000dc282c00370c5b000dc023c003700bf000dc02f400370c87000d4023e1a5e008f824a82f320037026f000dc09b400370c5b000dc02ec00370697000dc18a40037000d000dc01cc0bc50005820d80016082e00058000800161bba000581378001604da000586b080016000a001b800d8023e0802008f82e88023e031e008f84ac8023e13ba008f83fb8023e0e62008f82d78023e0306096c800dc377400370001000dc106c00370417000dc0014003700eb000dc104c00370755000dc358400370c5b000dc006c011f008f0162c0274058b016d0162c02fc058b00bd006b405b604de016d808f805b602be016d80a1805b6132e016d80b9805b61416016d8136805b60e46016d819a805b60156016d8056805b602da02c5804a80b160afa02c5868d80b1604a202c580f782c4a02db072300b6c093c02db026f00b6c09b402db05eb00b6c0b6c02db043300b6c085c02db03ad00b6c33e402db07ad00b6c0914171100d7804e8035e02e600d7808f8035e028600d781948035e18b600d782e48035e0d2e00d7810f8035e045600d785808035e09ae00d781118035e045e05d88047c09bc011f00010047c047c011f0d610047c3774011f015f0047c050c011f09970047c106c011f04170047c104c011f07550047c0c34011f0a0b0047c36c4011f02310047c11c4011f03230047c316c011f04470047c2704011f0abd0047c2b1c011f0ac90047c1864011f03b50047c109c011f03d90047c0f7c011f03db0047c27ac011f06390047c123c011f035b0047c035c011f00f30047c0b64011f088d0047c023c02db05f900b6c03a402db0acb00b6c19640be100f38209803ce013e00f384988169a01af035b006bc035c01e700f300b6c1b9402db066703e44023e18b6008f80578023e111a008f83c48023e0bf2008f81118023e07520906800dc377400370001000dc106c00370417000dc0014003700eb000dc18cc00370413000dc1d5400370a0b000dc36c400370329000dc0c8c0037026d000dc316c0037074d000dc036c0037009d000dc02d40037008f000dc006c02db00bf00b6c036402db00bb00b6c172402db069700b6c34bc02db072300b6c1b1402db0a7500b6c1f5c02db02f100b6c003402db00a5031b4023e0002008f85058023e0836008f820b8023e0826008f83a68023e18b6008f81918023e0652008f86d88023e1bba008f80028023e01d6008f806d8023e016a008f83aa8023e013a008f85308023e1ac2008f80af8023e04de008f81368023e190e008f8047805b6003e016d805e805b61a5e016d824a805b60f6e016d83e9805b60d8a016d82f5805b605b6016d8122805b60866016d810b805b61936016d8309805b60e16016d82f8805b61736016d84ac805b602da02c5811280b160d86096e8047c321c011f009d0047c0c34011f03290047c0c8c011f026d0047c316c011f00bb0047c1724011f06d90047c1a5c011f05eb0047c0bc4011f0c8d0047c0034011f008f0162c10cc058b087f0309403ae04de00eb8136803ae1ac200eb81ff803ae098600eb80c6803ae12b200eb84ee803ae0fee00eb8398803ae13de00eb80c1825b201b7063b006dc105c01b70413006dc1d3401b70a61006dc1d5401b7030d006dc282c01b70ac9006dc293401b70983006dc00ec01b7001f006dc023c01b700bb006dc008401b705c5016c402ee061a00bb820b802ee1ab600bb804f802ee0e0600bb82f7802ee17a605f68047c0c34011f00110047c0054011f04870047c21bc0db1003b83a6800ee1946003b85cd800ee0a7e003b800a81882000b041b0002c105c000b04130002c1d54000b00010002c3584000b0ddd0002c057c000b0db10002c0ca4000b03230002c09bc000b0c5b0002c017c000b00630002c0184000b0005001dc050c0077011f001dc265c00770089001dc023c0077003b005dc1004017701bf046e4023e02e6008f808f8023e0286008f81948023e18b6008f84e18023e013a008f810f8023e0d2e008f85808023e0456008f81118023e09ae008f811781762007709c1001d4022604de008980a18022602be0089808f80226132e008981ff80226038208dc801dc0ca400770323001dc316c0077005f001dc03b400770755001dc08c40077026f001dc09b4007703b5001dc27ac0077048f001dc0d6c007708a3001dc317405b1000581368001608360005820b800160826000586e88001600ca00058319800160eaa00058505800160652000581188001618b6000586f1800160e9a0005865780016195a000584c1800161386000580088001614de05408000c377400030db10000c20ac0003041d0000c1064000304150000c358400030de50000c00ec000300010002c1d54000b07530002c275c000b00050044c2d8401130b250044c37a4101d) (ReplayFast.packedGroup 3 0x8f808f8023e02e6008f84cb8023e0112008f80c88023e13d6008f85ae8023e084e008f80f782b32011301730044c2564011309630044c2fdc13b1004585058011604de00458136801161b4e0045845f801161306004583fb8011608a20045833a8011602de004580c882c82001b0c5b0006c282c001b001b0006c3764001b00bd0006c02fc001b070d0006c18ec001b06450006c190c001b026f0006c09b4001b0b070006c20ac001b041d0006c1064001b04150006c2b4c001b009d0006c035c001b07f90006c1a5c001b04110006c1d14001b0c870006c00340c25001b86b08006e02be001b81378006e07fe001b82618006e0382001b84ac8006e0fee001b84f78006e0306001b80c48205a000b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4581918011610560045820e8011608320045820a8011604de004581368011618b60045858380116179200458386801161bb20045824b801160c8600458322801160c7600458328801160186004580608011601c200458077801160c32004583a38011600be00458006801160eaa0045821f801160826004583fc80116008a008f83448023e0286) (ReplayFast.packedGroup 0 0x45800d801161416004586b08011602be00458194801160462))))
def a1 : List (Nat × Nat) := [(0,0xd5e1c5057026012208003c810407c01d), (2,0xd5e65c0e2826012208003c810407c01d), (6,0x32e87141c00cc06082bc12208003c810403a019), (13,0x38a0c906082bc122041), (29,0xd5e5d008f038013c098030015009e03e011008003a00e), (34,0x65d0e283801980c1057826012208003c810407c01d), (68,0x17e8ba20f1072030415e09f0470210082031), (109,0x1abcc685540e283801980c806082bc13c09804881e40c003e01e00e004001d), (121,0xbf01180740304148079024810403a019)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f003fc0ca400ff0231003fc0c8c00ff026f003fc09b400ff0c5b003fc1c3400ff063b003fc011400ff09e9003fc2d8400ff07c3003fc017c00ff042d003fc06f400ff0de1003fc313c00ff0be3003fc206c00ff0063003fc01a400ff00c3003fc03b400ff05fb003fc139c00ff0a53003fc379c00ff0223003fc041400ff007f005dc229c01770321005dc2c6c01770549005dc0b0c017709eb04d5401160e1a0045831d801161792004581378011604da0045858380116073e004581948011606460045862d801161bb200458328801160186004580608011600be004584eb801160e9a004584e8801160fc600458693819d2007b0265001ec36c4007b0ddd001ec0004007b0005001ec0e7c007b014d001ec3584007b015f001ec0ca4007b0323001ec09bc007b026d001ec316c007b041b001ec3474007b005f001ec019c007b006d001ec0114007b07ff001ec2a54007b008f001ec26ac007b018d001e4023e029a008f83ff8023e152a008f85a28023e0bda008f81378023e04da008f812a8023e0322008f85e88023e1352008f86c982472007b05ef001ec105c007b03b5001ec20c4007b0c1d001ec2f84007b021f001ec17dc007b06bd001ec08ac007b003d0047c0c6c0a95004586ee8011608360045868e801160bda004580228023e0652008f81918023e18b6008f802f8023e0186008f80328023e082e008f82098023e04ca008f86d88023e0002008f80028023e0462008f86b08023e0e9a008f80758023e0176008f84e88023e011e00d781128035e0ff600d7806b8269a011f041b0047c105c011f04130047c03ac011f00bb0047c2744011f0ddd0047c3474011f05ed0047c0114011f03290047c0c8c011f0c5b0047c017c011f00c30047c01a4011f02650047c36c4011f00010047c0014011f014d0047c3584011f015f0047c09bc011f026d0047c023c023f0b61008fc269c023f05eb008fc2f34023f0de1008fc313c023f0be3008fc294c023f05f7008fc1b8c0bf100eb86ee803ae083600eb868e803ae0bda00eb8022803ae065200eb8191803ae18b600eb802f803ae01be00eb8031803ae04ca00eb86d8803ae000200eb8002803ae073e00eb80a6803ae1ac200eb80af803ae046200eb8137803ae04da00eb81ff803ae038200eb80c6803ae021a00eb86f4803ae135600eb841c803ae09c200eb8274803ae09f600eb8111803ae08fe00eb8125803ae045200eb81c9803ae0fae00eb8315803ae147200eb82b1803ae153200eb8127803ae1a9200eb84df803ae084a0780805dc106c01770417005dc104c0177074d005dc377401770d1d005dc17b401770045005dc0ca401770323005dc316c0177005f005dc030c01770065005dc018c01770265005dc36c401770001005dc00140177039f005dc053401770231005dc09b401770d61005dc02ec01d702250075c1fec01d700d70075c2d8401d709a70075c283c01d70c990075c0b8401d70a4f02f84035e000a00d781cf8035e029a00d780af8035e04de00d7805a8035e1a4e00d781da8035e13d600d784c58035e048a0a56805dc106c01770417005dc104c0177074d005dc377401770d1d005dc17b401770045005dc0ca401770323005dc316c0177005f005dc019401770265005dc36c401770001005dc001401770d61005dc023c01770b61005dc17ac017700bb006bc03ac01af0ddf006bc27dc01ad00eb820d803ae082e00eb8137803ae1ac200eb80af803ae17a200eb82fb803ae07b600eb8194803ae064600eb862d803ae1a3a00eb802f803ae01f200eb8061803ae00d200eb8033803ae0bda00eb80a6803ae04ca00eb8136803ae14a600eb8122803ae131600eb86a8803ae09ce00eb8271803ae0dd600eb838f803ae0bf200eb810f803ae044600eb812e803ae116600eb8349803ae0b4200eb86778207201af0ddf006bc2754134d00bb81cf802ee029a00bb8137802ee076a00bb858a802ee048e00bb860e802ee17c200bb858d802ee045600bb84d3802ee141a00bb84ea802ee096205408047c106c011f04170047c104c011f074d0047c0194011f05ed0047c3474011f039f0047c0534011f0d610047c057c011f026f0047c316c011f00090047c3274011f0d270047c004c011f09ab0047c17c4011f02550047c2f44011f0a4f0047c364c19d5004581948011606460045862d8011600be0045807c8011601be0045820d8011604ca004586d8801161bba0045800080116000a004580a68011608e200458136801161ac200458223801160976004580228023e168a008f83ff8023e152a008f855e8023e0bde008f852d8023e105a008f806a8023e0bae06388022c11c4008b0db10022c111c008b06190022c17d4008b03290022c0c8c008b0c5b0022c017c008b00df0022c01ac008b00630022c106c008b04170022c104c008b02650022c3774008b00010022c0014008b039f0022c0534008b0d610022c057c008b02310022c09bc008b026d0022c1d34008b00450047c0ffc011f01c10047c0634011f010d0047c26ac011f08390047c1384011f04e90047c0894011f04fb0047c088c011f047f0047c092c011f01c70047c08a4011f03930047c14cc011f0a390047c08bc011f00130047c093c011f03350047c17c4011f09bf0047c1114011f07bb0047c1a94084900458209801160e9a004585bc801160c76004580338011600ca0045813780116149a004585648011609620045869a80116134e004580de801161bc2004583fd80116189e004585f18011609ce004582a0801160bee004582fc80116043e004585e080116062a0045817c8152a000b026f0002c130c000b0b0904ef400061ac2000186ee8000602be000186d88000604de0001813680006000200058002801160036004580228023e0802008f82e88023e031e008f84ac8023e0fee008f84ee8023e011e00bb8468802ee080600bb8279802ee030200bb80c1802ee0a620a6c8047c3584011f01bf0047c057c011f07270047c139c011f01b50047c0624173d) (ReplayFast.packedGroup 3 0x2410010c358400430c5b0010c008401d700d70075c1c8c01d700bf03c44035e049e00d780558035e015a00d784df8035e0c6a00d782128035e0c3204968010c09bc0043026d0010c0634004303ff0010c0904004304710010c358400430c5b0010c18ec004305f50010c111c0043084f0010c1c1c004307010010c1b74004306350010c1114004306190010c2524004300bb0010c28e4004307890010c275c00430d970010c008401af00f5006bc1d3401af0b79006bc212c084d00bb8127802ee015e00bb84df81092008b004503e1401fe04ca007f8002801fe029a007f8137801fe04da007f86b0801fe00fe00bb81ff802ee031a09aa803fc107c00ff0265003fc001400ff014d003fc358400ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2186ee8008600020021800280086073e002180a6800861ac2002180af800860462002181918008618b60021803f800860ff60021802280086038200218086800861072002182708008609d20021827d8008604460021823f800860496002180e3800860452002181c980086004200eb84f4803ae16ae00eb854c803ae147200eb8055818ea0043) (ReplayFast.packedGroup 0 0x86007a00218132800861b62))))
def a2 : List (Nat × Nat) := [(0,0x6af0e2826012208003c810407c01d), (2,0x7141f00e00608264122085), (16,0x1abc38a0cc057027812208003c810407c01d), (30,0x1abccb81c506602b812208003c810407c01d), (71,0x1abcc681c50a083941820b0057027c13209104200f8070030), (93,0x3b583d01e20c1056817409a01d), (107,0xcba1c507a03c41820ad030817409001d)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1183a6800461ac200118000800461bba001180af80046029a001180078004613020011800d80046141600118132800461b620011800280046073e00118194800460462001181918004604de001181368004618b600118564800461a6a0011802f800460022001581db8005607720015860e800560322001585f0800560e620015858a826ea00230a0b0008c006c00230d610008c057c0023014d0008c260400230ac90008c328c0023063b0008c293400230bd50008c260c0023041b0008c105c002302650008c0014002307f70008c08c4002303230008c09bc00230c5b0008c26ac002309eb0008c2f44002303df0008c0f6c0023048f0008c1cc400230acb0008c24bc002303a90008c27f4002305f10008c088c002309fb0008c198c002308a50008c17bc0023003f0008c247c124d000f86ee8003e0002000f80a68003e1ac2000f80af8003e04de000f81368003e0042000f81fb8003e0802000f80df8003e031e000f84d18003e0022000f80078005616c2001582fe810b2001f03290007c0c8c001f0c5b0007c09bc001f02650007c36c4001f0ddd0007c0004001f00050007c09b4001f00210007c063c001f04010007c3584001f015f0007c0fdc001f02430007c0534001f08330007c1b54001f09e10007c20ac001f041d0007c06fc001f09a30007c0114001f09e50007c017c001f00c30007c0194001f00110007c0894001f039f0007c11c4001f062f0007c00f4001f00770007c01ec001f04130007c003c002b080d000ac01c4002b009b000ac0254002b065b000ac2d94002b0b5b000ac18640c15000f820b8003e1056000f820e8003e04da000f862d8003e18fa000f838e8003e0d8a000f86ea8003e0fc2000f83318003e045e000f800a8003e086e000f83b78003e0456000f82248003e0be6000f8007801fe0742007f85428114200ef0329003bc0c8c00ef0c5b003bc20ac00ef041d003bc279400ef005f003bc03e400ef00df003bc030c00ef006b003bc01a400ef0067003bc019400ef0063003bc09bc00ef026d003bc063c00ef0401003bc106400ef0077003fc1d3400ff0413003fc113400ff044b003fc367400ff0213003fc251c1b3500778137801de04da007780c7801de080200778121801de06460077862d801de18fa0077838e801de0d8a007786ea801de0fc20077833a801de002a0077821b801de092e007783b7801de00f2007782ba801de0be60077830c801de0aee00778577801de084a007780e4801de04c200778545801de075a05608022c0e7c008b014d0022c042c008b05b10022c2864008b03730022c0e3c008b04650288400f61b62003d8427800f61292003d8238800f6088e003d833b800f60022003d831d800f60dba003d8380800f60e0e003d8137800f604ca003d86ee800f60002003d8002800f604da003d8010800f6031e003d8200800f61ac2003d80af800f607ee003d8121800f6029a003d8419800f60daa003d84f0800f6044a003d81cf800f60652003d8118800f60646003d8415800f6083a003d820c800f618b6003d802f800f600ca003d8035800f61a82003d8209800f6089a003d8227800f60eee003d863f800f61342003d83ac800f60896003d8388800f6176e07ce8008c09bc002302650008c36c400230ddd0008c0004002300050008c09b4002300210008c063c002304010008c35840023015f0008c0fdc002302430008c0534002308330008c1b54002309e10008c0894002301bf0008c268c0023039f0008c0ca4002303230008c316c0023041b0008c105c00230d1d0008c17b4002304130008c17e40023005f0008c1d34002300630008c01940023006b0008c030c002300f90008c1c44002307c10008c1d24002304110008c1fe400230011001ec2d84007b02df001ec17ac007b0443001ec3264007b05f1001ec293c007b02e1001ec02dc007b09f3001ec1b14007b0079054b4004608360011820b800460826001186ee800460002001180a6800461ac2001180af80046106600118112800460652001181918004618b60011802f8004600d6001183e0800460e92001182088004600ca001181fb8004604860011836a800460e9a001183888004601f2001180618004600d2001180318004604de0011813680046031e001181cf800461b62001181188004604be0011801e800460e3a0011805a80046045e0011851d80046002200458009801160d8a004585b2801160a82004582f880116045600458527801160f76004585f680116105a004580078011600f200458348801160ca6004582ba8011605c60045822c8011600560558801ec0194007b0c5b001ec106c007b0417001ec104c007b074d001ec1c44007b006b001ec1f04007b0749001ec1044007b07f9001ec11c4007b026f001ec09b4007b0447001ec213c007b0949001ec00f4008b00770022c01d4008b07770686400f6109e003d84a4800f608e2003d8223800f600ca003d862d800f60836003d820b800f60826003d83a6800f60e22003d8035800f60f82003d83a4800f60822003d83fc800f600d2003d8031800f60652003d8118800f604de003d8136800f61a66003d85d3800f60f1e003d8175800f600f2003d8348800f6081a003d82f8800f60456003d83bb800f60056003d8117800f60f76003d86918155a004302650010c36c400430ddd0010c0004004300050010c05340043026f0010c09b400430d610010c00f4004300210022c1ffc008b0045003fc0ffc00ff018d04d54011604ca00458002801160ffe004585a280116029a00458194801160462004581918011604de00458136801161ac20045862d80116160e00458386801161bb20045824b801160186004580708011601de0045830c8011600be00458022801fe1356007f84f5801fe1352007f85ae8109a008b04970022c1864008b014d0022c20ac008b041d0022c09bc008b0d610022c097c008b0c1d0022c0efc008b03c10022c2794008b09bf0022c0ea4008b0b5d0022c1d8c008b04270022c05dc0afd) (ReplayFast.packedGroup 3 0x2181cf800860652002181188008604de0021862d800861356002184f58008617a2002181ef8008607b600218398800861596002184978008617ce002182f88008604460021812280086024e002180098008614ae0021850c80086017e00218114814ca002b00b5000ac0e7c002b014d000ac3584002b015f000ac0ca4002b0323000ac0994002b026f000ac09b4002b0c5b000ac017c002b0b65000ac019c002b0069000ac030c002b05eb000ac34bc002b0a53000ac10cc002b0245000ac2d7c002b0d51000ac139c002b04e3000ac17dc002b02c1000ac087c002b0223000ac0c54002b054d000ac152c002b0b23000ac153c002b0549000ac0d34002b034f03264004608360011820b800460826))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b0008c282c002302650008c36c4002300050008c1fdc0023039f0008c08c40023026f0008c09b40023074d0008c0044002b00150010c0084007b03b7001ec0ee4007b0c1d001ec0644007b0be1001ec1cc4007b0b1504dd4008614160021805a8008608360021820b800861ac2002180af80086029a002184c080086003600218002800860fee) (ReplayFast.packedGroup 1 0x23041b0008c105c002304130008c3584002300010008c37740023015f0008c05340023000f0008c26040023))))
def a3 : List (Nat × Nat) := [(7,0x6af0e282b812208003c810407c01d), (8,0xd5e65c0e2827812208003c810407c01d), (34,0x1f00e006a034019c0c806082c015c0a904f026412208f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6190075c296c01d70cf70075c109401d7035b0075c02bc01d7061103c440356085200d5819480356064600d5841580356083a00d5862d8035615a600d58386803561bb200d584e880356018600d582098035607f6044e8007c3584001f042b0007c06f4001f00010007c08fc001f0db10007c0ca4001f04710007c18bc001f03230007c09bc001f026d0007c316c001f041b0007c3304001f04170007c1d7c001f06bf0007c17b4001f04af0007c104c001f01210007c12cc001f03850007c00d4001f00530007c0fec001f07550007c018c001f00690007c003c01ab03f7006ac100401ab05d1006ac063c01ab0aed006ac252c01ab093f006ac06ec01ab0011006ac095c01ab019d006ac066c01ab0cf5006ac23c401ab07f3006ac24f401ab0427006ac0e2c01ab0399006ac088401ab07d9006ac273401ab069f006ac17dc01ab068b006ac17e401ab0725006ac19241b81001181948004604620011862d8004612760011859a8004603c60011824480046045e0b368007c106c001f04170007c104c001f07550007c0c34001f03290007c0c8c001f0c5b0007c17b4001f03fb0007c03b4001f00df0007c030c001f00610007c018c001f00010007c014c001f06bf0007c12cc001f075f0007c08cc001f0cc10007c10ac001f04290007c08fc001f0db10007c08c4001f026f0007c09b4001f0d610007c0044001f018d0007c24fc001f000f006ac027401ab0697006ac29d401ab0723006ac18c401ab06d9006ac08ac01ab0335006ac029401ab0489006ac01fc01ab013d006ac09241279000f81378003e04da000f80c68003e127e000f86b08003e07fe000f84a58003e037a000f80908003e00c6000f80308003e00ce000f80348003e001e00d5818680356000200d5802980356006a00d5820980356047e00d586d880356065200d582388035618b600d582238035616f200d5825d803560c3200d5852d80356190200d5810780356084a00d5804d803560bf200d58065803560bee00d5818a803560e4a00d584398035618ea00d58324837020197026f0065c09b40197018d0065c0ffc019703850065c12bc0197015d0065c1234019701df0065c0e6401970bf50065c143c019708210065c08240197038d05714026e04de009b81368026e031a009b849f8026e07fe009b84a58026e070a009b80908026e037a009b86dd8026e10fa009b849d8026e032e009b80fd8026e0376009b82dc8026e1666009b8597813da0023030d0008c12cc002302330008c10ac002304290008c0c8c0023026d0008c316c00230011004dc027401370697004dc29d401370723004dc18c4013706d9004dc0cd4013700ab004dc02b4013700a5004dc01fc013700b3004dc15f4013702dd004dc0b6c013701ed004dc07640137020f0640401fe08ae05a48008c0c34002303290008c09b400230c5b0008c2b14002301ed0008c076400230c810008c083c0023048f0008c0d6c002308bd0008c0b64002300af0008c18440f11000f81868003e0002000f801a8003e1b62000f81948003e04de000f86b08003e18b6000f82618003e0d86000f80ad8003e02ba000f82fc8003e0bee000f854f8003e062a000f84398003e18ea000f8007800460b920011843c80046199606488007c2b1c001f02d90007c1f24001f002b02e7400061b62000181188000604ca000181378000604da000186b08000618b6000186ee8000602be000180008003e029a000f81cf8003e000a000f8007800460fee00118505800460036001184c08004604e200118008801fe160e007f8386801fe1bb2007f8070801fe01de007f8010801fe076e007f81dc801fe06fe007f860e801fe0322007f81e0801fe17c2007f84ac801fe162a007f84dd801fe00ee007f83ce801fe0b12007f858b801fe113a007f84fc801fe1526007f80c2801fe075a0aa4803bc05bc16410021824b800860c32002186b08008602be002180a6800861302002183fb800860652002181188008604be002184d58008613d6002185ae80086084e002183b18008603de0b288008c003c002302650008c36c400230ddd0008c0004002300050008c0534002302310008c09bc0023026d0008c35840023041b0008c105c002300110010c008400ef0077003fc01fc01370c1d004dc064401370731004dc256417ed007f80b9801fe0fee007f80a6801fe1ac2007f80af801fe04de007f84d5801fe131e007f85e8801fe132a007f8398801fe09ae007f81d4801fe025a09fc803bc053400ef0265003bc001400ef07f7003bc2a5400ef0173003bc358400ef015f003bc260400ef001b003bc0e7c00ef0329003bc08c400ef0323003bc09bc00ef026d003bc316c00ef005f003bc030c00ef003d003bc0dfc00ef0c1d003bc064400ef03bd003bc2f8400ef04db003bc256400ef0b15003bc302400ef022b003bc26e400ef021f003bc2fdc00ef096f003bc088400ef023706a9400f602e6003d80af800f6029a003d84c0800f6000a003d83fb800f604de003d84d5800f613d6003d84c7800f617a2003d8128800f6132a003d852b800f609ae003d8122800f6025a003d84dc800f614ca003d81bb81fca0043041b0010c3774004300010010c05340043000f0010c099400430db10010c0014004307f70010c004400430a950010c17bc00430d610010c057c004309810010c006c00430a0b0010c0ca4004302310010c11c4004303230010c09bc0043026d0010c316c004304470010c213c00430abd0010c2b1c00430ac90010c2b14004306390010c0054004300f90010c03f4004300ff0010c017c00430021001ec26f4007b0191001ec256417ed002184a4800861ac2002180af80086029a002184c0800860036002185638008608360021820b8008604ca00218002800860fee00218137800861356002184f58008617a2002181ed80086091e00218398800860bee00218565800860d1a0021832b800860be20021816c800860c5a0bee800ac0354002b0545000ac1ee4002b0351000ac032c0f91) (ReplayFast.packedGroup 3 0x3fb007ac113c082500eb86b0803ae085600eb80de803ae085200eb811f803ae065200eb8118803ae064600eb8415803ae083a00eb8137803ae04da00eb862d803ae16a200eb848c803ae197600eb83af803ae0a2600eb865c803ae061a00eb806a803ae048200eb81ff803ae098600eb80c6803ae0ff600eb868c803ae00b200eb8031803ae00c200eb8061803ae01be00eb8076803ae1b4a00eb86db803ae01d600f5804e803d60b9200f583eb803d60e4600f5836c803d6043e00f5819a803d6015600f58242803d611ae00f58196803d6044200f581548114a01d7026f0075c09b401d7018d0075c0ffc01d702410075c0ca401d7082b0075c316c01d7063b0075c111c01d706350075c12ec01d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9980308026600c60099811f8026606520099862d80266061a009982e280266045e0099827b8026604560099834b8026610de0099804c803d60ad200f58222803d60de200f5809b803d6079a00f58212803d60d6a00f5810781c1201ab0429006ac0ca401ab0323006ac20ac01ab041d006ac316c01ab0dd9006ac035401eb00c3007ac1d5401eb) (ReplayFast.packedGroup 0 0x26608e200998223802660c32009982fa8026601da))))
def a4 : List (Nat × Nat) := [(0,0x357871412208003c810407c01d), (7,0x1abccb81c506002b813009104001e408201d), (8,0x2380f107303901c00de06803341940c8063830017c09f04c010403a019), (10,0x35785f81c008003f81e40c806002f013c07c037), (16,0x35885f02f00e006a03141820af04c824410808003c815008201d), (30,0xe285801f00f107003501900c1057827c13809904882000c2020), (59,0x3c41c80c105b82bc11c084), (63,0x7202d01580a803600f005c024006), (76,0x35785041e20ee07003781a80ae04f8238100079030015009a04502080fc03a019), (77,0x38a0ff078833c1980c905f02ec16e0ae056827c122084), (101,0x7141fe0f1066032417c0bb05b82a4122084), (106,0x32e87141c00cc064030015c09804001e408201d), (117,0x1bb4cba1c507003301800ae04f026012208003c810407e01d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d83eb80076043e001d819a80076014a001d82d580076103e001d865b800760446001d82ec80076003a00bf83a6802fe00fe00bf8209802fe089600bf83e5802fe016600bf8227802fe0d4e00bf8363802fe0a9e00bf86ea802fe069e064c804cc10ac0133004b004cc1744013307fb004cc09bc0133026d004cc063c01330401004cc0fdc01330243004cc003c01330d61004cc06f401330429004cc00040133023f004cc36c401330329004cc08c401330471004cc0c8c0133082b004cc107401330c5b004cc18ec013305f5004cc111c013306dd004cc18d4013304bb004cc0264017f08e1005fc24fc017f0059005fc018c017f0061005fc037c017f00bf006ac1d5401ab027d006ac104c01ab004d006ac014c01ab06f5006ac330c01ab0a5b006ac34b401ab0cf5006ac2cd401ab093b006ac122401ab0929006ac04f4127900bf849f802fe04ca00bf836b802fe064600bf862d802fe061a00bf8578802fe0af600bf8131802fe045600bf819b802fe088a00bf8290802fe036e00bf80cd800420133042b004cc20ac0133041d004cc09bc01330d61004cc316c01330513004cc32e401330d19004cc305401330893004cc0aac01330051015e4012e001e004b820f8012e1ac2004b82158012e037a004b82148012e0002004b811f8012e1b62004b81948012e08e2004b81918012e1056004b820e8012e04de004b81368012e044e004b862d8012e01d6004b80908012e01aa004b81ff8012e031a004b84a58012e127e004b804c8012e00b2004b81fd8012e0476004b82278012e0bda004b82098012e0eaa004b806c8012e01ce004b813a8012e0866004b815c8012e092e004b830c8012e0062004b82128012e143a004b83d48012e041e004b80ef8012e084e004b84f28012e009600bf807f80b1a0063009d0018c0c34006303290018c0c8c00630c5b0018c02b4006307230018c02fc006300bd0018c03bc006307890018c15ac006305750018c1b640063085d0018c00c408d500e7804e8039e065200e7862d8039e015600e780498039e0e4600e784fa8039e017a00e781118039e0b4e00e7810f813d201b3082b006cc107401b30329006cc0c8c01b30c5b006cc026401b303fb006cc113c01b30413006cc1d5401b3030d006cc17b401b30059006cc09bc01b3026d006cc36c401b3000f006cc035401b3018d006cc130c01b303ff006cc11c401b30001006cc03ac01b3042b006cc08fc01b30265006cc358401b3063b006cc111c01b3084f006cc0b3401b30707006cc1c0401b306dd006cc252401b300e9006cc03d401b302c9006cc1fc401b302d3006cc1ff401b3020f006cc0b4401b3035b006cc223401b3065f006cc17e401b3086f006cc188401b30dbb006cc17dc01b300d90073c039c01e300f10082c15dc0d2d00d980578036606b600d9819480366064600d9862d8036617ae00d9830880366093a00d983c48036601b206ec807ac08ec01eb042b007ac09bc01eb026d007ac063401eb093f007ac358401eb03ff007ac252c01eb0121007ac06f401eb082b007ac107401eb04af007ac03d4020b0dd70082c2794020b00ff0082c1464020b08fd0082c1c54020b01e5049d403fe129600ff83d4803fe03b600ff80d0803fe127600ff849a803fe037600ff81f6803fe07de07b4807ac130c01eb082b007ac107401eb0d61007ac026c01eb00cb04f2403a61b6200e98427803a6129200e98405803a608e200e98223803a6105600e9820e803a6089e00e98209803a60eaa00e98186803a6000200e9811f803a6065200e98118803a6064600e98137803a604da00e986b0803a618b600e98428803a60d6a00e982ff803a6199200e98107803a605a200e981ad803a60e7a00e98446803a6015e00e98310803a60bf200e986d9803a60bee00e98058803a60f1200e982b5803a60c2200e980738371a016300d90058c03a401630657045d40266085600998238802661b620099800080266001e009980758026604de009981368026601aa009980c680266127e009986b08026607fe009984a58026602420099820f80266037a0099821480266047e009981948026604ca0099841580266083a0099820c8026618b6009980308026600ce009980618026601da0099804c802c601ea00b18209802c6089e00b1837a802c6198600b1801a802c600a600b1807f802c6092200b18082802c600e600b08082c20ac020b041d0082c104c020b044f0082c09bc020b026d0082c0634020b04c30082c0ffc020b04190082c3584020b02830082c0a1c020b04330082c2524020b009b0082c032c020b0cc90082c125c020b027b0082c112c020b07cb0082c083c020b08730082c0a14020b04bd0082c02b410b900b18061802c604de00b18136802c6031a00b18261802c607fe00b1820f802c6085600b18214802c6015600b18049802c60c0200b182b8802c6177600b18529802c6013600b18065802c6199200b1805880416089a0105822580416041e0105861b81d4201ff0231007fc316c01ff009d007fc1a5c01ff0723007fc08ac01ff0335007fc02ac01ff00a5007fc122401ff0433007fc180c01ff013d049e403d6018600f58030803d6085600f58137803d604da00f580c6803d6127e00f58261803d6083e00f58214803d6065200f58118803d6064600f5862d803d60eaa00f586ed803d61ba200f58186803d6013a00f586f7803d60d2e00f58391803d60db200f58219803d6045600f5819a803d6014a00f58207803d6086e00f58244803d6033200f582f9803d607a201ba804cc09bc0133026d004cc06340133093f004cc3584013303ff004cc252c013304c3004cc090401330121004cc00040133023f004cc36c401330329004cc11c401330265004cc20ac0133041d004cc10640133063b004cc111c013306dd004cc18d401330619004cc026401eb0755007ac09f401eb0413007ac00d401eb0053007ac1bd401eb0cc3007ac109c01eb009b007ac032c01eb0cc9007ac113401eb044b007ac083c186d) (ReplayFast.packedGroup 3 0xb382ec802ce044600b3827a802ce02ba00b38059802fe089e00bf8209802fe0bee00bf82fc802fe1bb60cc68059c08cc0167023f0059c316c0167004d0059c0124016700530059c01fc016702490059c02cc017f093d005fc15f4017f013d005fc0f4c017f06f3005fc0b5c017f0973016a400760856001d82e8800760ff6001d81378007604da001d80c7800760802001d8121800760852001d8194800760462001d8191800761056001d820e800760832001d86b08007618b6001d85a8800760a26001d865c800760966001d868c80076182a001d818680076013a001d802c8007600c6001d80308007600d2001d80618007601be001d86d2800760b92001d834b800760db2001d83918007614ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa581378029604da00a580c780296127e00a58119802960ba200a583fd80296080200a581fb802961ac200a580de80296085200a5811f80296046200a5841580296083a00a5818680296013a00a586d2802960b9200a5834b802960db200a583918029614ea00a5810f80296045600a5819a80296015a00a58052802ce0b5600b38244802ce045e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa5819180296009600a586d880296000200a5800780296013200a5800e8029611c200a5802c8029601be00a580618029600d200a580338029600c200a58031802960856) (ReplayFast.packedGroup 0 0xa5862d802960652))))))
def a5 : List (Nat × Nat) := [(14,0x197438a0e0066830015c09e04c0244100079030810407e01d), (24,0x10007d03c818409e04c022810406202200e8064024010), (37,0x1abc38a0cc06002b813009104001e408201d), (76,0x1abc38a0c0057026012208003c818008201d), (82,0x1abc38a0c0057026012208003c810403a019), (88,0x3ab1c0c23a0e404001f40f206402d813406e029), (115,0x6802c012208e04001e40c204f026810403a019), (122,0x18d438a0f807003301920c005f02ec16e0ae04f8244082031), (127,0x32f18d41fa0f107203781a00cf064831417c0bb05802b411c03a)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b820d8012e061a004b86428012e009600958121802560ba2009580c78025619f60095804c80256014a0095804e80256084e0095830c80256092e0095836e802560c6a009585b080256012a00ab82e3802ae04e200ab8434802ae0c4e00ab8545802ae0d1600ab8115802ae155600ab8484802ae113605168025c00040097075f0025c106c0097082b0025c1074009709190025c2d440097000f0025c2bfc0097023f0025c36c4009703290025c09bc0097026d0025c35840097025f0025c012c015700ab0056c0edc015b03b90056c276c015b018d0056c1b34015b04610056c2b4c015b07630056c2c34015b09470539402ae0ebe00ab820d802ae083e00ab8415802ae083a00ab848c802ae074200ab85a8802ae072e00ab857f802ae047e00ab8118802ae18b600ab867d802ae013200ab8052802ae084e00ab830c802ae092e00ab8380802ae0dba00ab8221802ae086600ab8434802ae0dc200ab8533802ae197e075a8052c084c014b094705514026608e20099812f80266088e00998427802660976009984a68026614b6009984a382a8a00970d610025c057c009703230025c09bc0097026d0025c097c009701bd0025c09c400970de90025c252c00970b610025c1c340097042d0025c125c0097063b0025c1d8c009705fb0025c1864009704df0025c1374009704270025c096c009702590025c29040097093302124003e0002000f811f8003e1b62000f81948003e0462000f82388003e0646000f84158003e083a000f86b08003e18b6000f82148003e0856000f80de8003e001e004b800e8012e0836004b80268012e16a2004b848c8012e1976004b8025802660966009981c2802660486009982e8802660ff60099803980266084e0099830c80266092e00998223802660dba0099831a80266017e009980618026600b20099811d8026608ce0099808d80266022a009984f280266110a07f28039c09bc00e7026d0039c063c00e705d10039c100400e703f70039c0e1400e7039b0039c12cc00e706ff0039c34b400e70d250039c23c400e703710204401361ac2004d821580136037a004d811f801361056004d820e8013604de004d80a08013616e6004d8090801360a5a004d837e8355a009700010025c003c0097001d0025c106c00970d610025c10ac009701bd0025c10a40097023f0025c36c4009703290025c08c4009703230025c20ac0097041d0025c09bc0097026d0025c316c00970b510025c246400970cbb0025c12bc0097004d0025c252c0097004b0039c2c2400e7037f0039c063400e703bd0039c1b3400e707fb0039c376400e704970039c030c00e706190039c016400e704270039c08ec00e704670039c01c400e709e50039c132c00e70b770039c0dd400e703770039c24ec00e70209037d401c60736007185f1801c6100600718088801c6026204ea8026c10ac009b04290026c0ca4009b03230026c09bc009b0c5b0026c0ffc009b078d0026c3764009b04970026c030c009b06190026c0164009b04270026c08ec009b01ed03754012e08e2004b86d88012e0002004b80078012e0096004d841580136083a004d865d801361232004d85a880136003a004d820d801361ac2004d821580136037a004d821480136047e004d8194801360462004d81918013604ca004d862d801361296004d8026801c600b2007181fd801c6047600718227801c60826007183a6801c618fa00718038801ce0986007383fd801ce08ce00738111801ce1a56007386eb801ce0cfe00738167801ce13ca007383d0801ce015600738049801ce1ade08448038c08ec00e303850038c0e6c00e304b30038c0c8c00e302650038c20ac00e3041d0038c09bc00e3026d0038c358400e30c5b0038c2c1c00e3070d0038c376400e303b50038c125c00e300e10038c370c00e306190038c279400e304270038c2f1c00e306ff0038c332400e302590038c17a400e3020f0038c1c3c0849004d8238801361b62004d800080136001e004d8025801361056004d820e8013616a2004d848c80136070a004d81cd801360966004d865d80136003a004d820d80136083e004d8215801360852004d811f801360646004d8132801361ac2004d862d801360186004d86ec80136009a00718219801c6092e0071830c801c6084e0071837f801c619920071849e801c6041e00718126801c6084a00718056801c6112a007183bf81c8a009b042b0026c130c009b07fb0026c030c009b082b0026c1074009b09190026c2d44009b001d0026c106c009b041f0026c3584009b01bd0026c10a4009b023f0026c0ca4009b02310026c1064009b026f0026c09b4009b0c5b0026c01cc009b00ab0026c024c009b0d2f0026c1804009b0bbb0026c294c009b074d0026c34ac009b00cb0026c3324009b060b0026c1f14009b044b0026c119c009b020f0026c1864009b0c370026c056c196d004b84158012e083a004b865d8012e1232004b85a88012e003a004b820d8012e083e004b86b08012e0856004b80de8012e047e004b81948012e0462004b81918012e18b6004b831d8012e088e004b83c68012e0dee004b83668012e0866004b825d8012e0c32004b83fd8012e14b6004b86958012e1992004b82338012e041e004b811d8012e02b6004b82128012e00b2004b865a8012e015e004b80768012e018e085c800ec08fc003b075f000ec2dcc0d7d000f86b08003e0856000f80de8003e0852000f80008003e047e000f86d88003e0652000f81188003e0646000f84158003e083a000f81378003e04da000f862d8003e001e001d8025800760486001d81fb800760802001d82e880076031e001d84a5800760ff6001d804c80076003a004d847080136127e004d802c801360186004d8052801360eaa004d820980136089e004d837a801361986004d8026801c600a600718576801c6037600718059801c6050200718038802fe04da00bf8434802fe0d960dd48059c24fc01670cf50059c24ec01670b350059c24a4016704890059c04f41279) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x41f006ac2d1401ab0aff006ac057c01ab082b006ac09bc01ab00af006ac2ce401ab0427006ac1ffc01ab099b006ac186401ab00e7006ac125c086500af8109802be128e00af84a182c12015b04470056c2af4015b0a5b025d402ae072e00ab80af802ae074200ab81c2802ae171e00ab867d802ae042e00ab84c2833ca012b026f004ac09b4012b0d61004ac1bf4012b06f9004ac2144012b0cf3004ac130c012b0193055d4012e0002004b80078012e15fe004b86b08012e02be004b811f8012e1b62004b81188012e08e2004b83178012e0646004b84158012e083a004b81378012e04da004b862d8012e16a2004b848c8012e0ebe004b865c8012e0966004b81cb8012e095e004b81d08012e070a) (ReplayFast.packedGroup 2 0x6cc1ffc01b30397006cc050c01b30a4f006cc2a4c10e100d5804a80356168a00d5811f8035604ca00d58415803561ac200d5805580356198200d5866180356082600d583aa8035601aa00d981ff803660f1a00d984e882b4a01ab0d61006ac099401ab023f006ac025401ab00ab006ac330401ab))))
def a6 : List (Nat × Nat) := [(7,0x6af0e2830015c09104001e408201d), (14,0x18d01800ae04c824408203f), (37,0xd5e1c5057027813009104001e408201d), (38,0xe2830015c09f04c824408203f), (56,0x3c41b00cf05b82c015a09904a024411c08d), (57,0x38a0ff068033c19a0be05d82dc13208e), (74,0x1c5066030416c0ae04f824408203f), (76,0x35783c41c80e006f03501820be05d82dc0fc060), (82,0xff07883901bc0d406082f81760b7), (85,0x38a0f807883501820be05d82dc13e091), (86,0x37683c41c00c104f82440fc060), (87,0x7f83c41c80d406082f816e09f), (89,0x3fc1c80e006a033c1900c706002f81760b704f8270130020), (95,0xd5e65d0e285801fc08003c81840a804f026012404001d), (106,0x7141c00d4066030415c09f04c0244100079030810407e01d), (108,0x1e20e006a83381820bb05b827c122084)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8137800360a4a000d82918003603da000d82df8003603aa000d80b580036147a000d828180036001a000f81da8003e0042000f85b88003e143a000e8010c35840043042b0010c07b40043026f0010c06f400430a3d0010c16fc004303b50010c16ec004307fb0010c0754004305030010c12bc004303230010c09940043082b0010c09b400430c5b0010c08ec0043015b0010c017400430ce30010c003c004300210085c34040217012b00824008603aa0021849e800860b26002180108042e032e010b81e8806ea020b01d50082c0714020b01950082c07e4020b03cd0082c166c020b0bdf0082c15940fe5002181d38008612820021849e800860e7e0021828280086070e002182e682622001f01d50007c07b4001f097b0007c0eec001f0a310007c1a640d29000d8292800361ac2000d82158003603da000d8135800360a46000d80b58003603aa000d82818003604de000d80de80036147a000d82df8003604ca000d826180036153a000d85d780036001a000f80928003e1422000f826e8003e07c2000f849d8003e0b26000f80f08003e077604048006c09ac001b042b0006c1494001b01d50006c3584001b01bd0006c09bc001b05bf0006c07b4001b05230006c05ac001b05030006c0994001b04c30006c2a74001b051d0006c28f4001b04af0006c28d4001b03230006c09b4001b0c5b0006c1b0c001b023b0006c0574001b005d0006c338c001b041b0006c1c34001b04970006c1864001b0a230006c2504001b03cb0006c07e4001b01bb0006c24ec001b04cf0006c0fac0d29000181188000608e2000181328000604de00018136800061ac20001812f8000618b6000186d8800060002000d811f80036001e000d80ac800361416000d80068008600960021857f8008616160021800d8008604e2002180a680086073e002183fb8008613020021807380086152a002180828008619a20021838680086160e002186ec80086092e002183b18008601c200218077800860c32002182bf800860042010b82138042e075a010b80c882a9a020b07f70082c0534020b0a950082c0564020b09810082c0e7c020b026f0082c12bc020b0afb0082c293c020b0a510082c2664020b0a930082c0d8c020b01550082c26ac020b0d5504f84039e161600e783fb8039e003600e786b08039e02b200e7811f8039e04de00e7812f8039e01ce010585908041601e2010586678041603de010581098127a01e30d610078c1fdc01e30b210078c0f5401e301590078c12bc01e303a10078c280c01e30ac3041a4039e15fe00e7811f8039e105600e785818039e0ec200e781d08039e083600e780c58039e0ec6070c8025c3584009701590025c08fc0097082b0025c09bc0097042b0025c06f4009701230025c07c4009704070025c12e4009706c30025c2094009707af0025c25bc009709710025c05041605000d86b08003602b2000d811f800360462000d83178003604ca000d81378003604da000d80258003615fe000d8585800360036000d83fb80036001a00e780a18039e015a00e780758039e01ce00f18259803c617a600f18590803c6032200f184f5803c6164e00f18055803c6111e00f18128803c6128600f18255803c619b200f18345803c6160200f184f1803c6082e00f18111803c6048a00f18209803c60cc207548073c358401cf0b0b0073c03ac01cf01430073c1fdc01cf01590073c08fc01cf02310073c03a401cd00eb80ac803ae080200eb80df8237201d3026f0074c09b401d303b70074c064401d309590074c122c01d304030074c25bc01d308f7046c4039e028600e7800d8039e161600e7857f8039e047e00e781188039e04de00e786b08039e18b600e781da8039e13d600e78073803a619ae00e980f782b3201cf026f0073c0ed401cf01430073c1fdc01cf0a0b0073c09b401cf04af0073c2bec01cf097f0073c338401cf02510073c109c01cf068b0073c186401cf04970073c1e3401cf041b0073c105c01cf04130073c17e401cf07550073c1ec401cf05c7016e400360096000d8585800360fee000d811f800360462000d84158003604de000d8136800361ac2000d8073800361642000d8200800360322000d81ee8003607be000d82c38003607ea000d84ff80036001a0ccc8073c012c01cf0b0b0073c1fdc01cf0d610073c056401cf023f0073c20ac01cf041d0073c2c0c01cf07610073c106c01cf004f0073c003401cf04010073c256412dd004f820c8013e082a004f83aa8013e0d12004f82098013e009e04508025c282c00970d610025c05640097023f0025c08c40097026f0025c09b400970c5b0025c10ac009701bd0025c048c009701f10025c101c009704b90025c1b0c009708250025c1ebc009709710025c255c00970d3b0025c144c009709690025c2ba400970cd10025c07640097093f0025c334c0097018f0025c063400970cd50025c34e4009700c306ec4003e0002000f86d88003e04ca000f86b08003e001e004b80af8012e009600e780a68039e000a00e7806a8039e0ffe00e7854a8039e10660094806ac0e7c01ab014d006ac2bfc01ab0d61006ac057c01ab023f006ac20ac01ab041d006ac09bc01ab025f006ac2d4401ab0919006ac1d7c01ab04af006ac0e8401ab0385006ac106c01ab018b006ac1d8c01ab078d006ac1b3401ab0837006ac26ac01ab099b006ac337c01ab0511006ac0dec01ab037900b44012e0002004b80078012e15fe004b86b08012e02be004b811f8012e1b62004b82388012e1056004b820e8012e04de004b81368012e009600d585a280356028600d5813880356015a00d5806a8039e048600e781fb8039e0ba200e780df8039e031e00e7855f8039e102200e7836a8039e13c600e786ab8039e11a200e784e28039e096600e781cb8039e15fa0160806ac09b401ab026f006ac2d1401ab0271006ac20ac01ab0d61006ac025401ab00d50073c2c2401cf018d0073c036401cf0cc10073c330c01cf06cd0073c104c01cf09d10073c2b4c0ea9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x265001fc0004007f042b001fc0084007f0619001fc125c007f026b001fc3584007f094b001fc16ec007f0241001fc254c007f000f001fc1fec007f01bd001fc28d4007f0329001fc08c4007f0471001fc18bc007f0323001fc20ac007f041d001fc09bc007f026d001fc316c007f04af001fc3324007f0a25001fc35e4007f0a29001fc2874007f09e5001fc04ac007f005d001fc018c007f0067001fc338c007f041b001fc18d4007f06dd001fc007c007f0195001fc177c007f0a87001fc029c007f0259001fc28fc007f0755001fc28ec0d1d001f81d38007e12a6001f84a08007e127a001f828e8007e0bb6001f81038007e033e001f81c38007e1362001f81e8806ea001f042b0007c0004001f0a350007c0ca4001f02310007c11c4001f062f0007c0994001f026f0007c09b4001f0c5b0007c2c24001f01930007c003c003f0021000fc1864003f0497000fc1bdc003f041b000fc17c4003f0417000fc17b4003f05ef000fc104c003f0d59000fc2434003f0317000fc1d54003f074d000fc2734003f001f001fc00fc0217066906324008617460021813580086084e0021843d8288a001f026d0007c09bc001f01930007c2c24001f042b0007c28d4001f026b0007c0c8c001f02650007c3584001f0c5b0007c12bc001f0cc90007c286c001f0a250007c1864001f0d790007c125c001f06f70007c106c001f09170007c338c00b9000d86b0800360856000d80de80036146a000d81358003604ca) (ReplayFast.packedGroup 0 0x7f))))
def a7 : List (Nat × Nat) := [(0,0x1abc38a09104001e408201d), (6,0x7141c20cc06002fc16c0ae04f026012208103c810407c03c), (7,0x1abc38a0e106002f816c0ae04f026012208503c810407c01d), (15,0x32f18d42000fd07703841ac0d4068033c1920c505f02ec11c03a), (16,0x3b583e01c80d406782f8102041), (31,0xd5e1c507203841a80c906002f81760b6057027813009103c810407c01d), (37,0x7141800af04c824408203f), (39,0x18d816c09e04c010407e018), (106,0x1c506082b813c099048821008203f), (115,0x38a0cc06082e015e0a004f024408203f), (116,0x1c5078835417c0b605802bc14009f04e026011c084), (117,0xe283c419a0c1057827c122084), (120,0x7141820be05d82e016e0af0500244108041), (130,0x3fc1ee0e4070835c1a80d0067832416c0ae0540238110084)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3850093c04ac024b01250093c081c024f02050093c2ec4024f093d0093c24ec024f01950093c076c09d9012581d38049612a6012584a580496023e012581dd80496038a012580ca8049609da012580dd8049603b6012582e6804961276012580b3804960362058c808fc0e9c023f0953008fc2504023f093d008fc1474023f019f008fc06ec023f05cd008fc0f4402cd011581918045618b6011581948045600ba0115820b804560826011582fc804560e9a011584e68361a0027026f0009c0ed4002707fb0009c254c0027094b0009c06f4002707990009c004c022b0d01008ac2874022b01ff008ac07f4022b012b008ac2ec4022b093d008ac24ec022b0195008ac076c09d9001384a98004e12f6001384588004e079e001380cf806ea001f042b0007c0004001f0a350007c2e8c001f04710007c18bc001f03230007c0994001f082b0007c1074001f026f0007c3584001f0c5b0007c086c001f04c30007c003c00270a1b0009c289400270b0d0009c1864002708cf0009c35e400270b950009c125c0027070d0009c1b3c0027041b0009c10ec00270b970009c11b40bd9000f82158003e12a6000f86b08003e1296000f80068003e037a000f80008003e146a000f81358003e0652000f81188003e0646000f84158003e083a000f81378003e18b6000f86b18003e0f32000f80078004e044a00138009804561af2011580ff8045603fa0115849e804561276011581248045604ae0115808f8045614220115860f8045604b6011584f28045600ba011580348045600de0115808a80496083601258368804960f7a0125818d82802023f0225008fc3584023f042b008fc06f4023f0329008fc08c4023f082b008fc1074023f0c5b008fc08ec023f015d008fc0494023f005d008fc147c023f0063008fc093c023f0115008fc106c023f05f1008fc105c023f041303e64045600ca0115820c804561ae2011583a68045607e601158209804560896011583e5804561b46044e8009c09bc002703690009c130c0027021b0009c35840027042b0009c06f4002700010009c040400270a350009c09ac002703290009c0c8c002702650009c09b400270c5b0009c288c0027073b0009c2e2c002706190009c125c0027070d0009c106c002705f10009c105c002705ed0009c104c002707810009c1d34002709cd0009c1c8400270013008ac2e5c022b0cad008ac056c022b0a37008ac0174022b0a11008ac0e24022b071b008ac0fa41709000f81b08003e1ac2000f82158003e1296000f80de8003e0002000f80808003e0652000f81918003e04ca000f81378003e18b6000f83618003e0476000f802e8003e00d6000f80078045603fe011580fe80456127a0115822f804561276011580cd806ea001f04c30007c086c001f0a350007c11c4001f0a230007c1cec001f06190007c233c001f04970007c186c001f070d0007c106c001f05f10007c17b4001f07810681400360856000d8000800360206000d81358003608e2000d83178003604ca000d81378003604da000d86b080036001a000f82008003e031e000f800780456143e01158223804560c3201158511804560042011585d48045602d605228007c10ac001f05d10007c1fec001f0d610007c1004001f094b0007c09bc001f026d0007c063c001f03f70007c06f4001f0ba30007c09ac001f025f0007c254c001f000f008ac00fc022b0aeb008ac2894022b0925008ac15b4022b015d05ce400fe0a4a003f8291800fe02d605028007c254c001f0a9d0007c1474001f01b30007c259c001f03cb00dd400361ac2000d821580036037a000d8000800360206000d851a800361746000d8135800360652000d8238800360646000d81328003604de000d81368003618b6000d80068003e142e000f850f8003e088e000f84278003e187e000f830c8003e1292000f85118003e1732000f8007800fe10f6003f8584800fe031a003f81df800fe0782003f833d800fe0d9a003f83fd800fe158e003f82c1800fe18ee003f820d800fe122e003f80ae800fe180a005c8007c3584001f042b0007c09bc001f0b990007c07b4001f02310007c144c001f03290007c20ac001f041d0007c1064001f026d0007c316c001f05230007c05ac001f05b70007c3464001f005d0007c01a4001f0d170007c106c001f041f0007c1c34001f06f70007c1b74001f04330007c16ec001f0a1d0007c2eac001f0d410007c1e5c001f025b0007c1f2c001f000302a4400361ac2000d821580036037a000d800080036146a000d8135800360652000d8238800360c5e000d81918003604ca000d81378003618b6000d80068003e001e003f808a800fe007e011f81ff8047e07b2011f81ed8047e0b82011f851e8047e0d2a011f811d8047e02ba011f812e8047e1436011f802e8047e123a011f830c8047e0836011f824b81c32022b042b008ac0c8c022b0265008ac09bc022b026d008ac3584022b0c5b008ac091c022b05bf008ac0634022b0a1b008ac2894022b0619008ac35e4022b0497008ac1b34022b0a4d008ac106c022b0917008ac33f400b9003f86b0800fe0856003f84a5800fe0652003f8000800fe001a003f8007800fe0ff6003f80de800fe146a003f85d1800fe04d6003f8118800fe08e2003f8317800fe0646003f8132800fe1056003f820e800fe04de003f862d800fe12a6003f8010800fe076a003f830c800fe119e003f8120800fe0b76003f8211800fe092e003f801f80456021601158512804561af2011584f28045600ba0115867f8045600c6011580358045600de01158601804560c6a01158465804560dba0115808a8047e0bbe011f80538047e002e011f860381f32022b0069008ac20ac022b041d008ac2794022b0329008ac1064022b026f008ac2504022b0445008ac1474022b01a5008ac13c4022b01e1008ac10bc022b0115008fc1d54023f0a6304904045600c60115862d80456115a0115864b80aba021709530085c24b40217087b0085c239c0217097b0085c0f3c0375) (ReplayFast.packedGroup 3 0xd610093c10ac024f01bd0093c0004024f026b0093c0994024f026f0093c04b4024f01270098c0ffc026303d90098c0f6c026305c10098c1a540263023b0098c056c02630a1b0098c1454026301150098c18640263041b0098c125c0e19012d86b0804b60856012d80de804b60002012d8238804b60c5e012d8132804b604de012d8136804b60b7e012d80c6804b61436012d8512804b60a2a012d830c804b61af2012d824b804b60e1a012d820d804b6122e01148093c0034024f0d610093c10ac024f01bd0093c0004024f026b0093c08c4024f04710093c18bc024f02650093c09bc024f000f0093c1fec024f03b50093c004c024f0a250093c1454024f0d790093c25e4024f0a1d0093c12bc024f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x93d009ec1474027b04c9009ec092c027b019f009ec0784027b01bb009ec24ec027b042f009ec06bc027b07f3009ec054c027b0565009ec08ac027b0697009ec1d54027b0a630490404c6082e01318209804c60eaa013186c281d32025b041b0096c17c4025b04170096c17b4025b0d730096c104c0e990125813780496095e012581c280492024f) (ReplayFast.packedGroup 1 0x27b0a1d009ec08ec027b0953009ec252c027b0329009ec20ac027b041d009ec1064027b026f009ec2504027b))))
def a8 : List (Nat × Nat) := [(6,0x35787141800b6057027813009103c810407c01d), (7,0x35787141c80e106a03301800ae04f026012208503c810407c01d), (9,0xe284001fe0f107203841a80cf06602dc122084), (31,0x10007b03b81bc0c005f82d815c09e), (133,0x8003fc1dc0e407083501a00cf066032417c08e), (138,0xed46af31a07141e20e106803001760ae056027813007902080f806001d), (143,0x10007e83e81dc0e106b03501a00cf06483141760b205702b011c03a), (146,0x38a10007e83c41c80e106a034019e0c905d82dc15c0ac04f027011c088), (147,0xd5e1c507083301800bf057027813009103c810407c01d), (150,0x65c0e2850419e0ba057027809e03e01e00c004001d), (152,0xc6811c067830015c0ac04f026009e04101f00c003a004), (158,0x3a01c5c38a12c08c04001fa0fa07883901c20d606a034019e0c905b82b81580a804c0238110084026810407601d)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd821580036037a000d80068018e001e0063850f8018e088e0063861f8018e03da006380ec8018e0c32006385118018e00c60125811f8049600420125844b81bf200c70d610031c10ac00c700010031c09ac00c7026f0031c099400c704710031c040c00c702310031c003400c7000f0031c111c00c706190031c288c00c70b990031c287c00c70a170031c28d400c703290031c0c8c00c7026d0031c316c00c700630092c2c24024b018f0092c0efc024b03c10092c1b34024b05830092c245c024b005d0092c01ac1801006386b08018e0856006380008018e04d6006381378018e04ca006382388018e0206006381188018e001a006380078018e088e0063830c8018e1446006385cc8018e143e006380ec8018e03da006385d18018e037a0063861f8018e142e0063851a8018e0652006381918018e10560063820e8018e18b60063864a8018e0042006380be8018e00c60125836b80496024a012b8121804ae11c2012b80f3804ae10da012b85d4804ae00ba012b824d804ae04b2012b8267804ae03fe012b8030804ae00ce012b8035804ae147e012b81f1804ae127a012b8601804ae0eaa012b83f6804ae0c6a012b8186804ae0456057a8031c358400c7042b0031c09bc00c70b990031c213c00c709490031c11c400c704470031c0ca400c7082b0031c107400c70c5b0031c090400c704c30031c16ec00c70a1d0031c279400c707970031c017400c700630095c01a40257006b0095c01bc02570c030095c1c1c025707010095c18d402570c050095c000c025704490095c302c025707550095c2de40257030d0095c2cfc1b71012584278049612920125823880496088e012581948049604de0125862d804960e1a012581da80496158e012585ea80496094e0125820d80496122e0125833e804960bda0125802e804960eee0b868007c0484001f01bd0007c09bc001f07ab0007c0514001f07690007c075c001f0d750007c14b4001f0d110007c362c001f04fd0007c20a4001f03c70007c0d8c001f04d50007c12ac001f03750272400361ac2000d821580036037a000d8000800360206000d85d18003604d6000d81188003608e2000d83178003604ca000d841580036083a000d80068003e047e000f85a88003e1232000f83af8003e0836000f800780496142e0125861f804960d9a0bbc8007c3584001f01bd0007c09ac001f026f0007c050c001f0d630007c286c001f0a250007c1864001f0d790007c125c001f078d0007c1c34001f06cd0007c1bdc001f0a1d0007c25e4001f07fb0007c04ac0249000d8215800360002000d808180036146a000d8135800360652000d81188003608e2000d8317800360646000d8132800361056000d81378003604da000d86b08003618b6000d80068003e001e015382008054e031e015384a58054e0b5e015380a18054e142e0153850f8054e088e015384278054e0a26015384a28054e18c2015383cc8054e0c32015384a48054e1a32015380938054e04ce015385118054e00ba015383838054e0e020153836e8054e03fe015380fe8054e00c6015380378054e087a0153821a8054e1a82015380988054e0862015382f28054e0892015385318054e002e04a280a1c35840287040100a1c252c0287026f00a1c09b40287018f00a1c1744028703f700a1c06f40287026b00a1c254c0287011500a1c358c0287079900a1c04a4028703bb00a1c04f40287058b00a1c079c0287086d00a1c28540287049b05ce404f61296013d81eb804f603c6013d834a804f6093604ce8094c259c025304fd028e4049e0856012781948049e18b60127848b8049e025a005c808ac3584022b0401008ac252c022b026f008ac09b4022b018f008ac1744022b01bd008ac2e8c022b026b008ac097c022b0a25008ac2494022b056d008ac05741739000f80068003e1ac2000f82158003e037a000f80008003e0206000f851a8003e1746000f81358003e0652000f81188003e08e2000f81918003e04ca000f81378003e18b6000f800780456142e0115850f80456088e0115861f804560a260115830c804561446011585cc80456022a012781df8049e0782012783668049e0b060127848b8049e025a005c808ac3584022b042b008ac09bc022b0b99008ac07b4022b0329008ac08c4022b082b008ac1074022b0419008ac316c022b0945008ac3184022b0d19008ac1e64022b005d008ac07f4022b0069008ac04b4022b093b008ac107c022b070d008ac1b74022b0d41008ac2fcc022b0433008ac3044022b000302264003e1ac2000f82158003e037a000f80008003e146a000f85d18003e04d6000f81918003e04ca000f84158003e083a000f81378003e18b6000f808a8003e001e0127812a8049e07fe012781ec8049e07b6012782e08049e147a0127834a8049e02b60127812e8049e1436012785868049e0c320127824b8049e0f1a012785268049e172a0b96808ac3584022b042b008ac06f4022b0001008ac28d4022b0329008ac11c4022b062f008ac0c8c022b0265008ac09bc022b026d008ac316c022b05bf008ac0634022b0a1b008ac2894022b0619008ac35e4022b0497008ac1c34022b041b008ac245c022b01150093c04b400b9000f86b08003e0856000f84a58003e024e000f80068003e037a000f80008003e146a000f81358003e0652000f81188003e08e2000f83178003e0646000f81328003e1056000f820e8003e0832000f81378003e18b6000f83fe8003e12a6000f80108003e001e01298512804a60c3201298467804a60ff6012981da804a61af2012984bc804a6143a0129824b804a60482012982dd804a6025601298094804f60476013d802e804f600c6013d8030804f600d2013d8092804f6025a013d8465804f60e02013d836e804f60c6a013d821a804f60262013d8224804f6014e013d82ef804f60872013d809e8050e0406014381e78050e07a6014382cc8050e0fd601ba8053c08c4014f0c5b0053c029c0287001700a1c1f34028706df00a1c000c0899) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8cf00a9c348402a7032900a9c20ac02a7041d00a9c106402a70c5b00a9c018c02a7041b00a9c232c02a7070100a9c1b7402a7012b00a9c104c02a7044b00a9c113402a7044f00a9c114402a7015300aac1f6c02ab097700aac29b402ab098d00aac0e1c13110153812e8054e04b6015381f38054e085e0153801581aa2025706190095c3584025701c30095c316c0257074d0095c27340257098305194049602a2012582da804960386012580af804961b3e012582468049608fe04e08031c08c400c704170031c17b400c70a6b0031c104c00c702f10031c1d5400c7074d0031c273400c700090031c2efc1181000d8000800360206000d85d18003604d6000d81188003608e2000d8132800361ac2) (ReplayFast.packedGroup 2 0xa9c358402a7026f00a9c08c402a7026d00a9c09c402a7015f00a9c070c02a7098b00a9c054402a70daf00a9c33c402a70a1300a9c16d402a70b9300a9c049402a70a2700a9c0ed402a70b9100a9c217c02a70b8300a9c093c02a70a2b00a9c097402a7025100a9c186402a7049700a9c0eb402a7))))
def a9 : List (Nat × Nat) := [(6,0x6af0e2830015c09804881e408201d), (7,0x38a10007c03c41c20cf04f8270130091), (49,0xed46af31a02d815c09e04c01b80bc05c027811407c03c01c00c004001d), (83,0xbf411c056027813005b026810407601d), (138,0xe7e1c507f03e01c20cf0668244102041), (146,0x3c41c80e106a033018a0c105602a4138091), (147,0x32e07141800ba05702b013c04f02080f807001d), (148,0x2000f807083781ac0d40680334190098), (149,0xed46af2e804001fa0e106f83501920a004f02440a804f02080f803a004), (158,0x4001fe0f807883ac1c80e1068033c19a0c8), (161,0x1cfc38a0f8070833c19a0b704c0244102041), (169,0xed46af0e284001fa0e106082d815c098048813c08203e01d00e006001d)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4781378011e04e2004786b08011e02be004781358011e0386004782da8011e1b5e004784c58011e144a004786788011e1426004786a3827b2001b00030006c0004001b01030006c2e8c001b026b0006c11c4001b02650006c20ac001b041d0006c09bc001b0d610006c10ac001b01bd0006c0034008f0a1f0023c111c008f0c3f0023c1864008f0a230023c011c00af023f002bc013400af0919002bc008400af020102db4011e1ac2004782158011e0002004781358011e04de004781328011e08e2004780818011e001a004782238011e0c32004785118011e17320047850f8011e142e0047851a8011e0652004781918011e04da0047862d8011e008e005785848015e031e005781df8015e0782005783668015e0b060057848b8015e18020057803580172008f0d610023c10ac008f00010023c09ac008f026f0023c0994008f04710023c040c008f000d0023c111c008f06190023c288c008f0b990023c213c008f09490023c287c008f01ed0023c2e8c008f01bd0023c30fc008f0a170023c000c008f0a350023c0ca4008f02310023c0c8c008f082b0023c1074008f0c5b0023c2514008f00210023c011c00af0141002bc048400af0c95002bc05f400af0c4f002bc346400af09a3002bc14b400af005d002bc1e5c00af006b002bc01b400af0c13002bc300c00af0b79002bc1c1c00af0701002bc305c00af0c05002bc24f400af0449002bc07fc00af05cb002bc271c00af04c7002bc121c00af05ff002bc243c00af026302ea4011e04ca004780008011e0856004782388011e0206004780068011e088e0047830c8011e04d6004786b08011e1746004780de8011e187e004780108011e143e004784a28011e04de004785118011e1732004784278011e1292004780f68011e142e004780018011e146a004781948011e0462004781918011e00ae004780238018e0ba2006380f38018e10da006385d48018e0ff60063824d8018e099e006380b58018e03fe006380fe8018e11d2006381f18018e07ca006382918018e0b1e0063849e8018e0b32006383f48018e02660063844f8018e035a006380888018e09a607f2802bc358400af042b002bc09bc00af0b99002bc07b400af0329002bc08c400af0323002bc20ac00af041d002bc106400af0c5b002bc090400af04c3002bc16ec00af0a1d002bc279400af0797002bc017400af0067002bc01a400af00570031c1b7400c706350031c350400c704130031c112c00c707cb0031c248400c7044f0031c21cc00c7002b04664015e06460057862d8015e0652005784158015e083a005784f28015e00ba005780338015e08560057820d8015e024e0057820b8015e0bda005786308015e0bee005782f78015e0f4e0c048023c316c008f0ac90023c1c34008f041b0023c245c008f04170023c0174008f0413069a400361ac2000d821580036037a000d8001800360002000d808080036146a000d8135800360462000d8238800360c5e000d81918003604ca000d81378003618b6000d869e800361a86000d80a78003618b2000d862a8003612a6000d85b6800360836000d86178003616d2000d820b800360bda000d800e800360c32000d8512800360e76000d8209800360f02000d824b800361b02000d84e680036149a000d811282e5a000700010001c040c000701010001c28d400070ba30001c09ac000704710001c09940007082b0001c10740007026f0001c09b400070d610001c316c0007000d0001c015c000700550001c000c008f0a170023c287c008f04470023c02b4008f06770023c1864008f0a230023c011c00c702470031c2c2400c7018f0031c063400c703bf0031c0f0400c706cd0031c2f5400c70a4d0031c2d3c00c7041b0031c2e5400c70c010031c105c00c700390031c104c0075004784278011e1292004782388011e088e0047833b8011e04da004781378011e04e2004786b08011e02be004781188011e10560047820e8011e18b6004785878011e128e004785158011e002e004780df8011e1336004785638011e1592004785ea8011e0e1a004785268011e133e004785ca8011e0836004780c08011e082e004782f68011e1542004782098011e0eee004785598011e00760047801c81cda002f0a11000bc079c002f03b5000bc24dc0d85000380008000e001a0003802a8000e00ae0003851a8000e04da000381378000e04e2000386b08000e02be000381358000e0462000382388000e0c5e000381918000e04ca000384158000e083a0003820c8000e18b6000380e18000e0b6a000380a88000e1b5e000384c58000e1436000385128000e19e2000386908000e0c32000385098000e17260003824b8000e076a000385138000e0482000385c88000e04a2000385bd8000e10be000381278000e1282000381248000e0792000380928000e02aa000380238000e0966000380318000e0e020003836e8000e0c6a000384858000e0256000382098000e0896000382268000e082e000382278000e0006001782248005e002e08b68031c08c400c7041b0031c29e400c70ab10031c105c00c702230031c104c00c704810031c1d5400c7074d0031c08941121004780aa8011e1ac2004781378011e0b6a004781188011e02a2004781368011e04e2004785098011e1b5e004786788011e02be004780e18011e1316004781da8011e17220047842f8011e1282004781248011e049e004785158011e04ba004785138011e04a2004781208011e0c320047824b8011e1726004786908011e0652004784158011e083a0047820c8011e18b6004780318011e02a60047820d8011e0e020047836e8011e0c6a004784858011e0256004780538011e002e004780238301a02ab026f00aac054402ab0d6100aac09b402ab027100aac36bc02ab0cf100aac16d402ab015f00aac070c02ab098b00aac2e4c02ab023100aac284c02ab012500aac165402ab0a2700aac0ed402ab0b9100aac217c02ab0b8300aac161c02ab04af00aac054c02ab03f500aac0834151d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1590006c06f4001b01230006c1b0c001b026b0006c1704001b0a250006c2a9c001b05bf0006c3604001b0cb10006c05e4001b0c430006c3624001b05850006c161c001b09610006c1424001b051b0006c16540729000380008000e0206000381358000e0462000382388000e0c5e000381328000e04de000381368000e1ac20003800180036001a005780af8015e029a005781cf8015e008e0057850f8015e088e005780028015e149e0057830c8015e1446005781d68015e0da6005780b88015e12c20057802b8018e0322006381df8018e07820063860e8018e08f6006384df8165200af0d61002bc057c00af026f002bc2c3c00af0947002bc2aac00af08ff01da4011e029a0047851a8011e04da) (ReplayFast.packedGroup 2 0x361ac2000d80de8003602b2000d81358003603e2000d826e800360246000d8361800360b82000d829780036001a005786bc8015e0a6e005784808015e03c2005781da8015e12760057869e8015e0dd2005785bb8015e07ca005781b18015e09e6005782558015e06ee08428006c3584001b))))
def a10 : List (Nat × Nat) := [(1,0x1abc38a0ae04881e408201d), (6,0x39f83e01c20cf062830015e09c048820409e041), (11,0x2000ff07e83c41c80d406803381900c505802b813c091), (35,0xe7e1c507c03841820ae04c8244102041)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe380718049e092e0127830c8049e084e012782128049e06560127802d8049e01da0127807c8049e00c6012780a58049e1a32012786298049e0496012781998049e12b6012783ef8049e049e07128031c10a400c701550031c106c00c704270031c20ac00c7041d0031c106400c704150031c1a0400c7074b0031c1a0c00c704130031c35a400c7044f0031c033c00c500e380938038e048200e3802a8038e1ac200e3810a8038e042200e381358038e085600e382148038e105600e3820e8038e083200e381378038e04da00e3862d8038e02a600e380a58038e17fe00e3868c8038e16c600e381fe8038e02b600e380328038e00ce00e380348038e01c6016181748058615a20161807280586083601618383805860e020161836e805860c6a016180ac80586082601618225805860f960161822680586089e01618439805860c2a01618193805860056092080acc186402b3075500acc1d3402b309cd00acc35a402b30b9500994039605d200e585688039618b600e581fe8039600d600e5803380396082e00e582f680396082600e582fc803960bee00e583a680396139a00e5818a8039610e600e58004803961b1e00e5830a803961b2600e5801581f5201c70c5b0071c0ff401c700f90071c03b401c700df0071c01a401c704290071c0c8c01c7082b0071c107401c704190071c09b401c704270071c109401c706170071c0cac01c7035b0071c055401c7041b0071c1c1c01c706dd0071c18d401c706110071c248c01c706090071c038c01cb00e500acc1d5402b3074d00acc1dcc02b300b900acc1b9402b30ad700acc2b6c02b3060500acc034c0abd0155821380556082e015582f680556082601558067805560eaa015583a6805560172006280a9c10a402a7000100a9c0c8c02a7082b00a9c107402a7041900a9c105402a7026f00a9c358402a70c5b00a9c1a0402a7074b00a9c124c02a7068300a9c104c02a7041700a9c113c02a7041b00a9c002402a7070700a9c1c0402a706dd00a9c35a402a70d9300a9c018c02a7061900a9c187402a70a5f00a9c1d1c02a7044100a9c1fe402a7013300a9c019402a7005b00a9c0ff402a70aad00a9c1f1c02a70db303e2404ce0a820133866e804ce001604868093c0154024f0d610093c0854024f02110093c09ac024f042b0093c10a4024f00010093c0994024f082b0093c1074024f04190093c1054024f026f0093c0ed4024f012b0093c1a04024f074b0093c1a0c024f01270099c104c026704970099c105c0267044f0099c18640267041b0099c109c02670d690099c033c00c5012b8137804ae076a012b84a5804ae0ff6012b80de804ae0296012b808c804ae039e012b85ff804ae1036012b8272804ae12b6012b830f804ae03ee012b8468804ae153a012b827e804ae078a012b8286824ea024f02430093c10ac024f04290093c0c8c024f082b0093c1074024f04190093c1054024f0c5b0093c1a04024f074b0093c1a0c024f04130093c105c024f044f0093c106c024f00090093c1c1c024f07010093c1b74024f06350093c35a4024f0d930093c027c024f0ba50093c018c024f06190093c1874024f07470093c1104024f07f90093c2d1c024f005b0093c0ff4024f0aad0093c1f1c024f094f03e24018e06460063862d8018e084e006382128018e115e006381958018e00b6006383738018e01f20063856f8150a00ab0d61002ac085400ab0211002ac09ac00ab042b002ac06f400ab0429002ac0c8c00ab026f002ac09b400ab0c5b002ac174400ab04c3002ac064c00ab00db002ac048c00ab0063002ac053c00ab0c59002ac35ac00ab0d83002ac34dc00ab0bc3002ac017c00ab0225002ac03b400ab00f9002ac0154024f04970093c1864024f04270093c1094024f0c530093c092c024f03330093c256c024f07df0093c093c0e25012384158048e083a012383af8048e19760123820d8048e084e0123837b8048e0c320496806dc048401b7014502964018e04de006381b28018e04da006380c98018e0986006382e88018e1ac20063810a8018e0422006381358018e0856006380de8018e0852006380008018e06460063862d8018e0006006380a58018e176a006385ff8018e1a32006386168018e17860063802f8018e044a006380768018e01f20063802a8018e092e0063830c8018e084e006382128018e18a6006381258018e0666006384ad8018e0fbe0063812781c4a00ab0c5b002ac017c00ab006b002ac086c00ab0429002ac1bdc00ab06cf002ac106c00ab0417002ac17b400ab0413002ac17e400ab05f7002ac1dc400ab0d93002ac1d2400ab074d002ac1ab400ab0411002ac1dd40ff1000382618000e0ba2000382148000e10560003820e8000e08320003820a8000e18b6000383408000e0e96000383a08000e130e000382508000e08260003802d8000e14e20003820b8000e089e000380328000e0836000380048000e0cca000386738000e0a820003837b8000e0016000385a18000e0bd2000383018000e003204828000c11c4000303230000c09940003026f0000c09b400030d610000c316c000302310000c0ca4000300010001c09ac00070ba30001c28d4000701030001c000c00ab0159002ac015c00ab0d67002ac006c00ab0271002ac015400c70a170031c287c00c704470031c02b400c701ef0031c05d400c706190031c127c00c70a230031c0eb400c70063006dc0edc01b703b9006dc2c2401b703bf006dc0f0401b70461006dc1fdc01b70ae7006dc1aec09b1006381328018e04de006380538018e13be00628053c0564014f08ef01da4018e0ba20063837b8018e17aa0063820d8036a00af0d61002bc056400af0a35002bc09ac00af062f002bc09bc00af0c5b002bc10ac00af01bd002bc048c00af01f1002bc14bc00af05c1002bc1b0c00af04dd002bc003400af0a1f002bc111c00af0619002bc288c00af0b99002bc240400af01e1002bc2aa400af093b002bc05fc00af06e9002bc0f9400af0467002bc0ddc09e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe386b08038e042a00e381088038e04d600e382148038e064600e381328038e18b600e380718049e04aa012782008049e07fe0127809380586092e0161830c80586084e016182128058602aa016185798058606560161820d80586181a0161807c8016a024f026f0093c0f6c024f03df0093c0ffc024f04010093c0954024f04290093c0004024f03230093c20ac024f041d0093c3584024f0c5b0093c1c34024f0a4d0093c106c024f04170093c17b4024f01550093c104c024f0d930093c2dfc024f074b0093c2e54024f0b970093c056c024f01170093c0ebc099900e3802a8038e1ac200e3810a8038e042200e381358038e085600e380de8038e085200e380008038e064600e381368038e18b6) (ReplayFast.packedGroup 2 0x93c10ac024f01450093c09bc024f0d610093c3054024f0d190093c0c8c024f026b0093c316c024f02150093c1094024f032b0093c016c024f006f0093c01b4024f006b0093c019c024f04290093c0994024f082b0093c1074024f04190093c09b4024f074b0093c35d4024f044b0093c1134024f0c3706c64038e00aa))))
def a11 : List (Nat × Nat) := [(0,0xd5e1c504881e408201d), (1,0x35787141fc0fc06a030015c09e04e026010a08002080f807001c), (42,0x1abc38a10107083501800ae04882140f2041), (43,0xdda1c507c030015e09c04882040c0041), (49,0x1dac38a0fe07e030015c09e04e026010808003c810407c01c), (83,0x2000f107203501900c505f02bc122084), (109,0x3841a00cf062827c122085), (113,0x6af0e284041c20d406002b813c09804881e408203e), (114,0x3b51abcc680fe06002b81580a804f02000f204f022810407c030), (145,0x7141fc0ae04f021408203f), (147,0x76b35807142020e407083501800ae04f827012208403c810407c01c), (149,0x1c508083e01e20e4070835019e0c804e8260122084), (153,0x702357955023c05e02a013c07c02000f806401c004), (169,0x6b035787141fc0fc072030015c09e04e026012208404001e408203e), (170,0xed663407f03f01800ae04f026010808003c813c08203e), (172,0x3b51abccba6362e8071423c0fe057027813005402780f8040004)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe500bcc125c02f3078d020d405de0232017781ff805de08020177812a805de18b601778215805de018e017786b5805de04d6017781fe805de01f2017786b0805de04de017786c1805de18b20177810a805de042201778214805de000201778191805de04ca01778213805de02d201778071805de15e60c0c808cc316c0233042b008cc031c02330d6b008cc09ac023303fd008cc03e4023300ed008cc053c02330d61008cc085402330211008cc06f402330429008cc09b40233011900bbc125c02ef061900bbc109c02ef042500bbc0cac02ef0c5300bbc092c02ef033300bbc256c02ef07df00bbc093c0e25011986b080466018e0119821580466037a0119802a804660ff60119813780466029e011984ce8046603ea0119862d804661ad6011981358046607fa01198035804661b060119862c804660422011982148046600020119841580466083a0119820c80466082a011981368046602d20119830c80466119e0119830e8046601ca0119830d804660e8e0119820d804660e02011984658046602ea0119862880466188a011981da80466039e0119808c805de113e050680bac106402eb074b00bac110402eb041300bac112c02eb044d00bac1fe402eb016f0227405a618b601698215805a61ad601698135805a607fa0169807c805a600d6016986b0805a604de016986c1805a618b2016980a7805a6042a01698108805a6085201698000805a6064601698132805a610560169820e805a608320169820a805a6084e01698212805a60c2e01698195805a601c601698383805a60e02016980b0805a6082e01698227805a6186601698067805a61b5601698228805a618a2016983a5805a60d0601698225805a616fa044c8071c316c01c703fd0071c01bc01c7006d0071c01ac01c700670071c019401c7042b0071c10a401c7026d0071c106c01c704170071c17b401c704130071c17dc01c705f90071c033c01c7074d0071c1d2c01c70d7f0071c2bd41a1d00c7802a8031e085600c784a98031e1ac200c7810a8031e042200c781358031e000200c782388031e0c5e00c781918031e04ca00c784158031e083a00c7820c8031e082a00c781378031e18b600c780718031e047e00c786d08031e0d6600c7835b8031e197600c783af8031e095e00c782138031e0d1600c7820d8031e0c3200c781958031e092e00c7836e8031e0f1a00c780938031e029600c780958031e1a3200c785b18031e048200c7802c8031e02b600c786248031e0c6a00c780768031e196e00c782ef8031e018e085a8093c1a0c024f005101494038e00aa00e386b08038e042a00e381088038e04d600e382148038e064600e381368038e18b600e380718049e024e0169824b805a60c3201698213805a6084a01698195805a600b60169806f805a601da0169807c805a602d20175812a805d615e6017583f2805d60bae01758199805d610ee0175856f815e202d3032300b4c316c02d3032b00b4c016c02d300f900b4c03b402d3014500b4c10ac02d3042900b4c09b402d30d1900b4c314c02d3024b00b4c0ccc02d3085900b4c1f7c02d3024f03894049e01c60127802a8049e1ac2012781088049e0852012780008049e0646012781378049e18b601278093805a602d20175812a805d60802017581ff805d607be017581ed805d60f1a017585bf805d6149a0175820d805d6082e017582f6805d60826017586c9805d60d92017583a5805d6172e017580ad805d6022e017581d78133202d3082b00b4c107402d3041900b4c105402d3000100b4c015402d300e300b4c049c02d3061d00b4c1d1c02d3061900b4c186c02d302e900b4c2b4402d308cf00b4c051402d30d6100b4c085402d3021100b4c09ac02d3042b00b4c10a402d3032300b4c099402d3026f00b4c09b402d30c5b00b4c346402d30c1500b4c0ff402d3006700b4c01a402d3006b00b4c01b402d3016900bac04ac02eb0b6300bac090402eb015b00bac05ac02eb08cb00bac1c1c02eb070100bac1b7402eb063500bac05b402eb017500bbc113c02ef046d00bbc05dc02f3044b00bcc1f2c02f3044d00bcc21cc02f3032700bcc268402f3000705f8405de05d201778568805de083a017784e6805de0d92017783c1805de16a6017786bb8112202eb0c5b00bac0ff402eb00f900bac03b402eb006900bac233c02eb061900bac10a402eb047100bac18bc02eb026d00bac17dc02eb05f900bac0c9c02eb017100bac1a2c02eb060f00bac189402e7032300b9c316c02e706e700b9c150c02e700d300b9c03441511017181ad8344a02df046d06ca405b6119e016d820b805b60bda016d8209805b60bee016d82fc805b608da016d84e68365202d70c5b00b5c0ff402d7006f00b5c01b402d7006b00b5c019c02d7041b00b5c105c02d7041300b5c36440bf10169862d805a604d6016981fe805a600d6016986b0805a6042201698215805a6085201698415805a6083a0169820c805a604da016983a5805a61aea01698220805a6082601698225805a6089a016983fc805a6082e01698227805a61b1e0169820d805a61b260169838083652024f01450093c3584024f02150093c09ac024f042b0093c10a4024f03230093c09bc024f026d0093c316c024f04250093c0cac024f005b0093c019c024f006b0093c01b4024f006f0093c049c02d303df00b4c0f6c02d3078d00b4c106c02d3041700b4c104c02d3074b00b4c2ffc02d3071b00b4c363402d3015b00b4c045c02d303af02664049e0646012781358049e18b6012786b08049e042a012782128049e06560127802d8049e01da012780378049e00da012780358049e00ce012781ad8049e0422012782138049e028a012782158049e0ff6012784a98049e0852012781328049e10560127820e8049e04de012781368049e1a320127860a8049e024e01698095805a616c601698120805a602b6016986c6805a60c6a0169832c805a602c20169820b805a6089e01698224805a61866016984388114202c305f700b0c30dc0bf1) (ReplayFast.packedGroup 3 0xd61002ac084400ab0001002ac20ac00ab041d002ac106400ab0415002ac031c00ab0055008cc0134023306b3008cc1adc02330cbb008cc2bd4024d005586b08015604de0055821580156018e005586c1801561ad60055862c80156029e005581168015600aa011983fd8046612a6011981088046604d6011980de804660002011981328046610560119820e804660832011981138046618b6011981fe8046600ce011980358046600da0119808c805de1852017786cc805de131e017783a5805de0826017783e5805de089a0177860c8114202330d61008cc09bc0233042b008cc031c02330d83008cc35ac02330c59008cc08440233026b008cc10a40233026d008cc046402ef017700bcc186402f3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x619008cc125c0233070d008cc054c0233041b008cc052c02330bff008cc21840233071b00724031e04da00c781378031e032200c780c68031e031e00c785848031e048e00c782148031e064600c7862d8031e084e00c782128031e02aa00c781958031e083600c7802d8031e0d9a00c785258031e092e00c783218031e0e7200c7852482b5a00ab) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x55008cc0f0c023303bf008cc09b402330191008cc06340233018f008cc1da402330b09008cc358402330215008cc08440233026b008cc10ac02330429008cc031c0233) (ReplayFast.packedGroup 0 0x8cc09bc0233))))))
def a12 : List (Nat × Nat) := [(42,0xd5e1c508083841a80c005702440f2041), (99,0x76b0e283f81f80d506002b813c09804001e408203e), (113,0x32e07141800ae05602a013c09904882000fe04101f00e006001c), (140,0x1abc38a101070830015c09804881e408203e), (147,0x5d207f02b813c09c03f010407e01c), (176,0x76b3581974bf01c50a083f01f00ac0540200078030), (180,0xed66b035787142020e106002b813c09904881e408203e), (181,0x1abccb80e106a033c1800ae05602a013e091042020009e04502080f8070030), (182,0x1da8e2e6af31a04b815c0ac054013c07c004), (183,0xe807172aa04b809e03e01780b4052004), (184,0x5f025808003e81e409a04501e00c005a029), (185,0xed465d0e285f818008003f81e40dc06402f010407c03c), (186,0xe8071731b16a025c0ae05602a013804f01f0070024004)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbc3002e4050e08320143862d8050e0e96014385568050e11b6005c8062c09bc018b015b0062c0464018b0b3b0062c1bdc018b014b0062c106c018b074b0062c105c0825001380628004e04de001386b08004e0856001380de8004e00aa001380f68004e147a001384a98004e0852001380008004e0646001381328004e10560013820e8004e08320013820a8004e04da0013862d8004e1446001386178004e1af20013806e8004e13ca001380a18004e0d02001383a58004e0d06001385568004e0026014f82098053e089a014f83e58053e0896014f802e8053e092e014f83238053e1686014f82278053e00ca014f80338053e00d2014f80358053e0012014f85dc8053e0106014f83bb8053e19ce014f85918053e18e2064880a1c052c188d001386b08004e04de001382158004e04ca001380628004e1446001386bc8004e10560013820e8004e037a0013802a8004e03da0013851e8004e01ba001384f28004e12a6001386178004e0852001380008004e08e2001383178004e06460013820c8004e082a001381368004e18b6001383408004e0e96001383418004e155a001382098004e089a001382258004e0ee60013802e8004e082e001382278004e00d60013820d8004e0012001386d58004e0dee001383808004e0e8e001382208004e0ff2001383568004e0106001386528004e08a2001380a18004a01bb015d006ec126c01bb095d006ec2ddc01bb01e1049d4031604de00c586b080316085600c580de8031600aa00c580f680316147a00c584a98031604a600c5821480316000200c581918031604ca00c5841580316083a00c5820c8031604da00c5862d80316006e00c580c18031602f200c580a78031618b200c586b5803161b0600c58625803161a8600c585b68031618ae00c585d7803160a3e00c581fe80316084a00c585e1803160e9600c5812580316049e00c5827c8031600d200c5806f8031601da00c581ad803160e2600c5837680316089a00c5822580316153600c58518803161a2600c5812c80316018a05d2801bc09bc006f0d61001bc10ac006f01bd001bc28f4006f0323001bc20ac006f041d001bc1064006f0415001bc09b4006f0c5b001bc01ac006f0037006ec0374030b005b00c2c0ff4030b031d00c2c0c7c030b032b00c2c3464030b014b00c2c3574030b074b00c2c2ab4030b08bd00c2c1f14030b0d7900c2c16ec05350183820c8060e082a0183830e8060e0e8e0183830c8060e0c360183824b8060e119e018381378060e0856018380de8060e03da0183851e8060e0852018380c08060e08360183837b8060e0e02018384658060e0232018380a98060e02ee017480c0c18640303049700c0c10ac0303042900c0c11c40303026f00c0c105c0303041300c0c1d2c0303014b00c0c2ffc03030b6300c0c05dc0303015b00c0c086c030306cf00c0c05b4087501798137805e61ac201798215805e6037a017980f6805e6147a01798191805e610560179820e805e608320179820a805e618b6017980bc8060602fe018183a5806060d06018185a1806060826018182278060603060181811d806060f8a0181846d8060612ba018182dd806061af2018180c0806160e82005a80c1c10a40307000900c1c104c0307041700c1c106c0307064700c1c125c03070d6100c1c10ac030701ed00c1c20ac0307041d00c1c10640307026d00c1c316c030703fd00c1c01ac0307018100c1c11340307018300c2c112c030b07d100c2c2ee4030b0d8f00c2c03240c99018381378060e0856018380de8060e147a018382148060e02ba018382dd8060e12ba018385258060e1792018383bb83432030300df00c0c3584030301ed00c0c06f40303032300c0c09bc0303026d00c0c056c03030d7900c0c16f403030a1100c0c10940303025900c0c096c03030b1103f3405fe0856017f84a9805fe1ac2017f80de805fe0646017f862d805fe109a017f80a5805fe0496017f828f805fe1a32017f8127805fe03a2017f81fe805fe1116042480bcc09bc02f30d6100bcc10ac02f301bd00bcc07b402f30a3d00bcc20ac02f3041d00bcc106402f3041500bcc108402f300e300bcc105c02f3044f00bcc106c02f306f700bcc1c0402f3011900bcc054c02f3017700bcc1a0402f3068300bcc279402f3042900bcc002402f3082b00bcc107402f3041900bcc358402f3026f00bcc10ac02f3011900bcc06f402f301ed00bcc28f402f3017700bcc1d2c02f3044d00bcc054c02f3044b00bcc105c02f3041b00bcc105402f3026d00bcc316c02f303fd00bcc019402f3006b00bcc36ac02f3074700bcc110402f3071100bcc1fe402f3089300bcc1ab402f3042d00bcc020c02f303f700bcc329402f300130228405de02960c3080b4c112c02d30c3702264054e037a015380ae83622023301bd008cc07b402330a3d008cc056c16e100e382158038e12a600e386b08038e037a00e381328038e04de00e381368038e18b600e382098038e0eaa00e383a58038e029600e3841e8038e17fe00e385b18038e0a3e00e384af8038e1a3200e382fb8038e153e00e380ad8038e03a200e381fe8038e0bd600e385e18038e0bf200e382128038e00d200e380768038e02e20432802ac20ac00ab041d002ac358400ab0211002ac015401c707690071c038c02330cbb008cc1d7c02330427008cc106c02330619008cc125c0d9900e381378038e04da00e3802a8038e031a00e380c78038e0ed200e386b08038e042200e381358038e085600e382148038e023200e3862c8038e1ad600e386c18038e01c60153830c8054e01ca0153824b8054e0e1a041a8071c316c01c7026b0071c10ac01c701190071c35ac01c703fd0071c03e401c700df0071c015401c70d610071c09bc01c7014f0071c308401c702510071c360c01c70c590071c09b401c7018d0071c063c01c707690071c085401c702110071c10a401c700010071c0c8c01c704270071c109401c701690071c038c02a7035b00a9c199c02a70a4b00a9c1b940c99) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x70700a7c1b74029f0c6900a7c1b9c029f084900a7c0cf4029f00d300a7c0344029f002b022e403161ac200c5821580316037a00c581918031604de00c5862d8031602b600c5862c803161af200c582e080316084a00c584a58031601c600c581958031606b600c582de8031609be00c5820b8031600b600c5812c8031604b600c5820d8031601be00c5807680316095a00c5832a803160aba00c5837b82b7a0027042b0009c254c002700550009c3584002701bd0009c0004002703230009c20ac0027041d0009c09bc00270c5b0009c07b400270a3d0009c004c018b06190062c060c018b04970062c01ac018b00c500a7c050c029f014b00a7c14a4029f051f00a7c257c029f0d1900a7c0744029f) (ReplayFast.packedGroup 2 0xa7c10a4029f032300a7c20ac029f041d00a7c1064029f041500a7c316c029f074b00a7c1a0c029f0aad00a7c050c029f041300a7c1134029f08db00a7c02e4029f077500a7c0194029f006b00a7c03e4029f041700a7c113c029f0dab00a7c339c029f061700a7c106c029f00cf00a7c0024029f))))
def a13 : List (Nat × Nat) := [(9,0x35787141fe0e106a030015c09e04881e408203e), (27,0x38a12f08003b81c20d406002b812208003c810407c01c), (42,0x6af0e284041c20c005702440f2041), (98,0x3b59ac038a10007083501800ae056824410007f03c810407c01c), (110,0x10007e83c41dc0e406802b0152091), (113,0x76b35817e038a10007203841a80c0057026012208003c810407c01c), (140,0x10007f83c41a80cf06282b4122084), (161,0xc6c14006002b815809c02080f807001c), (167,0x6b00e2830015c0ac04f027010007f03c810407c01c), (169,0x7f83c41c20cf06282a4122084), (180,0xed66b032e97e8ba21c50a083f01f00ac0540200078030), (187,0x10007203841a80cf0628274122084), (191,0x1dacd621c508003901c20d406002b813a09104001e408203e), (192,0x1da8d5e6340e284b82000f107203841a80c0057024407c01c)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90072c32a401cb04b30072c045401cb022b0072c049c01cb0a370072c0394028b0c73038d4049e037a012780f68049e02b6012783758049e128a012783fd8049e1b760127827a8049e0236012781da8049e0956012782d68049e06c6012781b78049e1a5a012780dd8049e03560596808dc2514023701a7008dc2054023701a305ef4045600ca01158030804561486078e8072c17b401cb01bd0072c07b401cb015b0072c1bac01cb035f0072c0d9401cb03690072c1b0c01cb0a370072c14ac01cb0beb0072c190401cb01b90072c08dc01cb01f30072c24ec01cb0a2d029d4038e085200e384158038e083a00e3820c8038e082a00e381368038e18b600e383a58038e0d0600e382098038e082e00e382278038e083600e380048038e18fa00e380638038e084a00e381528038e04e600e383428038e0c3200e383fc8038e092e00e383838038e0dba00e3841f8038e0f0200e386a68038e1a9e06b88063c10a4018f0c7d0063c0024018f03230063c316c018f032b0063c0d6c018f005b0063c0194018f00c30063c037c018f00ed0063c339c018f05410063c1dac018f05770063c0104018f00b90063c3754018f06210063c0cf4018f033b02ad402e60c7600b98309802e6014600b9819e8177200ab041f002ac10ac00ab06f7002ac10cc00ab07fb002ac046c08cd00418195801060ade0041849180106067a06208001c10ac000704290001c00040007082b0001c1074000704190001c10540007026f0001c3584000700550001c000c00830da10020c32ec00830b510020c24640083075f0020c358c0083041b0020c048c008304270020c049c008306190020c052c008304970020c1ca40083078d00bb4000e00aa000386b08000e0856000380de8000e08e2000383178000e04ca000380018010603ae0041800980106008200b98512802e6185600b985b48003a008300b90020c1864008304970020c35840083026f0020c10ac008300550020c000c008301450020c1da4008301bd0020c036c008300370020c10a4008300010020c0c8c0083082b0020c10740083026d0020c0104018f01770063c2ffc018f078d0063c279402d500b986b0802e604de00b98215802e600aa00b98001802e6028a00b983b4802e6037a00b9806d802e6006e00b98132802e6002600b980eb802e60a3e00b98127802e60f5600b98125802e6085200b98000802e6064600b98415802e6083a00b98136802e618b600b98213802e6143600b98020802e6185200b9846a802e6170200b980bb802e612be00b985ff802e6084a00b985e1802e613ca00b98413802e602d600b9861181e3200830d610020c09bc0083042b0020c0514008307690020c06f4008300db0020c00dc008301d70020c1eac008301210020c147c008309a50020c0c8c008302650020c20ac0083041d0020c1064008302270020c1d2c0083000f0020c050c00830d8b0020c104c0083044d0020c236c008307cb0020c08b400830d990020c019c0083006b0020c01b400830c190228400de02b6003782e08342a0027026f0009c06f4002700db0009c1da4002701210009c07b400270a3d0009c05dc00270d8100074000e00aa000382158000e0852000380008000e04ca000381378000e1ac2000380018004e0b7e0013869e8004e0e52001380a58004e0e96001382098004e082e0013820d8004e0d9a0013824b8004e0c32001382138004e1436001380638004e1af200408001c015400070d610001c10ac000701bd0001c0004000704710001c18bc000703230001c0994000709530001c004c00070003001bc00dc017300b90071c2e8c01c70a250071c045401c700c50071c052c01c701d1028f40316085200c5841580316083a00c5820c80316082a00c583a5803160d0600c580a180316052600c583ae80316051a00c581508031611b600c5803580316001200c583d080316093200c586c982d4a01730013005cc000c01730037005cc186401730497005cc10ac01730953005cc015401730d61005cc06f401730429005cc00040173082b005cc10740173026d005cc018c0173014b005cc14a40173095f005cc2ffc0173070d005cc27940173041b00724018e0c320063824b8018e0852006381918018e10560063820e8018e08320063820a8018e0e96006383418018e0286006380a78018e0826006382268018e11b6006380358018e0526006383ae8018e082e006380048018e0836006383838018e0e02006386c982d4a006f0619001bc125c006f0055001bc3584006f042b001bc06f4006f0001001bc11c4006f062f001bc0994006f026f001bc056c006f0d79001bc1704006f0a25001bc252c006f00370031c16bc00c704df0031c060400c701e50031c106c00c7093b0031c23f40e19000380098000e0856000384a98000e00aa000386b08000e037a000382148000e0002000381918000e04ca000384158000e083a000381378000e18b6000382138000e1436000380628000e092e000380018018e0082006384268018e0296006382948018e04960063828f8018e1872006384af8018e17fe006381278018e03a2006385e18018e13ca006384138018e111604248020c10a4008303230020c20ac0083041d0020c1064008304150020c316c0083074b0020c1a0c00830aad0020c050c008304130020c236c008300b90020c01940083006b0020c03e4008304170020c113c00830ce70020c20b40083041b0020c033c008300090020c114400830c690020c1b9c008308490020c010400c700d10031c35940891000380008000e00aa000380098000e018a000381328000e1436000382158000e0646000381378000e1ac2000380ad8000e18b2000386bc8000e0b82000380bf8000e000600628062c0994018b0a1b0062c109c018b042b0062c254c018b0d610062c06f4018b04290062c09bc018b026d0062c031401c7014f0071c052c01c705290071c147c01c70c390071c257c01c701d10071c1c3401c7041b0071c105c01c701550071c064c01c5) (ReplayFast.packedGroup 3 0x14b80a28052e0e9a014b83448052e0296015580d480556102a015580d180556023601558277805560376015581158055604b6015580d7805560e660155842d81792029703b500a5c10b40297059d00a5c221c0895014581918051618b6014581958051600b6014580618051600da014580328051600c201458001805160856014582148051610560145820e8051604de01458136805161ac2014583ba80516018e01458227805160826014583aa805161b7a0145863d80516194e0145823480516024e014581158045201cb0d610072c056c01cb026b0072c316c01cb005b0072c01ac01cb042b0072c10a401cb026f0072c09b401cb04170072c17b401cb04130072c1d5401cb074d0072c1dd401cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x14b80768052e01be014b80308052e0002014b80018052e1ac2014b81078052e01c6014b82158052e128a014b80f68052e037a014b84158052e083a014b820c8052e082a014b81378052e02b6014b808b8052e075e014b83758052e17ba014b80a38052e01ca014b820d8052e0e02014b836e8052e0dee014b86478052e086a014b83fd8052e043e) (ReplayFast.packedGroup 0 0x14b82108052e0646014b81358052e18b6014b81958052e00b6))))
def a14 : List (Nat × Nat) := [(1,0x35787141c20c005702440f2041), (9,0x1c508003fc1f00f1070833c13e091), (27,0x100078835019e0c50568280122084), (32,0xd5e17c0b0038010007d03c81580a804f026810403e01b), (42,0x6b032e87141c00d006002c015a09e04e0244098020), (49,0xed46af0e283f81800ae056027813808003c810407c01c), (92,0xd6217c07002000fa07902b015007801b), (98,0x1da8d5e1c507f03301800ae056027813807e02080f807001c), (99,0x357997438a0e006002000fa07902080f805e01f), (113,0xd5e1c507e03801a80c0057027813808003c810407c01c), (114,0x1abcc681c508083fc1c00d406002f015c0ad04f026012208c02080f8078038), (138,0x6af0a083801a804f02280f807002000f806402c00e), (141,0x3fc1c80d4068033c1920c504b024411c089), (147,0x3fc1e20d406783141780b705702b41300960488230108036), (162,0x6af32e87141fe0d406002f015c0ad04f026012208c04202000fa07902080f803e004), (165,0x1ac0d5e1c508083fc1a80c005702b413c09103e81e408203e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x181838d80606117201818639806060b6601818246806060bde018180f98060611be0181811a819b2013f0471004fc111c013f00b5004fc0184013f0065004fc030c013f0115004fc14d4013f06c5004fc337414dd007d8000801f60006007d8135801f61ac2007d8107801f601c6007d8215801f60646007d8415801f6083a007d820c801f6082a007d8136801f618b6007d8212801f60656007d81ad801f600b6007d8033801f600d2007d803e8027e0c86009f83228027e0c76009f804f80606020e01818087806060e9a018183a2806060826018182268060611b60181820880606089e018183fc8060602fe0181824880606028e018185ff806060f96018182258060610ea01818439806061b1e064c80bfc0c8c02ff0c5b00bfc016c02ff00df00bfc030c02ff006b00bfc10ac02ff042900bfc09b402ff009d00bfc220c02ff06ab00bfc1f5c02ff0cf900bfc238c02ff034b00bfc1b6c02ff053900bfc00ac0c99010f80018043e0c76010f82148043e0646010f862d8043e0656010f802d8043e112a010f83288043e01da010f806f8043e0186010f80328043e0856010f81328043e1056010f820e8043e04de010f86b08043e018e010f82278043e0826010f8087805fe028e017f85ff805fe17b6017f80a2805fe0db6017f83d1805fe01460d3e80a2c18ec028b035b00a2c1e3c028b071d00a2c15dc0171010f831d8043e0c8a010f82148043e04ca010f868a8043e0db6010f85cd8043e0172071c804fc0c8c013f0c5b004fc3584013f020f004fc1094013f0003004fc01f4013f063b004fc10a4013f026b004fc0cac013f005b004fc2254013f0651004fc2bdc013f00c3004fc1bbc013f0647004fc125c013f00df004fc0184013f035b004fc0004013f00e3004fc10ac013f01ed004fc06f4013f0265004fc20ac013f041d004fc1064013f0415004fc09bc013f026d004fc056c013f0117004fc0ebc013f06eb004fc2f74013f0147004fc0394013f041b004fc027c021f06890087c0274021f08830087c1aac021f0c230087c1f5c021f02590087c0d2c021f00a30087c2b64021f06b10087c13bc021f06030087c15dc021f01e90087c13fc021f07330087c0ac4021f021f0087c065c09d9009f81918027e18b6009f81958027e00b6009f80308027e0006009f84158027e083a009f81368027e018e009f82278027e118e009f82098027e028a009f83aa8027e061e009f81788027e013a0534803ec0c8c00fb026b003ec316c00fb0d61003ec083c00fb0425003ec0cac00fb005b003ec037c00fb00c3003ec01ac00fb0069003ec018400fb035b003ec000400fb0003003ec038c00fb042b003ec06f400fb0429003ec099400fb082b003ec107400fb0419003ec105400fb026d003ec108400fb014b003ec041c00fb0707003ec1bdc00fb07fb003ec05e400fb074d003ec104c00fb044d003ec236c00fb044f003ec05a400fb0dab003ec057400fb0bcf003ec1d1400fb0b6b003ec047400fb0491003ec13d400fb010f003ec10b400fb05c3003ec027c00fb08bd003ec0d5c00fb0547003ec0c8400fb0949003ec0d2c00fb007d00bfc21d402ff08cd00bfc11e40d81017983c6805e606460179862d805e6084a01798195805e600b601798000805e6000601798071805e6085601798132805e610560179820e805e604de017986b0805e6018e01798227805e60826017980aa805e6028e01798627805e61a32016080aac10a402ab0c7d00aac0cac02ab032300aac316c02ab077500aac1bdc02ab06dd00aac1c0402ab005b00aac03b402ab00c300aac019402ab075500aac36f402ab0a6100aac11a402ab078f00aac14fc02ab0b9b00aac002c02ab004100aac121c02ab0dd500aac00640c41010781918041e18b6010781958041e00b6010780358041e00ce010786b08041e0856010780de8041e0852010781378041e04da0107820d8041e122e0107820b8041e0bda010786d58041e0826010782fc8041e0e92010783a68041e0822010783ba8041e0012010783fc8041e02aa010783fd8041e020e017980a3805e606fa01798627805e61876017982fb805e617d20179857a805e611420179818a805e60fe6017982f8805e6043e017982a5805e60442017985a5805e6004604868083c10ac020f041b0083c0554020f07fb0083c0cac020f04290083c0c8c020f0c5b0083c105c020f04130083c1d34020f07750083c17b4020f005b0083c01ac020f0dab0083c1d24020f04110083c1fe4020f00090083c0194020f00030083c3584020f01bd0083c0004020f026d0083c345c020f07550083c2e6c020f01150083c002c020f01790083c17dc020f015d0083c041c02ff0bcf00bfc047409e90107820d8041e082e010782098041e0852010782f68041e18b60107802d8041e00d6010786d58041e0e92010782088041e0ff2010780348041e0856010781378041e04da010784008041e020e017f8110805fe081e017f8423805fe05e6017f85a5805fe0a9e017f82f8805fe046e017f866d805fe074a017f809d8351202f3032300bcc316c02f3032b00bcc016c02f300ed00bcc037c02f300c300bcc01ac02f3006900bcc10a402f3026d00bcc1c9402f30d8f00bcc1f4402f30c2700bcc027402f3072300bcc29d402f3079f052e40556082e01558209805560852015582f68055606460155862d8055606560155802d8055600d6015586d5805560e9201558208805560e9a015580368055600ce0155803280556000601558215805560002015581328055604de01558136805561ac2015582618055606ca015581b38055602aa017980a3805e6189e0179850c805e60bee017981cd835f202ab032b00aac10a402ab032300aac316c02ab074d00aac1dd402ab005b00aac01ac02ab0dab00aac1d2402ab041100aac1fe402ab000900aac03b402ab006500aac018402ab042b00aac1d5402ab0b9b00aac31e402ab002900aac19c402ab00cd00aac020c02ab008100aac032402ab0c2700aac02740ef9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe5820980396082e00e5822780396001200e58698803960e5600e581fe80396064a00e583e2803961b6604488060c1864018304970060c1bdc018306dd0060c1c04018304710060c111c018300b50060c273401830d150060c1d54018304690060c03040265009f82388027e0006009f803e8027e0c32009f82238027e0852009f805a8027e0002009f81358027e1ac2009f81078027e01c6009f81378027e0856009f80ad8027e17ba009f80a38027e037a009f80f68027e0dd6009f81d78027e022e009f81918027e04ca009f81368027e18b6009f820d8027e082e009f82f68027e01ca009f82098027e0012009f818e8027e064a009f84e68027e0eaa009f82f88027e013a009f804f8060607fa) (ReplayFast.packedGroup 2 0x9f80008027e0006009f81358027e1ac2009f81078027e01c6009f81378027e0856009f80ad8027e17ba009f80a38027e037a009f80f68027e0dd6009f82388027e00fa009f830c8027e088e009f824b8027e0852009f81328027e1056009f820e8027e18b6009f804f803960dee00e5841f803960182))))
def a15 : List (Nat × Nat) := [(62,0x76b35787142020ff06a030015c09e04881e408203e), (79,0xd5e1c508083fc1a80c005702b413c09103c810407c01f), (96,0x1da8d5e65d2e807141f00e004f026010005002780f804001f), (131,0x357997038a0ff06a030015c0ac04f027412208003e81e408203e), (135,0x6b1357997438a0d406002b815809e04e824410007d03c810407c01f), (162,0xd626af0be05e023c0e006a02000fa07902a013c07c03c01c008003e00e), (170,0x3581abccba5d00e283801a80c004f026010007d03c810407c01f), (188,0x76b3581abccba1c507e03501800ae056027812208003c810407c01f), (191,0xd621c506002000f2074030810407c03c01800bc05a019)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0700b3c1b9402cf07d70358403de0c7600f78067803de18b600f783b5803de0e4600f78309803de067600f7819c803de0d4200f7807b81de2021b0bff0086c0474021b01bd0086c09bc021b078d0086c323c021b0cc50086c2b941001008782148021e04d60087803e8021e00aa008780018021e05ce008786948021e04ca0087828c8021e0002008782138021e01ca008781d98021e0222008782158021e0646008784158021e083a008781378021e04da008786b08021e04be0087862d8021e00ca008780618021e01be0087807c8021e0ed6008780a78021e089e008782fc8021e064e00878043804360c76010d85fd804361322010d81ae80436068a010d83eb8043600f2010d832a804360d56010d8125804360efe010d83f1804360bfe010d83aa80436120a010d83038043615ea010d842a80436021a08568043c0154010f082b0043c1074010f0c5b0043c3584010f025f0043c10a4010f042b0043c000c010f026b0043c0b9c010f007d0043c34a4010f04270043c0994010f05190043c0004010f00e50043c0ecc010f01110043c053c010f044f0043c17e4010f03270043c0194010f072d0043c030c010f07010043c0064010f008700b3c2e5402cf0ce500b3c36f402cf05ff00b3c1d5402cb014706284006600ca001981d98006604de0019829f80066045e0019800c805960eaa016580a38059606fa0165842a8059608ee01658327805960e1a016584db80596039a0c3c800cc01940033053f000cc150400330701000cc030c0033076b000cc1cb400330429000cc19940033000b000cc36f400330487000cc006402cb062100b2c21bc0ed9014f807c8053e0c2e014f84a48053e0186014f83b58053e00d6014f80328053e0012014f80678053e0d42014f82a18053e0a8a014f819e8053e04c6014f80698053e01a2014f83108053e0c26014f86ea8053e15b6014f85ec8053e06a6014f811a814f2022304270088c0c8c022302650088c316c0223041b0088c245c022304170088c17b4022303fd0088c17e4022300090088c033c022300650088c01ac022303270088c2124022307370088c339402230c690088c1a84022302370088c18f4022305ef0088c099c0223022f0088c0e1402cd00e5821480396064600e5841580396083a00e581368039618b600e583a580396028600e580a780396082600e5803280396018600e5806f8039601f200e5831d80396089e00e583628039617f600e5800480396019e00e5852381f5a00ab0d61002ac099400ab0003002ac01f400ab0519002ac07ac00ab042b002ac000400ab082b002ac107400ab0419002ac105400ab026f002ac027c00ab0683002ac000400ab0d61002ac09bc00ab0265002ac10ac00ab0003002ac01f400ab0519002ac07ac00ab009f002ac1d2c00ab0413002ac105c00ab041b002ac20ac00ab041d002ac113c00ab015b002ac09ac00ab01bd002ac10a400ab02e7002ac316c00ab0d29002ac002400ab00e5002ac0a9c00ab0427002ac186400ab0497002ac34c400ab078d002ac0154022303fd0088c252c022302430088c1f1402230dd7038640396082600e5820b80396083600e5841580396083a00e58227803961ac200e580ad80396085600e580de80396085200e581918039604de00e5862d8039601ca0111828980446045a011180888059602ca018181fe806060fe2018183e2806060892018185e880606070201818231824d202cb00cf00b2c002402cb006500b2c030c02cb00f900b2c1a8402cb072d00b2c150402cb076b00b2c185c02cb082d00b2c150c02cb054500b2c281c02cb033d00b2c034c02cb045700b2c184c02cb059f00b2c323c02cb021d040140396085200e5841580396083a00e5820980396089e00e5806780396082e00e5820d803961ac200e580ad80396085600e580de8039604de00e5862d803961b9e00e5859d803960f8a00e586858039607fa00e5807c8281a013f03b1004fc056c013f01bd004fc045c013f0867004fc1334013f0907004fc0e3c013f0391004fc0e0c013f094b004fc1fec013f077b004fc13d4013f01a9004fc0ed4013f01d3004fc22ac013f061f004fc1cd4013f0527004fc05940b21007d8135801f60006007d8214801f60002007d8238801f61056007d820e801f604da007d86b0801f618b6007d8107801f601c6007d803e8027e0c32009f824b8027e088e009f804f80396016a00e583a680396082600e5846d80396082e00e581fe80396195600e5820d80396018600e586a781db2016b0471005ac000c016b0619005ac111c016b0497005ac10ac016b0429005ac0c8c016b082b005ac1074016b0d61005ac316c016b00b50072c03940303014700c0c2ffc030309e500c0c0ff4030300c300c0c052c03030d4f03b64052e18b6014b84158052e083a014b86b08052e0856014b80a38052e17fe014b84f28052e07fa014b80368052e00d6014b80338052e00ca014b82148052e04da014b820d8052e082e014b82f68052e0826014b82fc8052e0bee014b80048052e139a014b86bf8052e1b1e014b857a8052e0f0207368072c11c401cb06190072c111c01cb04970072c187401cb04290072c099401cb082b0072c107401cb026d0072c316c01cb00e500a5c20fc029700c100a5c104c029708db00a5c113c029703fd00a5c00241a6100e5805a8039618b600e5820d80396122e00e5820b803960bda00e581fe80396082600e580048039600ca00e58061803960eaa00e5864e80396173600e5836280396013a00e582f18039606760722804fc11c4013f0003004fc01f4013f0619004fc111c013f0497004fc0004013f026b004fc3584013f020f004fc038c013f042b004fc07b4013f01bd004fc10a4013f0323004fc09bc013f0c5b004fc056c013f0117004fc052c013f06eb004fc2f74013f0147004fc027c01cb074d0072c0ab401cb02790072c104c01cb009d0072c105c01cb041b0072c20fc01cb0c8f0072c328401cb0c9f0072c087c01cb031d0072c02f40a69) (ReplayFast.packedGroup 3 0x8782158021e0002008784158021e083a008786b08021e04be0087862d8021e084e008780728021e0766008780888021e010e016782098059e11b6016782278059e029e03fc8043c10a4010f026b0043c01f4010f00550043c000c010f02e70043c34a4010f02650043c1464010f00010043c109c010f00e50043c0ecc010f01110043c3584010f01eb0043c10ac010f01bd0043c0c8c010f082b0043c1074010f026d0043c316c010f008700b3c016c02cf03fd00b3c0c7c02cf032700b3c08ec02cf09e500b3c17e402cf0bff00b3c118c02cf044f00b3c051c02cf000900b3c033c02cf075500b3c272402cf010d00b3c125c02cf064700b3c18ec02cf009d00b3c03dc02cf00fb00b3c038402cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd610003c1c1c000f07010003c1b74000f06390003c1b9c000f0c6d0003c0344000f010d0003c1f2c000f044b0003c2ff4000f0b8d0003c2684000f000704b24043602ba010c8043c0154010f007d0043c09ac010f00010043c021c02cf00b500314021e0852008780018021e05ce0087803e8021e1a520087802a8021e04ca0087828c8021e04d6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf90003c10a4000f06170003c01ac000f04750003c01a4000f04130003c105c000f041b0003c20ac000f041d0003c1064000f044d0003c0c9c000f042b0003c0c8c000f) (ReplayFast.packedGroup 0 0xf0c5b0003c0ff4000f))))))
def a16 : List (Nat × Nat) := [(3,0xd606af2e887141fa0e006002b013a09104001fc0f206e02080f806002f), (12,0x1ac0d5e65d2e807142820fd070035018009d04882000f205e01f008003e00e), (42,0x35787142020d406002b815a09e04881e408203e), (62,0x35787142020ff06a030015c09e04881e408203e), (67,0x35787142020d406002b813c09103c810407c01f), (79,0xfe07e83e01e20ec070035019e0c506002b413a091), (90,0xed46af0e2830015c0ac04f027412208003c810407c01f), (114,0xe283801a80c005702b013c09c04001fc0f205e02080f803e01c), (123,0xd6265d0e285801c008003f81780b0056027810405e01f), (134,0x6b032e87141fa0f106782a413a091), (136,0xed665c07f03001780ae05602000f205e027810407c01f), (165,0x1da8d5e65c0e2830015c0ac04e826412208002080f807001f), (167,0x357997438a141070033c10007f03c81c00bc04f01f00bc04001f), (178,0x6b032e87141e20cf05b8274132091)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc410043c0afc010f02bd0043c0c9c010f03150043c0174010f00650043c019c010f00690043c1504010f053f0043c31c4010f04870043c29bc010f02f902a5400e6083a0039862d800e600d60039801c8021e00ba008782a08021e0a7e008781938021e11a6008783c98021e0bf2008786308114200fb0677003ec316c00fb041b003ec105c00fb05ed003ec104c00fb05f9003ec17dc00fb0009003ec1d2400fb0327003ec0c5400fb0411003ec017400fb0065003ec019c00fb0069003ec01ac00fb006d003ec35f400fb0c61003ec1cdc00fb07bd003ec0d1c0eed007986b0801e604de00798215801e600aa007980f6801e600460079803a801e6037a0079851e801e6128a00798001801e6085200798000801e6064600798415801e6083a0079820c801e604da00798113801e618b60079803e801e601ba007984f2801e607fa00798032801e600ce00798034801e600d600798036801e600de00798061801e6010e0079863e801e60e5a007983b5801e600f2010f82098043e089a010f83e58043e0896010f820b8043e089e010f81938043e10e6010f80048043e19ce010f86388043e021e0167821b8059e186a0167831f8059e08a2016786308059e0f32016782248059e03fe01678306817ca021f0c7d0087c09b4021f0c5b0087c1c1c021f07010087c043c02cf00c900b3c233402cf08b306ea4043e1b56010f80048043e0a72010f85be8043e118a010f80138043e0662010f822a8168a00f30429003cc000c00f30227003cc09b400f30001003cc10ac00f30055003cc358400f301ed003cc09bc00f301bd003cc28f400f30023003cc01d400f3007d003cc037400f3082b003cc107400f309e5003cc316c00f303fd003cc019400f30067003cc01a400f3006b003cc01b400f3006f003cc021c00f30c7d003cc030c00f30323003cc01e4021f044f0087c17e4021f05f70087c0c9c021f03150087c0404021f00190087c125c021f06470087c041c021f0b950087c0bcc021f02f10087c194c021f054f0087c2264021f034f024e4041e062a010781938041e18b6010781fe8041e00d2010780338041e00ca010782a08041e0a7e010786388041e14de010782a58041e11320107817c8041e04b2010782438041e09e20107812d8194a00330429000cc31f400330701000cc260c0031010181368040618b60101803d804061166080a803cc316c00f303fd003cc030c00f30429003cc31f400f3076b003cc019400f30d61003cc10ac00f301bd003cc07b400f3026f003cc28f400f300dd003cc099400f30009003cc339c00f30541003cc006400f30497003cc191c00f3063b003cc274400f306ef003cc034c00f300790080c0204020307a30080c0cec07e10079820b801e6085200798004801e618b6007981fe801e600d600798033801e6085600798191801e610560079820e801e604de00798136801e60cde0079829c801e6046a0079817c801e6060200798243801e614de007983d0801e605ea0079803c804060202010786338041e004e010782288041e18c204488080c1064020305e70080c21cc0203065d0080c1534020306b10080c1144020302590080c07ec020305b90080c21b4058100d3839c8034e092e00d3862d8034e07fa00d380358034e00ce00d382148034e04da00d382fc8034e0bee00d3818a8034e10e600d385dc8034e1b1e00d3806481e7a010f09450043c0c8c010f0c5b0043c106c010f04170043c17b4010f04130043c17e4010f05f70043c0024010f0dab0043c0c9c010f03150043c21cc010f0d7f0043c3184010f07990043c1cdc010f05f10043c1b44010f0c0f0043c1ef4010f079b0043c099c010f00c90043c2d2c010f066b0043c173c010f05550043c0d1c08b5007d86b0801f60856007d80f6801f60046007d8137801f600aa007d803a801f6016a007d8212801f6020e007d8087805e200eb01bd003ac07b400eb0a3d003ac251400eb015b003ac2f9400eb0119003ac0ebc00eb0a11003ac28dc00eb01e5003ac318400eb0cc9003ac24ec00eb03e1001f4008e04de002386b08008e0856002380de8008e00aa0023851e8008e0006002382148008e0002002382388008e0646002381328008e10560023820e8008e0832002383a58008e08260023820b8008e089e0023820d8008e004600758080801d602060075850b801d6088e00758427801d6054a00758144801d60e0e00758380801d61292007585cc801d60eee0075806e801d6028600758226801d611b600758225801d600d60b7c8011c10a4004700030011c00040047074b0011c104c004704170011c106c00470c7d0011c20ac0047041d0011c113c004700090011c09bc00470d610011c10ac004701bd0011c015400470a3d0011c0c8c004704190011c10540047026d0011c316c004700e30011c2e64004700dd0011c050c00470aad0011c1134004708db0011c1f2c0047044b0011c0194004700670011c01a4004707750011c1dc4004705410011c14fc004707470011c31c4004704410011c1fe400470a6f0011c2d9c004708990011c008c00eb0259003ac121c00eb04f1003ac096c0ca500558001801560852005580008015604ca0055841580156083a0055820c80156082a005581368015618b6005581358015600fa0055828c8015600aa00758043801d60d06007583a6801d6082600758226801d611b60075820b801d6089e00758193801d607fa0075820d801d61b5200758035801d601860075823a801d60e8a00758003801d6056e00758213801d60c320075824b801d619560075849c83752000f04110003c316c000f03fd0003c03e4000f00c30003c20ac000f041d0003c1064000f044d0003c0c9c000f04130003c105c000f04290003c0c8c000f026f0003c09b4000f0007003ac190c00eb063b003ac2fec00eb07f9003ac239400eb035d003ac01d401a703470069c01e401a703490069c1b2401a70dbf0069c034c02cf017f00b3c17a402cf058100b3c114402cf049100b3c21ac0891) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x798011801e6143e0079802a801e61ac200798215801e6037a00798214801e6000200798137801e604da007980ad801e61732007982e0801e601c6007984a5801e6075e007985ee801e60b5e007982de801e609be007980a3801e604b2007980f2801e61276007980ed801e603ba007981da801e60d8600798295801e6044a0079811b801e600f2007d820d801f60dee007d8583801f61496007d824b801f60c76007d830c801f6084e007d8212801f615e6007d81958279a00f302e7003cc34a400f30471003cc099400f30a1f003cc0c8c00f30c5b003cc105c00f305ed003cc1c6c00f30413003cc17dc00f303fd003cc1d5400f30065003cc01ac00f300c3003cc037c00f300ed003cc199400f30893003cc14fc00f30849003cc2c4400f302e5003cc010405b90023802a8008e0006002386b08008e0856002380de8008e0852002382388008e0646002381328008e10560023820e8008e04de002381368008e18b6002380f68008e147a00238011801e600ea0079803c801f60206007d850b801f6088e007d8427801f60cee007d830c801f61292007d8511801f601ba007d84f2801f600fa008783838021e0e020087836e8021e0072008784048021e1016008783ab8021e064e008783bb8021e00ba0087803582df200730429001cc09b40073042b001cc11c400730447001cc213c00730949001cc20ac0073041d001cc27940073007d001cc31f400730419001cc316c00730983001cc00e4010f) (ReplayFast.packedGroup 0 0x1e6000600798238801e604ca))))
def a17 : List (Nat × Nat) := [(3,0x1abcba25a60e283f41c00d406002b013a09104001fc0f206e02080f806002f), (12,0xd606af32e9740aa81c50a083f41c00d4060027412208003c80f804001f), (17,0x35787141fe0d406002b813c09103c810407c01f), (28,0x357955038a10007f83901c00d406002b81580a803201800a804101f00e003e004), (42,0x1abc38a10106a030015c09e04881e408203e), (58,0x8003fc1e20d406783141800ae056827813a091), (60,0x35787141a80c005702b413c09103c810407c01f), (105,0xd625f82aa07141800ac05402000f204101f00c005e00e), (128,0xd5e65d2e8155438a16007002b813c08003c817809e04101f00b805a029), (131,0x55408003c41dc0d006002000bc04502080f807003001680a403e00e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4170040c17b4010304130040c17e4010300090040c1d2c010303270040c0174010300650040c01ac010300c30040c339c0103022f0040c19e40103064f0040c2884010303a50040c3004010307370040c2d9401030081052a4021608520085800180216048e008586518021604de008581e0802160786008581df8021604da008580c880216031a008580c7802161612008582158021600020085823880216064600858132802161ac20085862d8021600460085802a802160d9a0085852580216092e0085831d802160c320085803e8021601860085807d8021600b60085811e80216065600858212802161732008581078021603d60085828080216084e008581338021615e60778803ec099400fb06ef003ec10b400fb05fb003ec024c00fb03f9003ec02840f450055862d8015608360055800c80156082e005582f68015600ca005582098015619ce005583a580156045e005581d78193a0047026f0011c0f04004703bf0011c09b40047018d0011c063c0047026b0011c129414410019820d800661ac20019862d8006607fa0019802d800660e3600198192800661b6605f08003c000c000f04290003c11c4000f03230003c0994000f082b0003c1074000f04190003c1054000f0d610003c316c000f00550003c0064000f074d0003c104c000f04170003c113c000f041b0003c008c000f044d0003c236c000f03270003c0174000f006b0003c36ac000f07450003c1044000f00270003c112c000f0007003ec040c00fb0a17003ec111c00fb084f003ec1d6400fb0707003ec1c0400fb094903c34001e10560007820e8001e0032000783a68001e00460007846d8001e0832000786b08001e00aa000782098001e089e0007820b8001e0836000782268001e06460007862d8001e064e0007802e8001e00d60007820a8001e0852000786d58001e0e8a000782088001e004e000782258001e00ce000783e58001e10e6000780008001e0d06000780018001e04ca0007803e8001e1b52000780428001e17f2000780038018a010b074d0042c104c010b04170042c106c010b04270042c1d6c010b06190042c3654010b049703804009e0856002781378009e02ba00278013802160b82094a803ec006400fb082b003ec107400fb0419003ec105400fb0429003ec1d3400fb0413003ec113c00fb0023003ec236c00fb0323003ec316c00fb044d003ec0c9c00fb005d003ec01ac00fb0dab003ec1d1400fb0411003ec030c00fb0069003ec105c00fb041b003ec015400fb0003003ec358400fb042b003ec06f400fb026f003ec09b400fb01ed003ec28f400fb0025003ec009c00fb07cb003ec112c00fb007d0042c125c010b06430042c191c010b0c350042c1fe4010b063f0042c363c010b04510042c1e1c010b0c610042c0bcc1821007d83a6801f60826007d820b801f60836007d8238801f60e0e007d8380801f600f2007d8223801f6109e007d83ac801f612920786803cc09b400f30c5b003cc22cc1ba9006384158018e083a0063820c8018e0896006380348018e089a006381938018e0852006381368018e00c60079824b801e60c860079830c801e60ff200798212801e61b1e007983928193200c7044b0031c01ac00c7044d0031c104c00c704170031c106c00c701690031c232c00c707010031c186400c708cf0031c186c00c707f900b74009e0856002780de8009e0852002781378009e02ba002784ba8009e0436002783618009e0dee002784c88009e044a0027824b8009e0c86002783238009e0eee002783fc8188a004b026f0012c3584004b042b0012c06f4004b01ed0012c28f4004b0c5b0012c0c9c004b005d0012c01ac004b04130012c105c004b041b0012c20ac004b041d0012c113c004b04290012c020c004b00850012c19c4004b05570012c00ac004b00270012c1124004b0c610012c1144004b063f0012c009400c7015d0031c16ec00c7095d05d64008e0032002383a68008e08260023820b8008e0836002384158008e083a0023820c8008e082a002380008008e0d060023802a8008e0006002386b08008e0856002380de8008e08e2002383178008e04ca002381378008e04da0023862d8008e02b6002385cc8008e00ea002382e08008e17ba002385128008e1296002380a38008e0b5e002382de8008e09be002383448008e03ca0023849d8008e03b6002380ee8008e0e1a002385258008e156e002385838008e0896002383e28008e092e002383218008e0e72002384498008e07fa0023815a8008e15ae02b2800cc015400330003000cc10ac00330429000cc000400330471000cc0b9c00330323000cc09940033082b000cc10740033026f000cc09b400330d61000cc316c00330023000cc287c00330d29000cc01e40033007d000cc018c003300b5000cc109c00330087000cc113c00330413000cc17e400330327000cc016c003300c3000cc03e40033076b000cc038c003300e5000cc17dc00330101000cc00640223010f0088c27941b1d010f857981f7201cb01bd0072c057401cb05c10072c252c01b900e382148038e000600e381738038e004600e386948038e00f200e3803e8038e18b600e382388038e04ca00e3850f8038e064600e384158038e083a00e3802a8038e000200e380318038e016a00e382138038e010e00e382278038e0bf200e381938038e00b600e380618038e0ed600e380768038e01be00e385ae805e2010f00030043c3584010f042b0043c06f4010f04290043c20ac010f041d0043c09bc010f025f0043c316c010f00c70043c053c010f04250043c0ff4010f023b0043c2794010f05c10043c252c01b9006382148018e05ce006386948018e08e2006381328018e143e006380728018e084e0062803ec10a400fb0003003ec0b9c00fb0d29003ec11c400fb0265003ec287c00fb0001003ec316c00fb041b003ec245c00fb0417003ec17b400fb03fd003ec104c00fb0009003ec01ac00fb074b003ec02d400fb0427003ec044400fb0849003ec0e940da1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x41b0042c1b34010b02470042c09b4010b06ef0042c33e4010b00930626402061ac2008182158020604da00818137802060322008184a5802060782008181df80206031a008180c780206048e0081800180206037a00818214802060646008181328020610560081820e8020618b60081865180206010a008180408021e0d9a0087850b8021e0c760087803e8021e0186008781fe8021e00b60087811d8021e13ca008784698021e1786008785bb8021e0bc200878102824ea010300850040c10a4010300030040c091c01030ca30040c09bc010303c30040c0efc0103026d0040c06340103018f0040c2c240103042b0040c0004010304710040c0c8c010302650040c316c0103041b0040c245c0103) (ReplayFast.packedGroup 2 0x8782158021e1612008783fd8021e1ac2008780de8021e0852008781918021e10560087820e8021e08320087820a8021e18b6008780ad8021e022e008785b58021e09ea008783448021e043e0087804e8021e010a008780618021e017a0087802d8021e063a05348042c1d34010b04130042c105c010b))))
def a18 : List (Nat × Nat) := [(3,0xd5e1c506a030015c09e04881e408203e), (12,0x65c0a0039018a0c005702b4122084040010407c038), (17,0x6ed0e283e01e20e006a82b4102041), (18,0x174438a10007f83501800ae04882000be04101f00e006002d), (19,0xcba57e0e284b82000f106a030015209101f00c005e02d), (42,0xcb80e406e03141800ae0568250122084040017809e04101f00e003e01c), (49,0x6af2e895f838a14107e03e01c80c005602a010006602080f806002f), (60,0x6b032e87142c008003c81840bc04f02080f805a029), (62,0x6b132e85801980c804001e40c205e02a013c04001f), (64,0xd5e1c506a830015c09103c810407c01f), (66,0x7142c00d504f02000f206102c013c04001e), (67,0x1c506a830015a09e04e8244100079030810407c01e), (114,0x8003f41e20cf06282b0152091), (135,0x1ac42fc0d404001fc0f206402f015009e03e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf8017812da012f082b004bc0c8c012f0007004bc10ac012f0121004bc24fc012f00a3004bc01b4012f0001004bc1d2c012f013f004bc3584012f0bff004bc09bc012f01bd004bc14b4012f0101004bc1074012f09e5004bc08cc012f0913004bc2354012f0003004bc0334012f00df004bc030c012f006b004bc01a4012f0067004bc09b4012f00cf004bc03f4012f063b004bc2744012f078b004bc0424012f035d004bc0d14012f07d7004bc1ecc012f0a4b004bc1aac012f00970088c098c022307550088c17a40223012f03f740426092e0109830c804260c8e0109820b8042601f2010980618042600da010980358042600ce01098215804260852010981918042610560109820e804260832010981368042618b6010985fd804260eee0109807d80426084e010980bd804261236010982248042608a2010985a580426165a05e6807ec20ac01fb0323007ec001c01fb042b007ec048401fb093f007ec028c01fb006d007ec000401fb074b007ec04fc01fb0d61007ec2ffc01fb026f007ec06f401fb052d007ec040401fb041d007ec279401fb0003007ec033401fb006b007ec10a401fb0471007ec106401fb0707007ec1c0401fb00fd0084c111c0213084f0084c2de402130c930084c252418810101820e804060632010181938040611a601018438804060272010185e280406045604d4807ec0c8c01fb0001007ec000c01fb0007007ec028c01fb00cd007ec107c01fb074b007ec235401fb0433007ec1c0401fb0707007ec10a401fb082b007ec107401fb0d61007ec10ac01fb013f007ec2ffc01fb09e5007ec01ac01fb0dab007ec1d2401fb0411007ec03b401fb006d007ec018401fb0419007ec09b401fb0c5b007ec24e401fb0619007ec034c01fb0949007ec03ec01fb0db5007ec1fe401fb0755007ec0c1c01fb030b007ec059401fb0b6f007ec2f1401fb08650212403ee0d920c408069c107c01a704330069c0d5401a703570069c0d6401a708a90069c1bc401a707550069c109401a7085304814033e085600cf82148033e04da00cf82fc8033e0bee00cf81938033e062a00cf84398033e019e00d384e88034e01a600fb86c7803ee0d9200fb8326803ee05e600fb80158153a019f03150067c0c9c019f0dab0067c1d24019f04110067c107c019f07070067c1c04019f04330067c12d4019f002b0067c2be4019f08cd0067c3654019f0083003c40336018600cd80358033600d200cd821580336127e00cd809080336046600cd86b080336037a00cd82148033604de00cd81368033618b600cd820d80336122e00cd820b803360bda00cd8209803360bf200cd83a580336064e00cd846a80336027e00cd85ff803360a5a00cd8489803360bee00cd805a80336019a00cf83c58033e10d200cf83978033e01c600cf8067803ee1b2600fb83a78363a01c7041b0071c01bc01c7006b0071c343c01c70871048e40336083600cd820b803360bee00cd82fc80336082600cd82f680336122e00cd80378033600d600cd823880336088e00cd84278033616f200cd84a4803361b1e00cd83bb80336180a00cd84648343a016b017b005ac246c180500a382158028e000e00a380908028e000600a386b08028e037a00a380008028e08e200a381328028e04de00a380ad8028e0d8600a38051802d604d600b5808c8287a0147026f0051c10ac01470d610051c056c014700810051c1d2c014704130051c105c0147041b0051c20ac0147041d0051c113c01470dc50051c1064014704150051c1a04014701210051c06f4014706c30051c10a4014703230051c099401470c5b0051c028c016b03fd005ac016c016b08e1005ac1f14016b031f005ac0c94016b0dd3005ac1124016b03b5005ac1c34016b0a4b005ac1d04016b0c73005ac1704016b0497005ac191c016b063b005ac1ddc016b020f005ac1144016b0619005ac0274016b0427005ac2ecc016b00fd05034028e105600a3820e8028e04de00a382158028e1ac200a380ad8028e010200a383a58028e082600a382278028e1b8a00a3820c8028e082a00a383408028e024200a380de8028e0d8600a382148028e064600a381368028e18b600a380308028e00d600a380618028e01be00a3807c8028e016a00a3824b8028e0c8e00a3831d8028e168600a3830c8028e013a00a384718028e0fae00a3867c8028e0e4600a385fd8028e0db600a380498028e084e00a380f68028e0ae600a383758028e084a00a381ad8028e0dda00a380518033615b200cd812c803360f4a00cd82bb8033609de00cd8228803361a1200cd80f4803361b7600cd83c280a2a016b00c3005ac09bc016b0d61005ac056c016b0081005ac1d2c016b0413005ac105c016b041b005ac20ac016b041d005ac113c016b0dc5005ac1064016b0415005ac1a04016b0121005ac06f4016b06c3005ac0c8c016b0c5b005ac1084016b078d005ac1c04016b0087005ac02d4019b08e10066c1f14019b0dd301da402d600d600b58030802d602b600b58040802d60e9600b58209802d6082e00b5820d802d6083a00b58227802d61b8a00b5820c802d6082a00b58340802d6024200b580de802d60d8600b586d5802d60e8e00b58220802d6168200b58364802d60a7200b582ab802d6046a00b586e5802d6089600b5831f802d6112600b58462802d608a200b58216802d6081e00b58084802d6033200b5809a8134a010f074b0043c104c010f04170043c106c010f07070043c0334010f00830043c0324010f08070043c02740ed90081809f82f72000f00030003c10a4000f00010003c0994000f082b0003c1074000f04190003c1054000f026f0003c09b4000f0c5b0003c001c0103018f0040c0634010300810043c1a0c010f074d0043c104c010f04170043c113c010f041b0043c1b34010f0a4b0043c2f24010f04970043c190c010f06450043c191c010f0a170043c18ec010f07450043c1ddc010f04110043c1fe4010f0b950043c021c016b044d005ac236c016b03fd005ac01ac0c45) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x670017c10ac005f093f0017c0484005f02330017c3584005f01bd0017c10a4005f082b0017c1074005f026f0017c09b4005f0c5b0017c1d2c005f08d50017c04fc005f0bff0017c14b4005f09130017c2794005f01010017c025c005f044f0017c17b4005f05f90017c17dc005f03150017c033c005f04970017c1ce4005f063b0017c2744005f06190017c363c005f0bfb0017c109c005f017b0017c246c005f04490017c243c005f05ff0017c2104005f079f0017c00bc00870bfd00214033e105600cf820e8033e089e00cf82fc8033e0bee00cf818a8033e0bda00cf81918033e085600cf849f8033e00da00cf80808033e13ca00cf820f8033e01da00cf80618033e00d200cf82148033e04ca00cf81368033e18b600cf83c68033e0e0e00cf836e8033e0e0200cf82198033e129600cf80b88033e096a00cf81888033e019e00d1849c8034600f200d1830c8034610d200d180b08034601a600d180bd80346123600d1801680346089200d182ff8034605da00d1817780346159e00d1801782592019f042b0067c252c019f03150067c01a4019f04290067c11c4019f082b0067c111c019f084f0067c0b44019f02770067c1864019f09490067c00b4019f04270067c18e4019f046f0067c0c8c019f0c5b0067c19cc019f0c6d0067c0344019f0bfd0466400b60bda002d8037800b600da002d849f800b6083a002d8134800b602f6002d848d800b6041e002d8224800b60bfe002d83ca800b6005a) (ReplayFast.packedGroup 1 0x5f03230017c0004005f00030017c001c005f00a30017c0334005f00f90017c037c005f00c30017c01bc005f006d0017c01a4005f))))
def a19 : List (Nat × Nat) := [(3,0x6af0e2830015c09e04881e408203e), (22,0xed665e0a083fc1fa0f1077035019e0bf057028013e08e04201c80c804101f00f005c02d01580a4024004), (23,0x357974038a14106a030015c09104001e408203e), (64,0x33c18a0b0056827c13a091), (67,0xd601c50b0038019e09c04001e40de04f0178080038019), (81,0xd5e1c506a030015c0ad04881e408203e), (90,0x197025c0ff06a033c17e0ae05602a014009f042013c07c030), (102,0x357997038a14107003501800ae056027c12208002080f807001c), (113,0xcb814106f02b81580a8050027c11c08404001b809e04502080f8070030), (125,0x75638197e8aa812e05602a00c804f01f00c005e004), (128,0x197826c0de05702b01500a004f827411c08402080f807a038)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d852c82012004f015b0013c09bc004f03a30013c241c004f03850013c31cc004f04b30013c1bdc004f0c8f0013c1fcc004f08150013c2dd4004f036d0013c0ed4004f01630013c0e2c0d3d0025820c80096082a002583a5800960d06002582098009600a2044e8003c000c000f042b0003c10a4000f00010003c11c4000f03230003c0994000f082b0003c1074000f026f0003c09b4000f0d610003c316c000f00070012c0094004f0b090013c063c004f018d0013c0efc004f03c10013c009c005b026b0016c040c005b0a1f0016c008c005b0a210016c0394005b05830016c2794005b08d30016c0174005b006b06004009e1ac2002782158009e04da002781378009e0322002784a58009e1612002780908009e037a002782148009e0646002784158009e083a0027820c8009e082a0027862d8009e005a002781fe8009e00b60027811d8009e063e002781958009e005e002783668009e092e0027831d8009e0c32002782128009e0f520027812c8009e004e006380a18018e13ca0063809f82f3a004f026f0013c3714004f00270031c020400c706810031c038400c7009d02a3400be18b6002f81fe800be003209168016c09bc005b026d0016c0634005b018f0016c091c005b04290016c0994005b0c5b0016c030c005b002d0017c1b34005f063b0017c1304005f06ef0017c10b4005f05fb0017c024c005f03f10017c02840f45002d862d800b61ac2002d8415800b6083a002d820c800b6082a002d8214800b60856002d8061800b6004e002d8037800b600d6002d8034800b604de002d81de800b604da002d80c6800b6031e002d8584800b60646002d820d800b6122e002d820b800b60bda002d8209800b60bf2002d83a5800b6064e002d809f800b617fe002d8612800b610c6002d82fb800b61a1e002d8368800b61806002d8041800b611c6002d82e7800b61836002d85b2800b6013a027e8013c09bc004f026d0013c0634004f018f0013c091c004f015b0013c3714004f00810013c1a04004f074b0013c12fc004f009d0013c104c004f04170013c106c004f06cd0013c1bbc004f0cf90013c024c05290025821580096000e00258090800960006002586b080096037a0025821480096000200258238800960646002581328009610560025820e800960832002581378009618b60025805180096004a002781358009e1746002780818009e142e0027850f8009e088e002784278009e187e002780f68009e0c32002784a48009e192a002785118009e0042002784698009e01ca002780be8009e13ca0027802e8009e00d2002780358009e18060027820f8009e0dee002783838009e0e02002786028009e089200278013800b611aa002d809f800b60866002d85b1800b60f2e002d8609800b616f2002d8319800b6138e002d815e800b6005a002f818a812d2004f0043014840096014600258003800960856002580008009606460025841580096083a002586b08009618b6002580128009e0286002781fe8009e027e002785ff82792004b00a30012c10ac004b00070012c0484004b00030012c3584004b01bd0012c10a4004b00010012c0c8c004b082b0012c1074004b04190012c1054004b026f0012c09b4004b0c5b0012c0184004b00670012c01a4004b006b0012c030c004b00f90012c0334004b002f0012c104c004b044d0012c236c004b04170012c113c004b00270012c1f2c004b044b0012c21cc004b00250031c125c00c7063b0031c30d400c706190031c18fc00c704510031c00ac00c70b430031c04fc00c7052d0031c255400c70dad0031c232400c7078b0031c21a400c704270031c112400c70a970031c0d1c0b01002b8323800ae092e002b8193800ae1b1e002b8326800ae0f0e002b80158018e05e6054e8012c20ac004b041d0012c028c004b002f0012c236c004b04190012c000c004b00070012c0184004b006b0012c030c004b00f90012c0c8c004b00010012c0334004b04130012c1134004b044f0012c009c004b07cb0012c019c004b044b0012c21cc004b03270012c107c004b00690012c3584004b042b0012c06f4004b04290012c0994004b06f70012c1c1c004b07010012c009400c708d50031c04fc00c704330031c36b400c705cf0031c364c00c700290031c00ac00c70bf10031c185c1255002581918009600020025800180096000e0025805180096019a00258380800960dba00258383800960f1a0025841580096083a002580178009611b60025820c8009600c2002580358009601860025807c8009608260025822680096089e00258013800960f96002580338009608960025843980096082a00258214800961b56002583a38009604ca002586b0800960882002580318009600860025803c8009610d20025810780092008704150021c36ac008707470021c11c4008704470021c213c0087069d0021c252401f5002784158009e083a0027820c8009e082a002782148009e1b56002783a38009e0856002786b08009e008600278013801b6027e0bfe8013c18ec004f026f0013c10ac004f01210013c3584004f01bd0013c0574004f06c30013c20ac004f041d0013c1064004f04150013c10a4004f0dab0013c1d1c004f03270013c0004004f04410013c009c00db006d0043c0954010f035d0043c3054010f017f0043c05040d01006d8000801b61056006d820e801b60832006d820a801b61686006d824b801b60c32006d831d801b60c8e006d8137801b60856006d8090801b61ac2006d80de801b602ba006d8361801b6064e006d8214801b604da006d862d801b617f6006d83bb801b6084e006d86e6801b6041e006d8417801b6084a006d860a801b606b6006d80a0801b602fe06808021c09bc0087042b0021c048400870d610021c06f40087015d0021c1b0c008703270021c10a4008700010021c0c8c0087082b0021c1074008704190021c105400870c5b0021c1e34008707010021c30540087013f0021c0504008706810021c110400870b410021c021c1b99) (ReplayFast.packedGroup 3 0x5d8212801761276005d821b8017615b2005d852c8201200b7026f002dc056c00b70081002dc1d2c00b70413002dc105c00b7041b002dc06f400b70121002dc1b0c00b70421002dc1b7400b70635002dc10b400b70243002dc026c00b702a7002dc21a400b7009d03b6400b61ac2002d80ad800b6047e002d80de800b61056002d820e800b604de002d8136800b618b6002d865d800b616a2002d848c800b60ebe002d8257800b60746002d81c2800b60836002d8012800b6022e002d85ee800b615ea002d8541800b6120e002d865c800b61296002d8013800b6092e002d831d800b60c32002d804e800b6084e002d8391800b60ae6002d843e800b6066a002d8212800b61276002d821b800b615b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b820a8016e04de005b81368016e18b6005b80ad8016e005a005b80268016e0102005b83408016e0e96005b82098016e089e005b837a8016e1986005b801a8016e00a6005b86398016e070a005b82258016e1126005b802d80176092e005d831d801760c32005d804e80176084e005d83918017603da005d82b98017610fa005d819a801760dd6) (ReplayFast.packedGroup 1 0x16e000e005b811f8016e0006005b86b08016e0856005b80de8016e0852005b80008016e1056005b820e8016e0832))))
def a20 : List (Nat × Nat) := [(3,0x35787141800ae04881e408203e), (18,0x18d815c09e04e010407e01c), (19,0xd6065d0e283c41a80cf05f02ec16e0ad050824411808a), (21,0x358955025c12c06002000cc04f022810407c03001780b4052024), (22,0x7142c00e006a033c15c0ad04f0244100079027810407e01c), (23,0x32e05001c80c506002b8122084040010407c038), (33,0x1abcbf412e07002b015009c032018009e03e01800bc038004), (45,0x1abc38a16006a030015c0ad04882000f2041)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5b001ac1d2c006b04bf001ac1a04006b0413001ac0274006b0417001ac113c006b0cc3001ac106c006b00350028c014c00a306cd0028c125c00a304c10028c186400a304270028c076400a30c810028c083c00a304250028c1d0400a300590028c1abc00a30c230028c02a4052900498215801261612004983fd801260dfa00498137801260786004981df8012604da004980c880126031a004980c780126076e0049811f801261ac2004980de801260852004981918012610560049820e8012618b60049865d801261232004983af80126004a004981d28012610320049820d801260c9e0049865c801260d9a0049809d80126092e0049831d801260c320049804e80126084e004980168012601860049801980126196e004981938012600b20049811d8012613ca004985e78012610020049808e813d2006708190019c0e14006704b30019c1fec006701bd0019c09bc0067015b0019c31cc006701170019c20ec0067087d0019c13d40067093b0019c2dd4006707670019c07ec0f21002d8366800b60982002d8137800b604da002d80c6800b6031e002d8123800b600fa00848014c001c0053023f0014c000c00530d610014c10ac005301bd0014c00040053026f0014c00a4005b002d0019c0484006700330024c04fc0093052d04aa400ce085600338000800ce000600338003800ce005200338016800ce127e00338026800ce047e003386b0800ce037a00338238800ce0c5e00338191800ce10560033820e800ce08320033820a800ce04da0033862d800ce0e9600338340800ce08260033820b800ce089e0033837a800ce198600338024800ce00a6003381fd800ce063a0033818f800ce065600338556800ce02b60033802d800ce017a00338070800ce117a0033801980146092e0051830c80146084e005182128014603da05728019c09bc006701210019c06f40067015b0019c1b0c0067041b0019c10840067078d0019c18d40067042d0019c090c006700ff0019c026c0d15002d811f800b61ac2002d8215800b6037a002d8214800b60646002d8132800b61056002d820e800b604de002d862d800b61976002d85a8800b61232002d83af800b6004a002d8259800b6074a002d81c2800b60836002d8016800ce196e00338193800ce00b20033811d800ce13ca003385ff800ce07320033802e800ce023a0033867d800ce092e0033830c800ce084e003380f6800ce190200338107800ce0dd60033865e800ce0ff60033827a800ce091a00338400800ce1a4a00338576800ce027600338285800ce02ae09508016c20ac005b041d0016c2d44005b09190016c0094005b0af50016c32e4005b075f0016c106c005b03850016c0e94005b04af0016c32ec005b023f0016c3584005b01bd0016c0c8c005b026f0016c09b4005b015b0016c00b4006701170019c2f7400670a830019c0384006700ef0019c241c006700270019c252c006704970019c191c0067063b0019c18640067009d0019c109c006707d70019c15cc0067087d0019c10f4006704250019c24ec006704310019c0cac00670a590019c2a6c0067093d0019c092415b100298003800a6047e00298001800a61ac200298215800a6037a00298000800a604de00298030800a600ce00298034800a601860029806f800a600b600298028800a6024200298014800ce027e00338296825520053042b0014c24fc0053004d0014c08fc005304290014c0c8c0053082b0014c1074005304190014c10540053026d0014c358400530c5b0014c1d2c00530aad0014c1a04005304130014c236c0053044f0014c1bd400530cc30014c0124005300530014c00a4006704970019c18ec006706190019c0274006707230019c109c006703350019c07b400670c810019c083c006704370019c10940067069b0019c2b64006702630019c20140067020b04e9400a60e9600298209800a6082e0029820d800a6089a0029811f800a604ca0029820a800a60f1a0029837b800a600c600298637800a60896002983a3800a6112600298220800a60c6a002985a0800a60b9e00298019800a60052006d832482d9a00c7042b0031c252c00c703850031c24fc00c701210031c06f400c7026f0031c057400c709750031c0e6400c709b50031c1fcc00c707430031c13dc00c701370031c24f400c707d90031c208c00c705190031c296412750051806f8014601860051800380146047e00518001801460856005182148014600020051841580146083a00518136801461ac20051862d801461976005185a8801461232005180128014615ea0051865c8014600a20063824b8018e0c760063830c8018e013a006382138018e0e46006380f68018e128a006386408018e066a006381078018e086e006382128018e0d360063856c8018e04c6006384028018e041609d28028c001c00a3082b0028c107400a30b510028c246400a300010028c009400a30af50028c1d7c00a3041b0028c030c00a3005b0028c08fc00a300030028c099400a30d610028c017400a309e50028c10ac00a3075f0028c106c00a3078d0028c252c00a3082b0028c107400a30cb90028c32dc00a303270028c246400a30b510028c030c00a3023f0028c10a400a304710028c099400a304190028c09b400a30c5b0028c014400c7009d0031c20fc00c7076d0031c345400c708eb0031c327c00c702510031c112c00c70a730031c186400c7020f061b401460ebe0051820d801460f1a005184a58014610560051820e80146196e00518193801461232005185a88014619760051811f801460832005182238014609760051830c8014614b6005184a28014614e6005181078014602d2005180b0801460e9a005180288113a00bb042b002ec1bdc00bb07fb002ec1e3400bb094b002ec0e1400bb03a5002ec12cc00bb01bd002ec09bc00bb015d002ec2ffc00bb010d002ec25d400bb0399002ec047400bb0519002ec33ec00bb0cc5002ec13d400bb03f7002ec34b400bb0d25002ec200400bb0a05002ec291412a1) (ReplayFast.packedGroup 3 0xa23001ac0084006b03bf001ac0f04006b06cd001ac160c198100298003800a6000600298215800a6085200298000800a6064600298415800a6083a00298137800a604da002986b0800a618b600298014800d6031e003580c6800d6077e003581e1800d6009200358026800d6006a0051809f8014617fe005184318014610c2005184f28014611a6005186608014619860051802c801460d9a00518209801460bf2005182fb8014600d200518061801460c7600518260801460eaa0051818a80146111200518397801460bf6042c801ac10ac006b026d001ac09bc006b0191001ac252c006b06fd001ac0634006b018f001ac08fc006b0429001ac0c8c006b082b001ac1074006b0419001ac1054006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x784d68001e08860007853d8001e0e02000780048001e19ce000783968001e15220007829c8001e0a82000781808001e0ff20007817c8121a000704710001c09940007026f0001c35840007042b0001c06f4000700030003c001c0053023f0014c00a4006b026b001ac2e8c006b0103001ac285c006b0a1f001ac111c006b0c3f001ac1864006b) (ReplayFast.packedGroup 0 0x1e083e))))
def a21 : List (Nat × Nat) := [(1,0x1abc38a0c005702440f2041), (3,0x6b032e95f838a12e08f03f819c03e01800bc04001f), (22,0x197438a16006a8278100079030816009e020), (25,0x1c507f83c41c80dc06b033c1980c805f02ec16e0ad04f0274122084), (46,0xd6065d0e283e01e20e006a030017c0bb05b82a413a091), (49,0x7141f00f107203801a80c005f02ec16e0a904f824410803a)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xa8d0028c0c8c00a30c5b0028c017c00a300df0028c01ac00a300650028c358400a3015f0028c20ac00a3041d0028c106400a304150028c09bc00a3078d0028c1b7400a307070028c1c0400a304430028c1bdc00a30ca30028c002400a30ce70028c36ac00a3099b0028c1d1c00a304410028c001c00a302130028c251c00a3097d0028c137400a3044b0028c096400a307d10028c31ac00a307bf0028c032400a308070028c1e7c1a61003586b0800d602be00358191800d604ca00358137800d604da0035862d800d6037a00358138800d61bd2003586f0800d613d20035801a8014600a2005380a48014e17fe005384d98014e0a5a005385b18014e17ba0053840d8014e122a005382008014e1662005382e08014e156a005381118014e042e005380c38014e04ba005385e18014e00be005380348014e00a60059847c82aba00a7041b0029c303c00a705ed0029c337c1655005186b08014604da005181378014604e2005186f480146006a005185b08014613d2005186f08014606460051841580146083a0051820c80146082a0051862d801460e9600518341801460532005181478014608260051820b801460836005182168014608420051814e8014600a20053802f8014e155a005382548014e042e0b988028c1d2c00a304130028c105c00a3041b0028c09bc00a3026d0028c030c00a300df0028c03e400a3076b0028c341c00a302550028c264400a307d70028c1fec00a3009d0028c1a0400a3014d04d5400d603da003585aa800d6128a0ab88014c3584005300030014c057c005300010014c0c8c005302650014c20ac0053041d0014c09bc0053026d0014c316c005301c30014c16d4005301510014c33a400530daf0014c08640053098b0014c2a3400530029001ac0eac006b0ae1001ac26bc006b0225001ac2cf4006b08c3001ac27b4006b0993001ac3414006b0251001ac192c006b0259001ac077c006b01a9001ac0694006b09e5001ac1c64006b085f001ac017c006b0223001ac26dc006b024f001ac0194006b0069001ac037c006b00ed001ac2b54006b0b11001ac1d34006b0755001ac1a8c006b00350028c107c00a300490028c186400a304970028c1c0400a30159022140126084e004982128012608160049856f812b2006b03ab001ac29dc006b04af0607400a619d200298546800a61ac2002986d7800a6064600298415800a6083a0029820c800a6082a0029862d800a60e9600298341800a60826002984eb800a6082e00298227800a600be0029820d800a6135a00298032800a600d60029823a800a60e8e00298220800a6000e002985a1800a6005200358226800d61b3a00358004800d611e604b08014c358400530ce90014c36bc005304970014c1864005304270014c03e4005300df0014c09bc0053015f0014c070c0053098b0014c0864005305b50014c0c8c0053026d0014c278400530b930014c27b400530d6d0014c10940053024b0014c308c005307d70014c0cd41a0d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4868029c358400a702130029c0eac00a701490029c057c00a709110029c045c00a709070029c251c00a7099b0029c26bc00a70a2f0029c2cf414fd005180008014600060051801480146006a005185468014606460051841580146083a0051820c80146082a00518136801461ac20051862d801460e9600518341801460826005184eb80146082e005182278014600be0051820d8014600ca005180618014601be005180768014601f2005180288014e092e0053831d8014e0c320053802980166135a0059821380166016e005983b58016619da0059858f801660fae005980048291a00a7063b0029c1d2c00a704130029c105c00a7041b0029c105400a706830029c09bc00a702130029c014c00b3044d002cc016400b70b61002dc23d400b70297002dc251c00b703f7002dc28ac00b7029f002dc219405450059810980166092e0059830c801660c76005985468016602be005981378016600120059863e801660ed6005980a280166084a005981d6801661502005984a38016614560059800b80166037e007c8029c084c00a7074b0029c104c00a704170029c106c00a70a8d0029c09bc00a70053002cc2d8400b308f5002cc0a5c00b30947002cc0704145d005381d48014e04260053824b8014e0c320053831d8014e04de005380048014e18fa005383b58014e028a005382128014e15020053853e8014e128e005382d7801f200a300010028c1d2c00a304130028c105c00a3041b0028c107c00a3) (ReplayFast.packedGroup 3 0x5984cd801660bd6005985348016612ea0059826e8016603520059812d801660bee0059838c80166044606c68004c084c001304130004c02440013006b0004c019400130a8d0004c057c0013026f0004c002400b30dab002cc1c4400b30749002cc104400b307f9002cc002c00b30401002cc0ffc00b3098b002cc127c00b30ac1002cc293400b30245002cc097400b30ca3002cc022c00b3008d002cc155c00b30ce7002cc0bec00b3030302434002e0426000b82098002e00d2000b80a48002e02be000b81378002e04da000b84a38002e1336000b84d78002e14d2000b84ba8002e167a000b812d8002e0bee000b83aa8002e0ca6000b818a8002e0d8e000b808a8002e0016005982a88016605fa))))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b82d48016e06d6005b80e58016e081e005b84e58016e169605f0802cc0eac00b30149002cc358400b3015f002cc244400b30117002cc241c00b30473002cc266c00b30d05023e4002600d2000980a480026151a000986b08002602be000981378002618b6000981098002600a6000982fc800260012005985b08016611f60059822180166128e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5f9002fc17b400bf0069002fc09b400bf05f7002fc2c7400bf0d4b002fc0c5400bf0385002fc364c00bf034703de4016e1ac2005b80af8016e04da005b862d8016e0e2e) (ReplayFast.packedGroup 0 0x6182468018603be0061838c8018602260820802fc0e5c00bf041b002fc105c00bf))))))
def a22 : List (Nat × Nat) := [(4,0x3581abcbf01c50a083fc1c00d4067030415c09d048821008203e01c00c005e01f), (5,0x1abcbf05540e285041fe0f107203801a80c104e824410804f01f00f0070030016808003e00e), (20,0x1abc38a0e106a02b813c09104001e408203e), (26,0x1c5070035019e0c1057027812208003c810407c01c), (36,0x76b0be05e01fc0fc04202000f206802e00f0070036), (40,0x1abc38a0d4057027813809104001e408203e), (41,0xff06a03141820ad04e8244108041), (44,0xd4062830415a09d04d0244108041), (45,0x32e155038a0fe07e034019a0c105b8274134091047821010004101c00bc05a006), (47,0x357997038a14107f03241820be05b82b81580a8050027812c091047821009e04101f00f0070036), (48,0x3c41c80d406803301920c506082dc1600a90500274122084)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1786 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1786 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1786 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1786 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1786 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1786 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1786 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1786 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1786 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1786 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1786 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1786 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1786 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1786 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1786 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1786 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1786 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1786 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1786 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1786 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1786 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1786 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1786 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1786 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1786 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1786 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1786 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1786 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1786 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1786 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1786 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1786 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1786 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1786 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1786 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1786 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1786 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1786 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1786 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1786 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1786 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1786 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1786 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1786 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1786 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1786 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1786 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1786 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1786 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1786 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1786 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1786 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1786 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1786 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1786 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1786 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1786 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1786 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1786 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1786 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1786 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1786 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1786 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1786 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1786 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1786 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1786 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1786 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1786 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1786 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1786 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1786 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1786 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1786 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1786 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1786 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1786 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1786 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1786 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1786 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1786 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1786 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1786 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1786 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1786 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1786 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1786 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1786 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1786 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1786 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1786 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1786 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1786 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1786 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1786 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1786 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1786 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1786 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1786 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1786 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1786 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1786 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1786 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1786 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1786 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1786 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1786 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1786 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1786 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1786 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1786 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1786 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1786 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1786 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1786 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1786 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1786 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1786 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1786 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1786 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1786 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1786 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1786 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1786 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1786 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1786 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1786 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1786 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1786 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1786 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1786 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1786 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1786 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1786 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1786 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1786 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1786 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1786 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1786 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1786 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1786 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1786 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1786 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1786 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1786 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1786 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1786 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1786 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1786 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1786 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1786 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1786 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1786 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1786 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1786 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1786 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1786 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1786 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1786 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1786 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1786 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1786 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1786 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1786 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1786 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1786 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1786 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1786 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1786 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1786 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1786 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1786 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1786 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1786 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 64, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<1786 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg175 : ∀ i : Fin 64, outRef (11200+i.val)%2≠0 → outRef (11200+i.val)/2<1786 ∧ newAt (outRef (11200+i.val)/2)=(11200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg176 : ∀ i : Fin 28, outRef (11264+i.val)%2≠0 → outRef (11264+i.val)/2<1786 ∧ newAt (outRef (11264+i.val)/2)=(11264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11292) : outRef i%2≠0 → outRef i/2<1786 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11292 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11292 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11292 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11292 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11292 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11292 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11292 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11292 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11292 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11292 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11292 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11292 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11292 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11292 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11292 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11292 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11292 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11292 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11292 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11292 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11292 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11292 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11292 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11292 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<11292 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<11292 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<11292 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 58, newAt (1728+i.val)<11292 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1786) : newAt i<11292 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
