import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x10006340fd440218d86cb18c870d16c06831a005801b186d019fc67d19f02c70b305683c94f133c00242050c4de16b010616b457d02ec0b913584cf02e04ce1334512144c50d143006a142c4da3c3029c0a8c33c0a683880fc022a0bf436d0c0c06101800af02a40f303c00e302c4041 else 0x191483b191c83d204480f245858616347e2162c7e03dfcf7a3dd0f693d18f07122048920d4837107089d22cc80d202cf6f1f787dc1f6c2e50b7c7d80b887d40b908291f588063dccf453c64f06094014c044010f1fac10d04307e71f6479401d00731ec00721ea07a73d08f163c0c3f9) else (if page < 3 then 0x2fd0b0c2c28b072af8a9b2a58a3528c8a301dc47771de0f8f3e38f8c3e24f833df8f773d90f5c3d28f303c78f8b3e208be24847111c4c8b61c407121c508b8246cf8a3e1cf4822ac6d91b6c8a01b686dc22889063e18f803decf753da8f613d1cf2d3c20847197465a196465819a066a else 0x3968bd72f44e5c2f50e772b94aaf391ca64393cd903874c8b3238d813204dd23220d7c37dcc8a35f8dcf358cc5c3580df83110d48310cdab378cc203734c1d344cbf91a28bc03430cf32c58cf12c54cef2c50cec33acadc3504d3f2b68d3e2974a5b13c8bef30ecad52b4cc3530d0a53)) else (if page < 6 then (if page < 5 then 0x2470912241c8e423288c122e48ae21948431fcc7e41ee07461ca07151bd86dd19c464f18045b5147848d108c3520c4c2e8095c14e04480c238a8e2b38c0e2c38c4ec938c8eca3bd8ebd3af0ef837fce003ad8ee03bc4ef4375cdd93618c6531a4c64318ce7d3090c23398cbd22f54bd0 else 0x206c81720507fb1fd87f41f247c41f007021bf46c01adc620187c61e185c613184060d183060718185571558551153c54b1528549150454014d03d20f443cf0f303c90f143c20f043be0ef43b60ea82860a0427e09e827109b8262366c67533784cc26dc9b2269c99b266498024c0923) else (if page < 7 then 0x2b2ca5e2924a4328cca1328e85b116d07f216c87f0245c51d1edc4ee0dec7ef22d07ee1fb48b01ed089e22707b2226488c2220886221c885129c38b0e2413e0d9433f0cf40b40be410903d80f403a40e70158054014404a00fcfa83e8c99c262c8d4234c8d1223c88e2234889207481c else 0x3288e9a3a24ec027c49fd27a4db625c4220087002621809ea1704cbc33386de3528d681e3c32a2250ccf1a8c0751b80b2e28889b82d34ab53744dc2275ce733b94d183954eda3b54cfd33eced83b40ecd39c4eb03004e523a70e9f3348b1330e4c382c34c212a84bea2a70c0f2b3cacc))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xa5c8843e54030034c9763bc0d1b3670e3838f86ec1db49f90afcafe08cc3511620c0405d08c530a4aeb198c6e7380cd1c189489310283f11c14db132e4c771808801157c32b015cdde3e9424a24943d927609dc189ca2a01a09d628202363ea8e0708109da37d4c932764e883248c91 else 0x2c383150c5886b0024018005c599166c4fe14085000d880372598967239c8e526b88eb0e903a612944a40e143860cdc338269489822008af3e987bf1f448033e848043e886c31c1cfa01c18f9f180c690181068f1570f9c1578f9b3e5cf983bb08d9236887c20908251f406c41a44296) else (if page < 11 then 0x29a4d1a2e4876400a0afd1340a832be0a6628b4b542d385050280e572c04cb63408b513860bdc2f84be029c4ca632a8ca73814ca92bc8e1a3a9450634e87651d9cd223480ec3301ce760284c853678d782ad8a25372cc5430c8aba2adcc723034a1728a4b6035c4dee37b0ded35dcd3d else 0x27a0db00d1809b03dc9e5290010b13bc9ef3698a072bcc7682ef409201e48a51b8c445097c0cd0cc402c112471a230c1f113d41cf074820d1e8c734083020b083c3560d600991cbc732211412904942ec141cb3130a0df63a84a3c1d8cbe32d74b5f2aeca8634ecb2f385ce1930b0be2)) else (if page < 14 then (if page < 13 then 0x217c52d06b01ab218485e099448c36bc8e90784cfa1b581b123e083202b456f15c01e606cc1de10f88fc20c082f3bdc2e707d8978192472a10409fa25c0448268489505ac9a4265419207fc1bb148c43f18a84fb072c4fa27549bd01f49c00a4c9bf0a448161d6c9c80d149d127109d2 else 0x1080bcf08dce28243865c08e02070c30c973264762079461408ec42208b823c2124df02174653252048e2de0bcc2e94ba72f1c564123cbc93230ca10d4c15d20e46ce1c2c3bc2bb45891588a8725ec75e3b2c21318f463c18e81e815c41e70af8e1315b81af14ac7171d84bae2f341d6) else (if page < 15 then 0x1638742099c57509a02762e3cce315ccb4921188260ed4ba42204b8321e8986167c850186c6a42258b2c3600611236040510907591640daa080867007909812d0c5782d58630103091f16e485a20c4afb1cc485c24b4d8d2f14b9c1cac2da1a0883315dc72932003fc08d453f0774848 else (if page < 16 then 0x3b30aee00006082f381ed232486207ac1ea07b070a15a45821b2474e020425a220824d158c25615e86ba13e443033d0bac3234b68085453614942c318542090924618105c8e814a82161424521230874714986c814dc27f15c884010103ca02508441f6808215d074323a8093027024c else 0x3eb82b7119846708407ab11383fb3b50d9d11a08cb0b447ad160cb28218cd5f147c6ab07701e931f025806c061624b84162ef8b46118cb420ea4c7a06a0db206a4c983610458096c195094c576095060b0658223092028220602750f203e416dc52424bc61c356cd03)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3ec0fb03ec0fb03ec05633ec04e81c5cfb019acd65110892b3ec06bd3ec055c23408cf3ec07cf3ec040226cc45c3ec0fb015a055b3ec024a31f4fb03ec023f0814fb01cb04033ec0fb00728fb00894872078020215c052622d89b226a01de15e05770fc4e16248091f2344fb00000575 else 0x18006010770fb03ec0fb03ec0fb03ec07133ec024e3ec01c80ec072d3ec0b5534948dd3ec0fb01c48c7f080c7330ebcfb03ec0fb0246cda23ec04433ec022a3ec0fb03ec08753ec0fb0091cb2c2060fb03ec0fb03ec0480236461021c47113ec0fb03ec0fb0090c8dc06588be1ec8fb0) else (if page < 3 then 0x3ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb0154cfb03ec07193ec0fb02148fb03ec0fb03ec0fb03ec0fb03ec01f93ec0fb03ec071f3ec07203ec01dd3ec079b else 0x3ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0cad3ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb02cb8fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb0)) else (if page < 6 then (if page < 5 then 0x3ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb0 else 0x3ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb0) else (if page < 7 then 0x3ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb0 else 0x3ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb0343cfb03ec0fb03ec0fb03ec0fb03ec0fb03ec03e73ec0fb03ec0fb03ec0fb03ec0fb03ec0fb0))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x3ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb0 else 0x3ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb0) else (if page < 11 then 0x3ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb0 else 0x3ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb0)) else (if page < 14 then (if page < 13 then 0x3ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb0 else 0x3ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb0) else (if page < 15 then 0x3ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb0 else (if page < 16 then 0x3ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb0 else 0x3ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb0)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x7f01f80dc03ffc07e037017fe037017807ff80fc07601ffe03f01d80bff80fc076037fc076037017ff03d80fc077ec076033015fb01f80ec067f80f4076033f203901b80a7c8104072037fe07701f80dfb80fc06e033ee03901b80cff01c80dc067c4062029008f101880b4023c406202f014cbc2532f08fcbc223f80bc04e00fc405a025006fa0310168097f01d80bc057ac05e02b005eb01d80bc057c40d2031014e90148094013880a404a009e4062029012e9014809c04b4809c04a009e4052027012e20290138097f01b80bc04f9c06e02f013e701b80a404f9c05e029013de029013801f701780a404f4a065014809642117c202100c80470808403a011c202100f8066100f80640238404201f00ee102f808403ff808403e00f8403e01b00bdb01d807c0375c06e01f00bd700f805c00fb807c02e007a202100880261008803c0133c03e00f005cf008803c0173402200d005c9014804401348044012007,0xb0b0add0aaf0a820a540a2609f809cb099d096f0941091408e608b8088a085c082e080107d307a507770761074b0735070806db06ae06810653062505f705c9059c056f0541051404e704ba048d045f0431040303d603a9037a03640336030802da02ad027f0251022401f701c9019b016d0140011200e500b70089005b002d0000) else (0xe206f03380bf881bc0ce04fe206f03580bf881bc0d604ffa0710368137881b40d604dfa07103681af881a4092029f207103480a7c81c40d2049e206903380a7881a40ce049b0853ec214db08526c2141b084bec2111c205d02c80870817c0b2021fe05f02b813ff817c0b604ffe06102f807ff81840be057fe06102f816fe81840ba04dc205d02d8136b2145f206102c8127c81640ae049c205902b8127881840a2011e20510248047881840a2049e205102680478814409a049e20510278047881840a204fe205102781278814409e04da785269e12fa7847e9e1119e04b023803f6813409600dd604f025802ed813c09600bd605b027812ed813409600b9e04d025802f5813c09a04be20690288126c812408e045ce04f023801eb813c08e007ce057027811f3812408e007ce057024811f3813c092047a084be8211fa08447f80fc05e01f,0xa300a0209d409a60978094a091c08ee08c0089208640836080807f207dc07c607b0079a07840756072806fa06cc069e06700642061405e605d005a205740546051804ea04bc048e04600432040403d603a80392037c03660350032202f402c60298026a023c020e01e001b201840156012800fa00cc009e0070005a0044002e0000)) else (if page < 3 then (0x6b82dc13e097d1066824411b9a0ad0488236b413a091046d6824411a08bd1064824411392099048822724132089043e4824411208799048822410f020710308106040f2071020c081f40e2041bf85f6fe179bf85c6fe161bf853efe14dbf8526fe13bbf84defe12fbf84a6fe11fbe85c6fa161fa0750368177e81ec0ea06dfe07b02d80eff81ec0d603bfe07b035816fe81ec0b603bfa07b03580eff81f40f603bfe07d03d816ff81f40f606bbc85c6f2161bc84bfc81dc0ea059fe07702b80dff81dc0ce037fe077033815fc81dc0ce037fe07903b80dff81e40ee057fe07903b819ee2161b8853ee214db88526e2141b884eee212fb884a6e2111b803c010007103701b00d0050b803c010007103701b00d0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030e206d02880c7881b40d2031,0xa2b09fc09cd099e096f0940091108e208b308840855082607f707c807b2079c07860770075a0744072e0718070206ec06d606c006aa069406660638060a05dc05ae05800552052404f604c804b2049c04860458042a03fc03ce03a0037203440316030002ea02d402be02a80292027c0266025001ec0188012400c0005c002e0000) else (0x3841a20cd064f0834419e091d10678324123c20d106783274419e0cd048f0834419e0cdeb066832c117b20d106482274419e0c9063f3835c18e087e706b833c18f820bf05c82c6020ff06082fffc17e0bb04fff830417e09fff06082fc15f820bf057827ffc1820bf05be082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb04fe082fc1760afc105f82ec16ffa0c105e82b70417a0ad04ee082f41760adff07d82fc177f60bb059826fec1760b3055df82ec16609bbf05e82ec1670107c8304173f20c105c8267e41820b905be082e416e099f705b82cc14f720b7059825eec16e0b3019e082c415e091ef05782ac14fda0bd0568296f415a0a5046f682c415a0a5b1056829411b7a0b10568296b41560a5046de82b41560a5b105682ac14bd60ad055822fac1760ad055f582bc15a0abaf05682ac117760af05682af9c16e0a7043db82bc14e087e5054829404bbe09f04d825f6c17609f04ded827c13608bbb04e826c117b609f04e826eec13e09d04deb82dc12e087,0xbc20b930b640b350b060ad70aa80a790a4a0a1b09ec09bd098e095e092f090008d108a208730844081507e607b707880759072a06fb06cc069d066e063f061005e105b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 6 then (if page < 5 then (0x3ac0d7d2069e7033f081877c0bfba05ddb02dec8167440a39e04fcb025e481271c08f7e03fbd01edd80eee40736e037b1018d780beb405b5602ba7013d080867c03f320199700bc880463c01f1a00d8b005c48026020f90708306020fd0708306020fd07c8306020ff0708306020ff07c8306020ff07c8386020ff07e8306020ff07e8386020ff07e83e6020fd07a8377f41f60f506ec041fe0fd07dff83ec1d60bbff07e83ec177fe0fd07d836e020f907a83a6020f907b83d6020ff07c83dffc1ee0d705bff83dc1ce0b7ff077833c15ffa0dd0668277f41c20dd04ef0837419a09ddd06d833413bc20dd06d8337e41b20c904cf08364192099f90708364193c20d10648247841a20cd048e88334192091,0x88e08790864084f083a0825081007fb07e607d107bc07a70792077d07680753073e0729071406ff06ea06d506c006ab06960681066c06570642062d0618060305ee05be058e055e052e04fe04ce049e046e043e040e03df03af03800351032202f202c2029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xf806701e009dc00ce030013b380aa04efe06601f8099c00cc03001333819804e0267f03200fc048e006401800919c0c80270123f817407e01d7002e80c003afe05b01f806dc00b603000dbf815c07e0177e02b80f802ef805701e005dc00ae03000bab80aa02ece057013805d980ae02600bb2015c0480175d02b807402eb605700d805dfc0a803f00a3f015007c0147002a00c0028a802a80a33815004e0146602a0098028c80540120051740a801d00a2d81500360145702a005c028fe04f01f803df809e03e007be013c07800f7002780c001e9e02a807b3813c04e00f66027809801ec804f012003d7409e01d007ad813c03600f57027805c01ea804f00a003dfc09003f004380120060008480154021900900240042b812002e0085402400500109e0480078021b30596cc065a505269404901040ff81fff40fbf607bf903cfb81dfbc0dfda06d,0xa4c0a1d09ee09cc099d096e093f091008e108b208830854082507f607c707980769073a071806e906ba068b065c062d05fe05cf05a0057e054f052004f104c2049304640435040603d703a803860357032802f902ca029b026c023d020e01df01bd018e015f0130010100eb00d500bf00a90093007e00690054003f002a00150000)) else (if page < 7 then (0x9b047822f1c14e087c7047821e5c11e08797044821e9410b16087d604b015fb03580afd81ac097b40d602bda06b025fb03681afb819c04fdc0ce047ea065012fb02d806fd816c097ec0be05bbe05b025dd02d812ef81740b7dc0ae047ee05f02bf702c815ec815c08f7c0b2057ea055ba055b2055b6055ae055940477404201df404201d8403a00d8403a01bb202100cf202100cc2019004c201900bcb015802e5803c0175803c0172c01a00bac01a00b8e00f003ce00f003dc01e0078e009003f802400fc08ddfac0d3bfc0fc03f01f3f81f007e03c7f03800fc060fc07001f00c1f00e003c0183f80fc055fc03e0157e00f0055e00300157f819c07e0277e03380f804e,0x824080207e007be079c077a07650750072f070e06ed06cc06ab068a066906480627060605e505c405a3058205610540051f04fe04dd04bc04a804940480046c045804450424040403e403c403a30383036303430322030102e102c002a0027f025f0240021f020101e901d101a201730144011500e600c400a20080005e002f0000) else (0x4001c20de0668324141b40d6ff06f833ffc1c20dfb404e0260109c20c105a0284109820b40508244109f80f807a8390169f00f507202d00e955005e011007d5400f804401f550014006e006703300e2051e105a0284122084c8048823409804801677839019e0af0517f83bc1c80cf0515e010007903b01a00c204901c6d03301960abd2839415ba50608106d415fc038018afe055ea0730390145a501ad380dc05e028013c094007bc02000f206802a80e2f814009f04d025811dac0b604c025c10d4408a0430212f81600af055029811db40ba04e026c115b305d82df4a0b5af051024411e084ef075832fec1de0ebef073829fbc1ce0c7f7077839fbc1d20e7f50728297a41ca0a5eb073f583979c1cbf60db065ef83741b7be0d704bef835c18fbe0d906bed835e94147ba09d046ee82741377a09d04dce826c11bb20b904cdc82641137209904bcc825c1133a099cb047822eac11e08b,0xac70a7d0a680a460a2409f509b9097d0941090508d308a1087c0840080407bb077f074306df06b0068d066a0638062005f105db0584053a04f104b50486043d040103de03c8038c036a03480326030402e202c0029e027c02670252023d021b01f901d701b50193017e016901470125010300e100bf009d007b0059004400220000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x57e0480043621a6c0a95f8aab55010c0840035540450210015b20d281d3641a507a57f0d282b0151740b605a02cf901900c5e40660316020ff07082a00f804101ce00102000f507203841bc0d005a02801096980c2021008f6037019a0ca0620232aa00bc03e00fe105f02f016e0b404f826811808400cdc01e008003881b80d8050014e941380988f017807c01f00d005801d9c07f030817ef81780bb05902a8135a00b0050024411c08cac05401c4082031b4c0ac05401f408203d01cfe83e81e80ec06e02f2e886941580a8d282b81580a80176941580a802ae230d9810407e01fb4c061010807ebf82e80750107a83901c20c105a6941c80c105882bc145a5067830415e0a204fdc01e00ae04001fc0e206e028013406002ed2839419804cc440a80145a600e00629006802c014009200f003c001f20f60740360171bb8d6355009e02f007ff03e81e00ec07583381940ae05501bb4a0e504f007b3c14409104782133c15e0a20478212bf82b805dee0c8063821a9c071037017809e04900f801e8813e0910478213841ba0d906682d010955009e01f007f40381c001fa0fa07a03b01794e03881840bc04f02300bc01d9e0a204f823c109b307f83e01dc0e606f036c17c0bbff06f827ebc14409f0478213841be0cfe106f827f7c19e09f,0xf030ede0eb90ea10e6f0e3d0e1a0df70dc50d960d740d520cfb0ce60c750c430bfa0bc80b4b0ae70ac40a6d0a3e09f509ac0970091708ce089c085f082f07f007be0799074f070506bb0630060005db05b6055f051504fd04cb044e041e03e203a60381035202ee02b202690237021f01d50171013500c400a20066004400220000) else (0x1b409e04d8237901a80cc06402a00d004401c00c7202d01580a803400e00624a07202d01580a95006802200e0060014006958088014006938088014006a783a80f406e03601ac09402ab883a80f406e03601ac09402aa783980ec06e034019c08c026bf83980ec06e034019c08c026b883980ec06e034019c08c026bf83680f405e02e016c09401a97821808c02600b0038010007ed474103974303974238183a81c806a03274238183981c806603276b07f01fb8b1bb41c8064ba45a7051027804401eba00a204f008803d748b520a20115d02d382880456a0afe09c00e5a604e0072d415fc130018b4c09800c76b07e01f3771b141ac056d620da02d0153771b141b405add86c5ce60cc0640130091a70ce60c802465f06601334e197f4e19cc19804cd34673cbc62105b00db1182e8075978c47978c420ba01d672310df905a02b806802ebf60b401a62205a02b806802ec445f905a00d2fd1744150028bf45d3bf00a80145f82e8da82b5da62bfe901e1c08dda0e00306ef07001835883580ac054d6069b067013b4e833809d97c190048c460b601b62005a00d2b51554120010,0xd110ce20c730c1e0be10b8c0b5c0b2c0ac80a640a00099c093808d40870084b083307e7079b0776074406f806b906870655062305fe05cc05a705820550051e04ec04d404950463043e042603f403dc03aa0385036d033b032302e402bf0280024e021c020401df01c701af01970181014f012a00f800c600a1007c005700320000)) else (if page < 11 then (0x3401600a00488230111e00c005882b81580a8f006002c41580a80485f02f01700b005001022c05600f006002e006ec06803341940c40464900c803401600a004bd00d80648318188088ec05e02c015a0aa04658028012208e04602231814c096047022010fdc0be05802bc15408eee05802bc1540a60477302b81500a7043009b201500980480224011e00e006883381980c8ec06e034019a0ca0467202d01580a8052828bd81dc0e8073831814ddc0be05802bc14c08e8003fc1ec0ee06f02fb7817c0a004f826812dec0be05c02dc14c096f605f02dc1640a604b6c02e014009904b0222000e106e03601a00a08003841bc0dc06c0282000e106f03601a00a08003f41f40ec06e02f2000e106f03701a00a0dc05e028013a09a0464001fe0fa07b037817d0007c83d81e80e806c7302d81500a7043009be817c0bc05d82c81550005e02e01600a002040017c0bc0580280081f00f007483981c80a8f807803a41c80c80544041fc0fc07c03c01c1f00b905b02d0150098fc07803b41d40e40665c829c1200890046082fc1680b304fff830417e0b4059ff82fc1680b3057f502e815c0ab0457302b81500a70437f03e01ee0e605b7e03801ba0da04e6d02e813c09c04df5036819c0cb0456d03381980cb0457f03801be0ce04f7c03801b20c804c6402a01300890437303581900c70436702b813c090047ff03c01de0ce0577f03f01f60da05d7e03ec1d40da05d7f03ec1d40da05d6082fc1680b3057e582e81580ab,0x112210d9109010470ffe0fb40f6b0f210ed80e8f0e460dfd0db40d6b0d220cd90c900c470bfe0bb50b6c0b220ad90a900a4709fe09b4096a092008d6088c084307f907af0766071d06d30689064005f705ad0564051b04df04a30467042b03ef03b30377033b02ff02c30287024b020f01d30197015b011f00e300a7006b002f0000) else (0xd005a02bc15a0a20500244109b30d283f41f40ec06e02f01697804001fc0f206802b80e00334803c81a00ae05002781240114c03601700a004d007802f4a0e105f028813e0910427703a81bc0da067823810f4e03701780a004f023002fd416c0b405982940ea025e105f02d013e09a04b0212000f907a03a017e0b7059fc83841bc0d006082d0109fa0cd060828013a09a0464001fe0f905e02dc140040d283f41c20c105f02b41232803400e0060029013002220050018004401c00c0045e010007903b01d00d0058bc02000f2076034016007140060020007c038018008240060020008403c0180084a80d403a01600ac04400aac03600c005902b01200312603300d805c027011001a800c004000f80780300105f010007d03d01b00b803cbf02000fe07a03b01b80bd2e03700f806002f015003a5c06e01f00c005e02a0134b80dc03001780a804c00e9701b807c030017809801d4e03701780a004f023003a9c06e02f014009e04a0235f810007f03d01d80dc03ea701b80bc04f025011801d4e037014009e04a023003a9c06e02f014009e04a0074e80f403e01e00ec05401a9d01e807c03c01d80c80354803401600a00490230022fc08003f81d80dc05e01f5f810007f03d01b80bc03eb002000c205e02e01600a14c03601700a004d02500329805c02801340940440064d80ec03e01c00dc04c016ef05b02a014e0890136c82f814009f04b023bdc1ae0be050027c135fe0fd077038417c0bbff07c83d01d00e106be802c0140091046021e000bc05b82c0140040f606f03601ae0c604b77037819e0ca063023bb81bc0d0067832811d940aa04d023811808be806c03401920c60447d03b81d80eb06502ab7814009f04d025811dfe0fa07b03b81bc0be8003fc1f40ee06f02fbe817c0bc05d82a8135ec0be05c02dc164096,0x14f41491142d13c91365130e12b71261120a11b4115e110710b1105b10040fad0f560eff0ea80e510dfa0da30d4c0cf50c9e0c470bf00b990b420aeb0a940a3d09e6098f093808e1088a083307dc0785072e06d70680062905d2057b052404db04920449040003b7036e032402db02920249020001b7016e012500dc009200490000))) else (if page < 14 then (if page < 13 then (0x1a7434a0ff0670304122071028e220d280b005155025c06e02580dc06002f00f803b1195503661a509701c40dc03001780b403e00ed3a0e006701c40a3a507f838419c0c104881c40a36a013c090030808402174034a09e04800874a10007f839019e0c1059f4238183900fe07103781934a12e07203380dc04e01f00c005e0290074001fe0fd07c83941c20a5e8465f072038414007f03d81dc0e2064028813c06f69818009004001b807c03001780a404a0200076941ca0a8035019b5881840be054027e5f2aa053028810007203841bc0d103201400560290108044013c0c2e00f5078039010007503881b80a0030014f030b803c01c808003e81c40dc05001800a7a11c0caa812e07201b80c803e01800bc05200eb4c5540d9830015808003700f806002f01600a404000eaa81b309702b00dc03e01800bc0580290075a60d2850018008003e81e40a803e01980c0041d00e2e06a03365f08003f41f20e105001c40a204fd284001c20de04881c40a204fd906941fa0f9e006701c40a2011e0614107802000e206e01f00c005e02d00774107a81f00f0075e2e0fe03901c40de02fd6217e04001fc0ec06e02a013c07dac40be054027807e000f907083781a00b405002134a073b4c14006002000f203e01d80c0041a507e02b015007cb4c055d2844015807102480c004001100774107e01f3a083e00f155034a12e08f03e81780bb04d01b807c03701800bc04001f0077422e8869425c0e405401c407c03701800bc01de00c004001c40dc06801f00c005e02d010003b4a07203501980c802c0145a60a0030010007d01f00dc060020aa812e05702000fe07103701840bc04f01d80cc06002ff804001e40dc06803381840ae04f01c009a9c0ce03901b80bc05402781340920220077302000f207603701a00ce05702480e004dc20d006482c015a0a204c824411e084ec07083341920b4058028812208c0425a62aa04400a0030014807402200e0045f02dc15e0ad052824411c08d0426803241680b0051028012208e0087c83841b20d105e02d013408c0426c83401980b0056026412208d0084001dc0e1068033c14008e030013a000be05982c01560a70510280081a506f02f81440a004f82381097804001e40ec06803080dc033dc0de068033c1920a20470213b81bc0cf064828812208e0427703781a00cf066828811c084,0x1af11a8b1a5919e6194c190d18a9185d181e17c7176e16e3168c15e5154b150e14cf1401136712da1240118c10ff106510330fc00f5c0f2c0ef00e630e240dd80d650d260cc20cac0c390bfc0be40b730b4e0b290a5b09c1092a08d3086007ac07220697060d059005130493042303b3034302d3026201f1018d012900c600630000) else (0x37706940fe05f00fe941c80e10678304123a5072033c1820ae030007c01fa507e83841bc0d0060fc0320150071034dc01e00cc06402a010007d0370140061a507003380c001f007e9429c0ce066032017406e02f00e801da50bf83b01cc0e4070834019a0ca06082f81700b005682800ec06e034019c0ac03600be942000c105f02cc1600ad0506941f20e106082f81600ad0507e83841820be05802b4140040d284b81c806e02d015807c03001780a401da505701680ac02ead40ae048007c01fa507f03380be01fd2833815002800f803eb5033812001f007e702400e2055028ff03ec1de0df05d670330120071028f802000fe079037019c0bc05001f00c3c00e174034a0ff072030417c0af010e942000ff07c83901820be05e02ec16c0aa04f823f4a100072030417c0bc048e941bc0be04f82474a0ff060827c123a507f83901820af048f4038b869425c0e405d013c07c03001780a6e806941fe0e4070833c182021d283901820b1048e9419e0c105f027f4a0f507203841bc0d006082834a0f507203841820be05e02dc15a0a004f8268033698280110060020007c03001680940400110076ee36281fc0be04fe8071736285f810007f037017807c037e8071736285f810007f037017807c03bd281f808003f01d00d806601ef007603901c00ce06683281900900465e016c08003c81a00aa0299403801900b604801a00c003801800bc053d00e406c032418c088d283fc1fa0f506082f01760b9055027c0eb0005f02e015a0a50500103661a507c03d41c9a50a703901c00ce04f01b80da06603201800a000eb4e1a505d027807e02fb4e1a505b027807e02fd9838013c06001f80bf661a509703900dc03e01800bc05200eb803f01f00f007202000e206e02800c0053a5097039017406e01f00c005e02900769413c06101080474a10007f83d41c80e106782fae00f5078039019008003a81c40dc05001800a6d3069423c0e0067030415a09a04881c40c005101f00ec03e00eba21a501600a2f808003e81b00be05b01e4001fe0c105d82c015a0a00206942000e106f0324140091d284001fe0e106683041235502e014e07802000fa07103701780a805002780b005000e,0x192218e31899183517eb17af173116e71669154f14eb148714241399135c131d12e012961257121b11df11a31126111110ab10060faf0f720f350eeb0e5e0df80dbb0d7e0d1a0c750bdb0b9c0b1c0a9c0a3809bb096408d90890080507ae077106cc0680063405ea056c04e10463042603c2032a025c022a01d3016f011800c10000)) else (if page < 15 then (0x65f07803bc1c80d806882440d2029cbc0fe07803901c00be05782a012207f01fd841e00e4070033817c0b0057827c12008e04001fc0d005e028010007c02901300438185c01e00e406082f815e0800370140060029b083f81e00e4070033817c0b0057827c12008003f81a00bc05002000fc0520260087f03c01c80e005f02c015e0ad053027c12007f036819008003f0087803b01c80e006e033819a0ca05b82bc15a0a70487203341960b7057829c14b97c2e00f0072034419e08003f81b80a0030014f783b41c80be05802bc15a0a50475c01e008003701940a155029c0ef06f833818e06e02f014009ffc0f007203801820be05802440aa02e00f69419e0be04f82475881fc0c205f02a78033c18008fd6205a02b0153a0840418207c03c5c40dc06c03581740b602ace04801c40c2051c105e82b80fe07b03580bb4a05501d00db771b140b4056d283901a00c1048823b4a0e4067830417c0aff007203381600a004881840a202ed283801580a80305f810007f03e81b80b603e00fda60d985001800a804000f806002d0140082000ee05f02cc15e0a505002440812808003f81ea0f0072038417c0b704f81f8053b20d282e8167d00e2e1a50a704b80dc05002780f806002f0077802b8120031f007203841bc0d006082000dc05001f00c005e0290077410d283b01c20c105e02e411807c03c6941c20be04f823ae00f007203801a20cf04001fc0c0030014e941dc0e405f02c015e08ec440f005700c405fb305701fc07e01fcc05601f40e206dc440f005700c40590007c838419c0a004e82400e20518003f41e00e106702f015a0a0048014409fa507e83e41d80e106082f017208cd986942fc08003f81f40f206e02f00fb381900900388147c01c80ce03f81bf4a0fd07203841820be0586941dc0e405f02bc123fc0f007203801820be05802bc14009f048eb10d986942fc08003f81f40f206e02a013c07d7441e0031008eb10bf05f010007f03e81e40dc06c02f015009a03f01d80cf5881fc0be054027dc01e00e4070034412208003f81b80c0030014e942fc08003f81b80c805e02a012c08e03ed2838417c0af04fff03c01de0e407083381820be03f00c403f9c0cc026007c01fb305400e806c028f006703301900a804001f40dc06802f014005000ed38170078033019008003e81e40dc050,0x1aa71a3419a7189a180016f3161b157715211487141713cd134d12c312861247121811e611a71150111410be108e105c10120fc80f580f1b0eb70e2a0db90d210cf10c570c280b770af70aba0a2f09d80999095c092008e1087007e5077406f606ba067e062705dd055304b9048703c6038702ef02640227019d0161012400800000) else (if page < 16 then (0x6cc34a0fc07a8393c01d80e006e034419c0ca0480233f81e0020d284001c80e105802b815a07c03c010005da5072034019e0c1048f4038b9b142e014e07802000dc05e028013c05200ed283f819c09e03f817f5803c01c20d006702c015a0a0048823c0a388c2fc1700a703c01dc0e1056824410007f037017809e03e01800a401d74425c0f0072030417e06e01800bc05200ed6212f078039010007f03701780a805002780a401dd08e066ee36285f81c808003f81b80c805e01f00ef819bb8d8a12f07803901bc0d0067833419208e03701a40be05101d80bc053c0c1e00e405d02d815c09004001fc0ea06102880f8053d042fc0f504001fc0ea07103701b40d603e01d80dfa086942000e407082f01600a003e01e0081b208003c01c80ce06603201820ba05b02bc15009e04882000fe06d03401900bc05001f00e004c00f00469419c0ae04f003f4a0fe06702780fe05f02a6702e813c03a007e942e20e406702e816c07f03701a009c03e01800bc053a50bf03381820bf04f82000fe06e032017801fb20b803c01c80d104882000fe06e01800a74a14e070834419c0b604f02440fe06e01b5c40fe06e034019c08c0370135d008803c013c09002800a4041c80de068033c15e0a5d283901a00af05002474a0e407083401820bf04ff8030012208fc461a507203841820bf058027c12208003f81b80a800ee0614f07802000fe06e02f014007c0300146941c20c105f82bc12208003f81b8058028b803c01c20d106782a010007f0370140060028008e941c00c105f81f00f00600176b00d283381980c805d02d810007f03a81b80c805e01f003b4a09e02780bc01fa50bf03381820bf057027c10007f037019005dac40fe05f02a007f7706942fc0c105f82bc10007f03701934a0e501600a32f869429c0e106882440fe06e02a003ae00f004001b80a003001600ac050027d282b805c02c0146230d285f81820bf04f82000fe06e032017b1196981820b005001fc0f607703081740a804d0207803901820bf03f81bc058028d285f810007f03a81b80c805e01f00ec06fc0c2fc17007802000fe06e02f014007c03001469412007f030817c021c5c2e00fe078034412208003f01b80a0030014f4038b81c40de04fe066230d285f81c808003f81ec0ee06e032016c07c01fe061a507202780fe07b03b81900b601ecbe161078039019c0c105f02b812207f03401840a003801700a401197cb4c5540a703c01c80ce06082f815009f04882380dc06d03201840bc05902a01435896981e00ec07203381820be056827c12208e03081640a8049cbe5a62aa05201e00ec072034419c0b0056828012206803201840ba054028003c011c0c2e00f0072030417c09104001b80a0030014e5e07f03c01c80e006082f815c0ad04881fc07fe00e405701fc0de064cbe161078039017c0af04f02440fe068030814008003f014809801197c2900f007203701a20be05b82bc15a0a004881a00c205402800234a0b604f013c06c00f,0x220f21d22162214020b5206b1fc41f7a1eed1e051d781cd11c2a1b351a8119da194d17ff17c2176b172f167d15e5155a14cf146b140513bc1372131b12ec123811ab1120107b10170f560f190e810e420dc20d920d120c940c570bca0b230ac00a35099b095108b7087807c407440669055a048c037d02e3024902000125004a0000) else (0xe821b30d283c01d40e606002cc1580a804001b80c2020f004001b80a002f0100047c018206e01078033c17c0af0408083a11ac4aa814e07281b80bc054028013c01dac4aa806702a013c0960478803c013c09002800c004188c36603f017807f1106941cb0007f83e41dc0de05f02d0167e00e40107803901c00ae0378182d305302500f006602b80d806802e014009a04a02480dc06002e008eee36295500d604f025811f5886942000ff07e83e41c80de05f02800a804f0238100053a507f82cc13e0910477f83c019c0c104801474a10007f83d41c80e106082f81760b7056e940cc03b01b80bc056028c461b301d00db4a14e07202a00dc06402f01500a004f014003b8184b81e00e403701a409603001780a401db30d284001fe0f9072030415a09fd283fc1c80c1057024001fac4cbe1a50a703381980c8037015003e00ed283fc1c80cf06082440c002ef0072033815c06fd6206102f815003fa507f83f41c80c105f02b41230007f839019e0be051023b58974034a16004f02000fa06102800834a0ff06082f813e08ef0057027806202800f7f83c01c80e106082f815009fcbc1a509703fc1c80c105802800dc03001780a403e00e8083fc1ea0e406082d32f06cc34a12e07201b806002f014807c01da507f83901c20c105f02c015a0a0d283fc1c80e106082bf5896982c008003c81840bc054028008358069419c09e007eb12aa04780bc05401f00dc04001f00756a057024009e00fe0617008083fc1e00e404001b80a0030014d7e048013c01fa507f83d41c80ae048818009002ed6255408f01780a803e01d808003e00ed2833813c090027804401f5a812004f017803ff019809003881b4021f80ce06601c40da04ebe03f01e00cc04e024010007a01e00433813c090038814403dac4b4c16004001840a8050026812404001fb804041fe0f0066032010006e02800c0059e00cc06401b40d206401600a2e883c01c80ae037fe033015c07103680bbb01d40da066032c1780b0056e382d81500a7,0x1710165c160615d7158e150114a81451141213ed13891367131e124311ea112910df1096100b0fb40f820eea0e5d0dec0d950d080ca40c680c290bc50b6e0aee0aa40a5b09f8094408fa086d07fc07b2073206f30673063405a7057505040484042d03ee03a5035c02de02950208017d011a00db0092002f0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1084 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4014 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008002000000000000000000000000000000000000000000001044000000001000811000000000100004002000000000000000100000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4015 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4015 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4015 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4015 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4015 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4015 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4015 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4015 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4015 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4015 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4015 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4015 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4015 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4015 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4015 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4015 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 60, refAt (1024+i.val)<4015 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1084) : refAt i<4015 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_8 : i<512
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4015, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1084) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4015, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1084
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6030026c121c009b06f70026c02f4009b083b0026c04cc009b00e30026c0394009b011f0026c052c009b00a90026c10d4009b072d0026c0334009b01050026c03ec009b07af0026c013c009b004d007fc16a401ff05cd007fc09ac01ff0289007fc164c01ff0587007fc0df4083900fb8063803ee07f600fb8020803ee007e00fb82d8803ee07ba00fb8133803ee050a00fb82c9803ee0b0e00fb81d180f6a0157042f0055c17dc07d100a981cb802a606ea00a980fb81802010b00830042c124c010b02930042c0a44010b08630042c063c010b06d30042c03ec010b00ff03314020e0926008384318020e10ce008382568020e096e0083818b8020e08560083818c8020e0826008381498020e0522008380c78020e07b2008383fd8020e0da6008384398020e08ce0083804180216051e008580b58021602d2008580b3802160e9600858317802160cd206368041c124c010702930041c0a44010708630041c063c010706d30041c0f64010708730041c119c0107044f0041c219c010704ad0041c12dc010703170041c11c40107047b0041c11140107063b0041c1384010708770041c1d2c010700830042c1224010b00850054c11fc0153081f0054c0724015300b70054c21d4015304470054c1c2c015304250054c21ac0153063f0054c02a410dd008582498021610c60085843380216095a0085825b80216010600858244802160ff6008581ec8021605260085814880216031e0085843b802160e96008581fc802160da6008584398021608ce0085822780216062e008581d68021608e60085814b8021608e20085823d80216072e0085819f8021608920085826880216088a0085831d8021609c2008583e28021610b200858212802160c7e0085822180216082a0085804380216010a00ab8055807060b9e01c182ec8070610de01c182268070608d2064c8043c12b4010f04b70043c0c5c010f08250043c206c10a1008383fd8020e0926008384318020e07b2008381498020e0522008380c78020e10ee008383a58020e07f2008383698020e10e6008382338020e089e0083831d8020e10ce008382568020e096e0083818b8020e08560083818c8020e0826008382718020e075a008382398020e052e0083814a8020e08e20083823d8020e072e0083819f8020e0892008382688020e088a008381ba8020e077a008383b08020e03820083839b8020e084a008382218020e03fa0083823f8020e0af6008381f58020e010e008382238020e042e008382ac8020e0ad2008381d58020e04620083811a8020e098e008383178020e0ca60083804180f9610d603e5831980f9604de03e583028121a0757055701d5c1614075701b701d5c071408dd008782498021e10c6008781ec8021e0526008781488021e031e008782388021e08f60087843b8021e0e96008784398021e0ec2008780e08021e0e6e008782128021e03fa0087823f8021e07d6008784338021e075a008782398021e08ce008782218021e0da6008782278021e072e0087819f8021e0892008782688021e072a008783328021e00a60087804380eae0d7207ae80fec124c03fb086300fec219c03fb029300fec0eb403fb047300fec21cc03fb046700fec0f6403fb029100fec063c03fb087700fec1d2c03fb076100fec070403fb073700fec109403fb044300fec1fec03fb03f900fec1b4c03fb044f00fec18ec03fb04ad00fec12dc03fb031700fec10ac03fb031900fec104c03fb04e300fec0a5403fb039700fec0cfc03fb044900fec134403fb044500fec0dd403fb03bd00fec0f9403fb01fd01d5c07940757062f01d5c09b40757023101d5c131c0757065301d5c021c0757011701d5c0e540757044701d5c085c0757060301d5c1804075706f701d5c1cb402150395824980e5610ce039581ec80e5605260395814880e56031e0395823880e5608f6039581d680e5608e60395836980e5608be0395833c80e560caa07ae8136c124c04db08630136c0f6404db02930136c0a4404db018f0136c1d2c04db01fd0136c0dd404db03bd0136c0f9404db07610136c09b4072b07fb01cac0fe4072b01c301cac1834072b021702be4079607f201e581498079606ea01e581de80796046a063c80e0c21cc0383076100e0c124c0383086300e0c0f640383029300e0c0a440383018f00e0c21dc0383074b00e0c1b4c0383046700e0c113c038303ad00e0c11cc0383029700e0c11c40383047b00e0c0e5c0383033f00e0c1124038304d100e0c1fec0383037500e0c0ef40383026500e0c14940383044700e0c15f4038301c100f2c072403cb024900f2c0f9403cb01fd00f2c216403cb061300f2c109403cb06f700f2c117c03cb062900f2c195c0f5d01c9824980726052601c981488072610c601c980c78072607b201c983fd80726077a01c981d68072608e601c9814b807260a4a01c982238072604ca01c983698072610e601c9823380726089e01c9843380726095a01c9825b80726062e01c9821580726063201c982388072608f601c981cb80726067e01c982248072609a201c9823f8072607da01c98332807260f5e01c9832381d1a0387029300e1c0dd4038703bd00e1c0924038703e500e1c07f40387054500e1c15240387045100e1c105c0387060f00e1c0e5407ed01c1814980706052201c180c78070607b201c181de80706075a01c1823980706052e01c1829280706088e01c18132807060c7601c1843380706095a01c1825b80706062e01c1821580706063201c182098070609c601c182388070608f601c181cb80706067e01c182248070609a201c181d580706046a01c182f5807060cd201c1823780706090a01c182638070603ca01c180e480706038601c180e0818960c4a062d8212818b6010a062d8043818b608be062c843bc21cc10ef0493043bc218c10ef0867043bc12b410ef04b7043bc0c5c10ef042b043bc0c6410ef0413043bc0a4c10ef03ad043bc11cc10ef0297043bc0a4410ef018f043bc0f6410ef03a7043bc0e9410ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4b7005ec0c5c017b042b005ec0c64017b0413005ec2194017b0585005ec18bc017b0225005ec18e4095d004f80418013e0926004f81498013e0522004f84318013e031e004f83698013e01f2004f807e8198a009b04930026c218c009b08670026c12b4009b04b70026c0c5c009b042b0026c0c64009b04130026c1fec009b02930026c0f5c009b00830026c0a0c009b02910026c063c009b03d90026c0214009b04470026c0ef4009b03ad0026c11cc009b02970026c1494009b03750026c0fcc009b07450026c08dc009b062f0026c08e4009b074b0026c18ec009b04e30026c08cc009b04c70026c0e5c009b03bb0026c06c4009b05690026c1564009b08590026c1124009b06d30026c0fec009b) (ReplayFast.packedGroup 2 0x6782338019e095a0067825b8019e062e006782158019e0632006782098019e052e006781498019e072e006781488019e067e006782248019e09a2006781de8019e0b9e006782ec8019e089a0067831b8019e017a006781178019e0c5e0067831c8019e00ce0850805ec12b4017b))))
def a0 : List (Nat × Nat) := [(38,0x1e00cf0608244100020), (39,0x3c009e020), (51,0x188c3661a50a003fc1dc0de06002f81580a804000f8060020), (65,0x3c00dc020), (66,0x3c005e020), (67,0xc465540d984780bc05401f008003e00e), (84,0x3b81bc0cf066829412208e), (85,0x155029814803601a00b8058028013409200f), (94,0x311969828010007f83f41dc0de06002f81680b304000f8060020), (225,0x1a508003841bc0cf05802b012208e), (242,0x34a0ff07c83841a00a0), (310,0x4001e00cf06002440c0020), (458,0x9703c01ca06e01f00c005e01f), (469,0x10007f83b81bc0be05a02cc1560a7)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe380a68038e01c200e381538038e09ae00e3815d8038e057200e381578038e056200e3824a8038e01ee00e380668038e018e00e3823d8038e015600e3834c8038e00d600e383588038e00c600e3802f80f7200d7006b0071c01b40b9900e1802680386092600e1814980386072e00e1814880386067e00e181de80386079e00e1825280386093a00e1826980386088200e1800e80386004200e182688038607aa00e1824c803860d1600e1823d80386094200e1822f8038610d20698802dc124c00b707f7002dc09bc00b706fd002dc1b2400b706c7002dc1b4c00b703bd002dc0f3c00b70483002dc12a400b704b3002dc099400b70527002dc075c00b70297002dc11cc00b70475002dc0d2400b7047d002dc12fc00b7005b0070c211401c302cd0070c124401c302b70070c016401c3065d0070c1bec01c30113034a4016e0926005b81de8016e0a4e005b814b8016e08ea005b82398016e03ae005b80f38016e03ba005b81328016e0fee005b81378016e0526005b81cb8016e07be005b81ba8016e0846005b81fd8016e0152005b83018016e0d92005b83638016e0d82005b82ae8016e04ae005b81eb8016e009a005b81288016e0da6005b81e78016e094a005b824e8016e0522005b819f8016e0106005b80428016e00b600e1832580386039e00e1837b803860a7200e18083803860a5e00e1808980386071600e18027803860ada00e181538038609ae00e181558038602ee00e1834a80386092a00e180158038608f600e182e380386065204768042c020c010b004d0042c1b4c010b04930042c0ef4010b03cf0042c1294010b02930042c0e5c010b02910042c0cfc010b00590042c20dc010b049f0042c13440881008380268020e0926008381498020e072e008381488020e067e008381e78020e077a008382538020e05520083824c8020e09a20440802dc0d2400b70493002dc0ef400b70293002dc0e5c00b7055d002dc095c00b706d3002dc016c010702cf0041c0aec0107068f0041c044c009d005b82498016e077a005b81498016e072e005b82ae8016e04ae005b80268016e0da6005b81e78016e094a005b824e8016e0522005b819f8016e0dea005b808d8016e0232005b80898016e029a005b80278016e054e005b826a8016e09ae005b81578016e0562005b81568016e0d2a005b824c8016e092a005b80788016e01ee005b80668016e0942005b823d8016e0156005b82568016e066a005b80618016e096e005b82188016e062e005b819d8016e0ebe005b809f81732009f004d0027c124c009f02930027c0e5c009f02910027c0cfc009f03bd0027c0f3c009f04a50027c1274009f04d30027c1104009f001d0027c0084009f04d10027c0f54009f068b0027c11ec009f045f034a401360926004d814980136072e004d81ba80136077a004d8148801360ff6004d843180136074a004d81d38013607b2004d80c780136075a004d823980136052e004d843380136095a004d825b801360106004d814180136010a004d8223801360a4a004d8027801360912004d82108013601ba004d843880136009a005b802d815ea01bb03fb006ec0a5c01bb0525006ec156401bb0569006ec0eac01bb00dd0070c038401c703bf0071c06dc01c701910071c140401c705870071c164401c705930071c08a401c701ef0071c141c01c7039902874038604a600e181fd80386052e00e18237803860a7a00e18205817ca01bb03fb006ec149401bb0559006ec15a401bb03ab006ec08bc01bb021d006ec161c01bb01c5006ec11bc01bb0507006ec140401bb0191006ec0e6401bb0591006ec164c01bb01ef02874016e0926005b81498016e072e005b81488016e10c6005b80c78016e07b2005b80428016e088e005b81ba8016e10ce005b82568016e096e005b80278016e0912005b82108016e0ff6005b81de8016e075a005b82398016e052e005b82928016e0106005b81418016e07ae005b802d803760e9600dd811c8037607ea00dd806e8038604b600e182ac803860c160568806ec1b4c01bb0493006ec218c01bb03d9006ec0a4c01bb0291006ec063c01bb005b006ec1d2c01bb0867006ec12b401bb04b7006ec013c01bb0489006ec0e5c01bb0085006ec111c01bb0375006ec108401bb03bd006ec0fd401bb0083006ec0a0c01bb07fb006ec08e401bb060d006ec07d401bb063b006ec0c5c01bb042b006ec0c6401bb0413006ec138c01bb03ad006ec11cc01bb0297006ec149401bb03fb006ec155c01bb0585006ec030401bb04c7006ec1cb401bb01f9006ec219401bb06f7006ec09bc01bb0439006ec013401bb086b006ec043c020900c182ce80306044600c1823780306043603fc802dc218c00b70493002dc0a4c00b70397002dc0a4400b7018f002dc0f6400b70085002dc111c00b70867002dc12b400b704b7002dc013c00b70489002dc10e400b70425002dc11c400b7004d002dc11fc00b707fb002dc0fec00b703bd002dc0eb400b70473002dc0a5c00b70525002dc020c00b70283002dc0c5c00b70445002dc112400b706d3002dc210400b700c1002dc038400b700dd002dc21ac00b707cd002dc016c0f5d00e1821580386063200e1820980386052600e181cb80386052200e1819f8038609a200e181de80386107600e18414803860c5e00e183ae82192009b04930026c0a4c009b03970026c0a44009b08630026c063c009b03d90026c0214009b04470026c0dd4009b08670026c12b4009b04b70026c013c009b04890026c1084009b07fb0026c0fec009b03bd0026c0eb4009b04730026c0a5c009b05250026c020c009b02830026c18ec009b03170026c10ac009b03190026c104c009b04e30026c0cfc009b04490026c1344009b04450026c1b4c009b07650026c013401c306030070c02a401c304250070c119c01c304870070c10d401c3044f0070c110c01c300b90070c019c01c300e10071c045c01c7080d0071c1d2c01c7026d0071c08c401c702350071c131c01c706f70071c1cb40209) (ReplayFast.packedGroup 3 0xe383458038e0cba00e382508038e063200e382568038e085600e3818b812da00b70493002dc1b2400b706c7002dc0ef400b70293002dc0e5c00b7055d002dc0f5c00b706d3002dc0dd400b703fb002dc0f7c00b706fd002dc1fdc00b70423002dc180c00b700a9002dc09bc00b7005b0071c20fc01c7083d0071c08dc01c708310071c11cc01c700e30072c211401cb02cd0072c1a6c01cb02b70072c0c3c01cb00590072c1bec01cb06f50072c044c0d3100e3814a8038e0da600e3837b8038e051a00e382498038e077a00e381498038e072e00e382ae8038e04ae00e381e78038e094a00e3824e8038e052200e3819f8038e010600e380428038e101600e3809a8038e023600e3808c8038e0226))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x55d0027c095c009f06d30027c0a44009f033f0027c0f3c009f004f0071c0a9c01c704d50071c1a5401c704990071c044c01c704a10071c197401c704ad0071c0c6401c704b70071c10ac062d004f80268013e0da6004f82498013e0526004f81cb8013e0522004f819f8013e079e004f81de8013e0882004f80278038e09a200e380898038e0932) (ReplayFast.packedGroup 0 0x9f04930027c0ef4009f02930027c0e5c009f))))
def a1 : List (Nat × Nat) := [(38,0x1e0020), (39,0x3d41e00e405d02a013c08003a81b80c205001f00c005e00e), (45,0xff078039019e0c1054024410006e), (53,0xbe02000fa06c02e00fc076033), (65,0xf005702780c202e), (66,0x1e00ae05402780c2031), (96,0xff07e83ec1ee0ee07082f81680b3), (110,0xd983fc1dc0ea073033c1680b005782b015008e), (112,0x36612e07803900dc06101800bc05801f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b81488006e067e001b81de8006e079e001b82528006e093a001b82698006e0c76001b82208006e003a001b80108006e003600e182688038607aa00e1824c803860d1600e1823d80386094200e1822f80386095a00e183f680386096e00e1806f80386022600e1818b80386085600e1818c80386082600e182718038609b600e1802d80386091200e1833b803860fd600e181a280386068e05aa802dc124c00b707f7002dc09bc0edd004f80268013e0926004f81498013e072e004f81488013e067e004f83638013e0d92004f80278016e100e005b84218016e09a2005b826a8016e0d86005b822082182009f04930027c1b24009f06c70027c1b04009f03bd0027c0a4c009f03970027c1574009f004d0027c0944009f06d30027c013c00b7082d002dc026400b7005b0070c021401c30059016640266010602de802dc124c00b706c1002dc0ef400b70293002dc0e5c00b7055d002dc013400b70251002dc013c00b7082d002dc1b1c00b706c9002dc016c013307dd004cc1b4c013303cf004cc120c013304a9004cc12cc01330375004cc0a440133033f004cc026401c3026f0070c19fc01c303e70070c12dc01c3017b0070c12b401c3057f0070c166401c304a10070c10cc01c302410070c126401c304d10070c135401c304950070c18d401c304410070c20cc01c3047b0070c11f401c302fd0070c015c01c304790070c12fc01c300b30070c00b401c304910070c12ec01c304130070c05cc01c303f70070c132401c301cd0070c0ccc01c306cd0070c178401c302370070c03bc0c5d00998249802660d82009981de802660526009981cb802660aba009980268026604a20099802780266105a00998363802660d920099802d802660fba009981e7802660906009982548026609660099804c80386060a00e1824780386059a00e1815b8038608fa00e1821580386097e00e1818b80386092200e1825b803860f1600e18089820ca0133004f004cc124c013306c7004cc1b240133005b004cc1f74013303bd004cc0a4c01330397004cc1574013303cf004cc12940133049d004cc18ec013304e1004cc0a440133033f004cc026401c302a70070c0acc01c304d50070c0ad401c304d70070c00a401c304990070c125401c304a10070c11ec01c304ad0070c12dc01c303170070c10ac01c306610070c0c6401c3078b0070c044c01c3011d0070c16dc01c305c10070c21b401c304dd0070c0ea401c304df0070c0dc401c300a30070c171401c3002d01f440266092600998364802660d820099812b8026607ae009980268026604a20099814980266072e0099814880266067e009981de80266079e0099825280266093a00998269802660c76009982708026608820099800e802660042009982688026607aa0099824c802660d160099823d8026609420099801480266095a0099825b80266062e00998215802660632009983c580266022600998070802660cb200998239802660d3e0099841881a1a009f04930027c1b1c009f06c90027c016c009f07dd0027c1b04009f03bd0027c0a4c009f03970027c1574009f02570027c0f5c009f004d0027c0944009f06d30027c18ec009f04e10027c0a44009f02650027c0774009f05270027c079c009f01d70027c0a5c009f04730027c11d4009f03490027c0d84009f004f004cc038c0133072b004cc12b401330485004cc12bc013304b7004cc0c5c01330489004cc19fc0133042b004cc0c640133048f004cc0fe401330683004cc1a14013304b9004cc121c01330099007cc0afc01f302a9007cc00dc01f30045007cc211c01f3011d007cc116c01f300f7007cc03d401f307f9007cc137c01f303a9007cc137401f30089007cc049c09d9009982438026609720099825b80266062e009982158026606320099820980266091200998249802660522009981b080266069200998369802660c760099802c80266054e0099831f80266108e0099808e80266013200f98322803e601da00f98086803e601ea00f98313803e604f600f98044803e6024e00f98019813b2013306d3004cc124c0133063b004cc03dc01330703004cc03a401330853004cc189c0133027f004cc026401f3013d02784038e092600e383638038e0d9200e3802d8038e04ca00e380eb8038e077a00e382938038e052e00e382398038e08ea00e380278038e069200e380f38038e0fba00e383698038e079e00e38071803e6094600f9815f803e6055200f9816f803e6103a00f98256803e60cea00f98341803e604d200f9825b803e60d1e00f9818b803e6023a08468071c124c01c706c70071c1b2401c7005b0071c099401c701d70071c0ef401c705270071c0a5c01c704730071c11d401c7004f0071c1f7401c706c10071c0a4c01c703970071c157401c7004d0071c094401c706d30071c0dd401c702910071c0cfc01c703cf0071c038c01f3026f007cc19d401f3067f007cc1d4401f302cd007cc0adc01f302eb007cc0f9c01f304b7007cc1a5401f3017b007cc12b401f30055007cc166401f304a1007cc0f1401f30499007cc0dfc01f304d103464038e092600e383638038e0d9200e3802d8038e04ca00e380eb8038e077a00e382938038e052e00e382398038e08ea00e380278038e069200e380f38038e0fba00e381498038e072e00e382ae8038e04ae00e380268038e04a200e38071803e6059a00f9833e803e607f200f98341803e6095a00f98342803e6096e00f9818b803e601ca00f9842380a9a01cb00ad0072c047401cb05c30072c1eac0b9100e382498038e077a00e381e78038e090600e382548038e096600e381a48038e08fa00e3825f8038e0da600e3834a8038e022600e3832e8038e0d1e00e382488038e07f200e3810281cea009f04930027c1f74009f004d0027c1b4c009f02930027c0e5c009f02910027c0cfc009f03cf0027c0ef4009f02790027c020c009f00850027c013c01c700b50071c19dc01c702b30071c12dc01c704410071c12b401c704d10071c12840931) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1b813c8006e003600e3815e8038e054e00e3826a8038e056a00e3824c8038e094200e382568038e096e00e3818b8038e0ec600e380708038e0fba00e382448038e0cee00e383f581fb201c304930070c0ef401c303cf0070c0a4c01c303970070c0a4401c3033f0070c135401c304990070c128401c304ad0070c12dc01c303170070c10ac01c303190070c0ad401c307630070c00a401c304a50070c127401c304d70070c1b0401c303d70070c013401c302510070c1fdc01c3005b0070c09bc01c301f70070c07ec01c3011f0070c058401c304b90070c121c01c305af0070c16b401c307a50070c1e5401c305ab0070c030c0ebd001b813c8006e009a001b83698006e0926001b81498006e072e) (ReplayFast.packedGroup 2 0x1c7001b0071c096401c702650071c013c01c704930071c1bf401c707f70071c0c4401c702cd0071c0adc01c707350071c1bec01c701130071c170c01c706950071c00ac01c701d101734006e04b2001b81328006e009e001b82498006e077a001b81498006e072e001b82ae8006e04ae001b83698006e0522001b819f8006e079e))))
def a2 : List (Nat × Nat) := [(13,0x7803901820bf0540278122080037018406002f), (39,0x3fc1e00e406082a0122080), (45,0x32f85c01e00e4067830412208003f81b8060029), (76,0xf007002b813c02e), (112,0x1e00e4067830413c09104001fc0dc06101f00c005201e), (113,0x78039019e0c105f82a013c09104001b806002f), (114,0x53c1e0080037014007c03001780b005000e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6182e38018609a20061819480186008e0061824a8018608f60061823b8018607d2006181b98018602ee0061818d801860646006182b6801860a22006181c280186070e00618266801860b120061819e80186066e0061819d80186031200618058801860f42006182d58018609b60061817980186018e006182718018601e20061818980186082600618328801860bc2006183258018606320061813d8018609d200618030802e6062a00b98260802e6027e05b28058c0134016306d30058c124c016303bd0058c0f3c016304830058c12a40163063b0058c0364016300970058c0c5c016304bb0058c03c40b61009782158025e0ec60097818c8025e09b6009782718104a00df01610037c047c00df03490037c12dc00df04b90037c121c00df03170037c10ac00df03190037c104c00df04e30037c136c00df07630037c16bc00df05ad0037c015400df05ab0037c033400df00cb0037c191400df012303af4015608560055818c801560826005581a480156018e00558061801560c8a0055809c81d7a00370259000dc013c00370493000dc0ef400370293000dc0e5c0037055d000dc0a440037033f000dc0f3c0037001b002ac038c00ab07dd002ac142c00ab00550037c0af400df02a70037c135400df02b70037c0acc00df07f30037c126400df00fd02504015609260055812c8015601c6005583ee8015600360055813280156009e0055836080156077a0055814980156072e005582ae8015604ae005583708015600aa006f8168801be059a006f833e801be0592006f8256801be00de009781378025e024e07508037c124c00df03bd0037c0a4c00df03970037c157400df02570037c19f400df04ad0037c12dc00df03170037c10ac00df03190037c0a4400df033f0037c0f3c00df04a50037c127c00df04d10037c125400df047b0037c0b2c00df07c10037c213c00df05b70037c0d8400df076b0037c11d400df01130037c058400df02950037c172400df067b0037c16b400df006f0428401560926005580278015601c6005583708015604b2005583ee80156003600558132801560d82005581de801560526005581cb801560aba005580268015604a2005581ba8015605220055819f801560c76005581e78015601fe00558137801560ea20055808b801560fe200558215801560632005582098015609c60055826d80156024e0055825680156020a005582508015600aa009780898025e02a60097824c8025e0b5e009782d68025e09a20097824a8025e0c6a0097823d8025e01620097804b802e60c3600b981fb802e6099200b980bc802e6066200b98197802e60b3200b9822b802e608f200b981af802e6005a00b98272802e606a6075e804bc09bc012f004d004bc0944012f06d3004bc124c012f0293004bc0e5c012f0375004bc11b4012f02ef004bc02e4012f00970099c0bd40267010b0099c05ec026702810099c1664026705750099c0e0c078900b1824a802c608f600b1831a802c6009e00b18249802c60c7600b18215802c6063200b18209802c609c600b1826d802c602a600b182d6802c6022600b1802a802c604de00b183a8802c60d8200b181de802c6052600b181cb802c60aba00b18026802c604a200b18369802c606ea00b18058804ce016601338099804f60c36013d81fb804f60992013d80bc804f60662013d8197804f60b32013d822b804f608f2013d81af804f6005a013d8272804f60122075e8099c124c026707510099c1b04026703bd0099c0a4c026703970099c1574026702570099c0f5c0267004d0099c0944026706d30099c0f3c026704830099c12a4026703750099c11b4026704bd0099c0f8c0267057f0099c1664026705110099c0f140267038b0099c0e0c026705750099c0a04026701ad0099c042c026705390099c08fc0ded012781378049e009a012781288049e0da6012782498049e0526012781cb8049e06ea012781de8049e096e012782448049e0162012780598049e0972012782438049e02f60127830d8049e0c32012782cc8049e07ee012780d68049e078a012781088049e06fe0542808bc124c022f06e1008bc03fc022f026f008bc1d44022f0265008bc1b04022f004d008bc0944022f06d3008bc0ef4022f03cf008bc120c022f04a9008bc12cc022f0293008bc0e5c022f0375008bc0c44022f0305008bc0bf4022f048f008bc19dc022f03e7008bc11f4022f00b3008bc12dc022f017b008bc12fc022f04bb008bc0414022f057f008bc1664022f0491008bc054c022f0173008bc0f14022f0413008bc0fdc022f037f008bc0734022f05e7008bc150c022f0631008bc083c022f07490260403fe04ca00ff8249803fe0d8200ff8026803fe04a200ff8369803fe077a00ff81e7803fe090600ff8254803fe052600ff81cb803fe06ea00ff807c803fe01fe0117825b8045e020a011780898045e020e011780848045e01e2011781408045e0976011781028045e0ea20117830d8045e07ee011780e68045e02f2011782b78045e0b32011781c080f12020b02650082c0ef4020b03cf0082c120c020b05c30082c1a54020b002b0082c0744096100ff8249803fe052600ff8148803fe005200ff812c803fe0a1600ff8132803fe0c7600ff8270803fe072e00ff819f803fe079e00ff81de803fe062e00ff8244803fe085600ff818c803fe082600ff8271803fe09b600ff807e803fe094200ff824c803fe09a200ff824a803fe0c6a00ff823d803fe0fd60658807ec099401fb0493007ec03ec01fb00ad007ec044c01fb015303f7403ee04ca00fb82e1803ee0d2a00fb8015803ee03a20484807cc0a4c01f30291007cc00a401f303bd007cc0f3c01f30483007cc12a401f304b3007cc18ec01f304e1007cc0e5c01f3033f007cc0c4401f30305007cc0bf401f3048f007cc11f401f3042b007cc12fc01f30317007cc124401f304b7007cc12b401f304a1007cc126401f304d1007cc125401f3047b007cc196401f300ad007cc054c01f305b7007cc1c340b81) (ReplayFast.packedGroup 3 0x2930030c0e5c00c3055d0030c1b4c00c3063b0030c138400c3068f0030c044c00c301610030c1a5400c300610045c0bac011703110045c123c011702e70045c1244011702f10045c1e840117002b0045c03c4011705c70045c011c011704df0045c0ea4011704dd0045c04ac011707cf0045c022c016305bd0058c0d6c0ea5006180b080186022a006180888018602260061808c80186023e0061824980186077a006181e7801860906006182548018609660061823a8018606920061823e801860522006181b08018608e6006181498018606ea006181cb801860832006180268018604a20061836980186067e0061831d8018600de006182568018609620061825580186094200618015801860932))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x61836080186077a006182ae8018604ae00618369801860c7600618200801860dfa006180fb8018603f6006180308022e059a008b833e8022e095a008b80378022e020e008b84048042200c304930030c0a4400c304750030c0d8400c303bd0030c0f3c00c304830030c12a400c304b30030c0d2400c3047d0030c12fc00c304d90030c11cc00c3) (ReplayFast.packedGroup 1 0x6182498018605220061823a8018606c200618239801860526006181ba80186072e0061820c801860ea20061813780186009e))))
def a3 : List (Nat × Nat) := [(13,0x3c01c80c105f82a013c09104001b806002f), (42,0x35883d40fe07b03a81840b2049), (48,0x6c81e00e406783041740b6054027c12208003700f806002f), (55,0x65f0b883f81ea0cc06402000ea07203701840a003e), (75,0xd620fe03901840be054), (124,0x6941fc0e4070033810006e03001780a003e01800bc05200e), (125,0x188c34a12e072030417e06e01800bc05200e), (130,0x197834a12e072030417e06e01800bc05200e), (147,0x65f078038419c0b0056824411e051)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d30066c0764019b05030066c1264019b02970066c1284019b04730066c11d4019b04ad0066c12bc019b04850066c0d24019b006f0066c12dc019b04b90066c121c019b045b0066c0c5c019b00f70066c10ac019b00970066c0c64019b04130066c138c019b06450066c136c019b01250066c1e84019b016301ee4020e04ca008380268020e0da6008382498020e077a008381e78020e094a008381498020e072e008381488020e067e0083831d8020e04b20083802c8020e0e62008381688020e05960083824f8020e059a008381638020e058a008382568020e09a2008380428020e096e008380ed8020e03aa008382948020e062e008381608020e05860083814b8020e0856008383b18020e08e60083823a8020e0632008381b08020e00de008382098020e0f4e008380b18020e02be008380b28020e00c2008380808020e01d2008380768020e0c4e008383228020e0286008380668020e0b9a008382d58020e06760083819a810c200c3004d0030c1b4c00c3010d0030c03dc00c306450030c049400c300c70030c181c00c305ab0030c0cf40861001b80278006e0926001b81de8006e0526001b81cb8006e0aba001b812b8006e079e001b82528006e0036006180308020e010600e381688038e0f5200e3824f8038e03be00e383df8038e01b202cc8041c124c010706c10041c0134010702510041c1b4c010702930041c0e5c010703750041c0f3c010703bd0041c0a44010700290041c038c010700830084c045c021301330084c04f4021305ff0084c1d44021304a30084c0264021304ad0084c049c021301070084c0424027f0437009fc03c4027f0281009fc12e4027f02d7009fc05ec0c31013d8369804f60926013d81de804f604de013d83e9804f60e1e013d8083804f6052e013d8102804f601e2013d828180b5a026704930099c0a4c026702910099c00a40267004d0099c0944026703bd0099c0f3c026704830099c12a4026704b30099c0c2c026702e50099c11f4026707c90099c12fc0267026f0099c1e6c09b1011781328045e0926011783608045e009a011781288045e0526011781cb8045e06ea011781e78045e077a0117808e8045e02c20117807e8045e0fe60117807f8045e0bfe011783a88045e09460117816e8045e01320117816d8045e0fba011782568045e024e011582e0804560e1a05b6807fc099401ff0493007fc0ef401ff00ff008ac0454022f01d3008bc0764022f0503008bc1ec4022f0297008bc123c022f0475008bc0814022f0203008bc1f44022f07a10378404560926011581e780456077a011582518045605ba0115804c804560f5a04ac807fc099401ff03bd007fc1f7401ff01d3007fc076401ff0503007fc1ec401ff07d9007fc0a5c01ff048f007fc11d401ff07a103e8403f6009a00fd8128803f6092600fd8148803f6067e00fd831d803f609b600fd8185803f6057a00fd8188803f6060600fd8172803f609c600fd8370803f60f9200fd8209803f6040a00fd8101803f6063200fd8179803f605f200fd8215803f6104e061e8071c124c01c702930071c0a4401c700290071c0e5c01c703750071c0ef401c701df0071c106401c705290071c0b9401c707510071c0a5c01c707d30071c05840f69008382498020e0d82008380268020e04a2008383a68020e0526008381488020e0052008381328020e077a008381e78020e0906008382548020e0966008380418038e0f9200e380e98038e03b200e382818038e052e00e3823a8038e069200e3823e8038e097e00e3826c8038e01b200e3824c8038e094200e382568038e096e00e3805c8038e0fa6079a806cc013401b30493006cc0a4c01b30397006cc0a4401b3033f006cc134401b30441026a402e602c200b9808e802e6069200b9831d802e6062e00b98244802e6085600b98330802e6063200b98209802e609c600b9826d802e6011600b982e0802e60e1a05b68045c1f64011707a103c040186003600618027801860926006181de801860526006181cb801860aba0061812b80186009a006181e780186094a0061814880186067e0061837e8018600c2008b83d48022e093e008b81668022e0872008b82688022e088204d48030c124c00c307f70030c1bf400c302930030c0a4400c300290030c0184011702df0045c0c440117070f0045c123c0117016103d8401860926006183fb8018604de006180fd8018603ee00618132801860526006181cb801860c76006181e780186077a006180308022e0872008b82948022e05ca008b82518022e052e008b83e98022e095a008b82398022e00de04748030c099400c3004d0030c1b4c00c304930030c0a4c00c303970030c0a4400c3033f0030c18ec00c303cf0030c0ef400c300830030c140c00c302970030c11cc00c304750030c1a3c00c3006f0030c12b400c304a10030c126400c304d10030c110409a9001b81328006e009e001b82498006e077a001b81498006e072e001b82ae8006e04ae001b81e78006e094a001b81ba8006e0522001b819f8006e0036006180ed801860832006180ea801860a52006183a880186052e006181378018608ea006181a48018606c2006180308022e011600b98168802e60cfa00b9824f802e6059200b98256802e609a200b9825b802e6092a00b98058802e608f600b983d3802e6085200b980ae8213a011704930045c0a44011703bd0045c14a4011702970045c11d4011703610045c0f3c011704830045c12a4011704b30045c0d240117047d0045c12fc011704d90045c0a4c011703750045c0e5c011704190045c1d44011701d50045c076c011702650045c1b4c0117033f0045c022c017307d3005cc044c01730161005cc1a54017307d5005cc1154017300b1005cc12dc017304ad005cc128401730499005cc134401730495005cc11ec01730429005cc0bf4017307d7005cc0814017300f10177402c6062e00b18388812220117026f0045c124c0117063b0045c136c0117079b0045c0c0c011704e30045c044c0d89) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x265000bc1b04002f004d000bc1b4c002f03cf000bc120c002f04a9000bc12cc002f063b000bc1384002f0291000bc0cfc002f0029000bc00fc002f0037000bc0114002f00cd000bc0b7c002f0311000bc123c002f0305000bc0bdc002f02f1000bc10e4002f01d3000bc0764002f042b000bc1ec4002f047d000bc0adc002f02eb000bc0b9c002f0317000bc0584002f0155000bc055c002f04bf000bc1bfc002f04b7000bc116c002f0491000bc12b4002f0281000bc03dc002f00f5000bc137c002f04a1000bc0c3c002f07bb000bc0ea4002f0199000bc1264002f01cf000bc0494002f04dd000bc15bc002f04d1000bc1874002f05a5000bc13ac002f008d000bc05e4002f0495000bc1314002f0753000bc005c01c704cd0071c11ec01c703990071c051401c7033d0071c0cec01c703e90071c139c01c7032d02da403360da600cd802280336092600cd814980336052200cd80148033604ca00cd81cb80336067e00cd831d80336079e00cd81de80336019a00e3821c8038e03b600e382948038e05ca00e382518038e05ba00e382538038e05b200e3816b8038e05a600e3814b8038e095a00e3824c8038e08e600e3823a8038e096e00e382688038e00de00e3818b8038e085600e3804b8038e063200e383d38038e082600e380b18038e02be00608066c1b4c019b00450066c124c019b02910066c00fc019b02930066c00a4019b02650066c18ec019b03cf0066c0ef4019b00850066c0364019b) (ReplayFast.packedGroup 1 0x2f0493000bc0ef4002f0293000bc0e5c002f055d000bc095c002f004f000bc006c002f06fd000bc1fdc002f01f7000bc07ec002f026f000bc020c002f))))
def a4 : List (Nat × Nat) := [(11,0x1e00e4067830417e0a804882000dc029), (13,0xf0072030417e0a804882000dc030), (48,0xe825a60bc05c02c00f507802000fe07503701a00c205e0280134092037), (65,0x1fc0f007003301900c105f82a010006e02800c405e02c), (69,0x6942fc0ce05d02d813c08003f81d40dc06402f013c07c00f), (88,0x69d06701fc0be054), (92,0x1a7434a17107f03381740b604f02000ea06e03201840a003e), (108,0x2e803c013c061), (126,0x5381fc0f0072033813c09103f01b80c002e), (127,0xbf05381e00d1067030417e09e04882000fe06e03201800bc02e), (138,0x1a50bf053810007f03701900bc054028013c07c00e), (139,0x5c41fc0f007203381820bf056827812208003701900c002e), (153,0x5c01fc0f0072024410007e03700c005c029)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95826e802560ade0095826680256018a009580078025609d60095812280256067a009583af8025607d20095804a80336013a05a68061c0bf4018706f30061c0bc4018705c10061c02240d4100b98249802e6052600b98148802e6005200b981de802e6072e00b982ae802e6009e00b98132802e6002e00b9800d802e60da600b9802c802e6001200b9808b802e6010600b98026802e604a200b983e4802e604de00b9822d802e6008200b9801b802e6008a00b98281802e6052e00b981e7802e6090600b98254802e6096600b9823a802e6069200b9823e802e6097e00b9826c802e6010a00b983f9802e6011a00b980ae802e608e600b980ec802e603a600b9801f802e6096e00b9818b802e6085600b98247802e6040a00b98101802e6087a00b983ef81eb2011b03bd0046c140c011b02970046c11d4011b04730046c0994011b063b0046c1384011b05af0046c16b4011b07b10046c0d9c011b01470046c0c64011b04df0046c104c011b03a90046c1914011b0121026e4021609260085823a8021604de00858369802160c760085826d802160622008581818021601fa0085827180216040a0085810180216015e008581798021605f20085807b8021601ea0085818a802160ca2008583258021604f600858044802160626008582d880216025e04ec8041c124c010706c10041c0f3c010703bd0041c0b94010704a30041c0264010702db0041c0aa4010707dd0041c1fcc010704ad0041c020c010b026f0042c049c0ea1008382498020e077a008381e78020e0946008382568020e096e0083818b8020e08560083818c8020e083e0083823d8020e05ba008381498020e0522008380148020e0da60083831d8020e09c20083822d8020e0106008580ae802160b82008582db8021606d2008584368021609be008581d481372010703bd0041c0f3c010704a30041c12b4010704b70041c0c5c0107042b0041c0c640107063b0041c1384010705af0041c16b4010707970041c0d9c010706e50041c137c010701290041c0ea409b90009800d800260da6000980228002609260009814880026007e000980208002600b2000981498002600520009800b80026009e0009836080026077a000981cb800260aba000980268002604a20009831d8002609c2000981ba80026079e000983a6800260012008380ef8020e03b60083820c8020e03aa008382948020e05ca008382518020e083e0083816d8020e05a6008383a88020e052e0083822a8020e0f6a008382568020e08f6008382398020e08ea008380b18020e02be008380ac8020e02c2008380ae8020e096e0083822d8020e062e008382158020e0632008382098020e0106008581008021602ea0085825c80216100a008582b68021601ee0085807a802160c96008580bb802160c8a0085826f8021608ee00858092802160752008582f8802160bb60085829a8021604ce0085813881aa2010702810041c124c010702930041c0e5c010702910041c0cfc010703bd0041c0f3c010704a70041c1264010704d10041c107c0107047b0041c128c010704ad0041c0b94010704550041c0b6c010702dd0041c0134010702510041c1d34010702790041c11b4010705610041c121c0107017d0041c15b4010700830042c16ac010b02750042c1e34010b04610042c09ac0b6d008382498020e077a008381e78020e0946008382568020e096e0083818b8020e08560083818c8020e0826008381408020e0526008381cb8020e05220083819f8020e094e0083824c8020e09a20083823a8020e08e6008380268020e0da60083831d8020e09c2008381ba8020e066a008380638020e0186008382648020e05c2008383228020e0dca008380b68020e0c96008380798020e04e6008381e28020e09be008382848020e033a008380f98109a001304930004c1b040013001b0004c1b4c001300590004c005c0013004d0004c09440013074d0004c0114001302910004c00dc0013003f0004c0104001302930004c00a4001302650004c013c001303bd0004c0e5c0013055d0004c18ec001304e10004c0f3c001300850004c0364001307c90004c074c001301d90004c140c001304990004c0a5c001304a10004c11cc001304750004c12b4001304af0004c1214001303490004c12dc001303170004c1224001300b90004c10ac001306610004c116c001303190004c104c001304e30004c136c001307a10004c058c0013015f0004c05640013015d0004c0024010702010041c05d4010704b90041c03dc010700f50041c18c4010706450041c137c0107064b0041c0494010703a90041c176c010705350041c1374010702710041c13ac010702670354400260926000981de80026079e0009806c8002609320009825080026095a0009825b80026062e000982158002606320009824480026069200098330800260c760009827080026090e000980048020e0b82008382db8020e0112008381b48020e09ba008381d48137a001304930004c0a4c001303970004c0dd4001303bb0004c0134001302510004c1f24001302790004c15840013017d0004c15b4001303bd0004c0f3c001300d90004c1264001304a10004c12b4001304870004c12dc001303170004c10ac001303190004c104c001302810004c1224001303490004c1984001306d30004c12940013049d0004c18ec001304e10004c0a440013033f0004c0024010704d70041c12540107047b0041c1e34010705ab0041c0cd4010700c70041c030c010704c90041c19140107048d0041c0e140107016d0041c03cc010703990041c0f14010704df0041c146c010701970041c07cc0b1d00098026800260da6000982498002605220009819f80026079e0009800e8002600420009820d80026001204f6800bc006c002f004f000bc124c002f03bd000bc0a4c002f0397000bc1574002f0257000bc0f3c002f04a5000bc1bf4002f07f7000bc07dc002f01fb000bc09bc002f0083000bc005c011b07a90046c127c011b02cd0046c10e401b1) (ReplayFast.packedGroup 3 0x85004ac1fcc012b008d004ac0574012b0473004ac074c012b003f004ac1b04012b063b004ac1384012b00c3004ac080c012b043d004ac1f7c012b07b9004ac10ac012b0319004ac0254019b05c10066c16dc019b03690066c21b4019b04df0066c0ea409b9009582158025606320095820980256092a0095823d8025602aa009580ad8025602c6009582498025608ea009581a48025605020095823980256077a0095814980256072e009582ae8025607ae009580268025604a200958369802560c76009582708025605de0095817a8025610260095807b8025601ea009580e7802560c96009583228025609be0095829c802560a5e00958092802560752009580cc80256070a009582ed802560b4a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d5004ac1574012b004f004ac0994012b0017004ac006c012b06d3004ac0164012b0029004ac0024012b0117004ac020c012b01d9004ac120c012b04b1004ac0134012b0251004ac1f24012b026f004ac116c012b0041004ac00dc012b0045004ac140c012b0297004ac12a4012b04b3004ac11d4012b0349004ac11f4012b04bf004ac1364012b) (ReplayFast.packedGroup 1 0x12b0493004ac0a4c012b0397004ac0a44012b033f004ac0ef4012b03cf004ac02e4012b04ad004ac1284012b0499004ac1344012b0495004ac11ec012b))))
def a5 : List (Nat × Nat) := [(4,0x1e00e406082fc15009104001b80c2029), (11,0xf0072033c1820bf054024410006e), (65,0x5c01fc0f007203381820ae056827812208003700f805c029), (66,0x7170d903f81e00e4068833813c09103f01b80da06803000b804c008), (70,0xd285f81c80c105f82bc10007f03701b40c805e), (74,0x3c01c80c806082fc15009e04882000dc029), (92,0x197c1e00e406082fc15009e04882000dc029), (97,0x34a14e072038019c0c804f01b80da06403001780a001f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x651004ac00bc012b0093004ac1714012b032d01f44016e0012005b80278016e0926005b81de8016e0526005b81cb8016e0aba005b81e78016e094a005b837e8016e0d7e005b802d80256093e0095806c80b3200b70493002dc1bf400b706bf002dc005c00b7074f002dc026400b707f7002dc1b4c00b703bd002dc0f3c00b70483002dc12a400b704b3002dc18ec00b704e1002dc0a4c00b70291002dc00a400b70059002dc016c012b0735004ac123c012b0305004ac0adc012b0113004ac0584012b047d004ac0204012b06fb004ac1bfc012b04bf004ac170c012b05c9004ac16b4012b0491004ac00bc012b036f004ac1374012b03a9026f4016e0926005b835f8016e0e9e005b837e8016e0132005b83698016e00b2005b800b8016e0fee005b81378016e0c76005b81e78016e077a005b806c8016e0932005b82508016e095a005b825b8016e00b60095818b80256023e0095800d80256012a009b81a28026e068e05aa804ac025401370493004dc0ef4013703cf004dc1afc013700d9004dc1264013704a1004dc12b4013704b7004dc0c5c0137042b004dc0c6401370413004dc1b4c013707f7004dc07ec01370487004dc03c40137074f004dc1bf401370099004dc01640137005b004dc047c01370135004dc07dc013704b9004dc09bc013706c1004dc0f5c0137004d004dc0944013704a5004dc127401370293004dc0e5c01370291004dc0cfc0137009b005cc020401730077005cc01f4017304d7005cc0ab4017302ab005cc072c017306cd005cc15e40173025f005cc06fc017301b9005cc18bc017304c9005cc031c017305fb005cc16ac017300cb03af4026e0da6009b802c8026e0926009b81de8026e079e009b806c8026e0932009b82508026e095a009b802d8026e02c2009b80898026e0526009b81488026e0052009b80268026e067e009b831d8026e0b86009b82e48026e01c2009b82d68026e005e009b81b78026e003a009b8010813f2012b06d3004ac124c012b07f7004ac07ec012b03bd004ac0f3c012b06bf004ac0364012b0499004ac1284012b04ad004ac121c012b00f1004ac1d3c012b06fd004ac0264012b0059004ac016c012b0111004ac1b04012b03d7004ac0134012b0251004ac1294012b049d004ac0a4c012b0397004ac0a44012b033f004ac009c012b04d7004ac0384012b0051004ac01dc012b007d004ac0ab4012b02ab004ac072c012b0579004ac097c012b01b9004ac1784012b033102644009e009a002782498009e0526002781cb8009e05220027819f8009e077a002781e78009e094a0027824e8009e09a60027800e8009e00420027822f8009e07aa047a800dc034c003702b5004b4005e09260017831d8005e079e001781de8005e09b6001781888005e09c60017806c8005e08260017824c8005e0632001782508005e0856001782568005e062e04b68004c013c001304930004c1b04001303bd0004c0a4c001303970004c1574001302570004c0f3c001304a50004c0a440013033f0004c0994001300170004c0024003702d1000dc19f4003702cb000dc127c003702c9000dc12b4003704d1000dc12dc00370495000dc0c5c003700b1000dc11ec0037001b0013c0b34004f07bf0013c0afc004f04290013c009c012b0085004ac09bc012b012703a8402160ed60085808e8021602c2008582e0802160b6e008582d7802160b5a008581a98021606ba075e8013c0024004f04930013c013c004f02d10013c1b04004f02cb0013c005c004f02c90013c0ef4004f02930013c0e5c004f055d0013c095c004f067d0013c12b4004f04b70013c02c4004f001b0013c0b34004f02910013c0cfc004f03cf0013c1294004f049f0013c1344004f04950013c11ec004f07bf0013c0afc004f04290013c1f0c004f02a70013c009c010b015d0042c213c010b07ad0042c049c0ea1002781de8009e0526002781cb8009e0aba0027812b8009e0cfa002782568009e096e0027818b8009e08560027818c8009e0596002781328009e0c76002782d78009e0b5a002783cb8009e0ebe002780968009e0252002782428009e0c4e002780e88009e028602c2800dc124c00370293000dc0e5c00370291000dc0cfc003703bd000dc0f3c003704a5000dc127c003704d1000dc12540037047b000dc0b2c0037055d000dc095c0037067d000dc1b4c003700d9000dc02d4003701df000dc14a4003702bf000dc0a5c00370429000dc11d400370361000dc1e9c0037015d042740026002e0009800d8002604ca0009802780026092600098360800260492000981de800260526000981cb800260aba000981eb80026009a00098128800260da6000981ba80026079e000981488002600520009802c8002600820009801f80026006e00098022800260012002780428009e049e002780ef8009e03b60027820c8009e0a52002781728009e09460027816e8009e05be0027816d8009e05a6002783a88009e052e002783da8009e0f86002781028009e0406002781378009e08e6002780ac8009e02c2002780aa8009e05ae0027816c8009e08b60027821e8009e01ee002784028009e0ff2002780e78009e0c96002780928009e0bf20027829c8009e0a5e002782d28009e049a0027818f8009e0aee002780138175a010b00090042c006c010b06d30042c0114010b04930042c0a44010b00370042c0104010b00590042c0a4c010b00290042c005c010b02650042c013c010b06c10042c0ef4010b03970042c1574010b004d0042c0944010b03cf0042c120c010b04a90042c12cc010b03750042c0cfc010b01170042c020c010b07c90042c0eec010b05030042c09bc010b02970042c116c010b04750042c0d24010b047d0042c12fc010b04d90042c0214012b07f3004ac0234012b015d004ac02e4012b04ad004ac1284012b0499004ac1344012b04d5004ac1254012b047b004ac025401370205004dc080401370175004dc0bf4013706f3004dc0bdc0137056d004dc16dc0137009b0066c05dc08ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9b84368026e04be009b80df8026e0372009b826e8026e0c5e009b82648026e0752009b82fd8026e09be009b804f81d7a012b0279004ac124c012b0293004ac0a44012b0029004ac1b04012b004d004ac0944012b06d3004ac0ef4012b03cf004ac120c012b04a9004ac12cc012b0397004ac0dd4012b033f004ac18ec012b04db004ac0c2c012b0303004ac005c012b04e3004ac11f4012b00b5004ac1c64012b06cb004ac1064012b0413004ac12fc012b02e5004ac09dc012b0751004ac0c64012b04d9004ac0164012b042b004ac1e6c012b0317004ac044c012b011d004ac12dc012b04ad004ac1284012b0499004ac1344012b0495004ac11ec012b0429004ac103c012b05b7004ac2174012b) (ReplayFast.packedGroup 2 0x9b82498026e0f6e009b82db8026e0856009b818c8026e0826009b83608026e07ae009b80268026e04a2009b81de8026e079e009b82528026e093a009b831d8026e09c2009b81498026e072e009b81488026e067e009b808a8026e0102009b803b8026e00fa009b826b8026e055a009b81558026e092a009b80e58026e08f6009b83668026e0af2))))
def a6 : List (Nat × Nat) := [(4,0x7803901820bf054024410006e), (11,0xfe078038013c07e), (13,0x1ac41fc09e03f81c80c205f), (19,0xf003080bc03e00f), (45,0x78039019e0c1054024410006e), (66,0x35883c010007f03701940bc054028013c07c00e), (74,0x7f03c01c80ce06082f812208003f01b80c2029), (77,0xd6217e0bc05381e00e406082f815a09e04882000fe06e03401900bc054028013c08e02f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7804a8029e08aa00a7825b8029e091200a783698029e04f200a7833b8029e013600a782538029e0e3600a780268029e04a200a783e48029e052600a781cb8029e06ea00a781dd8029e017200a780708029e094a00a7824e8029e052200a7819f8029e09ae00a7824a8029e08f600a783b68029e062e00a782158029e063200a7828a8029e005200a781eb8029e0c7600a782708029e01a600a783bc8029e08b600a780208029e007e00a7801b8029e01d200a783c28029e01da00a780ac8029e02ba00a783c68029e0b5600a7805380426066a010981e88042609be0109826480426076a010981b4804260786010981e68042603460109823c8042602da056c8076c124c01db02930076c0e5c01db03750076c0eec01db004d0076c094401db07c90076c1c6c01db03bd0076c0f3c01db00d90076c126401db04a10076c12b401db04b70076c0c5c01db042b0076c0c6401db04130076c09e401db06c10076c0f5c01db06d30076c18ec01db04e10076c03b4021303d10084c137c021303b10084c0ed4021303b30084c0d9c021300f30084c03d4021303c30084c172c021306310084c12e4021301a30084c0684021301970084c08040213056d0084c1b34021305790084c0f140213038b0084c1d740213023b0084c0ddc021305130084c048c021305950246403b6092600ed8149803b60d8200ed81cb803b606ea00ed81dd803b60e3600ed83b6803b6077a00ed81e7803b601b200ed824c803b6094200ed8256803b6096e00ed818b803b6085600ed818c803b6082600ed81eb803b6009a00ed8128803b60c7600ed8270803b6075200ed80cc803b6076e00ed81dc803b609ba00ed8076804260396010982c1804260d9a010982bc804260ade0109827f80426037e01098139804260c5e0109831081d7a01db02930076c0e5c01db03750076c0eec01db03c30076c12b401db04b70076c0c5c01db04af0076c01c401db00750076c172c01db07810076c04a401db06150076c064401db048d0076c15bc01db03c50076c0e6401db01cd0076c146c0b1d00e98249803a6052600e981cb803a6077a00e981e7803a6094a00e9824e803a6052200e9819f803a601b200e9824c803a6094200e98256803a6096e00e98244803a6017200e9826b803a6092a00e9823d803a60d8200e981ba803a6077600e9838d803a60eda00e98026803a604a200e983e4803a6062e00e98215803a6063200e98369803a604f200e9833b803a608aa00e9831d803a609c200e98071803a602be00e980ac803a602ae00e983c6803a60b5600e9819a803a6086200e9819b803a6067600e98053803a607a200e9826f803a6076a00e981b3803a606d600e981e1803a60b6a00e980ca80ab2014f004d0053c124c014f02930053c0e5c014f03bd0053c0f3c014f04a50053c1274014f02910053c0cfc014f00b90053c135c014f015f0053c16ac014f03350053c10c4014f03370053c1324014f03850053c1254014f047b0053c1b04014f03750053c0eec014f071b0053c1db4014f00d90053c1264014f04a10053c12b4014f04b70053c0c5c014f042b0053c0c64014f04130053c0f5c014f02510053c18ec014f04e10053c0ea4014f01990053c0edc014f03b90053c1374014f00a70074c072c01d305830074c1b3401d305790074c15bc01d304ff0074c06fc01d302730074c18bc01d3062103af4029e095a00a7825b8029e062e00a782578029e01d200a78053803b6011e00ed8246803b60ebe00ed81cc803b6028a04e68074c057401d305f10074c13ac01d304770074c0d3c01d301770074c163c01d3048d0074c0e640a3500e382158038e063200e3831d8038e09c200e382d68038e0c8200e383ca8038e06ce00e383af8038e09be00e380948038e075204dc8070c013401c302510070c1b4c01c304930070c0a4c01c303750070c0ef401c300ef0070c03c401c3077f0070c0ae401c304870070c07c401c3020b0070c15b401c3017901fb4034e092600d3822a8034e077a00d381e78034e01b200d3824c8034e094200d382568034e096e00d3818b8034e091200d383698034e04f200d3833b8034e017200d380658034e023200d381498034e072e00d381ba8034e077600d380268034e04a200d383e48034e0e3600d383608034e07ae00d380668034e07a200d381da8034e078600d380ca8034e034600d380d08034e095e00d382b68034e0d9a00d382bc8034e00ea00d381208034e02ea00d381c58034e037e00d383c08034e0f0600d382b08034e07ee00d3810a814c2019b04930066c12dc019b03170066c032c019b01610066c0a4c019b03970066c0ef4019b03cf0066c1294019b049d0066c0a44019b033f0066c135c019b04950066c11ec019b06c10066c0dd4019b03bb0066c1c6c019b076d0066c10ac019b03190066c0134019b02510066c18ec019b04e10066c0ea4019b01990066c0edc019b03b90066c1374019b03c30066c094c019b00cd0069c0c8c01a703630069c022401a7008f0069c11e401a705cb0069c121c01a7048d0069c05bc01a700710069c0e6401a7056d0069c0ab401a704ff0069c06ac0b0500cd808e803360be200cd82748033608ee00cd80948033602ee00cd82c780336091a00cd82b780336072200cd81cc803360396051a8065c05840197011d0065c10ac019703190065c18ec019704e10065c16b4019706410065c1e540197075f0065c04a4019703530065c1374019705bf0065c0ea40197036d026f402e6009a00b98249802e6052600b981cb802e6052200b9819f802e6077a00b981e7802e6094a00b9824e802e609a600b9800e802e6004200b9820a802e607aa047a804dc124c013703bd004dc0f3c013700d9004dc1264013704a1004dc12b4013704b7004dc0c5c0137042b004dc0c6401370293004dc0a4401370029004dc1b4c01370059004dc1edc0137078b004dc04d40137011f004dc044c0137011d004dc05840137040f004dc16dc0137084d004dc026c01730345005cc0d1c0b55) (ReplayFast.packedGroup 3 0xe181ba80386077600e1838d803860eda00e1825680386096e00e1818b80386085600e1818c80386077a00e181e780386094a00e1824e803860c7600e1827080386052200e1819f80386023a00e180b0803860b8200e182db80386022a00e180698038609ae00e1824a8038608f600e184368038609ba00e181d480386076a00e1826f80386078600e1805180386032e04768069c0e5c01a703750069c0eec01a7007f0069c01e401a704850069c12bc01a706150069c065401a701cb02b74029e092600a781de8029e079e00a7806c8029e093200a782508029e095a00a7825b8029e091200a7805c8029e056a00a782498029e0d8200a781de8029e079e00a7806c8029e093200a782508029e095a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d8269800760c76001d800e80086004200e98069803a607aa00e9823d803a601d200ed80ae803b60b8200ed82db803b606d200ed8436813f201d304ad0074c12dc01d303170074c10ac01d303190074c0a4401d3033f0074c18ec01d303cf0074c16b401d306410074c0d9c01d307970074c13f401d3012903af40386052600e1836080386072e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1d836080076072e001d81ba800760776001d838d800760eda001d825680076096e001d818b80076009a001d814880076067e001d81de80076079e001d825280076093a) (ReplayFast.packedGroup 0 0x1d8249800760526))))))
def a7 : List (Nat × Nat) := [(14,0x31183c01c80c105f02bc15a09104001fc0dc06d03201840bc054028013c03e00e), (77,0x7803901820be056827812208003f81b80c205e028013c05e029), (83,0x1fc0f007203381820be0568278122080037018405200f), (92,0xf0030813c03e00f), (101,0x1ac434a171072027810007f03701900bc054028013c07c01e), (102,0xcbe17107803ac1c80c105f02bc15a09e04882000fe06e03401900bc054028013c03c00f), (105,0x31183b01820be05802bc15a0a504881fc07e01f), (112,0x188c34a171072030417c0af056827812208003f81b80c805e02a014009e00e), (113,0x1ac434a17e072027810007f03701b40c805e02a013c07c01e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5181e88014609be0051802880466094e0119820f8046609320119823d8046609a20119808b804660b96011981b68046602820119809b804660eae011982df804660dca01198366804660af2011981a6804660eba0119812f8046601de05da808bc12b4022f04b7008bc0c5c022f042b008bc0c64022f0413008bc124c022f0293008bc0dd4022f0397008bc1064022f0751008bc09bc022f005b008bc013c022f06c1008bc0134022f0251008bc09e4022f0009008bc1c64022f050b008bc1154022f03bd008bc1574022f03d7008bc0a14022f0065008bc1214022f0117008cc0d3c02330123008cc16ac0233062f008cc0cf4023301bb008cc1334023301cd02bc4045e0926011781498045e06ea011781cb8045e0832011783a88045e04de011783658045e091a011783af8045e02fe011781ce8045e013e011781e68045e08f2011780c98045e0aa6011782ad8045e0ad6011780dd8045e02ea05328028c12b400a304b70028c0c5c00a3042b0028c0c6400a304130028c124c00a303d70028c013400a302510028c1b4c00a300770028c01f400a30051008bc12bc022f0485008bc03bc022f01cb008bc18bc022f01bb02bc404360926010d831d8043609c2010d8149804360522010d801480436009e010d80048043600b6010d804a8043608aa010d81ba80436072e010d81de804360aba010d800e804360832010d83a88043604de010d804d804360d82010d80268043604a2010d813c804360e32010d807480436095a010d825b80436062e010d80768043602c2010d808e804360222010d809a804360856010d818c804360826010d83658043607ae010d8369804360752010d826e8043601d6010d802880436083e010d823d804360212010d82e5804360512010d80388043605aa010d80e5804360336010d8366804360af2010d82c18043604be010d80df804360316010d80c180436031a010d8317804360a6a010d81fe8043608b2010d82d08043607ba010d81ce804360716010d835480b5a021304ad0084c12dc021303170084c10ac021303190084c104c021302850084c0194021303650084c0d8c021301210084c04a4021304850084c17c40213062f0084c1234021304770084c06ec0213017f0084c0dcc0213056502a9401460926005181eb80146009a00518128801460da60051814980146072e0051814880146067e005181de80146079e0051825280146093a005182698014600b2005182148014600a20109803b8042600fa0109823d80426095e01098242804260396010982bc8042604be010980dc804260bc2010981988132a01db01610076c047401db05ad0076c034c0b5d00e98149803a6072e00e98148803a6067e00e981e7803a6077a00e98250803a6094600e9824c803a6085200e98268803a6092a047a8069c10ac01a703190069c029c01a704df0069c0ea401a704dd0069c0d8c01a701290069c16fc01a7035d03af4029e06da00a780a08029e0b7e00a781a981d7a01370493004dc0a4c01370375004dc0e5c0137001d004dc106401370751004dc09bc013706c1004dc013401370251004dc09e401370719004dc025401370455004dc0a4401370029004dc1b4c013703bd004dc0f3c01370483004dc12a4013704b3004dc18ec013704e1004dc122c01370489004dc0b6c0137042b004dc12dc01370059004dc0c6401370789004dc1e2c01370413004dc0584013705ad004dc16bc0137009b0053c1374014f03a90053c137c014f01410053c04dc014f075f0053c18c4014f01230053c073c014f075d03664026e0856009b818c8026e0826009b82498026e07ae009b80268026e04a2009b81de8026e079e009b82418026e0526009b836a8026e0256009b80948026e0c5e009b82588026e0ebe009b80dd8026e0272009b83ae81a92003b0095000ec1154003b0279000ec124c003b0293000ec0a44003b0029000ec1b04003b06d3000ec18ec003b04e1000ec0e5c003b0375000ec0f3c003b03bd000ec0364003b0499000ec1284003b04ad000ec12dc003b0317000ec1224003b0677000ec10ac003b0319000ec026c003b04a7000ec1c6c003b03bb000ec1db4003b00a7000ec007401a703450069c0d1c01a702b50069c16ac01a700d30074c039c01d3011f0074c057c01d305ad0074c16bc01d305c10074c116c01d303670074c0d8c01d304df0074c0ea409b9001d8249800760526001d81cb8007606ea001d81de8007601b2001d824c80076079e001d804d80076094e001d81dd80076009a001d8128800760f92001d838d800760942001d825680076096e001d818b800760856001d818c800760826001d8148800760052001d83608007607ae001d836980076094a001d824e800760c76001d827080076067e001d8070800760ef2001d822d800760082001d801f80076006e001d802280076003a00e9826b803a6092a00e9823d803a6004200e98057803a602ba00e98071803a601d200ed81e8803b609be00ed81da803b606ce00ed8079803b601ea00ed81e1803b60b9600ed8318803b6097200ed80d1803b6034200ed8032803b60ada00ed82bc803b6055600ed81c5803b60f0600ed810a80fda01d304930074c0a4c01d306c10074c0e5c01d303750074c0eec01d3071b0074c1db401d303bd0074c0f3c01d300d90074c126401d304a10074c12b401d304b70074c0c5c01d3042b0074c0c6401d304130074c0f5c01d3004d0074c094401d3063b0074c138401d303a90074c066401d303b70074c0ee401d304dd0074c03a401db01cb0076c160c01db06cd0076c15e401db056f0076c13fc01db01bf0076c09cc01db062f0076c18840ebd00e981cb803a606ea00e981dd803a6078600e98256803a6096e00e9818b803a6095e00e98038803a600ea00e982e5803a6055600e98094803a60c2a00e980c8803a6091a00e982b7803a6078a00e981cc803a6039a00e9828d8163a0043042b0010c0c64004305c10010c16dc004303690010c21b4004304df0010c0ea409b9) (ReplayFast.packedGroup 3 0xd30086c137c021b00af0086c0ea4021b078d0086c1374021b05ab0086c0484021b012b0086c04a4021b02710086c0cd4021b078f0086c18bc021b04850086c1234021b04c90086c0b5c021b01bb0086c05fc021b017502a74014609260051836080146009a005181288014604f20051800480146009e005181de801460526005181cb801460aba0051802d80146003a0051838c8014601360051807480146095a0051825b80146062e00518215801460632005182098014606ea0051820c801460ea20051813780146012a0051822a801460522005180148014607ae00518369801460c760051827080146067e005181e780146026a0051808f8014602220051808e8014602c20051807680146021a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2930086c0e5c021b02910086c0cfc021b03bd0086c0f3c021b04a70086c1264021b04d10086c107c021b047b0086c0a04021b00e90086c12b4021b04b70086c0c5c021b042b0086c0c64021b04130086c0dd4021b04190086c1d44021b026f0086c1154021b06c10086c0134021b02510086c18ec021b04e10086c16b4021b05af0086c0d9c021b) (ReplayFast.packedGroup 0 0x86c124c021b))))
def a8 : List (Nat × Nat) := [(14,0xfe078039019c0c105f02b413c09104001b80c2029), (16,0x742358955029c0e403701b40c805e02a014009e00e), (40,0xb883c01c80c1054024410006e030815005200f), (77,0x1fc0f007203381820be056824410006e030815009c029), (83,0x1ac429c07f03d81dc0dc06b02f01500a004f), (105,0x74235885381c807f03d81dc0dc06402f01500a004f), (116,0x6220d282b809e00f), (118,0x74235885c41c808003f81b80c805e02a014009e03e), (132,0x188caa814e073030417c0ae054027c10807f03b81b80ce05e02a014009e03f), (134,0xbf05801e00e4067030417c0ae056827c12208003f81b80da06803201840a804f01f00b801e008), (139,0x6232d315502c014e078039c1c80c1054027c12208003f81dc0dc06b030815009e03f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7510028c09bc00a300510032c0194011303450044c0d1c011303490044c0f4c011307670044c0bec011305ab0044c11d40113047b0044c0164011300df0044c047c011302950044c0434011306230044c01f40ea900658028801960926006581498019606ea006581cb80196077a006582ae80196009e006580048019600b60065800e801960832006583a88019604de0065836080196009a006581288019604f20065838c80196012a0065822a801960522006580148019604ae006581eb801960da60065831d8019609c20065804d8019602120065822d8019605020065808b801960f120065825b80196062e00658215801960632006583c5801960e560065802c80196006e0065802280196083e0065823d801960042006580ae801960112006581d48019609be006581b38019601e60065807a801960b96006581718019609720065803280466039e011980be8046604020119816980466015e011982bc804660ada011982b78046604c2011980dc804660a22011981b98148a0113015d0044c124c011306c10044c0134011302510044c00240113004f0044c1c640113041f0044c11ec011303bd0044c0a4c011303970044c1574011307890044c12dc011303170044c10ac011303190044c0dd4011304190044c1d440113005b0044c142c0113063b0044c1384011303d10044c1374011301190044c172c011304ed0044c0a24011300710044c0224025f00930097c023c025f02d50097c121c025f04790097c1234025f019b0097c0804025f03730097c0e64025f051702c5404660926011981de804660526011981cb804660aba0119836080466009a01198128804660e32011983c480466096e0119818b8046608560119818c804660826011981ba804660832011981eb80466050a01198032804660242011980948046605a601198057804660c5e011982468046604c2011980dd804660732011980bf804660af2011982a9804660792011980e6804660a42011981b980f02022f06d3008bc124c022f0293008bc0dd4022f0397008bc1064022f0751008bc09bc022f0291008bc00a4022f06c1008bc0134022f0251008bc1c64022f0109008bc116c022f063b008bc1384022f03cf008bc0ef4022f0117008cc054c0233015d008cc0434023304a3008cc107c023304ad008cc11ec023304b7008cc0084062d011783698045e0926011781498045e06ea011781cb8045e0832011783a88045e04de011781488045e0052011783608045e009a011781288045e0e32011780848045e08b60117831d8045e09c2011781e78045e077a0117808a8045e0b5a011782d78045e015a011781b38045e021a011782518045e095a0117825b8045e062e011782158045e06320117826f8045e07520117826e8045e0256011780948045e015e011780a281d7a021b06d30086c124c021b00590086c1a640fa501098249804260c760109827080426023a010980b0804260b82010982db80426022a010983c480426096e0109818b8042608560109818c8042602020109826f8042607520109826e8042606c601098047804260b96010981ae81d7a0203036d0080c027c020305cb0080c0d4c0ebd00af8249802be0d8200af81eb802be009a00af8128802be052600af81ba802be077a00af8257802be10a200af8242802be039600af8239802be0d9a00af82bc802be037e00af80dc802be0a6200af81fb802be045a00af80bc802be030605428028c124c00a303bd0028c0a4c00a303970028c157400a3004f0028c002400a3005b0028c007400a3024f0028c09e400a306c10028c0144015f03d30057c1d9c015f02fb0057c11ec085100518249801460526005181ba80146072e005181de801460aba005180278014600120051802d80146003a0051820c801460ea200518137801460d82005180268014604a20051813c801460e320051804a8014608aa0051814880146005200518369801460c760051827080146067e005181e78014601360051807480146095a0051825b80146062e00518215801460632005182098014600a200af822d802be0f1600af8140802be020200af802c802be008200af801f802be006e00af8253802be083e00af83c9802be093200af823d802be09a200af808c802be021a00af8084802be075200af826f802be06ce00af8079802be01ea00af82e5802be05c600af825c802be022e00af80e7802be040200af8057804be0d9a012f816b804be0f1a012f83ae804be018e05aa8084c124c021303bd0084c0a4c021303970084c1574021300090084c016c021306c10084c0134021302510084c09e40213004f0084c1c64021304550084c03a4021304ad0084c107c0213047b0084c0a440213033f0084c0f3c021304a70084c1264021304d10084c04640213010d0084c0a04021304b70084c0c5c0213042b0084c0c64021304130084c0dd4021304190084c1d440213026f0084c0f5c021306d30084c18ec021304e10084c1374021301090097c02bc025f078d0097c16ac025f02710097c1e3c025f02d70097c0804025f01750097c11ac025f02d90097c2014025f00f70097c073c025f06cd0097c15e4025f075d0097c06fc025f01210097c14d4025f04ed0097c099c0ae101098249804260c760109827080426095a0109825b80426062e010982158042606320109826e804260526010981cb8042605220109819f80426077a0109836080426009a010981288042604f20109800480426009e0109838c80426079e010982538042609320109826880426083e0109823d8042606ea0109820c804260ea2010981378042600b60109822a804260aba010983c8804260212012f82d5804be0b96012f813a804be067a012f8038804be099a012f816a804be039a012f80bc804be03060542808cc0a0402330493008cc0a4c02330375008cc0e5c02330419008cc1d440233026f008cc016c02330009008cc1b04023303bd008cc15740233004d008cc094402330159008cc05740233078d008cc1e440b55) (ReplayFast.packedGroup 3 0x65837580196095a006583f9801960566006581808019607e20065817f8019608e600658028801960e46006580a98019602c2006580328022604de008982ff802260fba0089816d802260e56066a8032c122400cb04b70032c12b400cb04930032c0ef400cb03cf0032c120c00cb04a90032c12cc00cb048b0032c10ac00cb03190032c013400cb02510032c1b4c00cb045b0032c1e2c00cb08130032c1cac00cb020303e44014600fe0051803c801460962005181df812aa003b005b000ec0024003b004f000ec124c003b06c1000ec0ef4003b0293000ec0e5c003b055d000ec0134003b0251000ec1b4c003b0375000ec09e4003b0095000ec1154003b001d0028c093c00a307190028c106400a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x63b0044c136c011304e30044c104c011303190044c10ac011303170044c12dc011308270044c0af4011306d30044c044c0113011d0044c03f4011300590417401960926006583608019604ae006580268019604a2006581de80196079e00658241801960526006581cb8019606ea006581818019609120065817e80196096e006582fa801960bc6) (ReplayFast.packedGroup 0 0x44c124c0113))))
def a9 : List (Nat × Nat) := [(14,0xf0072030415009104001b80c2029), (40,0xcbc6210d981fc07e01f), (50,0xfe078039019c0c105f02b4122080037018009c029), (68,0xd985c41fc0f0072033813c09103f01b80c0029), (87,0x31183f81e00e4070030417c0ad04f8244074036), (128,0x1ac42fc08003f81b80d605e02a013c096047), (132,0x5c41fc0f007203801820be05702b412208003f81b80c805e02a014009e00e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x190041c124c010703bd0041c0f3c010704830041c12a4010704b30041c11f4010704bf0041c0074010700090041c013c010706c10041c0134010702510041c1b4c010702930041c0e5c010703750041c020c013705f5004dc124401370719004dc1e2c01370059016f4020e0da60083800c8020e08b6008382498020e077a008381498020e072e008382ae8020e009e008380048020e00b60083800e8020e0112008383608020e009a008381288020e079e008382418020e05220083819f8020e0106009b804d802760bc6009d83758027607e2009d823980276019a009d83e4802760406009d806180276095a009d8028802760942009d824c813520137048f004dc03840137077d004dc10ac01370317025b4020e0926008380448020e0fe6008383698020e08b6008381498020e0522008380148020e077a008381e78020e0906008382548020e09660083823e8020e097e0083826c8020e00ca008383608020e009a008381288020e0c76008382708020e072e0083819f8020e0106009b83e48026e0136009d82f1802760dd6009d8102802760406009d81f88027608e6009d804e8045e0186011780868045e095a011780ae8045e0942011783fa8045e0932011783188045e0c5e011782688045e0e020117824a8045e062e0117823d80082021b03bd0086c0f3c021b04830086c0424021b06b50086c1acc021b04b10086c0efc095501098318804260e46062e8061c12dc018704b90061c0c5c018700f70061c10ac018706310061c104c0631009d8369802760926009d8413802760856009d818c802760826009d83188027601ee009d838380ac201370493004dc0a4c01370397004dc0a440137033f004dc0f3c013703bd004dc123c013702b7004dc10ac013706f3004dc0c5c013704b7004dc12b4013704a1004dc1264013704d1004dc12540137047b004dc026c013b015d004ec1704013b05b7004ec1a84013b00c3004ec024c013b008f004ec0804013b03e9004ec1d4c013b009d017b4026e097e009b82488026e091e009b82498026e0d82009b81eb8026e009a009b81288026e0c76009b82708026e0b5a009b82d78026e0fd2009b81b38026e05d6009b826f8026e0396009b81d48026e0d9a009b82bc8026e09ba009b80df8026e0242030c8041c124c010700890041c1fcc010706c10041c0134010702510041c1b4c01070083004dc1f7401370059004dc03e4013705e3004dc1bac0d2d0019824980066077a001981e7800660906001982548006609660019823e800660526001981cb800660aba001980278006600120019802d80066003a00198044800660d82001980268006604a2001981ba800660226001980b0800660032009b81378026e0bfe009b83a88026e0832009b83f98026e0136010980668042608e601098070804260bc60109837580fc201c302b70070c020405bd009b82498026e04de009b83a88026e048e009b80268026e04a2009b81498026e06ea009b81de8026e072e009b82ff8026e0d82009b812b8026e079e009b804d803860bc600e1837580386024e00e181f880386095a00e1823980386094600e1839581a62013705ad004dc0a2401370493004dc09bc01370751004dc091c0137004d004dc094401370293004dc0dd4013703bd004dc0e5c013705ff004dc12fc01370291004dc00a4013706c1004dc1b4c0137063b004dc13840137048f004dc1244013703e7004dc0b7c013707e9004dc05ec01370059004dc1724013702eb004dc166401370255004dc072c013703c5004dc0dfc0b050019824980066077a0019814980066072e001982ae80066009e001980048006600b60019800e8006601120019803280066052200198014800660d82001980268006604a2001981ba800660032009b82fa8026e0d96009b82478026e0e32009b813b8026e0856009b80848026e062e009b80748026e096e04ac800cc047400330493000cc0ef400330293000cc0e5c0033055d000cc013c00330009000cc016c0033001d000cc022400330065000cc0a4400330029000cc1b040033004d000cc0944003303cf000cc120c0033033f000cc1fcc00330095000cc00640137009b0070c178c01c306eb0070c0fc401c304730070c033401c307c90070c0384021b07ad0086c1284021b00510086c126409a900cd814980336072e00cd814880336067e00cd81e780336077a00cd839780336055200cd826a8033600ee00cd803e80336093200cd84288128201370019004dc124c0137005b004dc0a4c01370291004dc00a4013703bd004dc0e5c0137055d004dc013c01370009004dc007401370065004dc0224013707f3004dc02540137048f004dc04240137077d004dc10ac01370317025b4006609260019802d80066052600198148800660052001981de80066072e001982ae80066009e0019800480066003a00198032800660112001983f980066012a001980b080066029a0019836080066009a00198128800660da60019819f80066079e00198123800660fba00198413800660032009b83a88026e0e36009b82158026e09aa009b815b8026e040a009b81018026e0632009b824c8026e0bc6009b83758026e0dee009b81588026e0826009b82508026e0576009b81f88026e0c5e009b807b8026e095a009b82398026e019a009b814a8026e07a2009b83898026e076a009b81568026e032a03c2804ac0584012b011d004ac18ec012b04e1004ac03b4012b0827008a402260926008983608022604ae008980268022604a200898369802260526008981cb8022606ea0089831d80226077a0089826d80226062200898271802260bea008982f1802260dd600898209802260626008981f8802260632008980778022608e6008982158022601120095804a8026e020e009b81378026e0fe20750804ac124c012b063b004ac136c012b04e3004ac104c012b0319004ac10ac012b0317004ac12dc012b04ad004ac0a4c012b0397004ac0dd4012b05f5004ac0af4012b072b004ac1c240e35) (ReplayFast.packedGroup 3 0x89000cc019400330291000cc00a4003306c1000cc095c0033004d000cc0944003306d3000cc0f3c00330483000cc12a4003304b3000cc0dd40033047d000cc12fc003304d9000cc00640137026f004dc02cc013705ff004dc1d4401370247004dc1064013707f3004dc020c013705e3004dc1bac01370127004dc0fc4013704ad004dc11cc013704a3004dc1cac013700cd004dc1a640137015300864020e0926008381378020e0ea2008383608020e07ae008380268020e04a2008383698020e0526008381cb8020e06ea008381de8020e07ce008381788020e02f6008382bf8020e0b32008380b98020e078a008381fb8020e06fe008380e68020e0bce008383668020e0af2008380df814c20033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6581cb8019605220065819f801960c6a006582688019609320065825080196095a0065825b80196062e006582158019606320065820980196060e006581a48019608ea0065809a8019602c2006583568019602120065812e8019600f20754800cc124c003303bd000cc0a4c00330397000cc15740033004f000cc00240033005b000cc00740033) (ReplayFast.packedGroup 0 0x196077a006581e7801960526))))
def a10 : List (Nat × Nat) := [(12,0xf0072030415009104001b80a8029), (50,0xd285c41f80f804001fc0dc06802f015405201f), (65,0x7f03c01c80e0067030417c0ad04881800a2048), (68,0xfe078039019c0c105f02b412208003f01b80c0029), (74,0x34a171072033813c08003f81b80c805e02a014009e03e), (97,0x65f07e03300e206d), (102,0x3661a505702780fe03f), (112,0x1c00ae04f01fc0c003f), (132,0x1d043661a50bf03f01f008003f81b80bc03e), (134,0x71736299783661a50bf03f01f008003f81b80bc03e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb826e8036e075200db810c8036e09be00db82a08036e013e00db81118130a019f04ad0067c12dc019f03170067c10ac019f03190067c124c019f08390067c091c019f084d0067c0a34019f06bf0067c1224019f04130067c093c019f02570067c0f5c019f02910067c0cfc019f06310067c033c01b70473006dc0a5401b700d1006dc18bc01b700db008bc1ac4022f0035008bc017c022f05c5008bc1784022f032d008bc0dc4022f031d008bc13d40ba900db82158036e063200db84268036e092600db81498036e052200db80148036e009a00db83698036e0c7600db82708036e009600db82e28036e007200db80178036e09ba00db81d48036e09be00db80798036e013e00db80358036e0ebe00db806d8045e06a605da8068c08dc109500cf82498033e107200cf81238033e07ae00cf80268033e04a200cf81498033e06ea00cf81de8033e106200cf81f88033e0d4a00cf80dd8033e037a00cf82428033e07ee00cf80398033e006a00cf80e68033e095e00cf82e28033e04aa06ce805ac104c016b06d3005ac124c016b065b005ac041c016b0821005ac18c4016b00ef005ac18bc016b084b0325402ce052200b3819f802ce022600b3808e802ce0d2a00b382e4802ce0b8600b382db802ce04c200b38196802ce005a00b381b8802ce09ea05d48057c124c015f03bd0057c0f3c015f02930057c0e5c015f02910057c0cfc015f004d0057c0274015f04d10057c1264015f04a10057c12b4015f04b70057c0c5c015f042b0057c0c64015f00890057c1b4c015f02650057c078c015f01df0057c076c015f01d50057c14a4015f073d0057c0a5c015f04730057c11d4015f03490057c0d84015f009b0057c0094015f07a70057c0584015f07e5032e40276092a009d8231811fa004b004d0012c124c004b063b0012c0f3c004b079d0012c0344004b00cf0012c008c004b0025027d4026e009a009b82498026e0526009b81cb8026e0522009b819f8026e0c76009b81e78026e077a009b826d8026e054a009b82718026e08c6009b82098026e09a2009b818c8026e0932009b82158026e0942009b818b8026e096e04ac8044c0134011304930044c0a4c011303970044c0a440113033f0044c0ef4011303cf0044c12940113049d0044c134c01130693033940066092600198027800660032008981418022600ca0089838d80226100e00898421802260dfa0089835f8022601b208608032c1b4c00cb04930032c0ef400cb03cf0032c120c00cb04a90032c12cc00cb063b0032c138400cb02930032c0a4400cb00650044c00a40113005b0044c02140113071f0044c19b4011306fd0044c1244011303050044c12fc08f900858369802160926008581de80216079e0085824180216095200858259802160c760085826d802160616008581888021609c60085823e802160dfa0085825f802160606008583cc8136200cb04930032c0ef400cb02930032c0e5c00cb055d0032c095c00cb07a301684016e0da6005b82498016e077a005b81e78016e0906005b82548016e0966005b831d8016e00b2005b80ef8016e0f0e005b81728016e0616005b83218016e08fa005b826c812fa00b30279002cc1b4c00b30493002cc18ec00b304e1002cc0f3c00b303bd002cc005c00b300d9002cc19b400b30499002cc0c6400b304a1002cc10ac00b304ad002cc0c5c096d001980278006609260019836080066077a0019814980066072e001982ae8006604ae001980268006604a2001981e780066094a001981ba8006605220019819f8006600120019802d80066003200598168801660cfa0059816580166093e0059816480166095a0059826880166096e0059824a80166062e005980588016608f600598215801660632005982098016600b200658166801960bea006582f1801960dd60065815380196059e006581f8801960dbe006582398019600ca008580848021600fe0085803c8214200cb04930032c095c00cb067d0032c12b400cb04b70032c02c400cb06c10032c1b4c00cb01610032c057400cb06810032c1eb400cb012703a8401660926005981de80166079e005982528016600320059824f8016609360059814980166072e005982ae8016604ae0059833e80166009e005981688016600120059836080166009a005981288016604f20059806c801660e32005982538016600b20065803b8019600fa00ae802cc124c00b30019002cc0b2c00b3005b002cc013c00b302d1002cc0ef400b30293002cc0e5c00b3055d002cc095c00b3067d002cc12b400b304b7002cc02c400b302c9002cc0a4400b3033f002cc0f3c00b304a5002cc127c00b304d1002cc125400b3047b002cc126c00b306c1002cc013400b30251002cc036400b30009002cc09e400b30719002cc129c00b30429002cc1b4c00b300b5002cc0c5c00b3001d002cc213c00b3015d002cc15cc00b3042b002cc0c6400b30413002cc18ec00b305ad002cc16bc00b300590032c0b3c00cb01cf0032c1b3400cb075d0032c048400cb01230032c189c00cb0141027c40166095a0059825b80166062e0059809c801660276005983af80166025a00ae800ec124c003b0293000ec0e5c003b0291000ec0cfc003b03bd000ec0f3c003b04a5000ec127c003b04d1000ec1254003b047b000ec10a4003b02cb000ec0d84003b0085000ec11d4003b0077000ec01f40e090019802d800660012001980278006609260019836080066077a0019814980066072e001982ae80066009a00198128800660da6001981ba8006605220019819f80066079e0019800e8006601120019800c801660c6a005981828016609a2005982fa801660bc600598375801660932005983f980166056a005981838016609420059807780166095a005980328016600b2009b81378026e024e0750802cc124c00b303bd002cc0f3c00b304a1002cc12b400b3004d002cc094400b306d3002cc0a4c00b30397002cc0dd400b3045b002cc1a5c00b300c3002cc016401370203004dc17fc094d) (ReplayFast.packedGroup 3 0x39814a800e601a200398183800e601de003981e5800e600be0039801c8033e0d6200cf802581712016704ad0059c12dc016703170059c10ac016703190059c02d40167011d0059c04440167014d0059c044c016701350059c124c016708390059c091c016704090059c1afc016704890059c0a4c016702910059c00a4016702570059c0f5c0167004d0059c09440167063b0059c1384016703bd0059c1984016700b30067c1704019f05b70067c033c01b70233006dc073c01b706a5006dc216c01b70537006dc067c01b701a9006dc036c022f04af008bc0894022f0411008bc1a9c07dd00db82568036e096e00db818b8036e085600db818c8036e00e600db80258036e090a00db82e28036e005e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x398345800e6015e00398044800e60d7e003983ac800e6077a003981e7800e6093200398250800e6095a0039825b800e6062e00398215800e6063200398127800e607ae003981ba800e6051a0039841c800e6048e00398203800e60e7a00398253800e6016a0039809a800e6022600398059800e60682003981a1800e6069200398373800e608ea) (ReplayFast.packedGroup 1 0x398369800e609260039812b800e60526003981cb800e605220039819f800e6009a0039804e800e609a2))))
def a11 : List (Nat × Nat) := [(12,0x1e00e406082a0122080), (14,0x35883c015008003f81b80ca05e028013c05e028), (18,0x1e009003f81840be054), (28,0xff07803901820ad04802000dc061), (44,0x3f81e00e404f01bc0c8061), (45,0x7f03c01c80c105f81bc0c8061), (50,0x7f03c01c80c105f82a012206f), (66,0xfe078039018209103f01bc0c8060), (68,0x780278120061), (77,0xfe07802400fc061), (78,0x2d302400c2021), (87,0xf0072030417e09004001b80c2029), (90,0x7030b803fc1e00e406082b413e0800370140060029), (104,0xd986941fe0f9072030415a09f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43b0005c1ccc001700db0005c097c001702510005c0dd4001706090005c207c001700390005c026c001704550005c1d64001703310005c002c00e304cb0038c120400e301b90038c1da400e3011702424008e0926002381498008e072e002381488008e067e002381de8008e079e002382528008e093a002382698008e092e002380268008e013a002382688008e0932002382508008e095a0023825b8008e04ae002383458008e015e002380448008e0d7e002382448008e0c76002382708008e062e002380148008e0da6002383ac8008e00720023804d8008e08aa002380678008e10460023821d8008e04f2002381eb8008e04a200238011801c60a6e007182bc801c6037e05308011c124c004702930011c0e5c004702910011c0cfc004703bd0011c0f3c004704a50011c1274004704d30011c125c0047004d0011c0274004704d10011c1264004704a10011c12b4004704b70011c095c0047068b0011c02bc004700890011c1afc004704890011c18ec004704e10011c0c5c004700290011c1b4c004707590011c00e40047009b0011c1154004700cf0011c208c0047043b0011c091c004707330011c1db40047081f0011c05840047014d0011c10ac004703190011c09e4004702630011c072c004701a10011c0734004704af0011c0f0c004704cf0011c01c4004700750011c0ed4004700230097c172c025f08110097c1214025f04dd0097c04a4025f07710097c1234025f07730097c0e640a39011982498046607ae011980268046604a2011981498046606ea011981de804660d4a0119829b80466037a011980e680fda019f01610067c0474019f042b0067c0c64019f05c10067c16dc019f01010067c137c019f03a90067c1374019f03630067c023c019f05cb0067c0d740ebd00b38249802ce003200b381de802ce052600b381cb802ce0aba00b3812b802ce052200b3819f802ce009a00b3804e802ce09a200b38345802ce015e00b38044802ce0d7e00b3801c802ce013600b3822a802ce079e00b3824c802ce094200b38256802ce096e00b38244802ce0da600b383ac802ce005200b3818b802ce085600b3818c802ce082600b3813c802ce07ae00b38128802ce094a00b3824e802ce09a600b3824b802ce0c7600b38270802ce06ea00b38076802ce08b600b38140802ce016600cf821d8033e080e00cf83bc8033e0c1200cf83998033e0e2a00cf801f8033e006e00cf80228033e08fe00cf82408033e0ef600cf8067804660516011980e7804660a6e011982bc804660476011983ae8046601b6011980968046602c6011980ae804660ed20119808c804be022e012f814a804be052e012f8242804be0366012f80da804be0372012f836c804be0792012f81fb804be072605fc8096c16b4025b05af0096c0d9c025b01210096c137c025b03a9026e4046609260119814980466072e0119800c8046605220119819f80466009a0119804e8046609a20119824c80466077a011982ae8046604ae01198345804660da6011980578046601120119835f804660eb2011981e78046609420119825680466096e011982448046600720119804d8046608aa01198059804660876011981ba80466080e01198399804660c760119827080466062e011980148046601da0119822d8046608560119818c804660ef20119801b804660e2a0119823f80466094a0119824e8046609a60119824b8046609020119813c8046607ae01198022804660ef6011980678046604a2011980e7804660a6e0119811d8046601b601198209804660516011983ae804660af20119801f804660c12011983b48046601a6011980b180466022e01198242804660372011981fb8046609960119819a804660bf6011982ed80466091a01198142804660242011980bf8046609ba011981e480466076a011980c1804660e820550808bc0974022f0125008bc14bc022f03dd008bc0e34022f038b008bc1aa4090d00db81d7814d201a705ad0069c034c0b5d00cf82498033e052600cf81cb8033e087600cf81de8033e0aba00cf800c8033e007200cf812b8033e052200cf819f8033e009a00cf804e8033e09a200cf83458033e015e00cf813c8033e04a200cf80678036e0a6200db81f88036e0dda00db814b811ca019f04930067c0a4c019f03750067c0e5c019f00190067c0224019f04070067c10ec019f03bd0067c1574019f02570067c0a44019f033f0067c0134019f009d0067c1344019f068b0067c02bc019f03cf0067c1264019f04a10067c12b4019f04b70067c0c5c019f042b0067c0c64019f063b0067c1384019f00290067c1b4c019f04130067c18c4019f00f30067c137c019f01990067c0f0c019f07330067c0ee4019f00c30067c0944019f06090067c0a04019f06bf0067c09e4019f03d70067c033c01b70297006dc1bb401b701bf006dc15e401b701cb006dc073401b7046f006dc1dcc01b703a1028e4033e092600cf81de8033e079e00cf81498033e072e00cf81488033e067e00cf80268033e003200cf804e8033e09a200cf824c8033e094200cf82568033e096e00cf818b8033e085600cf818c8033e0c7600cf82708033e0aba00cf812b8033e0d1600cf80148033e0da600cf80798033e09be00cf81dc8033e050200cf80578033e011200cf835f8033e007200cf804d8033e08aa00cf82448033e0eb200cf813c8033e07ae00cf81288033e094a00cf824e8033e09a600cf82398033e08ea00cf80a38033e029200cf82d68033e0b5600cf80ae8033e04e200cf819a8033e0ed200cf82658033e037a00cf83528033e0af200cf810f8033e044200cf80e58033e035600cf83a08033e0d5e00cf83548033e070e00cf82c08168a016704930059c18ec016704e10059c0ef4016703cf0059c1284016704ad0059c12dc016703170059c0a4c016702910059c00a4016700ed0059c1b4c016703970059c0cfc016704a50059c1274016704d30059c125c0167073d0059c129c016708230059c041c016707eb0059c00f40b85) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x42b0003c0c64000f04130003c09e4000f03d70003c0944000f04a50003c1274000f04d30003c125c000f063b0003c1384000f03750003c04d4000f011f0003c0444000f011d0003c033c000f02470003c208c000f081f0003c1824000f043b0003c1ccc000f00230003c0a2c000f01cf0003c14dc000f05790003c08ec000f075d0003c097c000f00db0003c03bc000f000b0003c001c00e305e10038c1c5400e304810038c1da400e301170038c121400e301b90038c132c00e303350038c17ec00e305ab0038c176c00e3075f0038c048400e303570038c137400e303cd0038c0ea400e303b50038c0fa400e304df0038c1dd400e3032903ad4001e0926000781498001e072e000781488001e067e000781de8001e079e000782528001e093a000782698001e092e0007840b8001e1046000781238001e095a0007825b8001e062e000782158001e06320007831d8001e09c2000781298001e0642000781e18001e04aa000780cc8001e032a000781e88001e09be000782578001e04f6000780a18001e00ea000782e88001e09e600078003801c60656007183ba813ba001706d30005c124c001703bd0005c0a4c001703970005c1574001702570005c0a440017033f0005c0134001700190005c0274001704d10005c1a2c001700ef0005c091c001703cf0005c12940017049d0005c134c001704970005c1264001704a10005c12b4001704b70005c02bc001700890005c1afc001704890005c208c0017) (ReplayFast.packedGroup 2 0xf00b30003c124c000f00190003c0ef4000f02930003c0e5c000f055d0003c095c000f02910003c0cfc000f004d0003c0274000f04d10003c1a2c000f00af0003c0224000f06bf0003c00e4000f009b0003c1154000f03cf0003c1264000f04a10003c12b4000f04b70003c1224000f06d30003c1d64000f00290003c0c5c000f))))
def a12 : List (Nat × Nat) := [(3,0x17107803901820a804001b80c2054), (89,0xf0072030415008003701840a803e), (103,0x74235885c41c808003f81b80c805e02a014009e00e), (105,0xe846b10bf05381c808003f81b80c805e02a014009e03e), (109,0x1f00f007783a41c80a8), (140,0x4001f20f006082f81600ad), (150,0x3a11c0c2fc0e404001fc0f206e03681900bc03e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4583388011609320045825080116095a0045825b80116062e0045821580116091e0045801c801160c760045818c801160826004582718011609b6004581488011600520045836980116067e0045825280116093a0045826980116092e004582708011608b6004580208011603b20045828180116090a0045814b8011608e60045823a801160cba0045838a80116007e00458022801c609020071814c801c60f6600718046801c602c6007180ae801c600e20075836e801d6004204888038c124c00e303bd0038c11cc00e3043d0038c11d400e302930038c0e5c00e3043b0038c18ec00e304b70038c0c5c00e3042b0038c0c6400e304130038c138c00e304db0038c157400e303d70038c013400e302510038c1b4c00e304e10038c0dd400e304050038c0f8400e307cb0038c108400e301f90038c07d400e304870038c12e400e300c30038c03dc00e300f50038c073c00e3064b0038c191400e304df0038c14e400e301250038c0ea400e301990038c14bc00e305db0038c147c00e305670038c0e3400e303890038c031400e308010038c16540919004183698010608b60041824980106077a004181e780106009a004183388010609320041825080106095a0041825b80106062e004182158010606320041820980106052600418148801060052004181328010607ae00418128801060c7600418270801060e7a00418011801060cb6004180838010602a6004183188010604fa004180778010601e20041807580106047a004180e7801060c5e004182438010609ba004183f080106040e004181d48010603d20041826f80106085a004181b380106050a05bc801cc124c0073063b001cc0ef4007303cf001cc013400730671001cc1264007304a1001cc12b4007304b7001cc0c5c0073042b001cc0c6400730413001cc138c007304db001cc0a4c00730291001cc00a400730265001cc0e5c00730135001cc044c0073014d001cc058400730023001cc10ec007301d3001cc076400730503001cc12bc00730485001cc0a5c00730475001cc1e84007307db001cc124c00730293001cc0a4400730029001cc11d4007307a1001cc12dc00730317001cc10ac00730319001cc104c007306d3001cc0e5c00730375001cc1014007303e1001cc1f2c00730421001cc07e4007301f5001cc121c007300f1001cc00e40083062f0020c0494008300690020c16f4008305db0020c0d6c0083034b03af400e609260039823a800e60f4200398239800e6096e0039818b800e608560039818c800e6082600398369800e60c7600398270800e6050e00398325800e60c8a00398061800e60276003982de800e606a200398095800e6091a003983af800e609ba003981cc800e603d600398344800e60752003982c9800e604c6003982968200a004704930011c0ef4004703cf0011c0134004706710011c1264004704a10011c0a4c004703970011c0a440047033f0011c12940047049d0011c134c004704970011c1cf4004704a70011c03ec004706e30011c0a64004704d70011c0fb400470495023d4002e009a000b81288002e0da6000b82498002e0526000b81ba8002e079e000b81de8002e03c2000b80f18002e0a4e000b80f38002e0e7a000b84248002e0ce2000b814b8002e0932000b82398002e08ea000b82508002e094e000b82568002e01f6000b825b8002e0226000b818b8002e0856000b818c8002e091e000b832e8002e07f2000b813781192000f00190003c124c000f03bd0003c0a4c000f03970003c1574000f02570003c0134000f06d30003c0a44000f033f0003c0f3c000f00890003c0274000f04d10003c1264000f068b0003c1284000f04ad0003c12dc000f03170003c10ac000f03190003c02bc000f06bf0003c1d64000f04890003c00e4000f009b0003c1154000f00070005c0d14001703470005c0f4c001702a10005c16ac0017081f0005c1c54001700df0005c039c0017011f0005c1de4001701070005c16dc0017084d02534001e09260007800c8001e077a000781498001e072e000782ae8001e04ae000781488001e067e000780268001e013a000782688001e0d16000780578001e01120007835f8001e00720007804d8001e08aa000781e78001e0932000782508001e095a0007825b8001e0912000783698001e0eb2000780148001e062e000782158001e0632000782098001e04f2000781eb8001e04a2000782528001e093a000782698001e0c76000782708001e06ea000780598001e000e000b822d8002e0502000b80058008e0c5e002380778008e020e0023812d8008e0e7a0023838a8008e00820023801f8008e006e002382038008e08fe002383ba8008e0eee002383048008e0e66002381da8008e035e0023806d8008e09ba002383108008e091a002381cd8008e073e002381ce8008e079200238011801c6039e007182bc801c60ade00718295801c6071e00718354801c6099e0071814f801c6067a00718063816aa0047004d0011c0944004704930011c0ef4004705310011c0fc4004706ed0011c0a5c08e5000b83698002e0926000b812b8002e0526000b81cb8002e0522000b819f8002e009a000b804e8002e09a2000b83458002e015e000b80448002e0d7e000b83ac8002e08b6000b81408002e0072000b804d8002e0052000b81de8002e079e000b824c8002e0942000b82568002e096e000b818b8002e0856000b818c8002e0826000b813c8002e07ae000b81288002e0c76000b82708002e06ea000b81438002e00160023821d8008e080e002383bc8008e0e660023808c8008e0c120023838a8008e0476002383ae8008e037e0023840a8008e0eea002380798008e0af20023826f8008e0396002380e68008e0772002382578008e00ea002382428008e0ee6002381d081472001704930005c0ef4001703cf0005c1284001704ad0005c12dc001703170005c10ac001703190005c104c001706d30005c1cf4001704a70005c196c001700770005c01f4001706310005c21440c95) (ReplayFast.packedGroup 3 0x758242801d608fe00758091801d603a20075821f801d60c5e0075809d801d6047e00758327818c200e3026f0038c124c00e303bd0038c0f3c00e3004d0038c19c400e304990038c128400e304ad0038c12dc00e303170038c10ac00e303190038c104c00e302930038c0a4400e300290038c094400e306d30038c18ec00e304e10038c0dd400e306bd0038c1be400e305e90038c11cc00e306310038c18bc00e301090038c03bc00e307b30038c042c00e302990038c03cc00e3000d0038c137c00e303a90038c137400e3002f0038c048400e305e10038c16f400e300690038c04ec10a10045824980116077a0045814980116072e004582ae80116003200458003801160016004581e780116009a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x75824c801d6094200758256801d6096e0075818b801d608560075818c801d6082600758149801d6052200758014801d604ca00758128801d60da60075831d801d609c20075839e801d6094e00758011801d600ae007580a9801d600e20075813b801d6080a007582d6801d60b5e00758244801d6101e007583cb801d60cce0075805b801d60ebe) (ReplayFast.packedGroup 0 0x1d60926007581de801d6079e00758026801d60ce2))))
def a13 : List (Nat × Nat) := [(3,0x3c01c80c105402000dc061), (5,0x1fe0f0072030417e09004001b80c0029), (17,0x25c0f0072030417e0ae04f02400dc029), (28,0x2e20fe07803901c20c105f82b413c09004001b80a8029), (32,0x5c01e00e4070830417e0ae056827812008003f81b80a0029), (34,0x3c01c80c105f82a013c08003701500a0029), (56,0x5f82e012807803901c20de060827812008003f81b80a805101f00c005e029), (58,0x5c01e00e4070830417e0ae04f024010007f03701500a2029)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e90020c166c008305b90020c02440919003983ff800e60e4a06a28019c18ec006704e10019c0a4c006703750019c0ef4006702910019c11cc006704750019c17bc0067053b0019c114c006702270019c0894006704df0019c0fc4006700490019c06f4006704770019c061c07ed0023811c8008e0926002381de8008e079e0023824c8008e0942002381498008e072e002382ae8008e0da60023831d8008e09c20023834a8008e0d32002383158008e08e60023842a81212001b02390006c1a44001b066f0006c0a5c08e5000b80038002e0032000b82498002e077a000b81498002e072e000b82ae8002e0da6000b831d8002e09c2000b81ba8002e0522000b819f8002e079e000b80068002e068a000b81a48002e0c6a000b81508002e060a000b81658002e08ea000b82688002e0e2a000b80148002e00160023814b8008e0932002381858008e0a52002382818008e094200238011800ce095a00338098800ce02260033825b800ce00820033818b800ce04de0033836d800ce085600338202800ce06320033837c800ce0bd200338184800ce060e00338077800ce0216003382ee800ce01e600338090800ce09be003381d481372001b02650006c001c001b00190006c124c001b03bd0006c0a4c001b03970006c1574001b02570006c0134001b03cf0006c1294001b02910006c0cfc001b000d0019c19f40067049f0019c0a6c006702cd0019c12b4006704d10019c19c4006707c70019c12dc006704950019c078c006701df0019c076c006701d50019c09bc006703170019c11ec006702d10019c1cf4006702bf0019c0b04006702c30019c10ac006703ed0019c0c640067002b0019c044c006701530019c1ef4006700b103cf400ae0b92002b82e1800ae006608528006c124c001b03bd0006c0f3c001b04830006c12a4001b04b30006c11f4001b04bf0006c0994001b00070006c0064001b004d0006c1b4c001b063b0006c1384001b02930006c0e5c001b03750006c0a44001b033f0006c00a4001b04d90006c002c001b00390006c077c001b01db0006c0754001b05290006c1cf4001b02970006c11cc001b04750006c011c001b008d0006c10ac001b03170006c12dc001b04ad0006c12c4001b04ab0006c1284001b04a30006c01d4001b04990006c00ac001b00570006c054c001b04d10006c1254001b047f0006c0284001b07a10006c09dc001b06b70006c122c001b040d0006c02bc001b026f0006c0034016700bb0059c02fc016707c70059c0bdc016702f10059c1244016707e70059c104c0167010b0059c1784016707e30059c01a4016704df0059c1914016703a90059c04ec016704dd0059c04ac0b7900af8249802be077a00af8294802be052e00af823a802be08e600af8369802be0cba00af8347802be092200af80fc81f1a014304930050c0ef4014305290050c0a5c014304750050c11cc0143004d0050c0944014306d30050c18ec014304db0050c0c44014304e30050c100c014307c70050c10f40143026f0050c041c0143068f0050c116c014300eb0050c0ffc014306510050c03d405f1008d824980236077a008d829480236052e008d823a8023608e6008d8369802360632008d8247802360cba008d813781f1a008f01df0023c1cf4008f01d50023c0994008f04930023c044c008f00750023c12b4008f04b70023c0c5c008f04930023c0994008f01df0023c0754008f073d0023c044c008f00750023c12b4008f04b70023c002c008f00450023c0584008f02930023c0a44008f00290023c1e9c008f00b10023c10ac008f048f0023c1f1c008f026f0023c07e4008f01f50023401d60526007581cb801d605220075819f801d6079e007581de801d6094200758251801d609320075834a801d609a20075824a801d608f6007581f6811fa008f042b0023c0c64008f04130023c0584008f01350023c124c008f03bd0023c14a4008f02970023c0754008f01db0023c077c008f02930023c0a44008f00290023c0994008f06d30023c12b4008f04850023c12bc008f07a70023c121c008f00f10023c011c00eb062f003ac049400eb0069003ac16f400eb05db003ac0d6c00eb034b03af4011e0972004782158011e0632004782098011e02c2004780888011e0236004782498011e08ea004782398011e0e7a004783698011e0c76004782708011e0526004781cb8011e05220047819f8011e079e004781de8011e050e004783258011e0c8a004780618011e0276004782de8011e06a2004780958011e0ebe0047826e8011e06aa004781ac8011e07520047826f8011e09de00478023801d6094e0075814e801d60932007582688217a008b02930022c0e5c008b02910022c0cfc008b063b0022c0f3c008b03bd0022c136c008b02e50022c0a94008b04e30022c1a54008b04130022c0fb4008b03190022c11ec008b042b0022c1254008b03170022c1344008b04b70022c1264008b04ad0250400e6003200398003800e6001600398249800e6052600398148800e6005200398132800e6077a003981cb800e60aba00398026800e604a200398369800e60c76003981e7800e60ce20039824c800e6094200398256800e6096e0039818b800e608560039818c800e6091e00398209800e609c60039826d800e6007200458022801d604de0075803a8023603a6008d80ec802360a06008d825780236090a008d814b8023608e6008d823a80236087a008d835e8023604ee008d8202802360f42008d824480236101e008d80078023607e2008d80e781c9a001f04930007c0a4c001f03970007c0a44001f033f0007c0ef4001f03cf0007c1294001f049d0007c134c001f04970007c1b4c001f00b70007c1204001f047f0007c1b74001f014f0007c1b5c001f07210007c09bc001f042b0007c0c64001f04130007c0134001f02510007c0a1c001f07290007c081c001f06450007c133c001f054d0007c04ec001f033d0007c0cdc001f020d0007c115c001f04c30007c139c001f000f0046c028407d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x398253800e6109200398011800e604a2003981eb800e60aba0039811c800e60d4a0039812f800e6105a003980d3800e60352003980cf800e6034a003981fc800e602220039808d800e6026a0039818c800e6082600398014800e60da60039812e800e600e60039801a800e6055a003982e2800e600660039814a800e600c60039801c801060082004783178011e0a5e004780778011e049a004781c68011e0bc2004782ed8011e0a92004780018011e0cbe004781a58011e019205d28020c044c008305c50020c12540083047b0020c097c0083011d0020c04440083010f0020c10ac008303190020c0134008301bd0020c1324008303310020c177c008305e10020c0c940083027d0020c21340083) (ReplayFast.packedGroup 2 0x398249800e60526003981cb800e6077a003981e7800e6094a0039824e800e605220039819f800e6003200398026800e60ce20039824c800e6094200398256800e6096e0039818b800e6001600398003800e6085600398247800e6001a00398244800e60c7e0039826b800e6092a0039823d800e6053200398089800e60e7a))))
def a14 : List (Nat × Nat) := [(5,0x3c01c80c105f82a010006e), (6,0x6941fe0e4070833c1820be), (7,0x1ac42fe10007c83d41e00e106702400fe07502f01500a204f01f00ec06e01f), (17,0x174425c0ff07803901c20c105f02a00dc03e01800bc05200e), (21,0x34a12e03700f807603701800bc05000e), (25,0x38195503641a507f83901820be05e02ec1720b6055019005e02b), (28,0x5c41fe0f0072030415c0a804f02000dc05f02a014006e029), (34,0xd284b81fc0e405d02b812007e03700f8060029)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x671002bc126400af04a1002bc12b400af04b7002bc0c5c00af042b002bc0c6400af0413002bc138c00af0251002bc1b4c00af073d002bc129c00af0039002bc011c00af04db002bc01d400af026f002bc015c00e300cd0038c020400e304730038c203c00e30405035e4015e0926005781de8015e079e005780268015e0ce20057824c8015e0942005782568015e096e0057818b8015e08560057818c8015e0526005781488015e0052005783698015e072e0057819f8015e094a0057824e8015e09a60057824b8015e0c76005782708015e00ae0071813b801c6080a00718244801c6101e0071805b801c609020071832c801c6015a007180a9801c60b5a007182d7801c60f2e007183af801c60252007181a9801c609ba007182dd801c60752007181b68137a00af026f002bc013400af0251002bc124c00af06bd002bc11cc00af0699002bc015c00e301530038401d6082600758249801d607ae00758026801d604a200758369801d6052600758083801d608b60075832d801d601de00758140801d60c62007583ae801d60e3a007580e7801d60d4a007580d381ce2008f04130023c124c008f03d70023c0134008f02510023c1b4c008f02930023c08e4008f082d0023c0034008f06a50023c0694008f01a90023c069c008f08570023c041c008f065b0023c03bc0e71002382498008e0c76002381de8008e079e0023800c8008e009a002383388008e0932002382508008e095a0023825b8008e062e002382158008e0632002382098008e09c6002380038008e091e002381498008e0522002380148008e0016002381cb8008e0aba002381eb8008e04a2002383698008e09c2002380b08008e00460047821d8011e1056004783a78011e0dd6004783748011e09b6004782448011e0fe6004783178011e0c62004781f88011e08e60047838b8011e0082004780678011e101e0047803f8011e00f208508020c0a4c008303970020c0a440083033f0020c0ef4008303cf0020c12940083049d0020c134c008304970020c1b7400830819014c4008e0226002382498008e0c76002381de8008e079e0023800c8008e009a002383388008e0932002382508008e095a0023825b8008e062e002382158008e0632002382098008e09c6002380038008e091e002381498008e0522002380148008e0016002381cb8008e0aba002381288008e0da60023819f8008e094a0023824e8008e09a60023824b8008e09c20023839e8008e094e002380118010609b60041801c8010600820047832c8011e0d320047800f8011e0902004782398011e04de0047805b8011e0d7a0047820281222008301110020c04d4008304ad0020c12dc008303170020c10ac008303190020c104c008304930020c0f5c0083004d0020c0944008306d30020c0ef4008303cf0020c12940083049d0020c0a4c008303970020c0dd4008302910020c0cfc008300cd0020c0204008300770020c01f4008304730020c135c008302ad0020c12140083043d0020c072c008305970020c1a94008301a90020c069c0083025f0020c06ec008301b90020c18bc008303f10020c0fdc008304c90020c03bc008302130020c0cc4008303350020c17ec008305470020c150c008305e10020c176c0083048d0020c071c008301870020c094c008302850020c15440083018101e24007e0926001f81de8007e009a001f83388007e0932001f81e78007e094e001f801c8007e0e7a001f80898007e021e001f82508007e095a001f825b8007e062e001f82158007e0632001f81498007e0522001f80148007e072e001f819f8007e094a001f824e8007e09a6001f824b8007e0c76001f82708007e0cb2001f82e18007e08f6001f82408007e0076001f824a8007e0bbe001f826b8007e0672001f800f80f5200730293001cc0e5c00730291001cc0cfc007303bd001cc0f3c007304a5001cc1274007304d3001cc125c007306e3001cc0a64007304d7001cc0fb400730495023d4008e000e002382498008e077a002381e78008e0032002380268008e0ce20023824c8008e0942002382568008e096e0023818b8008e0856002382478008e0016002380068008e10ae002380058008e09260023800c8008e009a002383388008e000e002381de8008e079e0023824c8008e0942002382568008e096e0023818b8008e0856002382478008e02260023839e8008e094e002384248008e004600398006800e6091200398149800e604a2003981eb800e6072e003982ae800e6047200398352800e604be0039808e800e606320039801c801060b6e00418426801060082004782428011e037200478023801d6077e0075842a811ca008f04930023c0ef4008f004d0023c19c4008f04990023c0f3c008f04a70023c1cf4008f01130023c043c008f04a10023c1a7c008f04af0023c1254008f04c90023c012c008f047b0023c11fc008f03310023c1714008f05df0023c00b4008f032701f4401060222004180898010604ba0041803d80106006a0041834e801060532004182e2801060bc20041824a80106065a004180008010608f603e8801cc006400730493001cc002c00730007001cc0ef4007303cf001cc013400730671001cc1264007304a1001cc12b4007304b7001cc0c5c0073042b001cc123c0073000d001cc143400730489001cc0a4c00730251001cc0f5c00730397001cc157400730239001cc1a940073025f001cc20b4007301a5001cc2124007303f9001cc129c0073073d001cc04440073010f001cc04d400730319001cc104c00730291001cc00a4007306d3001cc12940073049d001cc18ec007304e1001cc0dd40073033f001cc18fc00730299001cc135c00730495001cc11ec007300390020c1214008305e50020c06e40083062f0020c1324008300ef0020c0cc4008303350020c177c008305e10020c176c008302530020c00b40083002f0020c0d44008303e90020c11e4008304dd0020c1234008300050020c0604008301ed0020c12e40083056b0020c0ffc0ac5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4ad0008c12dc002303170008c10ac002303190008c104c002304930008c0134002302510008c1bac0023062f0008c18ec002304e10008c0a4c002302910008c00a4002303a90008c1374002301210008c0ef4002303d70008c1ba4002303f10008c11cc002306d30008c03bc002306310008c0e5c0023033f0008c0f3c002304a50008c1274002304d30008c1c5c002301630008c00c4002304850008c004400d3025f0034c06e400d305db0034c0cd40995001180a7800460752001182498004607ae001180268004604a20011814980046072e0011814880046067e001181de80046079e0011825280046093a001182698004606ea001182bc80046039a0011822c80046099e0011810480046066e0011822b800460496001182a78004602e2001181e28004608f2001180f980046002206ee8018c0544006301630018c01a400630031003dc176c00f705e1003dc13ac00f70271003dc090400f7026702c6401c60926007181de801c607e200718239801c60da6007181e7801c6009a00718338801c6093200718250801c6095a0071825b801c6062e00718215801c6063200718209801c60c5e00718077801c6052600718148801c60052007181cb801c6067e00718252801c6093a00718269801c6092e0071831d801c609c200718083801c608b60071838a801c609020071814c801c60042007180ae801c602120071803f801c600f20850802bc124c00af063b002bc0ef400af03cf002bc013400af) (ReplayFast.packedGroup 0 0x23))))
def a15 : List (Nat × Nat) := [(8,0x188cafe55407803b01d60e807203841a00cd064830417c0b005682000fe06e02f015009e03e01800a403e00e), (15,0x2e20f007202b813c090037014007c029), (17,0x2e20f0072030415009e04001b80a8029), (28,0x34a0ae04f024005e00f), (32,0x34a0ce04f024009e00f), (35,0xe0617007f83c01c80e106082f815a09004001b8060029), (43,0x2e00f007203841820be05702b413c09004001b80a8029), (56,0xb803f01f00f0072027812008003f81b80bc054028013c05200e), (58,0x7030b803c01c80e106082f815a0800370140060029)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15833580b6a002704930009c002c002700110009c1afc002703bd0009c0f3c002704830009c12a4002704b30009c11f4002704bf0009c0a4c002702910009c00a4002700070009c00640027004d0009c1b4c0027063b0009c1384002703970009c0cfc002702a30009c123c002704910009c1924002702fd0009c01740027042b0009c104c002703170009c138c002704b70009c12b4002704a10009c1264002704d10009c12540027047b0009c207c00270013000ac128c002b06d1000ac1de4002b04db000ac0474002b0161000ac1adc002b05c1000ac16dc002b085d000ac137c002b03a9000ac1374002b0363000ac023c002b05cb000ac0d740ea5001382498004e0016001380088004e0d7e001380038004e05fa0013800c8004e0526001381cb8004e05220013819f8004e077a001381e78004e091e001382158004e062e0013825b8004e095a001382508004e0932001382688004e092a0013840f8004e08f60013831d8004e0906001382548004e09660013823e8004e097e001382488004e0826001382718004e0da6001381518004e00ba001383248004e0052001382708004e00260015826d800560d6e0015807c8005600ee0015803e8005605d60015817380056077e001582398005608ea0015832e8005602260015808e800560b82001582db8005610ba0015826f8005607520015826e80056005e00158049800560b8a0015819680fa2002704930009c002c002706bf0009c001c002702fd0009c0064002702930009c0e5c002702910009c0cfc002703bd0009c0f3c0027048f0009c10ac002703170009c12dc002704ad0009c1284002704990009c1344002704950009c207c0027047b0009c1b4c002702a30009c0174002706490009c093c002700290009c1574002703d70009c0134002702510009c18ec002704e10009c0dd40027028d0009c1024002708390009c02d4002701350009c043c002701130009c0444002706590009c004c002b0295000ac0344002b00150011c1ac40047004b0011c01b4004705c50011c00b40047003b0011c00bc004703e90011c11e4004705df0011c185c004704dd0011c090c004700050011c0c9c004703790011c0914004704cd0011c0ea4004702f70011c1554004704df0011c0614004703930011c13bc004705190011c0a04004707fd02af400560da6001581868005601de00158249800560526001581488005600520015831d8005609c2001581518005600ba001581cb80056067e001581de80056079e001582478005608560015818b80056096e001582568005609420015824c8005609a20015824a8005608f60015832c8005606ea0015812e80056006a0015802f8005600c600158355800560b8a001582f0800560bb600158120800560002001581388005607d20015823c800560092001581bd8005609be0015835480056075205348009c124c002702930009c0a44002700290009c18ec002704e10009c0e5c0027033f0009c0ef4002703cf0009c123c0027042b0009c0c5c002704b70009c12b4002704a10009c1264002704d10009c12540027047b0009c1964002708390009c0f5c0027004d0009c0944002706d30009c0dd4002704730009c11d4002708310009c1a940027025f0009c004c002b02e7000ac06ec002b01b9000ac0c34002b03f1000ac1324002b00ef000ac073c002b0331000ac0cd4002b0537000ac1784002b05db000ac067c002b0253000ac00b4002b0285000ac1a9c002b0479000ac1d04002b037902a84004e0526001381cb8004e05220013819f8004e077a001381e78004e091e001382158004e062e0013825b8004e095a001382508004e0932001382688004e092a0013823d8004e04ba001380398004e006a001381758004e0b8a001380e58004e04aa00328008c124c002302930008c0a44002300290008c002c002300070008c0064002303bd0008c0e5c0023055d0008c0f5c0023004d0008c0944002306d30008c0cfc002303cf0008c12940023049d0008c134c0023063b0008c19c4002304990008c1284002304ad0008c12dc002303170008c10ac002303190008c123c002304130008c138c002300230008c015c0023043b0008c20ac0023074f0008c1bac002306e90008c136c002304890008c1fcc0023062f0008c18c4002303f10008c0104002300ef0008c11cc002300710008c203c002300b70008c11fc002300310008c1c5c002301630008c0594002301550008c00440027003f0009c00dc002701030009c004c002b0851000ac04ec002b00150034c176c00d303350034c0f5400d3033d0034c0cec0b99001580a78005608560015818c80056009a00158249800560526001581cb8005605220015819f80056077a001581e780056094a0015824e8005609a60015831d8005609c2001580908005602460015826e80056091a001583af800560752001581cc80056002a0069826f801a608ae0069804f801a6065e00698273801a6067a03d48009c0134002704930009c0a4c002703970009c0a440027033f0009c0ef4002703cf0009c12940027049d0009c134c002701250009c16940027032f0009c004c00d303d50034c1d7c00d3033d0034c0cec00d3013902e6400460926001181de80046079e0011800c80046009a0011833880046093200118250800460c760011825680046096e0011818b8004608560011818c8004608260011827180046000e00118247800460526001181cb800460aba001180058004600460011802b8004610560011826d8004604a20011821d800460dd6001181eb800460dd2001181f88004608e600118369800460e9e00118244800460fe6001180208004600e2001184078004600620011814880046067e0011825280046093a0011826980046092e0011805b8004609020011823f800460dae001183908004604de001183178004601de0011831880046005200118270800460216001181408004601e60011826f8004607520011829a800420063007f0018c01e410a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3f8249800fe07ae003f8026800fe04a2003f8149800fe06ea003f81de800fe087a003f8352800fe0372003f81fb800fe0992003f80c181aea006f0317001bc02c4019d00338249800ce0e160033835f800ce07ae00338026800ce04a2003381de800ce079e00338241800ce0526003381cb800ce06ea00338148800ce067e00338244800ce05b60033825b800ce00ee0033803e800ce095a00338255800ce096200338250800ce0396003381df800ce093200338239800ce09a20033821e800ce0d4a0033829b800ce0372003380d3800ce07ee00338264800ce0306045c8011c05840047011d0011c044c004702930011c0a44004700290011c0054004701150011c035c004700d50011c1b9c0dc9) (ReplayFast.packedGroup 2 0x2bc124c00af0737002bc091c00af070b002bc1afc00af0293002bc0a4400af0029002bc18ec00af04e1002bc0ef400af03cf002bc120c00af0397002bc0cfc00af0023002bc00cc00af0037002bc12dc00af04ad002bc128400af04a3002bc126400af0077002bc01f400af04d1002bc12ac00af04b1002bc00fc00af03bf0239400fe0396))))
def a16 : List (Nat × Nat) := [(8,0xf0072030415009e04001b80a8029), (9,0xf007203801820a804001b80a8029), (10,0x69425c0e406702b80dc04e01f00c005200e), (17,0x34a171072033815c08003f81b80a805001f00c005200e), (24,0x6230d981fc07e01f), (25,0x1e00e4070830417c0ad04f81fc09c03f), (27,0x74234e85c41c80ce04001fc0dc06402a014009e00e), (31,0x16981ea0f007203841820be05d82dc15a09f), (43,0x5c41e00e4070830417c0ad04f82000fe06e02a0140060029)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x381498000e0522000380148000e097e0003826c8000e0da6000381de8000e079e000382418000e09520003831d8000e0b860003839d8000e00a6000380568000e03fe000382ef8000e096a0003807a8000e014a000383288000e0b6e000382718000e0d6e04da8000c0064000304930000c00440003000b0000c004c0003070b0000c1cf4000307370000c091c000308350000c1afc0003024f0000c0a4c000302910000c00a4000303bd0000c0f3c000304830000c12a4000304b30000c11f4000304bf0000c1364000303970000c1574000303d70000c1b4c000303750000c0cfc0003063b0000c04d40003010f0000c044c000301110000c0474000300570000c136c000302e50000c0a94000303030000c138c000304130000c1cfc000303190000c10ac000303170000c12dc000304ad0000c1284000304990000c1344000304950000c11ec0003005d0000c0a54000300010001c0ba4000706b10001c0efc0007004b0001c01b4000705c50001c00b40007003b0001c00bc000703e90001c11e4000705df0001c185c000706510001c0014000700a30001c0de4000704cd0001c09fc000704ef0001c0be4000705ed0001c0734000702810001c03cc000702110001c0614000700690001c0c54000705050225400060926000181de800060526000181cb800060aba000180058000600220001800980006106a0001800c800060e160001839e8000600ba0001814b80006052a0001814880006067e000181e7800060c760001826d8000609c6000182098000606320001821580006062e0001825b80006095a000182508000609320001826880006092a0001823d80006054a00018172800060e6e0001812380006005200018241800060952000182598000608fa0001825f8000609b2000183698000606ea0001812e80006006a0001802f8000600c600018237800060b8a000180e58000600d20001803880006062600018077800060bb6000182f08000604e200018120800060002000380018012607d20049823c8012605e600498024801ce06f600738328801ce0d520073813d814d200e301cb0038c100c00e304930038c1cdc00e303d70038c013400e302510038c0a4c00e303750038c0ef400e3023f0038c1bac00e305e90038c1a9400e301a70038c06f400e303f70038c132400e301830038c0cc400e305550038c184400e305e10038c0de400e3027d0038c0f1c00e3059f029f401a60926006981eb801a6009a00698128801a6077a00698149801a60ffe00698351801a6087a0069838e801a60d4a006980d4801a6034e0724802ec124c00bb070b002ec0b9400bb0737002ec091c00bb0403002ec0f5c00bb004d002ec094400bb03bd002ec0a4c00bb0291002ec11cc00bb0475002ec10f400bb06a5002ec1d0c00bb02e9002ec17bc00bb0073002ec00d400bb02ed002ec171400bb01cb002ec095400bb0453002ec14ec00bb0183002ec116400bb038d002ec06f400bb054b002ec08ac07e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3824c8000e09a20003824a8000e08fe0003800180016000a0029803b800a600fa00298255800a60962002981df800a6007e04728002c0134000b02510002c1b4c000b04930002c0ef4000b03cf0002c120c000b04a90002c18ec000b04db0002c0c4c000b04e30002c08fc000b06510002c0ffc000b00f5025a4000e08560003818b8000e0926) (ReplayFast.packedGroup 1 0x380788000e0086000380758000e007a000382158000e062e000382458000e096e0003825d8000e095a000382508000e0946))))
def a17 : List (Nat × Nat) := [(0,0x2e20f0072030415008003701500a0029), (1,0xe2e6ee3629a6cce66210d283f81e00e4070837819c0c105f02d015c0ad051027c12008003c01c40dc06d0348140068030014809404400e), (46,0xd904b82500fe07803901c20c105f02b413e07e03700fc060029), (52,0x1b307a83c01c80e106082f81780ad), (56,0x2d304a01f20f407803841820be05d82d815a09f01c00c0052026)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s18 := by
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
  exact h18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1084 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1084 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1084 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1084 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1084 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1084 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1084 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1084 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1084 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1084 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1084 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1084 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1084 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1084 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1084 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1084 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1084 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1084 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1084 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1084 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1084 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1084 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1084 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1084 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1084 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1084 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1084 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1084 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1084 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1084 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1084 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1084 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1084 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1084 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1084 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1084 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1084 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1084 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1084 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1084 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1084 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1084 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1084 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1084 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1084 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1084 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1084 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1084 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1084 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1084 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1084 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1084 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1084 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1084 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1084 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1084 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1084 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1084 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1084 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1084 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1084 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1084 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 48, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1084 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4016) : outRef i%2≠0 → outRef i/2<1084 ∧ newAt (outRef i/2)=i := by
  by_cases he0_31 : i<1984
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4016 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4016 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4016 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4016 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4016 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4016 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4016 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4016 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4016 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4016 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4016 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4016 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4016 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4016 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4016 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4016 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 60, newAt (1024+i.val)<4016 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1084) : newAt i<4016 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_8 : i<512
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
