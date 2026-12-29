import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0xac827409e427e09cc4b309dc50d3760dc836b4d99366014b1120149111c444042c4e404281071378d9711000b910fc0b810d843501c047901bc06d11c444b110c2eb0cd8d960c681010c440fe0abc064018c2a50a900600504145050013b04e80ed03ac0b502c40ab02a80480118045 else (if page < 2 then 0xbe06d40a1028c0a142891b30e27387ce0837fcde936ccd9f3848db2367869804541141b881131b801111b7c6de379cdb102fc07701d86ab01d46a601cc6a537f4de6376cdcb36c0d9c0e00385152c54d0cf85190ce433c145cde536bcd9b0c745f50bd44c30bb85d30bc44c13790dae else 0x27989e526989a2268497d25ec97825dc919246066d19b867921f4e4038e0e31380cdee36e07b2385c6331eac80a20248671878620188480338585ff1e547f81e4c86417885e4179478a1fb0558147451b148c70713184c41b64e1436d03950e5c3420d047040d0079b1c082fa0be46d6)) else (if page < 5 then (if page < 4 then 0x3168b2e3034c802cc0c0f315cc912c3cbf62c24b0d2fd0c8131ecbe030dcaf02f84c6c2b34bca2b1cacb2f1cc5b3154aa916789f42e349f32e2c9f22e249f12e1c9c12e149872e0cb812614b7d2df09402e7093f2e6c45a2c0cae926e0ae22b849b52a9093924d8a972a5893527a49e8 else 0x31b8d89317cc6134d4c6234d8d6f2fe8bf82f34b512d50b4f3484d23347cb132c5cb12343cb153510d0d2b44ad42b40cef2b48d2f33b4a812a10ce52a18a80339ca83341cce43424cf52724cfe2720cf633a4cd0251cc1e31acc1c3240c1d31a4b2a2cbcc0e2cc4c103160b333044b29) else (if page < 6 then 0x1edc7741c3c6ef1af8609171c53613f84a20d842371138c281628b7b10d0897225488121fc86c205880b1fe87ce1eb07971d507371ba86dc1acc64a18d0600161852613b44cd12103ef0e703470ca03000af829305500c332c8cb332d0d5f3580d8b3628c933620d8d3214c873520d49 else 0x260ca9b2a6897e2a60abf26c89af26b89a726909a024c492e24ac920247891b245c8f824884ec13ac6e820047ff1ff448312086b11fa84811f9c7e511603240c9879e1b9479c1b902bc1e186ad103c3370cd41440c543130bb02ea02d02a80a980e5019c047010ce5a395481b2064818))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x23848cd30f885e08041fd23600282338b5c2d78b6c26cc5e72ef4be21a3009a2d005d72db4001281c9082260a1d0f0cc5931288ba2f90be72f94d752ec4bb035b8d6b35b0af82bd4af73400af63514cff350caaf3374ab034c0cdb34c4b6f2c409f027bcb072c149ed2b94ae32b38984 else 0x1db8e4700cc0d6218cd8530a4cc1331ca600efc0e315143a919a48c623108dd2da48ae2d94b6430f08b009c09cd277820c0bfcb5f2ad01860810c790dec95930e8b5b2c9083504c84af0b5cc66395c21322ec8c0236c8b90834e5c2b708be31f8b3722f4d182cd8b3534b0d19354c8d5) else (if page < 10 then 0x3564bb52adcab63418bee2cb0c0b3140abc2af89122c0499e267099b23f090f3014aff31d8c0a2f50be3100476a03604d2135c4d0119846a11903100a6c11f047411e02200e003780dd036403e00dc8171ff07e41f4840c0cc02e31e047993960e533950e5239445a33934e4a36045a5 else 0x25acbd33548c9e3280ada2bf4afb2a389502e64a622be86621990ade2774cbd25a0a2d259c9d904cc94d2454a24287ca633384ce32ed89dc2538b5813684d92fa8a212e60c9f2a2ca092a449612560b422d0cb472d10c8c3478b46274cca13528b1a11b4b1b198c6652ae8ab82ee8caa)) else (if page < 13 then (if page < 12 then 0xb802f432245dd026c8c923289282c94b26234c8d02a24a8a0ed8b8221dc65c249865e025007c0c085ec0edc6b41e603bb0ef456a18983b4070412807181f207c41f418e81c30c10183020407a1a34099061c63c1ce012e04ac07d0f14297281892325309241984a9328b0cce28b899f else 0x32743b01f88b623630b660f808bc15641e407e039321741dc237c3e322dc1ed276c26705d01570584271313405c03bc07e05d4119021824d01001bf22c471503908b8020004b08f835b00d428605ec8a31c5c9ab2a5070d1ed88a922a8a192be48b322908dc22d48cc22b08a1240c246) else (if page < 14 then 0x2a34c1920cc257128063827683a312841d20e7c2500b9463715981660628334064828e28707c70ba4a161cd881c2810a0027fc2e80e64a011cbc7b0049024e06245d8186496c291065d07541d432686241980a6c29f848c0688cb00fb8b6330e01d11eecb6129081aa06001ab05883dc else 0x39803720f2c3ca190c3c129ec1f718e43c92cc8a1b2cf815d1914259058c61820746440210b2b))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x3954e553954e553954e553954e553954e553954e553954e553954e553954e551318e553954e553954e553954e553954e550ee8a070214e5539541df0f08e5539545040f44a09197c81528c43e839545160e54a5d2cc42800674e5500001a12c841d714fc08e2c6c25b2978b3018d0824 else (if page < 2 then 0x3954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e552820e55295c28d0968e553954e553954e553954e55297ce552b48e553954e553954e553954e553954e552958e553954e553954e553954e553954e55 else 0x3954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e55)) else (if page < 5 then (if page < 4 then 0x3954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e55 else 0x3954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e55) else (if page < 6 then 0x3954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e55 else 0x3954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e55))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x3954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e55 else 0x3954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e55) else (if page < 10 then 0x3954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e55 else 0x3954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e55)) else (if page < 13 then (if page < 12 then 0x3954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e55 else 0x3954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e55) else (if page < 14 then 0x3954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e55 else 0x3954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e553954e55))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 7 then (if page < 3 then (if page < 1 then (0x37019809c02f04062029008c101880b40230406202f008e202f0148046080c405e029c405e02d008c101880bc05b2f096cbc2532f08fcbc2232d088ed016809401bb406202d012e202d0128037d01880b404b880b4056025d602f015802f580ec05e02bec05e02b005de02d015802fb01780b405729088e901880a404b880a404a009e4062029012d202701280279014809c04b880a404e025ce02f013801f380dc05e027dc05e027003de029013801f701780a404f4a0650168096940ca029012e102080840338408202100ec7c2236c07601f00df601f00d802fb00f8074037f00e806c0175c06e01f00bd700f805c00fb807c02e007ae01f00c805f700f806402ff00c805c00f4409a011006cd016807401b3405a011006cd00e804401b6807402200d9a02d006802e6807401a00b9202900c8026480a4022009920190088026900c804401324032009003c9008802400f48044012007,0xabe0a910a630a350a0709da09ac097f0951093b0925090f08f908e308b50887085a082d080007d207a40777074a071d070706d906ac067f0652062505f805ca059c056f0542051504e604b70489045b0445041703ea03bd039103630335030802da02ad02810253022501f701c9019c016e0140011200e400b60089005b002d0000) else (if page < 2 then (0xb20570248067081640ae049a204d02480470814409e011a204f02480468813c09a011a204f02681269e14da785269e13ba784de9e12fa7847e9e111a685069a11fa6844768134096045d604f025802ed813c09600bd605b027812f5813409600bd605b026812e7813409600bd604f026812ed813c09a04ba484be9211fd204902280273813c08e007ae04f023801f3815c09e047ce049023801f3815c0920479e049023801f3813c092047a084de8212fa084b682129a0847e82111fe03f017807ff80fc06e01ffe03f01b80bff80fc07602ffa04101e8077e810407a02d8203d0168076080f407601d8203d01d80b67612f9d847e76111ec06602b00dc081e4082039f204101c8067c8104072029820390148067c81040720378203901b8066080e406e0299b84be6e11f,0x958092a08fc08ce08a0087208440816080007ea07d407be07a80792077c07660750073a070c06de06b006820654062605f805ca059c058605700542051404e604b8048a045c042e040003ea03d403be03a80392037c034e032002f202c402960268023a020c01de01c801b2019c016f0140011200e400b60088005a002c00160000) else (0x66827412208dad04e824411b9a09d046822eb412208d045ce824411a08bd10648244113920a9048822724132091044d48264122089a9048822410f32091044821e040f2061020c081f40c20418103e81e40830207f03e81e6fe179bf8586fe14fbf84defe12fbf847ff81ec0ee05fbe8506040fa07501ec081f40ea05d8103e81d40dbf40f6075036c081f40f6075fe07b02d80eff81ec0d603bfe07d03d80eff81f40f606bbc8506040f207501cc081e40ea0598103c81d40d3e40ee06902cc081e40ee075fe07702b80dff81dc0ce037fe07903b80dff81e40ee057fe07903b819ff81bc09e02ffa06d02680b7681ac09a02dfa06d03580b7e81b40d604df206902480a74819c092029f20690338126c2141b0847f0817c0ae01fc205f02d807fe817409a01dc205d0268077e81840ba04dba05b0268077e81840ba05bc205d02d8137c8164092019c20590248067c81840b2049,0xaa70a780a490a1a09eb09bc098d095e092f090008d108a208730844081507e607d007ba07a4078e077807620734071e06ef06c0069106630634060605d805aa057c05660537050804d904ab047c044e042003f203c403960368033a030c02de02b0028202540226021001fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x3fc1820bf05be082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb04fe082fc1760afc105f82ec16f0107e830417bfa0c105e8277f41820bd056e082f415a09dc105e82ec13b820bd05d82b7fc1f60bf05de082fc17a0bbfb05d82cc157f60bf05d82cefc1760b304dfd82f41760ab8083e41820b9f906082e4133f20c105c82a7041720a904ce082e416e099c105c82dc153fe0f705f82df0417e0b905bdc82dc166097bb05b82cc067da0ad0528237b417a0ad052de82b414a08ded05882b414b620ad0528236f41620ad052d682ac14a08dbd05682ac14bd60af055822fa41720a9052dc82a414a089e905882a414b720b10548296a414e0a5044dc82a414e0a5b1054829c14b6e0a9053821f9c15e0a9053d782a414e087b705782a414f5a0a905280978414209f04eed82ec13e09bdb04f826c117b609f04e826eec13e09d04dcf827413608bd705b827c12fae09f04b821edc132097043eb827c132097b704f826412f3e09904b821f4419a091046e682b412208d,0xbc20b930b640b350b060ad70aa80a790a490a1a09eb09bc098d095e092f090008d108a208730844081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xf907a83641730107f83e41effe0f706b82dffc1ee0e705bff83dc1ce0d7ff07c83dc16ffe0f907b835ffc1f20f7073fe83b419a0aded075833415bf20e906482a6020e10688286020e106c8287841b20d1050c041c20d9068c041c20dd068f083741b20d1fd06e833413bfa0e106e8277841ba0cd04efe83841ba0cde106e836c13bfa0e106e836f841ba0db066fc8364192099f90708364133c20d90648267e41c20d9064f083641ae099f907083641afc20d906b8327841a20c9048f0834419a091e10688334193c20d106782474419e0c9048f0834419e0c9d10678334123c20d106783374419e0cd064f083741a20cdd10678334197b60cf065822fac1b60cf065f5833419608bdb0678334197c20d906883274419e0c9063eb832418e08780830417e0b180830417e0b9c105f82e41630106082fc17b820bf05e82c70417e0bd05cff82fc15e09fff05f82dc13ffe0bf05b82bffc17e0bb04fff82fc1760afff05f82ec16ffe0c105f827ffc1820bf057e082fc15e09f,0xbc80b990b690b3a0b0b0adc0aad0a7e0a4f0a2009f109c2099209620933090308d308a408750846081707e807b9078a075b072c06fd06ce069f06700641061205e305b405850556052704f804c9049a046b043c040d03de03af03800351032202f302c4029402640235020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x1e00e00380183c00e0055f006701c009de00cc0380133c01900700247802e80e003af005b01c006de00ae03800bbc01580700167802a00e0028f004f01c003de00900380043d41660a503a80cc04bb30596cc065a505269404901040ff81ffec0f7f2079f703bf781bfb40dbd2069e1030ee8177640b3a2051cf027e5812f240938e047bf01fde80f6e407362031ad016d580aea40534e027a1010cf807e7403b3601b9900ccb805e440231a00d89004c041f20e1060c041fa0e1060c041fe0e1060c041fe0f9070c041fe0fd070c041fe0fd07cc041fe0fb07bfe83d41ba0bd8083f41f60f58083fc1fa0fbff07d836c177fe0fb07582effc1f60eb06dff83f41f60db,0x81907ea07c80799076a073b070c06dd06ae067f0650062105f205a90593057d05670551053b0526051104fc04e704d204bd04a80493047e04690454043f042a0415040003eb03d603c103ac03970382036d03580343032e0319030402ef02da02c502b0029b026b023b020b01db01ab017b014b011c00ec00bc008d005e002f0000) else (0xb904c822764132097b904c825e6412e089a104c825e741339608f045d5823c1173608f045d582341173608d045c782341178e08f043d3823c10f2e08f043e3822410f4e089043cb822410f1e089043d282162c10fec0d602bde06b015ef035812fd81bc0d7ec0da06bde06d035f7033809f7819c04fbc0ce047ee06f033e9033809fb81a40cfbc0d2067ea065012db025806ef816c037ec0be05bbe05b025fb02e816ee816c0977c0ae017ee05f02bd902b811e5011dd0108077d0108076100e8037d00e806e100e806ec8084033c808403308064013c806402f0806402fe00d005c700b801ee009003f802400fc08ddfac0d3bfc0f003f01c3f01e007c0387c03c00f0070,0x828080607e407c207a0077e076907470725070306e106bf069d067b06590637061505f305d105af059a0585056405430522050104e004bf049e047d045c043b041a03f903d803b70396037503540333031202f102d002af028e027b025a023a021a01fa01da01b90199017901590139011b00fa00db00bd00a5008d005e002f0000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0xe106082d0142084c105a0284122084fc07c03d41c80b4f807a8390168074aa802f008803eaa007c02200fe105a028413e084aa800a0037082d014209104277839019e0af0517f83bc1c80af0517f83bc1c80cf0516082f813e09a04b02441177804001e40ec0680308124071a505682a7681980cb055e94182041a401dc0d0057028013c0920088003841b80d706802836603b01bf503981c80a2d280d6f814009f04d025811dac0b604c025c10d4408a0430212f81600af055029811d6004001840b60580280083660bb05be9416b5e0a2048823c109d60cb055fd83ac157da0eb055f783b41d7ee0e7053f7839c14fee0ef073fb83a41cfd60e7fb06d826f6c19609bdf06d826f7c1b60cbdd06d826fec1ba0dbdd06d832f7c1ba0dbd7063825fdc1ae0c7d906b825fdc1b20d7d906b831f6c1af4a0a3dd05e82777413a08dbd04e82377414209dbd05082768413a08dbd04e826e8413a09bd905c826764132089,0xb100ad40a980a5c0a2009ee09bc0980095b091f08e308a7086b081507b1078e075f073c06d8068e066b063c062605dd05a10572052904d204af0499045d043b041903f703d503b30391036f034d0338031602f402d202b0028e026c024a0228020601e401c201a0017e016901540132011000ee00cc00aa00880066004400220000) else (0x6c434d8152bf1556aa0218108006aa808a042002b641a503a6c834a0f4ba05b02d0167c80c8062f2033018be00c005882b8121e00ee06f033c1800ae056024011e08404001c007c03b01053025c12c07f83e81ee0f0066030015c0ac04202040e006f02800f806e030017803801800bf007703781800b605702a414009e048023c10c08404001c007c03701800bed3050018008001f00dc06002d010600103401680b0054828813e0910425a028413e0910424001ea0e407083781a00b40500213fc1f60f7072032c145fe0ee07082f81680a204f8238109f60e4067832c18e0a2f7072033c1960c70514041fe0f50720384169dc0e405f02dc1600af05102381096980c2021008e802a414a0a00488238119d80dc066832818808caa802f00f803f8417c0bc05b82d013e09a04602100330007f83b81c80de05f02dc145a504e02623c05e01f007c034016007554027804401ff80fb07503741756980c202100ffc83841700a004c82581110107a83901c20c105a6941c80c105882bc145a5067830415e0a204fe941e00e50386803301600ac050027012208804200331102a00516980380188003e41ec0e806c02e3771ac6aa013c05e00fcf051024411e084cf057828811e0848003841a00c105f02d013e084a204f824411e084aa804f00f803fa01c0fe817c0bc05d82c81359e0a204f823c109b307f83e01dc0e606f036c17c0bbff06f827ebc14409f0478213841be0cfe106f827f7c19e09fda06b7f837c19ffe0e106fda0270130084,0x116b1146112e10fc10ca10a710841055103310110fd50f170df00cfe0c8b0c760c130bd70b660b1d0aad0a640a1b09d10961092f08d90890085e07e1077d075a070306d106950663060d05c30579052f04ff0482045d043803ee03d603a40368032c02c8028c025a024201f901bd014c012a00ee00cc00aa008800730051002f0000)) else (if page < 10 then (0x8083f81f80f80780383e01800b905b02d0151f00b905b02d0150098c005c82d81680a804c7e03c01da0ea0720333f01e00ed0750390159820bf05a02cc13ffe0bf05a02cc15ff00f7073035816df00d906b0320131f00e006c8358131cc0d6067031c10df80e006e8368139d40da067032c115d40ce066032c115b40ce066032c115900a804c022410dcc0ce064031c10dfc0f0077833815df80dd06d0330139f80fb0750368175820bf05a02cc15f960ba05602af6819c0cb055d440e406a03301900457b03901680ac054ea04501e80dc06c035812805401a00700300174f07501e80dc06c03581280557f07501e80dc06c03581280552f07501e80dc06c03581280554f07301d80dc068033811804d7f07301d80dc068033811804d2f07301d80dc068033811804d7f06d01e80bc05c02d81280351f06b01d80bc05802b811802d4104e017007802000e80680191104e017007802000e80680191f04e017007802000e80680191f04c016007002000c80580114f045012805401a007003001741045012805401a00700300172f045012805401a007003001711045012805401a00700300174f043011804c016007002000f11043011804c016007002000fd041e007203874038b83a80d5d00e2e0e603371637683900c9740b4e0a20115a604e0072d30260031bb8d8a0d602b6ee36283680b5bb0d8ba70cbfa68ce7978c479c8c43888bf20b401a5f82e8da62bfe901e1880168034,0x10b8106e10250fdc0f930f4a0f010ec50e890e4d0e110dd50d990d5d0d210ce50ca90c6d0c310bf50bb90b7d0b410b120ae30a990a5c09c5096108fd0899083507d1076d070906a5064105dd0579051504b1044d03e90385032102bd028b0259022701f501c3019e01790147011500fd00e500cd00b5009d006b0053003b00250000) else (0x7403601a00c90630223e81dc0ec07583281550007f83e81ec0ee06f7f83e81ec0ee06f02fa000ff07d03b81bc0befa05f02f01760aa04d7e030017a0ba05a0273f017a0ba05a02b01397c0b805b82c814c096d0058028012208c0447b02f81700b7059029bc01a20ce0660320121800bd05d02d015809cbe05e02e01600a002040017c0b80580280081f40de06e036c19409aec06803341940c40467603701a00cd0650313a01b00c90630310111dc0de068033c18c08ee8068032418c0c40447602f01600ad0550232b01380900468228019600a00488238118088c6053025811c088043f702f81600af055023bb817c0af055029811de00e00688330190090f0070034419c0cc0647c03c01d20e60720323c01d20e60720320151b80d0066832818808cd0050024411c08c0447202d01580a8052828ba81740ac0558228055d40ae05602ac11402af007683a81c80cc0567702f81600af053023bb817c0b005782a814d0007f83d81dc0de05f6f02f814009f04d025b7817c09f04d025811dec0be05c02dc14c096e805c02c01520a60446c02e014009904b0223841bc0dc06c03401410007083701b00d00504001c20de06e03601410007083781b00d00504001fa0fa07603701790007083781b80d80684001c20de06e0340141b80bc050027413408c8003fc1f40f606f02fa000fd07d03d01d80dcc005f82e816c0ae04f7302d81500a7043009bf817e0ba05b02b813d0005e02e01600a002040017c0bc0580280081f00c005c82d8168098f806002e41680a804c7c03c01d20e607202a2020fc07c03c01c00c0,0x124f120611bd1173112a10e01097104e10050fbc0f730f2a0ee10e980e4f0e050dbc0d730d2a0ce10c980c4f0c060bbd0b740b2b0ae20a990a500a0709be0975092c08e3089a0851080807bf0776072d06e3069a0651060805bf0576052d04e30499044f040503bb0371032802de0294024b020201b9016f012500dc0093004a0000))) else (if page < 13 then (if page < 12 then (0x1f20d706082801320910438062f008003f81e40d005701c0066000ff07e83d81d60de06e02f2f008003c81d80d005802080de90079034015c0a004f02480234a0e105f028813e09104277038419e0a204f8244109dc0ea06f036819e08e043c001fe0ee07202dc14409f8003fc1dc0e405d828813fc20be05a027c1340960427202d01620af0528244109c20c905c02a414009904b6c03241820a9050026412d4006001f407c0380180083d81dc0e706302c41520a58003e41ce0d805b82a40f10005f02f01520a50500103fc19e0b704f826811c0878003fc16e0b005482800812803400e0060029013002220050018004401c00c0044e807c03c01d80c805401abc02000f2076034016007140060020007c0380180082a0070030014409c04c0245e81f407e03e01ec0d405aa0030010003e01e00c004140060020007c03c01c0082800c004000f80780380185f010007d03d01b00b803ca0030007c03c01c00c00412e01f00c005e02a013003a5806c01e00c005a02a0064b80dc03e01800bc04c00ea701b80bc050027811801d4e037017809e04a023003a9c06e02f014009e04a0075f80fe07a03b01b80bc03e9701b807c02f015009801d3a03d00f807803b015006a3c03e010007c0340160074400a0030010004401c0088800c004001100700300114803401600a004902301129006802c01400920460044780bc03e010007c02c00ebf02000fe07a037017807d6004001840bc05c02c01429806c02e014009a04a0065300d8050026812808800c88014006002000880300116004001840b805802800826c07601f00e006e02600b77038419e0c6048823b0415209f048823010fa00b00500244116088d0058028012208c043c001780b70580280081ec0de06c035c18c096ee06f033c1940c60477703781a00cf065031bb81bc0d0067832811d940aa04d023811808b,0x156d150a14a6144213de137a132312cd1277122011c91173111d10c71071101a0fc40f6d0f160ec00e690e120dbb0d640d0d0cb60c5f0c080bb10b5a0b030aac0a5509fe09a7095008f908a2084b07f4079d074606ef0698064105ea0593053c04e5048e043703e00389033202db02920249020001b7016d012400db009200490000) else (0x6941fe0fd07c83b81c80de05f5a60d2850018008003e81e40a803e01980c0041d00e2e06a0337f83f41c80e106f033c17c0a2d906941fa0f9ff07d83dc1c80c70515a60480104043fe0f006002fc15c0a904f023c109d00e2e06f02780bfa01c5caa812e03700f806002f016803a020ff07803841800bf05702a413c08003801b801dbb8d8a05f027807f4a073aa812c06701b80d806b028013c09a04901f00f006002f016803a000fd07083781a00b40500212e8069413c041010ff83c01800bf057027812008f04253025c12c07f83e81ee0f0070836019e0c005702b010808103800f807a037018003bec1b80d006683101740ad0464401ec0f007703781b00d0067823c10807001800bc0520270100046d3155022005001800b404001100755405702400dc05e01f00c005e02d012807c03201100748014007c03901800bc054029012808002200eaa80ae05401b80d004901f00e005e0290130046020ff07c03c01dc0e006f031c1800be05b4f02400a003e018009c04001f00d004400f5c06e02800f806002f016806402200e005c801600a003801b80c003e019008803801180090028013407c03b01c00b40400110076002400a003e01e00e00600200088038019800980400160078038018008003201600460026010005801f00e005202000c80580239c06e02f013c09a049013005801c008003d3819c07203701780a804f026812404400eee07203781a00cf05802bc14408e0426941dc0cf05f02d01440a004f821009db80bc05002780f806002f0070034017c20d006482c015a0a204c824411e084b4c554088014006002900e804401c008ce03701780a004f01f00c005e009003f203401680af052828012208e0420043b81a00cf05f028813e08e042013803db808c03e01800bc04c016007002000f0007803781400700300144092011b4c5540880140092030010004401dc80d005a02c014a0a00488238109fe0ee072034019e0be051023809dee0ee067832017c0ab04f82381170007f83f41ec0ee06f036018c0968003b81c20d0067828011c0600274001e00de06783241400700306941bc0be051028013e08e04277034019e0a2050027c11c084d283ec1b60c705f02d813e08e8003f01c20d8068033014009cee06f034019e0c90510238109dc0de06783241440910470212000e106f03401920b40500213b81bc0d0067833414408e0426802d015e0ad0510280122084ff07082dc1680a204f8238109fe0b705a028813e0910470213781ac0a004f826813008e0436802c01440a004f8244118010,0x1d3b1cd71c3d1c0b1ba81b781b2f1afd1a8d1a4e19ce192918ea18d4180617a2176316f315e6158314aa1437138312ec125211c7113d10b310290f9f0f150e8b0e010d770cec0c6f0bf10b750af80a7809fb097e09010885081407a1073106c1065105e0056f050b04a7044403e0037c031902b6025201ef018c012900c600630000)) else (if page < 14 then (0xd283901c20c105f02ec1700b7054827c12da507a83901c20c105f02e0161fc0f006001c3771b14aa811e02f00f804001f00e8047f81e007003780a38b85f81e00bf04f82000fe070037017807dfa0eb05d82c015a08ca003c018008003800f80600290107f03c015e09103800a3c017408003f81c00dc05e01f00c005e02900778030012008003801b807c02f0148083771b14aa811e02f00f804001f00c8047771b14aa811e02f013c07c02000f80678b85f81e00b005782b413a08e04001fc0e006e02f00fba01c5c0fe06f017da60a0044018008001f00c005a025010004401d4008803c018009f04801c009e03e01800b40400190075801e00d106782000e006102f008003bbb8d8a55408f017807c02000f807401de00ee06f033c11c0700308144023dc0e406082dc1600af052823b640f004081fc0e0061b003c01a20cf04882000e006102f0080033dc0e405b82c015e0a504f823ba01c5c0fe06f027f8030417c0b0054827410207f0387f03c01c80c105782a413e09104778039019c0c105f02e41600a904f826012208ec105f02f416c0a9050027c13a098048823afe0f0068824410007f03801b807c01f00cd381e00e106882440e006e02f007f4a0be05b82a413e099048823b771b140fe05f027eee36281fc0c205fa082700be05b01e00ec04001d0066ee362969818008002f00f806002d012808003e019008eee362955023c05e01f008003e01900774038b9b142fc08003f81b80bc03e01bf4038b9b142fc08003f81b80bc03e01df403901b00c90630223fc1e00e4070830415009f047c0017c0b80568294140040d9869425c0e403700f806002f014803b4a12e07202e80dc03e01800bc05200ed284001fe0f5072038419e0bebe02000fa06c02f816c0790007f83041760b00568280081a508003841bc0c905002474a10007f838419a0c1048e220d280b005155025c06e01b80c005e02d00f803b4a0ff07203841a00cf060dd00d282781200218003fc1f20e406782f8145a508003fc1c80cf06082cfa01c5caa814e09701b80a004f01f00c005e0290076942000ff07e83e41c80e104f81e00c10007f83901bc0d006782f8145fe0fd07803901c20cf06002b813c08fc004001b807c03701800bc05202000755409704a00d004101f00ec06e03001780a402200eddc5540d2833818009e04001b807c03001780a404000eaa814103700f806002f01480940400110075d00d2823c082021,0x1be81b5d1af91aca1a4a1a0e1981193818c7187e17e7176a16ea166a15b6157714dd142b13ad132d12bd125a12101185112210e3107310030f6c0ee20e570de60d820d430d040c930bdf0b5f0adf0a5f0a1609b3095c08de086007fc07a5074106ea0693066105ee05970558050104aa04030385032102a40227018000cc003f0000) else (0x1d0034a0fe07803901be0c105f02e41680a5051028013e099048823810807f038018409e03f010003bf81e0099038008003ffc0f005482640e0020fe078033813007001078024411e07f03800fff81e007001f00834a0e406082c41234e07f03c01a00ce056826412208103801b80bc00ee2e17e07f03c01dc0e1068033816e0a9053027412208103801b80bc03efe07802400e0020d2833c1820be04ff7039017c0b005782b414a08ed283d41c80e106f03401820a0b4c11002800c005202000e804401dfc0f007082bc15a09903800ffa01c5caa806e028013c07c02f014809404001d008d5408f81b807c02f01480940400110077170bf03f81ea0f007082f01600ad04c81c00dc05e01f00eff81e00be05802b414009904081c3f81e00e105782a013007001ff4038b95500dc05002780f805e0290100044011a5070830415e09f,0xa1508d20889084007f707ae07720735069005a8056c052f04cc046803f5039202eb026b01aa013a00d7003d0000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<918 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3680 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000004001001080000002421000258202401080010002000080008000000100004000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3681 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3681 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3681 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3681 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3681 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3681 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3681 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3681 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3681 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3681 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3681 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3681 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3681 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3681 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 22, refAt (896+i.val)<3681 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<918) : refAt i<3681 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_7 : i<448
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3681, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<918) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3681, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<918
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19182278064605fe0191820580646090a0191823e80646086a019181788064607ee0191815b80646055a019181828064609020191824580646091e0191817e8064608fe019182498064605f60191826d806460d7e0191809480646038e019180fb8064603fa019182798064604320191810a80646043a019181798064605ca0191823a8064608ee019183898064606760191816380646093e019181fe80646056a019180de806460d3a01918354806460076019180c88097e00da025f80418097e0a2e025f82eb8097e0b2a025f812d8097e04be06378167818de05aa0637821480fea07fb02f101fec04a407fb048301fec0f1c07fb03d501fec120407fb048b01fec123c07fb02fd01fec11fc07fb066701fec129407fb041901fec0c2407fb06bf01fec0b8407fb039501fec0b7c07fb032701fec109c07fb030701fec124407fb048d01fec122407fb048701fec127407fb048501fec11f407fb03f701fec0adc07fb043101fec14f407fb02ef01fec192c07fb066d01fec0fc407fb008301fec03a407fb003f01fec165407fb05b901fec0b5407fb013101fec0afc07fb05e102504071e090601c782188071e0df601c781708071e072a01c7821a8071e05e201c781828071e025201c781e38071e07aa01c782408071e091601c782478071e05fa01c7823f8071e0cce01c782528071e083201c781848071e0d7e01c7816f8071e064e01c782138071e060e01c782488071e091a01c782448071e090e01c7824e8071e093201c781ac8071e080201c780548071e0e3e01c781748071e089e01c7817f8071e090a01c7823e8071e07ee01c7834b8071e056e01c781568071e038e03fd817780ff60d3a03fd80f580ff6037a03fd81f680ff6058e03fd80c880ff6088e03fd828b80ff605e603fd812c80ff604aa03fd801d80ff605f203fd824a80ff60b7603fd806680ff601d205b480c8c120c032302e100c8c0e54032302df00c8c0c9c032303c700c8c0f540323066700c8c12940323041900c8c0c240323042700c8c0c1c0323049100c8c12340323048900c8c121c0323049d00c8c12140323047d00c8c12040323048b00c8c123c032302fd00c8c11fc0323043100c8c0d64032302a700c8c064407fb019301fec065407fb047901fec0bd407fb06a901fec125407fb005701fec18dc07fb00d9025640fb6090603ed821880fb6078e03ed81ea80fb6090203ed824580fb6091e03ed817e80fb608fe03ed824980fb605c203ed816f80fb6006e03ed824f80fb60df603ed81ca80fb6086a03ed817880fb6060a03ed809480fb60cce03ed825280fb6083203ed818480fb60d7e03ed821380fb6060e03ed824880fb6091a03ed824480fb6090e03ed805480fb60e3e03ed834b80fb6064e03ed824e80fb605d203ed822780fb605fe03ed820580fb6090a03ed823e80fb607ee03ed815b80fb6055a03ed838980fb6015603ed823a80fb602b206aa80e3c120c038f043100e3c1bec038f02e100e3c0e54038f043500e3c0bc4038f030500e3c04a4038f03c700e3c0f54038f048100e3c122c038f048f00e3c0bf4038f047f00e3c199c038f04a500e3c1064038f030900e3c1afc038f00a900e3c0c5c038f02df00e3c0c9c038f042700e3c0c1c038f049100e3c1234038f048900e3c121c038f049d00e3c1c7c038f02e900e3c113c038f02ff00e3c1214038f047d00e3c0fdc038f02b700e3c124c038f003900e3c127c038f066d00e3c01a4038f00e900e3c0564038f00ab00e3c0b1c038f064b00e3c1754038f05b900e3c0fc4038f001700e3c02ec038f02f900e3c08f405ed00ab8241802ae078e00ab81ea802ae0cce00ab8252802ae083200ab8184802ae084e00ab8183802ae092200ab8246802ae091200ab8243802ae015200ab834b802ae05c200ab81ca802ae05be00ab8193802ae093a00ab8174802ae089e00ab817f802ae081600ab8156802ae0df600ab8182802ae090200ab8245802ae091e00ab817e802ae08fe00ab8218802ae06b200ab820f802ae0e2600ab816e802ae08ea00ab8359802ae0d6a00ab8171802ae05ca00ab817a802ae038e02f28054c1bec015303050054c120c015304310054c0b84015303950054c1c640153071f0054c1c84015302bd0054c1c8c015303fd0054c1c5c015302eb0054c02ac015300a901f6c0bc407db02f301f6c0fb40dad03fd839080ff6057a03fd824180ff6086203fd837d80ff60e3203fd838f80ff605c203fd81ac80ff6078e03fd81fe81c9607be0725818281c96072a0725816f81c96064e072581ea81c960cce0725825281c9608320725818481c96084e0725818381c9609220725824681c9609120725824381c96093a0725824281c9608fa0725817d81c960e4a0727839381ca60a7a0729839481cae05d6072b839681cae0bea072b817881cae05fe072b805281cae084a072b817a81cae0e56072f80f3815920e5b07250396c1ca40e5b02eb0396c120c0e5b03c70396c10c40e5b02e10396c0e540e5b07270396c14f40e5b03750396c1c640e5b03590396c1bec0e5b03fd0396c1c7c0e5b03050396c1c840e5b07230396c18940e5b02bd0396c1c540e5b070f0396c087c0e5b01b70396c07040e5b01c30396c07b40e5b03cd0396c15440e5b03b90396c0d7c0e5b01710396c0de40e5b03d70396c0f3c0e5b04710396c151c0e5b03d30396c089c0e5b01970396c139c0895021f82418087e05c2021f81e38087e072a021f829e8087e0e3e021f838a8087e06b2021f81fe8087e0c32021f83128087e07be021f82b28087e0a12021f80ec8087e06f6021f81c18087e06fe021f81e98087e0aa2021f81b58087e075a021f80c08087e0372021f81e78087e080e021f82a38087e079a021f810f81cb60d62072d81dc8140a0e5707210395c0af40e5704830395c0b840e5703950395c0d640e5703c70395c1bec0e5707190395c0ff40e5703050395c1c8c0e5707250395c1ca40e5702eb0395c18640e5706670395c12940e5702fb0395c10c40e55) (ReplayFast.packedGroup 3 0x1338179804ce05ca0133830d804ce08ea0133823b804ce05ee01338389804ce067601338314804ce04660133824f804ce05f201338371804ce038e01338177804ce0d3a013381f1804ce0d520133801d804ce010601338328804ce0b2a01338167804ce023e0133816a804ce0266025f81808097e092e025f8122810a2038f03f700e3c19b4038f001700e3c01a40ba9019180548064609060191817080646072a0191816f80646064e019181e38064607aa0191833380646094a0191820c8064606120191821380646060e0191824880646091a0191824480646090e0191824e8064609320191818c8064606260191818b8064606b2019182008064608620191837d806460e3e0191834b8064605d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x133818c804ce06260133818b804ce08620133837d804ce0e3e0133834b804ce05d201338227804ce05fe01338205804ce090a0133823e804ce086a01338178804ce07ee0133815b804ce055a01338182804ce090201338245804ce091e0133817e804ce08fe01338249804ce03220133838b804ce03ee013380fe804ce09e60133810c804ce043a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x133816f804ce064e013381e3804ce07aa01338333804ce094a0133820c804ce061201338213804ce060e01338248804ce091a01338244804ce090e0133824e804ce0932) (ReplayFast.packedGroup 0 0x1338054804ce090601338170804ce072a))))))
def a0 : List (Nat × Nat) := [(84,0x7f03c00e0020), (85,0x1c5c2fc0fe078034017c09003801b80bc03e), (153,0x1fc0f005882600e003e), (227,0x3a01c5caa806e028013407c03001780b4022008), (271,0xf0072038019c0c105f02f015e0a804f826412208e), (502,0xfe078034017c0b1038013c07c029)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb0055c1b94015702dd0284401260152004981568012609060049837d8012607be004981828012605c2004981ca8012605be0049819380126078e004981ea801260cce004982528012608320049818480126084e00498183801260922004982468012609120049824380126093a0049821880126086a0049838f8012605e200498174801260d2e004982278012605fe0049809980126009200ab815e802ae014a00ab8053802ae05ea00ab8179802ae03a200ab80c3802ae079200ab837f802ae08ea00ab829e802ae086e06ac8024c02a4009304830024c0b84009303950024c0b7c009303270024c0f1c009303d50024c199c009304a50024c1064009303090024c109c009303070024c12440093048d0024c1224009304870024c1274009301330024c0dd40093049b0024c0c8c009303210024c0c74009304310024c1bec0093071f0024c1a5c009302e90024c113c009302ff0024c102c009304850024c11f4009304350024c0bc4009303f70024c0adc009302ad0024c0c14009304810024c122c0093048f0024c0bf40093047f0024c124c009300490055c1c5c015701f70055c13cc015702150055c0874015702f50055c0b940157061b0055c11dc015702f70055c0cec015706290055c127c015706e30055c02ac01cb069d0072c1aa401cb000b0072c01a40ba900ab8241802ae0cce00ab8252802ae086200ab81e3802ae07aa00ab8240802ae091600ab8247802ae05fa00ab823f802ae092600ab816f802ae067600ab824f802ae0dc600ab8170802ae072a00ab8193802ae083200ab8184802ae084e00ab8183802ae092200ab8246802ae091200ab8243802ae093a00ab8242802ae08fa00ab8029802ae0cda00ab80558039600de00e5804c803960b7a00e582d78039605a200e580a58039605b200e5819a80396060600e5824a8039604a6051c8024c02a4009304830024c0b84009303950024c0b7c009303270024c0f1c009303d50024c199c009304a50024c1064009303090024c109c009303070024c12440093048d0024c1224009304870024c1274009301330024c0dd40093049b0024c0c8c009303210024c0c74009304310024c1bec0093071f0024c1a5c009302e90024c113c009302ff0024c102c009304850024c11f4009304350024c0bc4009303f70024c0adc009302ad0024c0c14009304810024c122c0093048f0024c0bf40093047f0024c0d64009302fb0024c1afc009301290024c012401cb01f70072c13cc01cb02190072c085401cb021d0072c0bd401cb02e50072c11d401cb04770072c1c4c01cb02c70072c02ac01cb069d0072c1aa401cb00690072c18cc01cb029d0072c000401cb000b0072c11ec01cb02f70072c061401cb024b0293402ae090600ab8218802ae078e00ab81ea802ae090200ab8245802ae091e00ab817e802ae08fe00ab8249802ae05be00ab819d802ae093e00ab8170802ae072a00ab8193802ae0cce00ab8252802ae083200ab8184802ae084e00ab8183802ae092200ab8246802ae091200ab8243802ae093a00ab8242802ae08fa00ab8029802ae0cda00ab8037802ae013200ab80ac802ae0b7a00ab82d7802ae0dea00ab8168802ae029a00ab816c802ae028e00ab8181802ae092a00ab812981472009304830024c10c4009306fb0024c0b84009303950024c10d4009302f10024c0c14009302fb0024c04a4009303c70024c0f54009304810024c122c0093048f0024c0bf40093047f0024c199c009304a50024c1064009303090024c1afc009302df0024c0c9c009304270024c0c1c009304910024c1234009304890024c121c0093049d0024c04cc009303750024c126c009300a90024c1c7c009302e90024c113c009302ff0024c12140093047d0024c0fdc009302b70024c124c009300ab0024c0b1c009301910024c0ad40093069d0024c00dc0093049f0024c012401cb00690072c03a401cb06330072c16d401cb00010072c002c01cb03f10072c0bdc01cb00d10072c08f405f1004982428012608fa004981fb801260d22004982dd8012601ca00498024818ca032302fb00c8c02ac032302c700c8c120c032303c700c8c0f540323066700c8c12940323041900c8c0c240323042700c8c0c1c0323049100c8c12340323048900c8c121c032300a900c8c10c4032306fb00c8c1c7c0323069700c8c0b840323039500c8c0d64032302ad00c8c0b7c0323032700c8c1274032302e900c8c113c032302ff00c8c102c0323061900c8c10d4032302f100c8c0c140323012900c8c12040323048b00c8c123c032302fd00c8c11fc032306bf00c8c04cc0323037500c8c126c0323032100c8c12140323047d00c8c0fdc032302b700c8c124c0323053d00c8c0bbc032301d300c8c00e40323049f00c8c19b40323006900c8c03a4032305d500c8c16d4032305b900c8c18c40323047b00c8c0fc40323036300c8c036c032305e700c8c19ec032300b9017b402ae090600ab8218802ae0df600ab8170802ae072a00ab821a802ae05e200ab8182802ae025200ab81e3802ae07aa00ab8240802ae091600ab8247802ae05fa00ab823f802ae0cce00ab8252802ae083200ab8184802ae0d7e00ab816f802ae064e00ab8213802ae060e00ab8248802ae091a00ab8244802ae090e00ab824e802ae090a00ab823e802ae0e3e00ab8174802ae07ee00ab815b802ae092600ab81f6802ae0d3a00ab801c802ae093e00ab80558064602b2066c8099c120c026703c70099c0f54026706670099c1294026704190099c0c24026704270099c0c1c026704910099c1234026704890099c121c026700a90099c10c4026706fb0099c1c7c026706970099c0b84026703950099c0b7c026703270099c1274026702e90099c113c026702ff0099c102c026704350099c0bc4026702ad0099c0c14026703590099c1004026704990099c04cc032302bd00c8c0294032300a700c8c1864032302f500c8c0bcc032301e900c8c064c0323052f00c8c111c0323036300c8c0da4079d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3d50055c199c015704a50055c1064015703090055c109c015703070055c12440157048d0055c1224015704870055c1274015702fb0055c0394015702ff0055c113c015702e90055c10ec015702eb0055c1074015700490055c1bec015706cb0055c14f4015707150055c0b4c015704810055c122c0157048f0055c0bf40157047f0055c124c015706ef0055c00dc0157049f0055c0ab4015706250055c0b1c015703050055c1afc015703df0055c1004015704990055c05f4015701eb0055c02ac0267031b0099c1544026705650099c14240267015f0099c05d4026704df0099c0764026702dd0099c167c026704710099c151c0267035d0099c0d7c026704ff0099c0b2c0267026f0099c0f4c026703cd0099c112c02670195026840396060a00e5824180396078e00e581ea80396090200e5824580396091e00e5817e8039608fe00e5833380396094a00e5820c80396061200e5835f80396009200e5805480396055a00e5837d8039607be00e5821380396060e00e5824880396091a00e5824480396090e00e5824980396086200e5817080396072a00e581ac8039605be00e583808039605d600e5834b803960dde00e581e280396056200e5801b803960c4a00e5829e80396093e00e58367803960d8600e580ae80396015600e58221803960e0e00e58359803960d6a00e5817a8039605e600e580f38039603a205648055c0124015700a90055c0ab4015704830055c1bec015703df0055c0c140157) (ReplayFast.packedGroup 1 0x55c120c015702e10055c10c4015703590055c0e54015700a90055c0b7c015703270055c0f1c0157))))
def a1 : List (Nat × Nat) := [(36,0x7f03c0162070), (85,0x7f03c019c0be05782600e003e), (114,0x7f03c01c20be05781c009e03e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f3003fc1ad400ff0157003fc056400ff0441003fc19b400ff007f0099c01740b6100e580498039605f600e5818280396015600e5817880396025200e582418039605c200e581ca8039605be00e5819380396078e00e581ea803960cce00e5825280396083200e5818480396084e00e5818380396092200e5824680396091200e5824380396093a00e582428039608fa00e5821280396090200e5824580396091e00e5817e8039608fe00e5835f80396009200e5805480396055a00e5837d8039607be00e5824980396086200e58072804ce056a01338383804ce0d3a0133801b804ce00ee0133824f804ce0dda013380f3804ce0aca01338284804ce03a20133821b804ce05e60133823a804ce0d6a013380ac81aaa01cb00930072c0dd401cb02fb0072c0c1401cb00ab0072c0bc401cb01290072c120c01cb02e10072c0e5401cb02df0072c0c9c01cb03c70072c0f5401cb06670072c129401cb04190072c0c2401cb04270072c0c1c01cb04910072c123401cb04890072c121c01cb049d0072c121401cb047d0072c109401cb04810072c122c01cb048f0072c0bf401cb047f0072c1afc01cb00490072c02a401cb02ad0072c1bec01cb03df0072c124c01cb04310072c14f401cb02ef0072c074c01cb00390072c01cc01cb05650072c158c01cb06fd0072c127c01cb066d0072c0b7401cb02990072c11d401cb01590072c15c401cb06b50072c0f2405e50093817d8024e060a009380558024e05e2009380948024e0906009381708024e072a0093816f8024e064e009381e38024e07aa009383338024e094a0093820c8024e0612009382138024e060e009382488024e091a009382448024e090e0093824e8024e090a0093823e8024e084a009382408024e0916009382478024e05fa0093823f8024e0d7e009380248024e0152009381568024e0df6009381ef8024e0926009382188024e06b2009382008024e0932009381898024e01ca009381748024e0bea009381758024e02660093815a8024e07c6009380f58024e0d3a009382b28024e0a120093801b8024e03b20093816e8024e086e0093824f8024e09f60093823a8024e05c6009381e48024e05ea009383768024e0d66009380228024e02ae009380ac8024e0b620093804981102026704830099c0b84026703950099c0d64026700e50099c0ba4026705f50099c0bac026702df0099c0c9c026703c70099c0f54026706670099c1294026704190099c0c24026704270099c0c1c026704910099c1234026704890099c121c0267049d0099c1264026704010099c0bec026703050099c02ac026702f10099c04a4026704850099c11f4026704250099c12040267048b0099c123c026702fd0099c11fc026706bf0099c0124026700a90099c0ab4026706fb0099c124c026704310099c14f4026702ef0099c1b34026700390099c127c0267013300c8c07a40323039300c8c0e3c032302f500c8c1acc0323015d00c8c1b140323062500c8c15b40323058d00c8c05cc032303cf00c8c0bdc0323047100c8c0dcc0323063d00c8c150405f101338241804ce0862013381e3804ce07aa01338240804ce091601338247804ce05fa0133823f804ce092601338170804ce05be01338177804ce00720133824f804ce06b201338200804ce060a01338024804ce0df6013381ca804ce0a7a01338366804ce01ca01338174804ce0bea01338175804ce015201338193804ce0cce01338252804ce083201338184804ce084e01338183804ce092201338246804ce091201338243804ce093a0133824c804ce063201338189804ce05f601338055804ce05e201338094804ce090a0133823e804ce084a0133835f804ce055a013381ef804ce0aca01338284804ce03b2013380e7804ce03620133814c804ce060201338179804ce06060133835a804ce025e013380ac804ce02b601338362804ce0b2a01338336804ce0ada013382c7804ce00820133802e804ce00c6013380bf804ce08f201338250804ce0cf60133817c804ce01a2013381d9804ce028204c68072c120c01cb02e10072c0d6401cb03c70072c100401cb02fb0072c0c1401cb00ab0072c0bc401cb01290072c0e5401cb02df0072c0c9c01cb03d50072c199c01cb04a50072c106401cb03090072c109c01cb03070072c124401cb048d0072c122401cb04870072c127401cb04850072c11f401cb04250072c120401cb048b0072c123c01cb02fd0072c11fc01cb06bf0072c012401cb00a90072c0ab401cb06fb0072c0f7c01cb04310072c0394026702b50099c0f8c026701eb0099c1a74026705650099c1424026700770099c0764026702dd0099c10dc026706ed0099c13ec026703c9023a4039605f600e5818280396015600e5817880396025200e582418039605c200e581ca8039605be00e5819380396078e00e581ea803960cce00e5825280396083200e5818480396084e00e5818380396092200e5824680396091200e5824380396093a00e582428039608fa00e5821280396090200e5824580396091e00e5817e8039608fe00e5835f80396009200e5805480396055a00e5837d8039607be00e5824980396086200e5829e8039605de00e5836680396007200e5803980396093e00e583368039602b200e58359803960d6a00e5817a8039605e600e580f480396039e05648055c0bec015700490055c02a4015702ad0055c1bec015704830055c0b84015703950055c0b7c015703270055c0f1c015703d50055c199c015704a50055c1064015703090055c109c015703070055c12440157048d0055c1224015704870055c1274015704310055c0d64015700e50055c0bfc0157043b0055c113c015702eb0055c0ba40157041d0055c1b2c015706250055c14f4015707150055c02ac026703750099c087c026701b70099c0704026701c30099c07b4026703cd0099c1544026703b90099c0d7c026701710099c0de4026703d70099c0f3c026704710099c151c026703e70099c089c026701970099c139c0895) (ReplayFast.packedGroup 3 0x133831e80be200ff0483003fc0b8400ff0395003fc0d6400ff00e5003fc0ba400ff05f5003fc0bac00ff00a9003fc0b7c00ff0327003fc0f1c00ff03d5003fc199c00ff04a5003fc106400ff0309003fc109c00ff0307003fc124400ff048d003fc122400ff0487003fc127400ff0093003fc0dd400ff049b003fc0c7400ff02fb003fc0c1400ff00ab003fc0bc400ff0129003fc121400ff047d003fc109400ff0481003fc122c00ff048f003fc0bf400ff047f003fc1afc00ff0049003fc0ab400ff06fb003fc0f7c00ff0493003fc10c400ff053d003fc0bbc00ff01d3003fc00e400ff0565003fc158c00ff06fd003fc127c00ff02dd003fc0a6400ff0475003fc15c400ff02e3003fc0f2400ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1338252804ce083201338184804ce084e01338183804ce092201338246804ce056a0133834e804ce006e0133824f804ce060a0133817d804ce0d7e01338024804ce015201338156804ce0df6013381ca804ce06b201338193804ce03a2013381bf804ce05e60133835a804ce02ba01338361804ce0c4a0133831a804ce0ada0133817b804ce0302) (ReplayFast.packedGroup 1 0x4ce090601338218804ce078e013381ea804ce090201338245804ce091e0133817e804ce08fe01338249804ce05c20133816f804ce0cce))))
def a2 : List (Nat × Nat) := [(63,0x7f03c01c20ce05f02b00e003e), (73,0x7f03c01c20ce05f02600e003e), (85,0x3f81e00ce05f02bc0e003e), (114,0x7f03c01c20ce05f01c007c011), (153,0x1fc0f007083381720ad04c824410007003700f803e00e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3df0049c0d64012704010049c1264012703170049c0c4c012703190049c024c015702ef0055c1a74015703e30055c07ac015700770055c00ec0157050b0055c1aa4015704fb0055c01b4015700830055c03a40157027f0055c175c015705950055c16d4015705210055c0cfc015702590055c19ec015700cf017c4024e058e009381788024e0906009381708024e072a0093816f8024e064e009381e38024e07aa009383338024e094a0093820c8024e0612009382138024e060e009382488024e091a009382448024e090e0093824e8024e090a0093823e8024e087e009380398024e0cda009383258024e038e009380748024e07e20093817c8024e0b720093811e8024e017602f6803fc012400ff00a9003fc0ab400ff06fb003fc120c00ff02e1003fc0e5400ff02df003fc0c9c00ff03c7003fc0f5400ff0667003fc129400ff0419003fc0c2400ff0427003fc0c1c00ff0491003fc123400ff0489003fc121c00ff049d003fc10c400ff0359003fc01fc012707170049c0bac012706970049c10ec012704230049c0bfc0127023b0312401fe0092007f8054801fe055a007f8241801fe0df6007f81ef801fe060a007f8170801fe072a007f816f801fe064e007f81e3801fe07aa007f8333801fe094a007f820c801fe0612007f8213801fe060e007f8248801fe091a007f8244801fe090e007f824e801fe090a007f823e801fe0902007f8245801fe091e007f817e801fe08fe007f8249801fe0862007f81ac801fe05f6007f835f801fe0156007f8178801fe084a007f8094801fe00fe0093817f8024e0876009382278024e05d6009381748024e083a009383128024e058e009380498039601ca012b815a804ae0e0e012b834e804ae006e012b824f804ae0256018382b28060e03ce018380e08060e05ea018382a88060e0d66018380b88060e02d6018380ae8060e05ee0183823d8060e017605b88095c120c025704310095c0f1c025703d50095c12040257048b0095c123c025702fd0095c11fc025704930095c0b84025702df0095c199c025704a50095c1064025703090095c109c025703070095c12440257048d0095c0394025702b50095c1a74025700370095c127c025700930095c02a4025702ad0095c0124025707070095c0e54025703270095c1224025704870095c12740257007f0095c0bfc0257044f0095c0ba4025703590095c10ec025702eb0095c1074025706250095c0b1c025706190095c0bec025703050095c02ac025702f10095c04a4025704850095c11f4025704250095c1afc025706fb0095c0dec025701d10095c0dfc025703d30095c0bcc025705510095c0dac025703ad0095c1ad4025704790095c12540257015d0095c03640b6900e5804980396090600e5817080396086200e5805480396072a00e5816f80396064e00e581e38039607aa00e5833380396094a00e5820c80396061200e5821380396060e00e5824880396091a00e5824480396090e00e5824e8039600fe00e5817f80396089e00e5817480396055a00e581ac80396009200e5821d8039605d600e5820e803960c4a00e581638039605f600e5818280396015600e5817880396025200e582428039608fa00e5821280396090200e5824580396091e00e5817e8039608fe00e5835f803960df600e581ef80396092600e5829e8039605de00e580e98039602de00e5836080396007200e582b2803960ac600e582a88039605e600e5824f8039603e200e5816e80396030600e5835a8039609fe00e58237803960a8e00e580ae80396049e00e58135803960b7200e5815f8156a012704830049c0b84012704310049c02a4012703950049c0b7c012703270049c0f1c012703d50049c199c012704a50049c1064012703090049c109c012703070049c12440127048d0049c1224012704870049c12740127007f0049c0bfc0127044f0049c0ba4012702ad0049c0d64012700490049c10ec012702eb0049c1074012706250049c1bec012703df0049c1004012700930072c0f8c01cb017d0072c07ac01cb05510072c159401cb05090072c05d401cb04df0072c076401cb04710072c151c01cb03570072c0d7401cb04ff0072c09bc01cb025d0072c112c01cb03d30072c155401cb03c30072c0ebc09c9009382418024e05c2009381ac8024e078e009382008024e0862009380548024e072a0093816f8024e064e009381ea8024e0cce009382528024e0832009381848024e084e009381838024e0922009382468024e0912009382438024e093a0093803f8024e05fe009382278024e05d2009381568024e00920093821d8024e05d60093820e8024e0c4a009381638024e05f6009381828024e0156009381788024e0252009382428024e08fa009382128024e0902009382458024e091e0093817e8024e08fe0093835f8024e0df6009381ef8024e09260093829e8024e05de009383668024e0d920093801c8024e0aca0093824f8024e03d2009381c38024e071e009383638024e05ea009381e98024e0b22009383598024e031e0093823d8024e02ba0093824b8024e018605b8803fc0bec00ff0305003fc02ac00ff02f1003fc04a400ff0483003fc0b8400ff0395003fc0b7c00ff0327003fc0f1c00ff03d5003fc199c00ff04a5003fc106400ff0309003fc109c00ff0307003fc124400ff048d003fc122400ff0487003fc127400ff0485003fc11f400ff0425003fc120400ff048b003fc123c00ff02fd003fc11fc00ff06bf003fc012400ff00a9003fc0ab400ff06fb003fc0f7c00ff0493003fc10c400ff0359003fc024c00ff0375003fc126c00ff031d003fc039400ff02e9003fc17d400ff02eb003fc01fc025702b50095c1c1c0257069d0095c00dc0257049f0095c04cc025705650095c158c025701e70095c0a6c025702f50095c1bb4025703010095c1acc0257004f0095c0114025701570095c0564025704410095c16c4025700570095c0164025703f10095c128c0257067b0095c0c3c025703b30095c04ac0981) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xab8252802ae083200ab8184802ae084e00ab8183802ae092200ab8246802ae091200ab8243802ae093a00ab8049802ae06ea00ab824d802ae064600ab8190802ae063a00ab8218802ae090200ab8245802ae091e00ab817e802ae08fe00ab8249802ae0df600ab803f802ae0d2e00ab8279802ae05ca00ab823b802ae067600ab824f802ae055a00ab8174802ae089e00ab817f802ae081600ab823a802ae0e2600ab8163802ae086e00ab8182802ae040200ab8178802ae025200ab80fb802ae05ea00ab8242802ae08fa00ab821f802ae0d7e00ab8024802ae07be00ab829e802ae05de00ab80e9802ae00e600ab8029802ae0a1600ab8336802ae0ae200ab8037802ae013200ab8074802ae051a00ab82de802ae0b5e00ab82dc802ae0a4200ab81a6802ae044600ab833d802ae017202f68049c120c012704310049c0f1c012703d50049c12040127048b0049c123c012702fd0049c11fc012704930049c0b7c012706fb0049c01fc012706670049c1294012704190049c0c24012704270049c0c1c012704910049c1234012704890049c121c012700a90049c1a5c012704f30049c0b94012704770049c0cec0127049f0049c0ab4012702e10049c0e54012703270049c1274012702e90049c113c012702ff0049c102c012704750049c1c4c012702c70049c10dc012703050049c0804012702f10049c04a4012701fd0049c0bcc012701f70049c12140127047d0049c10fc012706bf0049c01240127) (ReplayFast.packedGroup 1 0x2ae015200ab8241802ae05c200ab81ca802ae05be00ab8193802ae078e00ab81ea802ae0cce))))
def a3 : List (Nat × Nat) := [(63,0xfe07802f80e003e), (73,0x3f81e009804801c009e03e), (85,0x3f81e00ac04801c009e03e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e10066c0b7c019b04190066c0c24019b04270066c0c1c019b04910066c1234019b02b50066c1a74019b00370066c127c019b06cf0066c0d64019b04010066c1bec019b01eb0066c05f4019b00a90066c0e54019b03270066c1224019b04870066c1274019b04990066c0c4c019b03170066c1afc019b00490066c0ab4019b04850066c11f4019b06250066c1634019b03cf0066c11ec019b036f0066c0dc4019b003d0066c145c019b05550066c096c019b02590066c0954019b04f70066c0be4019b04950066c0ecc019b00cd0072c128401cb00c50072c12a40b6d00ab8241802ae0cce00ab8252802ae060a00ab8218802ae078e00ab81ea802ae090200ab8245802ae091e00ab817e802ae08fe00ab8249802ae05c200ab816f802ae083200ab8184802ae084e00ab8183802ae092200ab8246802ae056a00ab834e802ae006e00ab824f802ae0d9e00ab81ac802ae080200ab8000802ae02fa00ab81f1802ae015200ab81ca802ae064e00ab8244802ae090e00ab824e802ae093200ab8189802ae0d7e00ab803f802ae009200ab8156802ae0df600ab8242802ae08fa00ab8100802ae03ea00ab81e2802ae0c1200ab8175802ae05ea00ab82a8802ae048200ab8361802ae09be00ab8073802ae06ae00ab8220802ae005a04788049c120c012702e10049c0d64012703c70049c1004012702fb0049c0004012703050049c0f54012704810049c122c0127048f0049c0bf40127047f0049c199c012704a50049c1064012703090049c1afc0127007f0049c1bec012703950049c0b7c012703270049c109c012703070049c12440127048d0049c1224012704870049c1274012704850049c11f4012704930049c10c40127053d0049c0bbc012702b10049c00e4012706f70049c1bbc0127049f0049c0bc4012704250049c024c015702170055c078c015701ef0055c0e4c0157038f0055c0bd4015703030055c014c015701430055c02ac01cb023f0072c090401cb02f90072c0bdc01cb01270072c18f401cb00e90072c057401cb05b10072c16cc01cb03490072c128401cb067b0072c0ecc01cb00cf0264402ae05ea00ab8241802ae05c200ab81ca802ae05be00ab8193802ae078e00ab81ea802ae0cce00ab8252802ae083200ab8184802ae084e00ab8183802ae092200ab8246802ae091200ab8243802ae093a00ab8242802ae08fa00ab817d802ae000200ab8158802ae0dde00ab8178802ae084a00ab826d802ae0dee00ab8150802ae060a00ab8240802ae091600ab8247802ae05fa00ab823f802ae0d7e00ab803f802ae009200ab8054802ae055a00ab8218802ae0c0200ab82b6802ae07b600ab828c802ae0a1a00ab80d5802ae02e600ab8203802ae075600ab817b802ae08e200ab82a0802ae05f200ab831e802ae02ba00ab838d81aca012704830049c0b84012703950049c0b7c012703270049c0f1c012703d50049c199c012704a50049c1064012703090049c109c012703070049c12440127048d0049c1224012704870049c1274012704850049c11f4012702fb0049c0004012704310049c14f4012702b10049c1bbc012702f10049c1094012706f70049c02a4012704990049c0c64012703130049c0d64012704010049c0c14012704810049c122c0127048f0049c0bf40127047f0049c1afc0127007f0049c0124012702ad0049c1bec012700930055c086c015701cb0055c06cc015701d50055c06c4015702f30055c0c04015700ab0072c08fc01cb02410072c0be401cb02f70072c18f401cb012f0072c120c01cb04310072c0f1c01cb03d50072c120401cb048b0072c123c01cb02fd0072c11fc01cb04930072c0b8401cb02df0072c0bbc01cb00390072c127c01cb06670072c129401cb015d0072c03ac01cb06b50072c16cc01cb05950072c058c01cb02d90072c010401cb03030072c128401cb025b0072c0ecc01cb0537028e402ae05c200ab81ac802ae078e00ab8200802ae072a00ab8312802ae0ada00ab82c7802ae02fe00ab81c8802ae079e00ab8237802ae0a4600ab81ed802ae06ce00ab82ab813b2012704830049c0b84012703950049c0b7c012703270049c0f1c012703d50049c199c012704a50049c1064012703090049c109c012703070049c12440127048d0049c1224012704870049c1274012704850049c11f4012700010049c10c40127053d0049c0ac4012706ef0049c0bc4012704250049c12040127048b0049c123c012702fd0049c11fc012704930049c0bbc012700390049c127c012706f70049c02a4012704990049c0c640127031b0049c0c4c012703590049c1004012703050049c1afc0127007f0049c0124012702ad0049c1bec012703df0049c142c012702dd0049c10dc0127029b0049c11d4012703010049c0b94012704f30049c0bac012700930055c0bd4015701f30055c0bcc015706b50055c04bc015701610055c056c015705d10055c1654015702cf0055c0abc0157003f0055c14a40157016d023d4024e0832009381848024e0d66009380ab8024e0882009381538024e005a009380178024e08f20093824a8024e02ee0093812a8145a000303050000c120c000303c70000c0f54000304810000c122c0003048f0000c0bf40003047f0000c199c000304a50000c1064000303090000c1afc0003007f0000c0124000300a90000c0ab4000306fb0000c0b84000303950000c0b7c000303270000c109c000303070000c12440003048d0000c1224000304870000c1274000304850000c11f4000304930000c10c4000303590000c0ba4000306970000c113c0003043f0000c07dc000302010000c13cc000302ff0000c0bd4000302f10000c0b940003040b0000c04a4000304750000c11dc000307130000c0cec000302c70000c127c000300930000c0dd40003049b0000c0c84000300ab0000c0ad40003069d0000c01dc000306a90000c01a4000301590000c1754000307090000c0a74000300010072c084c01cb01ed0072c11ec01cb03fb0072c06140871) (ReplayFast.packedGroup 3 0x49002dc0ab400b703df002dc121400b7047d002dc02ac00b702f1002dc033400b7023f002dc090400b702f9002dc0bdc00b7063d002dc03a400b7015d002dc03ac00b700e5002dc162c00b702f3002dc00ec00b7063f002dc16c400b70595002dc0fc400b7005b0095c04c40cf500e5803f80396015200e58156803960df600e5818280396090600e581e38039607aa00e5824080396091600e582478039605fa00e5823f803960cce00e5825280396086200e5816e80396086e00e58130803960d6600e5823a803960a2e00e5817a8039603ba02e48066c120c019b06670066c1294019b03050066c10c4019b03c70066c0f54019b04810066c122c019b048f0066c0bf4019b047f0066c124c019b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x493002dc0b8400b702df002dc106400b70309002dc109c00b70307002dc124400b7048d002dc024c00b702b5002dc1a7400b70037002dc127c00b706cf002dc0d6400b70401002dc1bec00b701eb002dc000400b7017d002dc02a400b70395002dc0c9c00b70489002dc121c00b7049d002dc126400b70319002dc0c4c00b70317002dc1afc00b7) (ReplayFast.packedGroup 1 0x2dc120c00b70667002dc129400b70305002dc0bec00b70431002dc0f1c00b703d5002dc120400b7048b002dc123c00b702fd002dc11fc00b7))))
def a4 : List (Nat × Nat) := [(0,0x1fc0f004801c009e03e), (45,0x7f03c01c20ce04c01c007c00e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb0061c1554018705410061c16dc0187026d0061c0944018704a30061c035c092900c182418030605c200c181ac80306072a00c1817d80306000200c1821880306015200c1815680306078e00c18024803060c4a00c1820e8030605d600c181ea80306090200c1824580306091e00c1817e8030608fe00c182498030605be00c1833380306094a00c1820c80306061200c1821380306060e00c1824880306091a00c1802180306056a00c1834e80306006e00c1824f80306015600c1826d8030605e200c1802d803060df600c1803f80306012600c18182803060d7e00c181ef803060a1600c182c58030603ae00c181c18030606fe00c180998030605e600c18180803060a4600c1828f803060ada00c182c7803060e3a00c1801d80306025e00c181d180306037200c180e280306030200c180748030602ba00c182d98030609c200c182d88030605b200c181aa803060afa04a28021c02ac008702f10021c02a4008704830021c0b84008703950021c0b7c008703270021c0f1c008703d50021c199c008704a50021c1064008703090021c109c008703070021c12440087048d0021c1224008704870021c12740087005b0021c0dd40087049b0021c0c8c008703210021c0c74008703250021c1bec0087007f0021c0bec008700930021c0004008703050021c12040087048b0021c123c008702fd0021c11fc008706bf0021c0124008702ad0021c0f7c008704850021c11f4008704930021c10c40087053d0021c0bbc008701d30021c00e40087049f0021c03040087050b0021c078c008702f50021c014c008700c30021c0b1c0087023f0021c0904008702f90021c0bdc0087063d0021c03c4008700e90021c03b40087066d0021c16c4008705af0021c018c008701450021c16740087067b0021c03440087004301f84030e05de00c381788030e0df600c382418030e07be00c380248030e015200c381568030e078e00c382188030e05c200c381ca8030e0a7a00c380e98030e0a1600c380f18030e05ea00c380298030e06ea00c382b88030e07aa00c382408030e091600c382478030e05fa00c3823f8030e092600c3816f8030e007200c3824f8030e02de00c381938030e0cce00c382528030e083200c381848030e084e00c381838030e092200c382468030e091200c382438030e093a00c3824d8030e064200c3818e8030e012600c381828030e090a00c3823e8030e06b200c382308030e0b1e00c382178030e0cc600c382868030e079e00c3823c8030e04ae00c380d28030e031600c381ed8030e0a5200c382f38030e087200c382038030e0a8a00c382388030e075600c381d98030e0aba00c382518030e05a200c3806d8030e028a04ca8060c0bec018300010060c016c018304830060c0f1c018304310060c0b84018303950060c14f40183016f0060c1bec018301d30060c02ac018302f10060c02a4018302df0060c0c9c018303d50060c199c018304a50060c1064018303090060c109c018303070060c12440183048d0060c1224018304870060c1274018303750060c126c0183031d0060c01fc018300930060c0c14018304810060c122c0183048f0060c0bf40183047f0060c1afc018302ad0060c10dc018304750060c0b94018304f30060c0bac018300c10061c098c018706c30061c149c018700e70061c0a8c088100c1837d80306053200c1818180306053600c1824180306086200c181e38030607aa00c1824080306091600c182478030605fa00c1823f80306092600c181708030605be00c1817780306007200c1824f80306072a00c1829e8030602de00c180e980306015200c18193803060cce00c1825280306083200c1818480306084e00c1818380306092200c1824680306091200c1824380306093a00c181ba80306093600c1819080306063a00c1802480306055a00c1818280306090a00c1823e8030606b200c18312803060b1e00c181e78030608f200c181b18030606ca00c1802a803060bce00c18294803060a8a00c181d980306094600c180a08030601b600c180918132a015700a90055c120c015702e10055c0e54015702df0055c0c9c015703c70055c0f54015706670055c1294015704190055c0c24015704270055c0c1c015704910055c1234015704890055c121c0157049d0055c016c015703750055c126c0157031d0055c1bec0157007f0055c0bec015700930055c0004015703050055c12040157048b0055c123c015702fd0055c11fc015706bf0055c0124015702ad0055c12140157047d0055c124c015704310055c0d64015702010055c1354015701f50055c1bbc015703c50055c07ec015702eb0055c0b94015702f50055c0ac4015700370055c1894015702f30055c1b0c015704750055c14f40157049f0055c039c0157015d0055c1104015707090055c008c015701c10055c11ec0157016b02a84016e0df6005b803f8016e05f6005b80498016e0002005b81828016e0906005b81e38016e07aa005b82408016e0916005b82478016e05fa005b823f8016e0cce005b82528016e0832005b81848016e0d7e005b80248016e0152005b81568016e05c2005b81ca8016e05be005b81938016e084e005b81838016e0922005b82468016e0912005b82438016e093a005b82428016e08fa005b82498016e0862005b81ac8016e0932005b818d8016e00b600ab817f802ae087600ab8175802ae083a00ab8100802ae03fa00ab8279802ae0c4a00ab8178802ae05e600ab8172802ae058e00ab8094802ae08ee00ab836a802ae067600ab824f802ae0d6a00ab80af802ae02ba00ab82cf802ae0b7200ab82da802ae065e00ab824a802ae072e00ab824b802ae018600ab8060802ae07e200ab806d819ea012704830049c0b84012703950049c0b7c012703270049c0f1c012703d50049c199c012704a50049c1064012703090049c109c012703070049c12440127048d0049c1224012704870049c1274012704850049c11f4012704250049c106c012702f10049c080405d5) (ReplayFast.packedGroup 3 0xbb834e802ee006e00bb824f802ee0df600bb803f802ee012600bb8182802ee0d7e00bb8060802ee05ba00bb805d8030e02ba00c383598030e0d6a00c3817a8030e03e602f2805dc120c017702e1005dc10c4017700a9005dc0ab401770359005dc0f1c01770049005dc1894017703d5005dc12040177048b005dc123c017702fd005dc11fc01770493005dc0b7c01770667005dc129401770419005dc0c2401770427005dc0c1c01770491005dc1234017702b5005dc1a7401770037005dc127c01770305005dc0bec017706bf005dc0e5401770327005dc122401770487005dc127401770485005dc11f40177063d005dc0be401770181005dc1634017703cf005dc11ec01770371005dc0dcc0177))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbb8024802ee05f600bb8000802ee05c200bb8054802ee055a00bb81ac802ee078e00bb8312802ee008600bb802d802ee072a00bb831a802ee08e200bb817b802ee07aa00bb8240802ee091600bb8247802ee05fa00bb823f802ee092600bb816f802ee0cce00bb8252802ee083200bb8184802ee084e00bb8183802ee092200bb8246802ee056a) (ReplayFast.packedGroup 0 0xbb8241802ee0862))))
def a5 : List (Nat × Nat) := [(33,0x7f03c01c20ce05601c00dc03e), (45,0x1fc0f006702600e003e), (73,0x1e00c105f81c009e00f), (85,0x7f03c01c20ce05781c00dc03e), (93,0xfe07803841a00ce05e01c00dc03e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9380fe8024e09e6009381788024e05ea009381798024e05ca009381fb8024e08ea0093823b8024e086e009383898024e06760093830d8024e058e009381198024e093e0093817b8024e05f200938049802ae06ea00ab824d802ae063a00ab8190802ae064600ab805d802ae05da00ab834e802ae033a00ab80e9802ae00e600ab8029802ae015600bd8285802f60cda00bd82b8802f600de00bd804c802f60cee00bd8146802f60b7a00bd82d7802f6060200bd8290802f6024a00bd80aa802f6048e00bd8251802f60cf600bd824b802f6076600bd8020802f6023600bd805e812fa01770485005dc11f4017703f7005dc01dc0177000b005dc1aa4017700690319402ae015200ab8241802ae05c200ab81ca802ae05be00ab8193802ae078e00ab81ea802ae0cce00ab8252802ae083200ab8184802ae084e00ab8183802ae092200ab8246802ae091200ab8243802ae093a00ab8049802ae06ea00ab824d802ae064600ab8190802ae063a00ab8000802ae086200ab837d802ae055a00ab8206802ae00fe00ab834b802ae09e600ab8172802ae08ea00ab8389802ae046600ab817c802ae059a00ab821b802ae0c3600ab817b802ae090200ab8245802ae091e00ab817e802ae08fe00ab8249802ae08ee00ab819d802ae093e00ab8163802ae090a00ab823e802ae05d200ab8219802ae05e200ab81fb802ae03ee00ab817a802ae009200ab81ef802ae06b200ab829e802ae05de00ab80e9802ae00e600ab8029802ae008600ab8285802ae0cda00ab8001802ae0ae200ab8065802ae00de00ab80ac802ae08f600ab81f8802ae0cee00ab8146802ae0b7a00ab8061802ae06ae00ab8256802ae060200ab8290802ae024a00ab806e802ae027200ab809d802ae048e00ab833d802ae0b4e00ab805e8125a012700010049c120c012704310049c1bec012700a90049c0ab40127040d0049c0f1c0127007f0049c0f54012706670049c1294012704190049c0c24012704270049c0c1c012704910049c1234012704890049c121c012706970049c13cc012702e50049c11d4012707130049c08cc012702f90049c0b34012704370049c186c012702f70049c12040127048b0049c123c012702fd0049c11fc012704930049c0b7c012704770049c0cec0127049f0049c0b1c012702e10049c0e54012703270049c1274012704850049c11f4012702e90049c10cc012702f10049c0fdc012701fd0049c0bcc012701f70049c0bd4012700490049c0f7c012703050049c0d64012704010049c1264012703170049c0c64012700430049c0bbc0127069d0049c0f8c012701eb0049c01dc0127003b0049c19440127050b0049c1aa40127011d0049c13ec012701590049c12840127067b0049c19dc0127027f0049c0ecc012701450049c0164012703030049c1484012702550049c12540127005b0049c1684012701210049c0ccc0989005b804c8016e02a2005b80a68016e0b5e005b819c813120087007300e34000600fe0001802480006015200018156800060df6000181828000609060001817080006072a0001816f80006064e000181e38000607aa0001833380006094a0001820c8000606120001821380006060e0001824880006091a0001824480006090e0001824e80006090a0001823e8000609020001824580006091e0001817e8000608fe00018249800060862000181ac8000605f60001835f800060002004380498010e00b6004381ba8010e0936004381928010e015600438021802ee05fe00bb821d802ee05d600bb820e802ee09e600bb8312802ee05ca00bb8163802ee08ee00bb836a802ee067600bb824f802ee0dea00bb80af802ee02ba00bb82cf802ee0b7200bb82da802ee065200bb824b802ee072e00bb824a802ee01b200bb806b802ee07e200bb8062819ea015703050055c120c015703c70055c0f54015704810055c122c0157048f0055c0bf40157047f0055c124c015706670055c1294015704310055c0b84015702df0055c1bdc015706cf0055c00dc093d004380548010e0906004381708010e072a0043816f8010e064e004381e38010e07aa004383338010e094a0043820c8010e0612004382138010e060e004382488010e091a004382448010e090e0043824e8010e00b6004381ba8010e0936004381918010e063a0043837d8010e00fe0043817d8010e0126004380008010e060a004382408010e0916004382478010e05fa0043823f8010e0d7e004382498010e0862004380558010e05e200438021802ee056a00bb81f1802ee0d3a00bb801b802ee093e00bb805d80306047e00c181208030605f200c1817b803060c7a00c180ae8030601da00c180618030605ba00c180608033603c600cd81098033603da00cd817a80336060600cd80a18033602c600cd82d9803360b5e00cd81808033605aa00cd802c80336049a00cd821480336094600cd81d98150a0187007f0061c1bec018703050061c120c018703c70061c0f54018704810061c122c0187048f0061c0bf40187047f0061c199c018704a50061c1acc018706b50061c0bd4018701f301794030602ba00c1807480306090600c1821880306078e00c181ea80306090200c1824580306091e00c1817e8030608fe00c182498030605c200c1816f80306006e00c1824f8030600b600c1837d8030600fe00c1817d80306012600c18182803060cce00c1825280306083200c18184803060d7e00c1802480306015200c181568030607be00c18285803060b1600c180eb8030605e600c1818080306007600c1809780306023e00c182d8803060b6600c181aa80306094600c1833d80306076600c1805c8130a01770043005dc016c01770375005dc0bec01770001005dc01fc01770049005dc02a4017702ad005dc1bec01770483005dc10c4017702e1005dc0e5401770359005dc0f1c01770625005dc18d401770471005dc02ec018302170060c0704018301c30060c07b40183056d0060c1634018303810060c0f3c018306130060c0dcc0abd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2f9005ec0b1c017b01fd005ec0bcc017b01f7005ec0bd4017b0409005ec1214017b047d005ec1004017b0499005ec0c4c017b031b005ec0c64017b059f005ec0b2c017b0107005ec0434017b0495005ec0c0c017b0397005ec0654017b01ef005ec19dc017b0497005ec180c017b0517005ec0c04017b012d005ec17f4017b0357005ec05f4017b0595005ec0d04017b0479005ec0bbc017b04a1005ec19ec017b0055005ec0ecc017b0125005ec0514017b00d502634024e0002009380248024e0152009381568024e0df6009381828024e0906009381e38024e07aa009383338024e094a0093820c8024e0612009382138024e060e009382488024e091a009382448024e090e009382408024e0916009382478024e05fa0093823f8024e0926009382188024e05c2009381ca8024e05be009380558024e0d2e00938049802f6086600bd837b802f605e200bd801b802f60dc6049e8055c0b84015703950055c0d64015703c70055c108c0157023b03124024e0002009382068024e059a0093803f8024e0092009380548024e055a009382418024e0df6009381ef8024e060a009381708024e072a0093816f8024e064e009381e38024e07aa009383338024e094a0093820c8024e0612009382138024e060e009382488024e091a009382448024e090e0093824e8024e090a0093823e8024e0902009382458024e091e0093817e8024e08fe009382498024e0862009381748024e0d2e009382198024e03ee) (ReplayFast.packedGroup 3 0x17b0305005ec120c017b0667005ec1294017b02e1005ec0e54017b06fb005ec0004017b02df005ec0c9c017b03c7005ec0f54017b0419005ec0c24017b0427005ec0c1c017b0491005ec1234017b0489005ec121c017b049d005ec02a4017b0093005ec0bfc017b043b005ec0bac017b0433005ec0bc4017b0431005ec1204017b048b005ec123c017b02fd005ec11fc017b0493005ec01fc017b04f3005ec0b94017b0477005ec0cec017b049f005ec1b8c017b06d5005ec1af4017b06f5005ec056c017b015f005ec0584017b044f005ec0ba4017b02ad005ec0d64017b0049005ec1074017b0625005ec08d4017b))))
def a6 : List (Nat × Nat) := [(0,0xfe07803380e003e), (33,0x1d00e2e554037014009a03e01780b4022008), (45,0x9783a810207d03d01d40dc06b02d80f807602a), (73,0xfe07803840e003e), (85,0x6941c80e106782c0140091), (93,0x2d306941c80ba037014009203e01780a403a011), (94,0xfe07802600e003e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a50053c1064014f03090053c109c014f03070053c1244014f048d0053c1224014f04870053c1274014f04850053c11f4014f03f50053c19cc014f00010053c100c014f04810053c122c014f048f0053c0bf4014f047f0053c19a4014f06e70053c00c4014f00af0053c16ac014f06f10053c178c014f02c70053c03dc014f02dd0053c0c0c014f051b0053c0bdc014f051d0053c090c014f0281020340296056e00a5817480296090600a5817080296072a00a5816f80296064e00a581e38029607aa00a5833380296094a00a5820c80296061200a5821380296060e00a5824880296091a00a5824480296090e00a5824e80296090a00a5823e8029607ea00a5800080296086200a581f58029608c600a5833980296080600a5824080296091600a582478029605fa00a5823f8029606b200a5829e8029605de00a580d380296009200a5817d80296084200a5803f80296041a00a581048029605e600a5817a80296010e00a5800f80296013600a582e080296015e00a58056802960b4600a582d6802960cae00a5819b80296005a00a5816380296092a00a5823c8029604560582803fc120c00ff02e1003fc0e5400ff0359003fc0bec00ff0421003fc000400ff0431003fc0fac00ff02df003fc0c9c00ff03c7003fc0f5400ff0667003fc129400ff0419003fc0c2400ff0427003fc0c1c00ff0491003fc123400ff0489003fc121c00ff049d003fc19cc00ff02e9003fc100c00ff0485003fc11f400ff0623003fc152c00ff0679003fc0b1c00ff0233003fc0acc00ff0303003fc195c00ff02f9003fc028400ff0127003fc019c00ff001702de4012605d2004982418012605c2004981ca8012605be0049819380126078e004981ea801260cce004982528012608320049818480126084e00498183801260922004982468012609120049824380126093a004982428012608fa004981fa801260002004982188012607d600498231801260ce6004982018012609020049824580126091e0049817e8012608fe00498334801260dce0049835c801260062004980578012605ba0049832b80126058e0049807b801260a360049817b80126049200498121801260602004982038012602ca00498047801260606004982e08012605020049804d801260aee0049810480bd2000304830000c0b84000303950000c0b7c000303270000c0f1c000303d50000c199c000304a50000c1064000303090000c109c000303070000c12440003048d0000c1224000304870000c1274000304310000c0d64000303050000c1bec000303df0000c02a4000302ad0000c012400030001003fc0af400ff007f0052c0bfc014b043b0052c113c014b02eb0052c0ba4014b041d0052c02f4014b00bf0052c0bc4014b00a50053c029c018302f50060c0bcc018306c10060c07440183053d0060c079c0ac900bf81ba802fe090600bf8170802fe072a00bf81ac802fe083a00bf830c802fe078e00bf8312802fe0e2e00bf8365802fe0a7a00bf810f802fe0e2a00bf80db802fe038200bf80e1802fe03da00bf81e6802fe0aa200bf81dc802fe02e200bf81bc802fe02d600bf81eb802fe08e200bf82a3802fe07a600bf81e7802fe044e00bf81d6802fe09ce044a805ec120c017b02e1005ec0d64017b0395005ec02a4017b02df005ec0c9c017b03c7005ec0f54017b0667005ec1294017b0419005ec0c24017b0427005ec0c1c017b0491005ec1234017b0489005ec121c017b049d005ec01fc017b02ff005ec113c017b02e9005ec10ec017b02eb005ec1074017b0001005ec0af4017b0049005ec0ab4017b06fb005ec0f7c017b0305005ec10c4017b0401005ec024c017b02f1005ec0294017b00a7005ec0bd4017b02f3005ec07a4017b0193005ec0f24017b0565005ec1424017b03d3005ec11d4017b01d9005ec0724017b04ff005ec0a2c082d009382418024e05c2009381ac8024e078e009382008024e072a0093820e8024e0c4a0093838b8024e07be009383658024e0a7a009380be8024e03d6009382a88024e0aca009382848024e02ea0093826f8024e06ba009381af8024e03b2009382388024e0a8e009381e98024e079a0093827f8024e04ba009381378024e032a009382688112a00ff0001003fc02a400ff06fb003fc120c00ff03c7003fc0f5400ff0667003fc129400ff0419003fc0c2400ff0427003fc0c1c00ff0491003fc123400ff0489003fc121c00ff0431003fc0b8400ff0395003fc01fc012702f10049c1c04012706970049c1bbc012702b10049c14f40127070f0382401fe0002007f815e801fe0092007f8054801fe055a007f8241801fe0df6007f81ef801fe060a007f8218801fe05c2007f81ca801fe06b2007f81e3801fe014a007f8053801fe05ea007f8179801fe0792007f823a801fe0dfa007f821b801fe039e007f80e8801fe0a12007f829e801fe03d604008000c0124000300a90000c0ab4000306fb0000c0c14000304830000c0b84000303950000c0b7c000303270000c0f1c000303d50000c199c000304a50000c1064000303090000c109c000303070000c12440003048d0000c1224000304870000c1274000304850000c11f4000304810000c122c0003048f0000c0bf40003047f0000c124c000304310000c0d640003007f0000c000401270093005ec0bfc017b06bd005ec10ec017b044f005ec0bac017b02e9005ec1074017b0433005ec07dc017b01fd005ec13cc017b0625005ec0bc4017b02f5005ec0bcc017b02e5005ec0b1c017b0235005ec08e4017b0477005ec1b54017b02f9005ec0bdc017b033b005ec127c017b06e3005ec1bd4017b015f005ec02f4017f0375005fc0a94017f049b005fc0c94017f031d005fc167c017f02c9005fc03f4017f0101005fc125c017f0301005fc0e5c017f0189005fc17fc017f01d7005fc1254017f0527005fc11ec017f0147005fc12f4017f016f005fc00fc017f00d3005fc10b4017f04a3005fc19ec017f03b3005fc0474017f00bf0060c04c40981) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xbd8193802f6078e00bd81ea802f60cce00bd8252802f6083200bd8184802f6084e00bd8183802f6092200bd8246802f6091200bd8243802f6093a00bd8242802f608fa00bd81fa802f6000200bd8218802f607d600bd8231802f60ce600bd81ac802f6056e00bd8052802f6056a00bd80df802f60d3a00bd8045802f6000e00bd8053802f605f600bd8210802f6015200bd8106802f609e200bd8179802f605ca00bd823a802f608a600bd805e80306058e00c1811b803060b5600c183248030605ee00c1805680306020a00c182f180306060200c1833b80c0a017b02e9005ec120c017b02e1005ec0e54017b02df005ec0c9c017b03c7005ec0f54017b0667005ec1294017b0419005ec0c24017b0427005ec0c1c017b0491005ec1234017b0489005ec121c017b049d005ec1214017b047d005ec0fd4017b0001005ec100c017b0359005ec182c017b051b005ec1844017b02f9005ec0b24017b02f7005ec03ec0c9100a9817d802a6090600a98170802a6072a00a9816f802a6064e00a981e3802a607aa00a98333802a6094a00a9820c802a6061200a98213802a6060e00a98248802a6091a00a98244802a6090e00a9824e802a608c600a98339802a605d200a98000802a6080600a98218802a60c4600a9833c802a6058e00a98181802a60b5600a980568178a014f02e90053c001c014f04630053c022c014f04830053c0b84014f03950053c0b7c014f03270053c0f1c014f03d50053c199c014f) (ReplayFast.packedGroup 0 0x2f605d200bd8241802f605c200bd81ca802f605be))))
def a7 : List (Nat × Nat) := [(0,0x3f81e0070), (36,0xf007083701800af04801c009e03e01800b403e019), (63,0x78038417c0af05302400e004e02080c005a00e), (73,0x7f03c01c80e006082f81600af050027c130091), (82,0x7803841b80c005882bc15809003800f803e019), (83,0x1e00ec07083701800bc04801c009e03e01800a403e019), (84,0x1e00ee070830017c09004701c009c03e01c00c001c008), (94,0x7803841b80c005e02c415e09003800f803e019), (95,0x7f03c01c80e006082f81600af050027c132091)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa781788029e08c600a7803c8029e05de00a782188029e092600a7801c8029e093e00a780528029e05f600a781fb8029e0ce600a780008029e080600a7833c8029e060600a780508029e014e00bd8163802f604d200bd832b802f60d2a00bd8056802f6060200bd80b281722014f04630053c0bbc014f04830053c0b84014f03950053c10c4014f00010053c0b7c014f06670053c1294014f03c70053c0f54014f04810053c122c014f048f0053c0bf4014f047f0053c0c9c014f04190053c0c24014f04270053c0c1c014f04910053c1234014f04890053c121c014f049d0053c1214014f047d0053c0ba4014f04990053c0124014f02f10053c01e4014f04930053c00e4014f049f0053c0294014f02fb0053c100c014f06790053c0c0c014f00a10053c0d64014f04010053c0e34014f038b0053c0e14014f03e90053c0fdc014f06730053c1a34014f06230053c0b74014f04530053c0a54014f06b90053c1724014f046b0053c11d4014f00af0053c0bd4014f03c90053c0bcc014f001f0053c16b4014f03370053c1254014f02870053c104c014f05610053c15d4014f03b30053c0dcc014f02b3029c4029607ee00a5820c80296061200a58334802960cde06548024c0004009304030024c120c009302e10024c0e54009303590024c0314009300490052c0bac014b02110052c103c0c31004980628012609060049817080126072a0049816f80126064e004981e38012607aa0049833380126094a0049820c8012606120049821380126060e0049824880126091a0049824480126090e0049824e801260932004981ac80126080200498231801260ce60049817480126090a0049823e8012609020049824580126091e0049817e8012608fe004981fa80126009200a5815a802960d3a00a5803e80296011600a580038029600fe00a580528029e017a00a783348029e014e00c1837480306057600c1805781702017b02e9005ec120c017b02e1005ec0e54017b02df005ec0c9c017b03c7005ec0f54017b0667005ec1294017b0419005ec0c24017b0427005ec0c1c017b0491005ec1234017b0489005ec121c017b049d005ec1214017b047d005ec0fd4017b0001005ec10c4017b03eb005ec100c017b0359005ec0bec017b00c1005ec1084017b020d005ec13c4017b063b005ec0bcc017b02e5005ec0b1c017b0475005ec1924017b0453005ec0b240a4100a582418029605c200a580dd802f200ff0483003fc0b8400ff0395003fc0b7c00ff0327003fc0f1c00ff03d5003fc199c00ff04a5003fc106400ff0309003fc109c00ff0307003fc124400ff048d003fc122400ff0487003fc127400ff0463003fc19cc00ff02e9003fc096c00ff0259003fc0c0c00ff02f9003fc178c00ff00ad003fc16ac00ff001b02d44012605d2004982418012605c2004981ca8012605be0049819380126078e004981ea801260cce004982528012608320049818480126084e00498183801260922004982468012609120049824380126093a004982428012608fa004981fa801260932004981ac80126080200498231801260ce600498240801260916004982478012605fa0049823f8012605de0049803d8012600fe0049806180126009200a580668029604b202f8803fc0ba400ff0463003fc0bbc00ff007b003fc120c00ff03c7003fc10c400ff02e1003fc0e5400ff053d003fc0b7c00ff0327003fc0f5400ff0667003fc129400ff0419003fc0c2400ff0427003fc0c1c00ff0491003fc123400ff0489003fc121c00ff049d003fc121400ff047d003fc0fd400ff00c5003fc126400ff0359003fc100400ff0673003fc000400ff0403003fc120400ff048b003fc123c00ff02fd003fc11fc00ff00a5003fc069c00ff0259003fc0be400ff00cd003fc01fc01a3020d0068c13c401a302090068c0bcc01a302e50068c0bd401a300870068c11d401a306470068c114c01a302c7022e40336090a00cd823e8033607ea00cd8334803360dce00cd807a80336006206568062c120c018b02e10062c0e54018b00010062c10c4018b03eb0062c0b7c018b03270062c0f1c018b03d50062c199c018b04a50062c1064018b03090062c109c018b03070062c1244018b048d0062c1224018b04870062c1274018b04990062c0d64018b04010062c118c018b06730062c0ba4018b04030062c1214018b047d0062c066c018b038b0062c0e34018b02eb0062c0fd4018b00bd0062c029c018b02fb0062c1084018b063b0062c0b1c018b02370062c0bdc018b00090062c030c018b02ef0062c1a74018b07150062c01f4018b008b0062c0834018b04f10062c189c018b02f30062c0b94018b00ad0062c1924018b05e30062c0414018b03030062c19dc060100c3817d8030e090600c381708030e072a00c380008030e086200c381f58030e080600c381ac8030e084200c3831d8030e046600c3817c8030e058e00c3816f8030e064e00c381e38030e07aa00c383338030e094a00c3820c8030e061200c382138030e060e00c382488030e091a00c382448030e090e00c3824e8030e08c600c383398030e05d200c3803d8030e018200c381068030e041200c381798030e05ea00c380438191a018302e90060c0bec018304830060c0b84018303950060c0004018304310060c0fac018304030060c0d64018304210060c18ec018302370060c0bdc018300090060c118c018304510060c02a40183008701794029e05d200a782418029e05c200a781ca8029e05be00a781938029e078e00a781ea8029e0cce00a782528029e083200a781848029e084e00a781838029e092200a782468029e091200a782438029e093a00a782428029e08fa00a781fa8029e08c600a783398029e090200a782458029e091e00a7817e8029e08fe00a783348029e0dce00a780188029e015e00a780248029e05de00a7834e8029e00fa00a780458029e000e00a78053803060bc600c182d580306060600c1807a8030604de02f88024c0ba4009304630024c01ec0091) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc5804780316010e00c582d680316060200c5817980316066e00c5813a803160bbe00c5824a803160af600c5814180f5a018703e90061c1564018705830061c11540187045702bd4030608c600c180008030605ba00c18149803060b9200c1805080c0a017b0001005ec120c017b0431005ec0b84017b0395005ec0fa4017b0359005ec0b1c017b060b005ec1844017b02f9005ec03ec05ed00a782418029e05be00a783338029e094a00a781e38029e07aa00a782408029e091600a782478029e05fa00a7823f8029e05c200a781ca8029e064e00a7820c8029e061200a782138029e060e00a782488029e091a00a782448029e090e00a7824e8029e090a00a7823e8029e05d200a7824c8029e0092) (ReplayFast.packedGroup 2 0x316090600c581e38031607aa00c5824080316091600c582478031605fa00c5823f803160cce00c5825280316083200c581848031605c200c581ca8031605be00c5819380316084e00c5818380316092200c5824680316091200c5824380316093a00c582428031608fa00c5835b80316000200c5821880316062a))))
def a8 : List (Nat × Nat) := [(36,0x7803841800af04c02400e003e), (63,0x7803841ba0c004e82400e003e01c00c001c008), (82,0x1d00e2e6c52aa02b812004f01f00c005e02d012807c032011), (83,0x3c01c20c005f02b014209804801c007c01f), (94,0x3c01bc0cf04701c00a2011), (96,0x280101078038418007001f00c005a020), (97,0x8003fc1c80de068033c14408e), (98,0x4782000f007703781b00a9038010407c039010007c03200e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5bb0066c16fc019b035302514031605d200c5805e80316000200c5824180316086200c5817080316072a00c581f480316078e00c581ea80316090200c5824580316091e00c5817e8031608fe00c582498031605be00c5801b80316093e00c5817580316064e00c5833380316094a00c5820c80316061200c5821380316060e00c5824880316091a00c5824480316090e00c5824e80316090a00c5823e8031607ee00c581ac80316039a00c58103803160af600c582fd8031605ea00c5835480316050200c58251803160be200c5824a8031606a600c5823d80316005e00c58326816fa00370483000dc0b8400370359000dc0f1c00370401000dc0e2400370385000dc000400370431000dc0e54003702df000dc199c003704a5000dc0f5400370481000dc122c0037048f000dc0bf40037047f000dc0c9c00370419000dc0c2400370427000dc0c1c00370491000dc123400370489000dc121c0037049d000dc12140037047d000dc0ba400370463000dc19cc00370499000dc0124003702f1000dc0bac00370009000dc0ad40037069d000dc124c00370037000dc127c003700a5000dc0bec003703e9000dc0fdc00370079000dc001c0037008b000dc01fc00370403000dc19e4003700a9000dc0c0c003705e3000dc02b4003700b5000dc02c4003700b7000dc1a0c003705ab000dc0b1c0037068d000dc0b7400370295000dc099c00370301000dc006c018b02f30062c00ec018b001f0062c1654018b05d70062c04dc0c81001b82418006e0002001b82188006e078e001b81708006e072a001b817d8006e0806001b816f8006e064e001b81ea8006e0cce001b82528006e0832001b81848006e084e001b81838006e0922001b82468006e0912001b82438006e093a001b82428006e08fa001b81fb8006e0b56001b81638006e0d1a001b82298006e08ea001b82d48006e003600c5817c8031607d200c5815a803160d3a00c5801b80316059a00c581ac80316079200c58053803160cb600c581478031608e200c5832c80316058200c582df803160bae00c582e68031606a600c5819e8133a014f05790053c09ec014f04070053c08940ac100a581fb80296083200a58184802960cd200a58337802960e1606e88004c0bac001304830004c0b84001303950004c0b7c001303270004c0f1c001303d50004c199c001304a50004c1064001303090004c109c001303070004c12440013048d0004c1224001304870004c1274001304850004c11f4001302e90004c0124001302f10004c0fdc001304630004c01e4001304990004c0d64001304010004c19cc001300010004c100c001302cd0004c12040013048b0004c123c001302fd0004c11fc001304930004c10c40013053d0004c0bbc001300390004c127c001300a50004c0bec001303e90004c029c001300c50004c19c4001300bd0004c195c001300310004c019c001300690004c02b40013066d0004c03040013061b0004c1874001302f70004c08cc001300090066c0be4019b00170066c033401a306470068c0bd401a302070068c01fc01a302f30068c148401a302c9032440336090600cd81e38033607aa00cd824080336091600cd82478033605fa00cd823f803360cce00cd825280336083200cd81848033605c200cd81ca8033605be00cd819380336084e00cd818380336092200cd824680336091200cd824380336093a00cd82428033608fa00cd835b80336086200cd824980336007200cd824f80336000200cd818a80336011e00cd8043803360b5a00cd81808033605e600cd819b8033604ea00cd810380336092a00cd82bd8033605ea00cd814180336013600cd802980336094600cd81a5816f2018b04830062c0b7c018b06670062c1294018b03c70062c0f54018b04810062c122c018b048f0062c0bf4018b047f0062c0b84018b03950062c0c9c018b04190062c0c24018b04270062c0c1c018b04910062c1234018b04890062c121c018b049d0062c1214018b047d0062c0ba4018b04990062c0124018b02f10062c118c018b00790062c0bac018b02ef0062c10c4018b04930062c00e4018b049f0062c0294018b02fb0062c0fdc018b06730062c0004018b04030062c19e4018b03030062c0314019b02c70066c195c019b00ad0066c0304019b05e30066c1a54019b008f018040316014e00c5800080316090600c582188031605c200c581ca8031605be00c5833380316094a00c581e38031607aa00c5824080316091600c582478031605fa00c5823f80316064e00c5820c80316061200c5821380316060e00c5824880316091a00c5824480316090e00c5824e80316090a00c5823e8031605d200c5824c80316009200c581788031608c600c5803c8031605d600c5817780316092600c5801c80316093e00c580528031605f600c581f4803160a7a00c581fb8031608da00c5833980316080600c581ac803160d1a00c583118031605ba00c5822980316052a00c58060803160d7200c582358031608ea00c580578031605ea00c581e48031605e600c5828380316003e00c58233803160b5a00c581b28031606b600c5819b803160a5200c5824a80316050e00c5820980316076a05788053c0004014f04830053c10c4014f02e10053c0e54014f02df0053c199c014f04a50053c0f1c014f03d50053c1204014f048b0053c123c014f02fd0053c11fc014f03270053c1064014f03090053c109c014f03070053c1244014f048d0053c1224014f04870053c1274014f04850053c11f4014f02e90053c1264014f00490053c0bc4014f04630053c01e4014f02eb0053c0bbc014f04930053c00e4014f049f0053c0294014f02fb0053c0fa4014f053d0053c0fdc014f06730053c100c014f03590053c029c018b06710062c02f4018b06570062c037c018b00310062c019c018b00690062c02b4018b00c10062c030c018b02650062c08cc018b02f90062c0314019b06470066c1704019b05cf0066c0bd4019b02070066c0794019b02f30066c19740af5) (ReplayFast.packedGroup 4 0x1d820c800760612001d821380076060e001d824880076091a001d824480076090e001d824e80076090a001d823e8007605d2001d8231800760ce6001d824c800760092001d81788007605d6001d800480076056a001d834e800760926001d801b80076093e001d80528007605f6001d81f48007606b2001d82008007607ee001d803c80076000e001d80458007600fe001d81f1800760806001d833c800760152001d8181800760bc6001d8056800760b56001d8163800760d1a001d82928007605ba001d814a800760592001d8282800760c82001d815180076003e001d801080076003a00cd817980336092e00cd823d80336073600cd81b2814aa00370483000dc0b7c00370667000dc1294003703c7000dc0f5400370481000dc122c0037048f000dc0bf40037047f000dc0b8400370395000dc0c9c00370419000dc0c2400370427000dc0c1c00370491000dc123400370489000dc121c0037049d000dc12140037047d000dc0ba400370463000dc19cc00370499000dc0124003702f1000dc0bac00370009000dc0ad40037069d000dc10c400370493000dc00dc0037049f000dc0294003702fb000dc0d6400370401000dc0fdc00370079000dc001c0037008b000dc01fc0037046d000dc000400370403000dc0e2c00370389000dc006c019b065f0066c02f4019b05ab0066c01a4019b00ad0066c1bc4019b05e30066c0b74019b03030066c0314019b02f30066c1444019b003b0066c1bcc019b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1d8000800760906001d82188007605c2001d81ca8007605be001d833380076094a001d81e38007607aa001d8240800760916001d82478007605fa001d823f80076064e) (ReplayFast.packedGroup 0 0x760036))))
def a9 : List (Nat × Nat) := [(4,0xf0070830015809e04c02400e003e), (13,0xf0070830014209e04c02400e003e), (14,0xf0070830017c09e04c02400e003e), (82,0x74038b9b14aa804f01f00bc052025010007c032011), (83,0x1fe0fa07703781b80cf06682f816e09a), (98,0x4b82000fd07803781b80cf05f82f016e09e04802380e003e01800bc052020)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3950024c10c4009300010024c100c009303590024c1084009302df0024c0c9c009303c70024c0f54009304890024c121c0093049d0024c118c009306730024c0074009304850024c11f4009303f50024c02f4009300070024c0dd40093049b0024c1c44009300ad0024c1bc4009302dd0024c030c009302370024c0bdc0093000b0024c0fa4009300a90024c1a540093008d0180400860002002182018008605d20021800d8008605f6002182418008605c2002181ca8008606b20021821080086017a0021816f80086064e002181e38008607aa0021833380086094a0021820c8008606120021821380086060e0021824880086091a0021824480086090e0021824e80086090a0021823e8008607ea0021823180086003a002180038008606ea0021824d800860ce6002182188008600260021804f800860cae0021832280086015a00218060800860b9200218061800860122002181198008606020021817c800860d2a00218278800860412002181728008605ea0021833b8008600560021818180086022204b6800dc0ba400370483000dc0b8400370395000dc0b7c00370327000dc0f1c003703d5000dc199c003704a5000dc106400370309000dc109c00370307000dc12440037048d000dc122400370487000dc127400370485000dc11f4003703f5000dc118c0037001d000dc001c00370375000dc126c00370673000dc12040037048b000dc123c003702fd000dc11fc00370493000dc10c400370669000dc1be400370031000dc02bc00370009000dc006c004302b50010c0bc40043069d0010c1c2c004300370010c19bc093d001d803e8007600f6069c800dc120c003702e1000dc0e5400370001000dc10c4003703eb000dc0b7c00370327000dc0f1c003703d5000dc199c003704a5000dc106400370309000dc109c00370307000dc12440037048d000dc122400370487000dc127400370007000dc0dd40037049b000dc118c00370673000dc0ba400370403000dc0024003702b5000dc1a7400370711000dc1bc4003702c7000dc03dc003700f5000dc0b74003702f7000dc0be40037024b000dc146c00370257000dc0c0c003705e3000dc0214003702f3000dc08340889000982418002605c2000981ca8002605be0009819380026078e000981ea800260cce000982528002608320009818480026084e00098183800260922000982468002609120009824380026093a000980038002606ea0009824d8002608c6000983398002605d200098000800260806000982428002608fa00098218800260a7a0009817780026013e0009832b80026018200098370800260b82000981638002601ee0009807a8002601220009815c8002605ee0009817c800260602000981258002604d600098214800260a36000981398002604a204068003c120c000f02e10003c0e54000f02df0003c0c9c000f03c70003c0f54000f06670003c1294000f04190003c0c24000f04270003c0c1c000f04910003c1234000f04890003c121c000f049d0003c118c000f06730003c0ba4000f00010003c100c000f04850003c11f4000f04810003c122c000f048f0003c0bf4000f047f0003c124c000f04310003c0d64000f04990003c0124000f02f10003c01e4000f03f70003c0024000f03f30003c006c000f069d0003c00dc000f0007000ec127c003b001d0010c0bec004303e90010c1054004306390010c181c004300bd0010c082c004302f30010c16ac004302f50010c00ec004300510010c01a4004306870010c16fc004306a90010c0cf400430353033d400760906001d81708007606b2001d81e3800760802001d81ca8007605be001d81938007607aa001d833380076094a001d820c800760612001d821380076060e001d824880076091a001d824480076090e001d824e80076090a001d823e8007605d2001d80248007605e2001d81fb8007608c6001d803c800760932001d800d800760d3a001d8003800760116001d803f800760862001d8240800760916001d82478007605fa001d823f800760926001d801b80076093e001d80048007607e6001d8339800760002001d8201800760cde001d8381800760dd6001d81638007605ba0518800dc120c003702e1000dc0d64003703c7000dc0024003703f3000dc0e54003702df000dc0c9c003703d5000dc199c003704a5000dc106400370309000dc109c00370307000dc12440037048d000dc122400370487000dc127400370485000dc11f4003702e9000dc0124003702f1000dc0fdc00370499000dc118c00370673000dc000400370403000dc10c40037001b000ec0bec003b03e9000ec1054003b0639000ec181c003b00bd000ec185c003b020b000ec0bcc003b0233000ec0bd4003b0087000ec191c05f1001b82418006e0862001b81e38006e07aa001b82408006e0916001b82478006e05fa001b823f8006e0926001b81708006e05be001b801c8006e093e001b81ca8006e064e001b83338006e094a001b820c8006e0612001b82138006e060e001b82488006e091a001b82448006e090e001b824e8006e090a001b823e8006e05d2001b81fb8006e08c6001b803c8006e0ce6001b83378006e0cda001b80348006e016a06de8004c120c001302e10004c0e54001302df0004c0c9c001303c70004c0f54001306670004c1294001304190004c0c24001304270004c0c1c001304910004c1234001304890004c121c0013049d0004c12140013047d0004c0ba4001300490004c0bc4001303f70004c118c001300790004c1264001303590004c1004001306730004c0004001304030004c12040013048b0004c123c001302fd0004c11fc001304930004c10c4001302eb0004c0024003702b5000dc1a7400370037000dc022c00370007000dc127c0037007f000dc0294003702fb000dc006c003b001d0010c197c004300bd0010c16ac004300690010c02b4004306f10010c178c004305c10010c0b74004303030010c0aec004305210010c0314004302c90010c192405e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x298333800a6094a0029820c800a6061200298213800a6060e00298248800a6091a00298244800a6090e0029824e800a6000e002981ba800a6093600298174800a600260029815a800a6004200298178800a600020029800d800a605f6002981f4800a6090a0029823e800a607ea00298231800a6003a00298339800a60806002981ac800a60cae002982d4800a6058e0029805e800a60d1a0029816e800a608a60029814a800a6018200298235800a608ea00298180800a6016a0029805b800a605ea00298336800a6079200298179800a6011200298024800a608f6002981f8800a606ae002981b3800a600aa00298014801e6095e00798161816120093003f0024c0c34009305bf0024c1654009303530024c0d0c0cf50021800d8008605f6002181748008609060021817080086072a0021816f80086064e002181e38008607aa0021833380086094a0021820c8008606120021821380086060e0021824880086091a0021824480086090e0021824e80086090a0021823e8008607ea0021823180086003a002180038008606ea0021824d800860ce600218000800860806002181ac8008608420021805e8008600420049834e801260e220049805680126009200798106801e6041200798179801e605ea00798042801e6013a05c08024c120c009306670024c1294009304190024c0c24009304270024c0c1c009304910024c1234009300210024c1a74009302e90024c006c009302fb0024c0b840093) (ReplayFast.packedGroup 1 0x298241800a60862002981e3800a607aa00298240800a6091600298247800a605fa0029823f800a6092600298170800a605be0029801c800a6093e002981ca800a6064e))))
def a10 : List (Nat × Nat) := [(3,0x3c01c20c004c02400e003e), (4,0xa004401e00e106002b012007002780f806000e), (13,0x780384180090038013c07c01f), (14,0x6220d28104062011), (16,0x7803841800af04801c007c01f), (20,0x2200f0070830017c09003800f805a01f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e10004c0d64001303c70004c0fcc001303950004c0b7c001303270004c0f54001306670004c1294001304190004c0c24001304270004c0c1c001304910004c1234001304890004c121c0013049d0004c001c001303750004c126c001304630004c19cc001302e90004c100c001304850004c11f4001304810004c122c0013048f0004c0bf40013047f0004c124c00130009000dc1a7400370037000dc127c0037066f000dc1bac0037070d000dc0b74003702c7000dc03dc0037060d017b4002609060009817080026072a0009816f80026064e000981e38002607aa0009833380026094a0009820c8002606120009821380026060e0009824880026091a0009824480026090e0009824e80026090a0009823e8002605d20009821f80026086200098000800260006000980098002605e20009823180026003a00098240800260916000982478002605fa0009823f8002609260009815a8002600720009824f800260cde000983368002600d20009805a80022002702e10009c0e54002703590009c0f1c002703eb0009c08440027040f022c4000e0906000383338000e094a0003820c8000e0612000382138000e060e000382488000e091a000382318000e05d20003800e8000e05c2000381ca8000e05be000381938000e078e000381ea8000e0912000382438000e093a000380038000e06ea0003824d8000e0ce6000380008000e0806000382428000e08fa000382408000e0916000382478000e05fa0003823f8000e0926000382188000e06b2000381758000e07ea0003800d8000e05f6000381f48000e0042000381788000e0006001381778004e0d3a001381f18004e006e0013824f8004e002600258388800960062002580288009600d200258056800960db6002583788009605ba00258012800a60cbe00298061800a6046e0029817b800a60016002980148011e0b820047804e8011e063e0047817a8011e0b5a004781038011e03ca004781968011e05e6004782bd8011e092e0047801d8011e04ee004782dd8011e0bae0047819e81282005304830014c0b84005303950014c0b7c005303270014c0f1c005303d50014c199c005304a50014c1064005303090014c109c005303070014c12440053048d0014c1224005304870014c1274005306730014c0ba40053001d0014c0dd40053049b0014c1c44005300690014c10c4005304810014c122c0053048f0014c0bf40053047f0014c124c005300370014c127c005300010014c0ae4005300850014c0234005300470014c194c005302f30014c0c04005305bb0014c0d4c005301cd0014c0934005304a30014c10a4005303b302a14009605ba00258000800960806002582418009608620025817080096072a0025833c800960d2a002581818009602ca03008009c120c002704310009c0f1c002703d50009c12040027048b0009c123c002702fd0009c11fc002704930009c0b84002702df0009c199c002704a50009c1064002703090009c109c002703070009c12440027048d0009c000c0027069d0009c00dc0027049f0009c0bbc002703e30009c0bac002700210009c11b4002702f10009c0004002703950009c006c002702fb0009c0fa4002702e90009c0c9c002704890009c121c0027049d0009c12140027047d0009c0fd4002704630009c0074002700070009c0dd4002706730009c100c002703590009c0b1c002700bd0009c197c0027068b0009c1a34002702dd0009c114c002702950009c1bac002706f10009c11d4002703010009c04fc002700b50009c02c4002702e50009c0234002700130012c0bcc004b04730012c00ec004b05bf0012c0d4c004b04a30012c19ec004b03b30012c0a14004b03430012c0cf4004b05030012c104c004b05790012c175c004b05f90012c101c004b039f0012c0a74004b000b0012c0b24004b057f017b4004e0906001381e38004e07aa001382408004e0916001382478004e05fa0013823f8004e0cce001382528004e0832001381848004e05c2001381ca8004e05be001381938004e084e001381838004e0922001382468004e0912001382438004e093a001382428004e08fa0013824d8004e015e0013836d8004e02a6001382318004e0606001380518004e0002001381e48004e05ea001382b98004e0056001382d68004e065a0013824b8004e072e0013813d8004e092a001382bc8004e0d76001383528004e09ae0013814f8004e05a2001381e081552000702eb0001c0084000702f10001c0004000704830001c10c4000702e10001c0e540007001b0001c0bec000703e90001c0ba4000702df0001c0c9c000703c70001c0f54000706670001c1294000704190001c0c24000704270001c0c1c000704910001c1234000704890001c121c0007049d0001c12140007047d0001c0fd4000704630001c0074000700070001c0dd40007049b0001c19cc000704030001c12040007048b0001c123c000702fd0001c11fc000704930001c0d64000702b50001c00e4000700130001c027c0007053d0001c127c000700290001c19c4000700bd0001c195c000706450001c037c000700670001c01a4000700950001c02b40007066d0001c0304000705c90001c030c000700910001c08cc000702370001c0c04000702f70001c0124000702f30001c1444000701e50001c15ec000702710001c09cc000704690001c1284000704970001c11e4000703f10001c0d1c000703450001c0094000703570001c000c094d0049800080126039a00498103801260af60049817a8012605b20049802980126005605ae8014c118c005304830014c0b84005303950014c0b7c005303270014c0f1c005303d50014c199c005304a50014c1064005303090014c109c005303070014c12440053048d0014c1224005304870014c1274005300070014c0dd40053049b0014c027c0053001b0014c0bec005302e90014c0074005306730014c0004005304310014c00a4009300ad0024c0304009305c10024c1724009306950024c02440601) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x981708002606b2000981e3800260006000981f78002600020009820180026072a0009816f80026064e000981ea800260cce000982528002608320009818480026084e00098183800260922000982468002609120009824380026093a000982428002608fa00098240800260916000982478002605fa0009823f800260b92000982e0800260122000980438002606020009824c800260856000981268002606ea0009836d80026003200098015800260a4200098165812d2000f03950003c0d64000f03c50003c1534000f05350003c06ac000f01a10003c1544000f036d01e74000e08c6000380008000e0806000381668000e0906000381708000e072a0003816f8000e064e000381e38000e07aa000383338000e094a0003820c8000e0612000382138000e060e000382488000e091a000382448000e090e0003824e8000e090a0003823e8000e0862000381ac8000e05d2000383398000e000e000381ba8000e09360003800e8000e0006000981f980026002600098178800260012001581fb8005605f6001581f480056082a0015831c800560c0e0015805e800560c2e001581058005605e60015811980056046e0015817a8005605f20015817b80056013a001581ec80056002a001b83138006e0c8a001b823a8006e00ce001b80428006e0112001b82298006e0d3a001b81808006e00a6001b83478006e0b7a001b809380c0a001304830004c10c4001300010004c000c001300130004c0bc40013) (ReplayFast.packedGroup 0 0x2608c60009804d800260906))))
def a11 : List (Nat × Nat) := [(1,0x1e00e106002400e003e), (3,0x7702f81600af0548294140091), (4,0xa004001e00e106001c00bc04d01f00ec06e030016808003e00e), (9,0x34a0ff072038415e09f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2582158009606ea0025818b8009606260025827c800960bae002582ca80096059e0025808f8009605aa002581958009606020025824b80096048a04288006c0bec001b00090006c0bc4001b04830006c199c001b04a50006c10c4001b03c70006c0f54001b04810006c122c001b048f0006c0bf4001b047f0006c124c001b02e10006c0b7c001b04190006c0c24001b04270006c0c1c001b04910006c1234001b00210006c1a74001b00370006c127c001b066f0006c0e54001b03270006c1224001b04870006c1274001b04850006c11f4001b04250006c0d64001b00030006c0fbc001b04630006c0004001b04030006c0094001b041d0006c17d4001b06050006c082c001b02f30006c0bd4001b06a90006c0214001b003b0006c1a24001b03d90006c01b4001b00b50006c178c001b05c10006c0b74001b03030006c0274001b06a10006c19dc001b042b0006c0bdc001b03010006c00340053011f02eb4009605f6002580048009605e200258241800960cce00258252800960862002581e38009607aa00258240800960916002582478009605fa0025823f800960926002581708009605be0025820c8009606120025821380096060e0025824880096091a00258010800960d3a0025801b80096093e0025833780096072a002581938009609120025824380096093a002582428009608fa002582128009606b2002580018009607de0025800080096080600258175800960d0a002583348009600360025816e8009600d600258073800960d56002583618009608ba04748010c120c004302e10010c0e54004302df0010c0c9c004303c70010c0f54004306670010c1294004304190010c0c24004304270010c0c1c004304910010c1234004304890010c121c0043049d0010c12140043047d0010c0bec004300090010c0bc4004304250010c0d64004300030010c0fbc004304630010c0004004304030010c12040043048b0010c123c004302fd0010c11fc004304930010c10c4004302b50010c00e40043049f0010c19bc0043066d0010c01bc004300990010c02d4004300e90010c0084004b06810012c1984004b06050012c17d4004b02f30012c082c004b02f50012c0f64004b009b0012c014c004b04750012c11dc004b04530012c1174004b06a10012c0b1c004b023f0012c0bdc004b02f90012c18f4004b00250014c1714005300290023c1264008f042b0023c0dd4008f031d0023c0c84008f05670023c16bc008f05bd0023c0b64008f03350023c0524008f02d10023c1254008f03030023c094c0a3900298241800a608ee00298170800a6072a0029816f800a6064e002981e3800a607aa00298333800a6094a0029820c800a6061200298213800a6060e00298248800a6091a00298244800a6090e0029824e800a6090a0029823e800a605f600298212800a6086200298240800a6091600298247800a605fa0029823f800a609260029801c800a6093e00298337800a60cda00298065800a6062e00298189800a60636002980148011e024e004780928011e06060047833d8011e0cee0047805c8011e06020047809c81692005304250014c19bc0053066d0014c01bc005305bd0014c1994005300110014c19ec005303f10014c02e400530041031540096000200258241800960862002581e38009607b20025823a8009608a60025823b800960136002581ea800960cce002582528009608320025818480096084e002581838009609220025824680096091200258243800960cc2002581668009605c2002581ca8009605be0025819380096093a0025818c800960112002582158009606020025818e80096064200258347800960b5e002582de80096029603028010c120c004302e10010c0e54004302df0010c0c9c004303c70010c0f54004306670010c1294004304190010c0c24004304270010c0c1c004304910010c1234004304890010c121c0043049d0010c12140043047d0010c0024004302f10010c1094004304310010c12040043048b0010c123c004302fd0010c11fc004304930010c00e40043049f0010c19bc0043066d0010c02d40043006f0010c01ac004303590010c000c004303ef0010c118c004300010010c100c004302cd0010c03040043001b0010c0bac0043041d0010c17d4004306050010c082c004302f30010c0bd4004304650010c0f640043009b0010c014c004304750010c11dc004305c10010c11740043013d0010c021c0043023f0010c0c040043042b0010c0be40043068f0010c0064004303030010c049c0b79001b833480052001304830004c0b84001303590004c0f1c001300030004c0fbc001304630004c0004001303950004c0b7c001303270004c0f54001306670004c1294001304190004c0c24001304270004c0c1c001304910004c1234001304890004c121c0013049d0004c12140013047d0004c12040013048b0004c123c001302fd0004c11fc001304310004c0fac001305e90004c004c001303c50004c0bac001306610004c18940013041b0004c19a4001302410004c0bdc001300150004c02bc00130009000dc0bbc0037069d000dc1c54003706f1000dc0834003704f1000dc0824003702f3000dc0b94003702f5000dc021400370477000dc178c003705c1000dc0c0c0037009d000dc19dc0037049b000dc10ac00370301000dc0dd40037000d000dc007c0037013b0259400260906000981e38002607aa00098240800260916000982478002605fa0009823f800260cce00098252800260832000981848002605c2000981ca8002605be0009819380026084e00098183800260922000982468002609120009824380026093a00098218800260002000980098002605d600098231800260cc20009800a80026015e000980018002606b2000981f7800260bd2000981e2800260c4a0009811f8002605f2000981f580026056a00098060800260a7a0009800380026041a000981048002605e60009800480bd2002b0485000ac11f4002b06db000ac1adc0855) (ReplayFast.packedGroup 3 0x48d0014c1224005304870014c1274005304850014c11f4005302d70014c1a3c0053024d0014c0c0c005305210014c0524005304d90014c16bc005303a90014c0e94005302b30014c015c005304790014c05e40b0100258241800960002002582018009605c2002581ac80096078e002580018009607de0025821880096072a002582318009607aa0025833380096094a0025820c8009606120025821380096060e0025824880096091a0025824480096090e00258330800960d02002583028009605e6002582fa8009604160025817a8009607b20025823a8009608a6002583508009605ee002580428009605be0025819380096093a00258240800960916002582478009605fa0025823f800960936))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4830014c110c005300010014c100c005304310014c0b84005303590014c0f1c005303ef0014c0e54005306050014c0bcc005305f50014c082c005302f50014c0f64005304750014c114c0053045d0014c08fc005304770014c0b34005302df0014c0c9c005303d50014c199c005304a50014c1064005303090014c109c005303070014c12440053) (ReplayFast.packedGroup 0 0x53))))
def a12 : List (Nat × Nat) := [(4,0x7803841800af038013c07c030), (6,0x78038419c0c003800f8060020), (10,0x6ee362969823c05e01f008003e00e), (13,0x6ee362969823c04f01f008003e00e), (16,0x78038419c0c003800f806002d), (18,0x26c12807803841800a8038017c07c030014809804201c), (20,0x4e81f20f007082b413e09c048823810207001f00f005e01a)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4030004c0d64001304230004c08ec001300c30004c0a4c001303030004c0b7c001303270004c0f1c001303d50004c199c001304a50004c1064001303090004c109c001303070004c12440013048d0004c1224001304870004c1274001304850004c11f4001303ef0004c02ac001305e90004c0bc4001303e90004c17cc001302eb0004c11240013060b0004c0be4001302dd0004c0b14001306230004c160c001302b70004c118c001304810004c122c0013048f0004c0bf40013047f0004c124c001302b50004c00e4001300a10004c049c0013053d0004c127c001306a50004c11340013066b0004c12540013029f0004c08a4001305bd0004c0d4c0945000582318001600020005824180016078e000581ea800160cce000582528001608320005818480016084e0005818380016092200058246800160912000582438001608620005800480016001e000581788001600260005833080012001f00710007c01d40d390005800480016056e0005817d800160906000581708001606b2000581e3800160006000581f7800160542000582318001600020005820180016072a0005816f80016064e000581ea800160cce000582528001608320005818480016084e00058183800160922000582468001609120005824380016093a000582428001608fa00058240800160916000582478001605fa0005823f800160926000582188001607d60005800980016078a00058175800160c5e0005820d800160cd20005800d80016058e0005811f80016048200058064800160102000580578001601ce0005817b800160d86000580028003e05de000f834e8003e07c6000f838a8003e006e000f80278003e0096000f80268003e008a000f81068003e09e2000f81048003e093e000f81798003e05ca000f817a8003e08ea000f823b8003e08a6000f80068003e0552000f804e8003e0056000f82218003e0b8e000f80078007e0602001f81fd8007e0276001f809a8007e0bee001f82d28007e0b2a001f824b8007e057e001f81a28007e0546001f81238007e0c3e001f813b81282001f04830007c0aa4001f04430007c0004001f04310007c0f1c001f04750007c114c001f04770007c0be4001f00970007c100c001f02e10007c0e54001f02df0007c0c9c001f03d50007c199c001f04a50007c1064001f03090007c109c001f03070007c1244001f048d0007c1224001f04870007c1274001f04850007c11f4001f03590007c0934001f06770007c1484001f03030007c0b2c001f04d90007c0524001f04b50007c0ea4001f03a50007c16bc001f029f0007c003c003f02b3000fc160408f1000d8040800360936000d82158003606ea000d80be80036003e000d82a8800360966000d82ca8003609be000d81ae800360592000d807f8003605aa000d81b0800360b1204968002c120c000b02e10002c0d64000b03c70002c000c000b03ef0002c10c4000b02a10002c0e54000b03c50002c18bc000b00010002c004c000b02eb0002c039c000b06c30002c08fc000b02f90002c02bc000b00970002c0fac000b02b70002c118c000b04030002c0b6c000b03d50002c1204000b048b0002c123c000b02fd0002c11fc000b04930002c199c000b04a50002c0b7c000b02b50002c00e4000b005f0002c018c000b00610002c0174000b053d0002c127c000b00070002c0834000b04f10002c0824000b02f30002c0b94000b02f50002c11d4000b04530002c0034000b05c70002c0014004302a90010c00ac004304430010c12d4004305af0010c0b2c004301110010c042c004302d90010c0d3c004305cb0010c14840043057b0010c19ec004304cd0010c0b24004302470010c0b54004303450010c009c0975000580008001609060005821880016078e0005823a8001608a60005823b8001605c2000581ac8001607de0005815080016072a000581e2800160c5e000581208001605ee0005811f8001605f20005804b8001601020005807080016058e000580098001605d6000582018001605be000581938001607aa0005833380016094a0005820c8001606120005821380016060e0005824880016091a0005824480016090e0005824e80016090a0005823e800160936000582158001606ea0005800f80016004200058181800160cee0005812d800160602000582908001602760005809a8001609da00058259800160b2a000581cc80016073a0005814e80016000a00258157800960a9e047a8010c05240043014f0010c16bc0043059d0010c0a9c0043002d0010c0b0c004303510010c11e4004304a30010c05dc004301b502c0400360002000d8201800360906000d817080036072a000d816f80036064e000d81e38003607aa000d833380036094a000d820c800360612000d821380036060e000d824880036091a000d824480036090e000d824e80036010e000d8044800360932000d8215800360602000d81ba800360056000d812680036096a000d816581482001302fb0004c120c001302e10004c0d64001303c70004c000c001303ef0004c118c001300010004c100c001303950004c0b7c001303270004c0f54001306670004c1294001304190004c0c24001304270004c0c1c001304910004c1234001304890004c121c0013049d0004c12140013047d0004c12040013048b0004c123c001302fd0004c11fc001304930004c10c4001300090006c0bc4001b04250006c0084001b02ef0006c1a74001b03e30006c00dc001b049f0006c19bc001b000d0012c1a04004b06610012c1814004b05f50012c0bcc004b020b0012c0214004b003b0012c0bd4004b06a90012c0f64004b006d0012c020c004b00990012c02d4004b00e90012c11d4004b04770012c114c004b045d0012c1a84004b023f0012c0bdc004b02f90012c18f4004b00250014c0aa40053031d0014c0c8c005304430014c1714005300290023c0c04008f04fd0023c047c008f01350023c175c008f05950023c0a74008f02a30023c0cb4008f05270023c091c092d) (ReplayFast.packedGroup 3 0x382488000e091a000382448000e090e0003824e8000e090a0003823e8000e0902000382458000e091e0003817e8000e08fe000382188000e06b2000382318000e0006000581f780016000a000981f480026015600098211800260476000982f9800260c1e0009815b800260bd2000982c980026018600098175800260cc20009817b8002605e20009816e8002605260009822980026052a000982248002606060009823a80026060200098171800260cfa00098057800260162000980598002602a60009800a800260012001f81778007e0d3a001f80de8007e011a001f808f8007e0a7e001f814e8007e06c2001f82eb8007e007a047a8004c0004001304830004c0b84001303950004c10c40013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2e10002c0e54000b053d0002c0f7c000b03eb0002c10d4000b02030002c1424000b05630002c15dc000b01a90002c14d4000b05330002c0acc000b03710002c0f04000b01db029d4000e0002000382018000e0906000381708000e072a0003816f8000e064e000381e38000e07aa000383338000e094a0003820c8000e0612000382138000e060e) (ReplayFast.packedGroup 0 0x2c0f1c000b))))
def a13 : List (Nat × Nat) := [(1,0xf007083000e003e), (2,0x1a508003fc1c80de06082bc1580a0), (6,0x6ee362969823e0de06402c015a0a8050024411c04901f00e006e026010007c038008), (7,0x6220d2810406202f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23834b8008e040a002382ee8008e083e0023830c8008e004600298014800b60ad2002d8117800b60a42002d8015800b60886002d81be800b6048e002d8126800b60bd6002d8203800b60762002d82bb800b60a2a002d81db813ba005702e10015c0d64005703c70015c0dd4005703870015c17ac005703630015c0e7407a100298001800a600020029814b800a6090600298170800a606b2002981e3800a6040a0029820f800a6058e002981ff800a607be00298218800a6072a0029815a800a60a7a002982ee800a608060029817d800a6004a00298002800a605e2002981ea800a6090200298245800a6091e0029817e800a608fe00298249800a605be0029801c800a6093e00298193800a60cce00298252800a6083200298184800a6084e00298183800a6092200298246800a6091200298243800a6093a00298242800a608fa0029811e800a604460029817c800a60a4200298021800a607260029814e800a60886002980e9800a60bca002982b1800a6030a002980c4800a6035e00298203800a60d62002981d3800a609d2002982bb800a6076e05148011c000c004700010011c0a5c004704830011c0b84004703590011c0f1c004703d50011c199c004704a50011c1064004703090011c109c004703070011c12440047048d0011c1224004704870011c0024004706970011c08140047041f0011c0b1c004704030011c0e54004703ff0011c1864004703df0011c10c4004702b50011c14f4004705dd0011c0ba4004702df0011c0c9c0047049d0011c12140047047d0011c0014004702f10011c0bec004704250011c12040047048b0011c123c004702fd0011c11fc004704930011c00e40047049f0011c00940047066d0011c1114004701cf0011c1764004701a70011c002c004704710011c15a40047022f0011c1484004700230014c0aa40053031d0014c0c84005304430014c061c0053024d0014c15bc005306ff0014c0aec005300990014c01bc005302b50014c120c005304310014c0f1c005302e10014c0b7c005302f50014c014c005305710014c16bc005305d30014c16f4005302d90014c0b44005305130014c0b9c07f1002381788008e056a002382418008e05c2002381ca8008e05be002381938008e078e002381ea8008e0cce002382528008e0832002381848008e084e002381838008e0922002382468008e0912002382438008e093a002382428008e08fa002382188008e06b20023824d8008e0856002381c78008e03de002383258008e08f2002381b98008e0896002381de813d2001703c70005c0b84001703590005c0ffc001702230005c1484001703930005c110c0017018702f2400260906000981e38002605c2000981ac800260006000981ff8002600020009814b8002608060009816680026072a0009816f80026064e000981ea800260cce000982528002608320009818480026084e00098183800260922000982468002609120009824380026093a000982428002608fa00098240800260916000982478002605fa0009823f80026092600098218800260012000b834c8002e0d26000b830d8002e058e000b811d8002e0466000b81728002e05ee000b81748002e05f2000b823a8002e08ee000b83538002e0676000b81018002e040a000b80ff8002e03f2000b824f8002e05e2000b81758002e05e6000b817a8002e07ee000b83138002e00d2000b80148002e0d3a000b80058008e0076002383548008e0b7e002381a98008e00ae0023833d8008e08f2002381f88008e068a002381ab8008e004604a68014c01a4005303f70014c005c0053069b0014c014c005305bf0014c0d1c0053003f0014c19ec0053047b0014c0fc4005303510014c0d5c0053002d0255400260906000981e38002605c2000981ac800260006000981ff8002600020009814b800260806000981ca8002605be000981938002607aa0009833380026094a0009820c8002606120009821380026060e0009824880026091a0009824480026090e0009824e80026090a0009823e8002609020009824580026091e0009817e8002608fe000982498002608620009817d80026001200298174800a60d3e00298350800a605f20029817b800a6004200298175800a6083600298334800a6003600298073800a60c7a00298012800a605de0029834e800a6003e0029801b800a605e2002983378127a004b00010012c120c004b03c70012c0f54004b04810012c122c004b048f0012c0bf4004b047f0012c124c004b06670012c1294004b04310012c0b84004b02df0012c0ad4004b00390012c0014004b049f0012c19bc05e10021817080086072a002181ac80086040a05f48004c120c001303c70004c0b84001303590004c000c001303ff0004c0004001302970004c100c001303950004c0b7c001303270004c0f54001306670004c1294001304190004c0c24001304270004c0c1c001304910004c1234001304890004c121c0013049d0004c12140013047d0004c12040013048b0004c123c001302fd0004c11fc001304930004c10c40013043f0004c0024004302ef0010c1a74004303e30010c00dc0043049f0010c007c004302f10010c19bc0043070b0010c006c004302eb0010c0814004306af030c4007e07c6001f81ef8007e05c2001f81ca8007e07d6001f821a8007e0406001f82848007e0e2a001f82228007e0a62001f80db8007e0a66001f81578007e06ca001f81dd8143a001304830004c0b84001303950004c0b7c001303270004c0f1c001303d50004c199c001304a50004c1064001303090004c109c001303070004c12440013048d0004c1224001304870004c1274001304850004c11f40013043f0004c0d64001300030004c0ffc001300010004c0a5c001304030004c12040013048b0004c123c001302fd0004c11fc001304930004c10c4001302b50004c00e40013049f0004c0014001302f10004c19bc0013066d0004c01ac001300690004c006c001306570004c0bac001302c70004c0814083d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4810011c122c0047048f0011c0bf40047047f0011c124c004702df0011c00e40047049f0011c0e54004703270011c199c004704a50011c1064004703090011c109c004703070011c12440047048d0011c1224004704870011c1274004704850011c11f4004702fb0011c0094004704250011c19b4004700e90011c008c0053069f0014c1a84005300210014c0be4005302f70014c0bac00530669031e4008e0906002381e38008e0862002381708008e072a0023815a8008e0a7a002380048008e06b2002380018008e07fe002380008008e052e002381ef8008e0806002381ea8008e0cce002382528008e0832002381848008e084e002381838008e0922002382468008e0912002382438008e05d2) (ReplayFast.packedGroup 2 0x5b04830016c0f1c005b02e10016c0d64005b03ff0016c0004005b04030016c10c4005b03950016c0814005b06af030c400a60d320029811d800a60d2e0029810281c5a004704830011c10c4004700010011c100c004700030011c0a5c004703c70011c0b84004703590011c0ffc004702b50011c0014004702f10011c0f540047))))
def a14 : List (Nat × Nat) := [(4,0x1e00e103800f8060020), (5,0x6942000e106f03441920c105e82dc15209f), (15,0x1a508003fc1c80de06082bc15a0a0), (16,0x34a0ff070830413e091), (17,0x3c01c20ce03800f806002d), (18,0x10007803781820a003801bc09e02d), (20,0x2e806941fe0e4070833c182021), (21,0x1a5070836417c0bd05b027c13a08f), (22,0x1e00e106082a013e070)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47813e8011e0af2004782b58011e0a56004781e08011e03c2004781bb8011e09ea0047821e8011e0a76004782008011e02f6044a8022c0fa4008b05310022c15dc008b06750022c116c0b0d00418000801060906004182188010605c2004181ca80106006e0041817d8010607d2004180188010608220041816f80106064e004181e38010607aa0041833380106094a0041820c8010606120041821380106060e0041824880106091a0041824480106090e0041824e8010608c6004183398010600820045816e801160b92004582e78011608ca0045804f801160142004581798011608560045818180116041e00458047801160cfe03008020c0004008304830020c10c4008302e10020c0e54008300370020c0bec008303e90020c00c4008302df0020c0c9c008303c70020c0f54008306670020c1294008304190020c0c24008304270020c0c1c008304910020c1234008304890020c121c0083049d0020c118c008306730020c000c008302ff0020c17b4008305ef0020c0bd4008302f30020c1194008303d90020c059c008301690020c0c0c008306770180400de000200378018800de082200378241800de05c2003781ca800de05be00378193800de078e003781ea800de0cce00378252800de083200378184800de084e00378183800de092200378246800de091200378243800de093a00378231800de0ce600378174800de086200378240800de091600378247800de05fa0037823f800de09260037801c800de093e00378001800de05fe00378242800de08fa0037821f800de01f20037832b800de00d200378056800de00760037801e800de05e200378108800de006e0041816e801060b92004182e780106013e004180508010608560041818180106011e0041833f80c02007b066f0336400ee0906003b8218800ee078e003b81ea800ee0902003b8245800ee091e003b817e800ee08fe003b8249800ee05c2003b816f800ee0072003b824f800ee0002003b81ca800ee064e003b8333800ee094a003b820c800ee0612003b8213800ee060e003b8248800ee091a003b8244800ee090e003b824e800ee090a003b823e800ee05a6003b81f5800ee0cda02f0801bc0004006f0031001bc1044006f0483001bc0b84006f0395001bc0b7c006f0327001bc0f1c006f03d5001bc199c006f04a5001bc1064006f0309001bc109c006f0307001bc1244006f048d001bc1224006f0487001bc1274006f0463001bc19cc006f0003001bc0bfc006f0431001bc17bc006f02f3001bc1194006f0167001bc05a4006f0303001bc19fc060100318241800c605c2003181ca800c605be00318193800c6078e003181ea800c60cce00318252800c6083200318184800c6084e00318183800c6092200318246800c6091200318243800c6093a00318231800c60ce600318174800c600060031817f800c6000200318242800c608fa00318240800c6091600318247800c605fa0031823f800c60862003181ac800c605d6003181fa800c600120031817d800c6080a003181f4800c600460031800a800c6006200378057800de0cae00378370800de058e0037836c800de08420037832f800de05ba068c8011c0454004701130011c125c00470397024a40026090a0009823e8002607ea0009807c800260036000980188195a000700010001c120c000702e10001c0e54000702df0001c0c9c000703c70001c0f54000706670001c1294000704190001c0c24000704270001c0c1c000704910001c1234000704890001c121c0007049d0001c12140007047d0001c12040007048b0001c123c000702fd0001c11fc000704930001c10c4000703590001c100c000700030004c0f7c001302970004c0ffc001300090011c0adc00470023001bc0bbc006f069d001bc0f8c006f001f001bc1a8c006f0037001dc013c0077004d001dc01140077002d001dc0bc4007702f5001dc127c007702eb001dc01dc00770449001dc0ba40077069f001dc1a84007700ab001dc0be4007702f7001dc0bec007700f3001dc19bc00770669001dc18f4007700ef001dc03a4007705b1001dc016400770057001dc128c0077067b001dc11e4007703f1001dc0ecc007700b9001dc130c00770357001dc18fc007704dd001dc1694007702d5001dc0f74007702a3001dc0b2400770589024b4008e00120023815b8008e0906002381e38008e05c2002381ac8008e0006002381ff8008e00020023814b8008e07be002382018008e072a0023816f8008e064e002381ea8008e0cce002382528008e0832002381848008e084e002381838008e0922002382468008e0912002382438008e093a002382428008e08fa002382408008e0916002382478008e05fa0023823f8008e0926002382188008e056a0023801c8008e00c6002380308008e00ba0023829e8008e000a0023824f8008e0bb2002381788008e05e6002380398008e05d20023834f8008e0d42002380108008e01560023817c8008e05ee002381758008e05f6002380798008e0836002383348008e004a0023831e8008e01e2002380748008e0b62002380208008e007e002382508008e0cf60023823d8008e07e2002381d98008e019e002381ab8008e09c6002382ce8008e0992002382588008e05960023816c8008e0662002381538008e0ac204948004c120c001303c70004c0b84001303590004c000c001303ff0004c0004001302970004c0f7c001304030004c0e54001302df0004c0c9c001303d50004c199c001304a50004c1064001303090004c109c001303070004c12440013048d0004c1224001304870004c1274001304850004c11f4001304810004c122c0013048f0004c0bf40013047f0004c124c001304310004c0024004700290011c0bec00470023001dc0bbc0077069d001dc0f8c0077001f001dc00dc007702f1001dc127c00770425001dc19bc0077002d001dc0bac00770697001dc19a40077069f001dc1c7c007706a1001dc0be4007706a3001dc0bdc007706a9001dc03a40c79) (ReplayFast.packedGroup 4 0x11e0002004782418011e05c2004781ca8011e05be004781938011e078e004781ea8011e0cce004782528011e0832004781848011e084e004781838011e0922004782468011e0912004782438011e093a004782428011e08fa004781748011e08c6004783398011e0822004781ac8011e082a0047805e8011e0cae004781fb8011e05e2004781088011e0862004781f48011e056a0047829e8011e033e004782a58011e008e0049817c801260a920049800b801260442004982cc801260b0e004981858012609a6004981f08012608f6004980cc8176a008f04830023c0b84008f03950023c0b7c008f03270023c0f1c008f03d50023c199c008f04a50023c1064008f03090023c109c008f03070023c1244008f048d0023c1224008f04870023c1274008f04850023c11f4008f02e90023c0fdc008f02f10023c0d64008f04150023c0004008f04310023c0fa4008f02110023c14f4008f019f0023c152c008f06d10023c06b4008f04110023c0114008f02dd0023c02f4008f04630023c19cc008f02ff0023c08c4008f022d0023c0bdc008f04710023c011c009303010024c1404009301010024c0a24009305970024c15e4009302cb0024c09e4009306210024c029c009303d70024c11e4009303850024c0efc009303110024c154c0895004781598011e0002004782418011e0862004781708011e06b2004781e38011e0522))
def a15 : List (Nat × Nat) := [(1,0x7803840e003e), (4,0x1bb8d8a5a6030813c07c030016808003e011), (17,0x6ee36281840be01f), (24,0x78030013c09003800f806002d), (27,0x78030012007002780f806002d), (29,0x9703c01de07001f00c005a00e), (30,0xe807172aa04b809e03e01800bc05a00e), (32,0xa003c018009003800f806002d), (34,0x8003fc1c80de06782f814408e), (35,0x2c011007803801a20cf06002dc14209f04801c006002d)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3782b0800de065a00378195800de06ae00378161800de045200378321800de07ca0037823c800de094600378063800de0622003780928166a002305bf0008c19b4002303470008c00fc0023067b0008c0fc40023034b0008c00440b7900358212800f2006700350019c00cc0855002f8241800be02ce002f80b4800be0606002f833b80c02004f00170013c118c004f00030013c0bfc004f00010013c120c004f02e10013c0e54004f02df0013c0c9c004f03c70013c0f54004f06670013c1294004f04190013c0c24004f04270013c0c1c004f04910013c1234004f04890013c121c004f049d0013c1214004f047d0013c1204004f048b0013c123c004f02fd0013c11fc004f02eb0013c1984004f00230013c00dc004f02fb0013c0104004f00270017c1124005f02f10017c0834005f04f10017c011c005f02f30017c0b94005f01190017c1194005f01670017c05a4005f03030017c19dc0601002780208009e006e0027817d8009e0906002781e38009e07aa002782408009e0916002782478009e05fa0027823f8009e0cce002782528009e0832002781848009e00060027817f8009e05d6002780118009e08c6002782138009e060e002782488009e091a002782448009e090e002783308009e002e002782188009e0926002781708009e05be0027801c8009e093e002780008009e072a002781938009e093a002782428009e08fa0027800a8009e022e002780358009e015e002780238009e05e2002783368009e004e002f816e800be0b92002f8232800be0136002f8179800be040e02f48013c000c004f02ff0013c118c004f04830013c0f1c004f03d50013c199c004f04a50013c1064004f03090013c109c004f03070013c1244004f048d0013c1224004f04870013c1984004f04810013c122c004f048f0013c0bf4004f047f0013c0bac004f00230013c045c004f00470013c0bc4004f00970013c0004004f04310013c0b84004f03950013c0fa4004f03590013c108c004f04050013c183c004f02f70013c124c004f02df0013c00e4004f049f0013c030c004f003b0013c059c004f01690013c0c0c004f03010013c19dc004f02e50013c00bc004f02f30013c1444004f01df0013c15ec004f02d50013c09cc004f02710013c125c004f04a10013c03f4004f00270024c0d140975002f8000800be0906002f8333800be094a002f820c800be0612002f81e3800be07aa002f8240800be0916002f8247800be05fa002f823f800be039a002f8103800be0af6002f817a800be05b2002f8140800be0136002f8029800be0b5e002f801781252008f04830023c0b84008f03950023c0d64008f04230023c0004008f04310023c0fa4008f04050023c0f1c008f05e90023c13c4008f063b0023c0b94008f003b0023c059c008f01690023c0c0c008f0677018040106002e004182418010605c2004181ca8010606b20041801b8010605f600418211801060002004182188010607d20041820280106078e004181ea8010609020041824580106091e0041817e8010608fe0041833380106094a0041820c801060612004180018010605fe004181758010600460041823180106084e004181838010609220041824680106091200418243801060cc20041816f80106064e0041824e80106090a0041823e801060c46004180228010605ba0041801d80106022e0041808c80106002a00418232801060892004181798010605e2004182f48114200770483001dc0b8400770395001dc0b7c00770327001dc0f1c007703d5001dc199c007704a5001dc106400770309001dc109c00770307001dc12440077048d001dc122400770487001dc1274007706d3001dc1b74085500378231800de0906003781e3800de07aa00378333800de094a0037820c800de061200378213800de060e00378248800de091a00378244800de090e00378330800de05d60037800b800de086200378240800de091600378247800de05fa0037823f800de092600378170800de05be0037801c800de093e003781ca800de056a0037829e800de00060037817f800de000200378193800de093a00378242800de08fa003781ac800de08360037800d800de00d600378057800de00760037801e800de05e2003782f4800de078a00378018800de041a00378278800de05e600378172800de08ca003780b3800de02d200378181800de0cee03008018c0e54006303590018c14d40063054d0018c068c006301a10018c0f5c006301b501e74005e0906001781e38005e0862001781708005e072a0017815a8005e0a7a001782318005e0006001780008005e05be001781938005e07aa001783338005e094a0017820c8005e0612001782138005e060e001782488005e091a001782448005e090e0017824e8005e090a0017823e8005e06b2001781748005e0ce6001780188005e0556001782088005e006e0017817d8005e07d20017820a8005e017a001780208005e0232001780568005e0cae001781fb8005e05e2001781088005e0c72001783168005e008e001780248005e05f2001782a48005e002e004b81108012e0b32004b82c38012e053a004b81858012e08f6004b80d08012e0a9e004b80c28012e0a6a004b82a58012e031a004b80d78012e0786004b83588012e07ae004b82758012e04e205e08024c120c009302e10024c0e54009304310024c0004009304110024c0d64009304150024c0114009302dd0024c054c009301190024c0fa4009304630024c0bfc009302df0024c0c9c009303c70024c0f54009306670024c1294009304190024c0c24009304270024c0c1c009304910024c1234009304890024c121c0093049d0024c12040093048b0024c123c009302fd0024c11fc009302310024c08b4009302f70024c161c0093064f0024c0a440093027d0024c0c0c009305790024c0284009302d90024c1854009304070024c1254009303a10024c0424009303cb0024c14b4009305c30024c040c009302a70024c0e14009300650024c12e40855) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4a5000bc1064002f0309000bc109c002f0307000bc1244002f048d000bc1224002f0487000bc1274002f0003000bc0bfc002f0463000bc00cc002f0001000bc1214002f047d000bc1204002f048b000bc123c002f02fd000bc11fc002f0493000bc10c4002f0359000bc00e4002f0017000cc009c0033049f000cc107400330411000cc117c00330605000cc1864003302f3000cc082c00330211000cc0bd4003302f1000cc026c003303d9000cc014c0033002f000cc17240033013f000cc0464003300e3000cc02d4003300b3000cc00d4003302fb000cc0fa40033060f000cc185c003302f7000cc0b1c00330235000cc00ec003302f9000cc004400330037000cc0c0c0033010d000cc049c00330597000cc16f400330103000cc0064085500378241800de05c2003781ac800de072a00378000800de0862003781f4800de0c2e00378163800de08c600378208800de0c3200378105800de05ea003781ec800de005e0037804d800de078e003781ea800de090200378245800de091e0037817e800de08fe00378249800de05be0037801c800de093e00378193800de0cce00378252800de083200378184800de084e00378183800de092200378246800de091200378243800de093a00378019800de090a0037823e800de0cee00378180800de011200378080800de0b2e003781e5800de059600378087800de092a0037824d800de0856003781cb800de0502003781ba800de032a0037824b800de0c06) (ReplayFast.packedGroup 0 0x2f))))
def a16 : List (Nat × Nat) := [(8,0xe807172aa04b825804d01f00f006e03001780b405400e), (11,0x34a0f006002d014a0a203901c007c03401800b404a022), (23,0x3640f004081c00c2041), (24,0x77039017c0b005782a414a08e), (25,0x2d30184082021), (26,0x74038b955025c04f01f00c005e02d), (29,0x2c00f0068833c12208003801840bc020), (35,0x5801e00cf05f82bc1220700308178082020)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s17 := by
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
  exact h17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<920 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<920 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<920 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<920 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<920 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<920 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<920 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<920 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<920 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<920 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<920 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<920 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<920 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<920 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<920 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<920 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<920 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<920 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<920 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<920 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<920 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<920 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<920 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<920 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<920 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<920 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<920 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<920 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<920 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<920 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<920 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<920 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<920 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<920 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<920 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<920 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<920 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<920 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<920 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<920 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<920 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<920 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<920 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<920 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<920 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<920 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<920 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<920 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<920 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<920 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<920 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<920 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<920 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<920 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<920 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<920 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<920 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 21, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<920 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3669) : outRef i%2≠0 → outRef i/2<920 ∧ newAt (outRef i/2)=i := by
  by_cases he0_29 : i<1856
  · by_cases he0_14 : i<896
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
      · by_cases he7_10 : i<640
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
            · have h := routePg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
    · by_cases he14_21 : i<1344
      · by_cases he14_17 : i<1088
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
      · by_cases he21_25 : i<1600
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
  · by_cases he29_43 : i<2752
    · by_cases he29_36 : i<2304
      · by_cases he29_32 : i<2048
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
            · have h := routePg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
      · by_cases he36_39 : i<2496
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
    · by_cases he43_50 : i<3200
      · by_cases he43_46 : i<2944
        · by_cases he43_44 : i<2816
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
            · have h := routePg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
      · by_cases he50_54 : i<3456
        · by_cases he50_52 : i<3328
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
            · have h := routePg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3669 → wantedMask (newAt (0+i.val))=get4 s17 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3669 → wantedMask (newAt (64+i.val))=get4 s17 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3669 → wantedMask (newAt (128+i.val))=get4 s17 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3669 → wantedMask (newAt (192+i.val))=get4 s17 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3669 → wantedMask (newAt (256+i.val))=get4 s17 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3669 → wantedMask (newAt (320+i.val))=get4 s17 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3669 → wantedMask (newAt (384+i.val))=get4 s17 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3669 → wantedMask (newAt (448+i.val))=get4 s17 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3669 → wantedMask (newAt (512+i.val))=get4 s17 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3669 → wantedMask (newAt (576+i.val))=get4 s17 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3669 → wantedMask (newAt (640+i.val))=get4 s17 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3669 → wantedMask (newAt (704+i.val))=get4 s17 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3669 → wantedMask (newAt (768+i.val))=get4 s17 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3669 → wantedMask (newAt (832+i.val))=get4 s17 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 24, newAt (896+i.val)<3669 → wantedMask (newAt (896+i.val))=get4 s17 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<920) : newAt i<3669 → wantedMask (newAt i)=get4 s17 i := by
  by_cases he0_7 : i<448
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
