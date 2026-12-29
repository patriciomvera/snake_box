import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 6 then (if page < 3 then (if page < 1 then 0x3743c703683c62ea806f01b40920cf808f0cf4bcd00580530dc40500d181c107181bf0710bd12ea4b952e0c12704c812c2ea00ef03500d3093c24e0340ba701a4200011c202010cb932e0405d017805f03b00630428109041410402d40b402cc0b002240880210083009c0260094020 else (if page < 2 then 0x79c5df07a861c176cc322fc0bb22e6c157056c159039c0e417d0c302ec007101d0073016805916d405616b85ad0b082cb10ec2c009d8274097c3cf096848309783ce09743cd1204235074c3fb2fa8bd32eb0b982e14142050c14d05183762eac33503cc11304441100d203cb03783cc else 0x2ee06951a48701332cc9830e0c172edc452115445411c466f19b87361c3472411144481128444112c655111c6511124653101440b1c5c3bf0ed43b40ee85e90ee0c9530d0bf32ed42f20bc02d90b6c2821aa823e0908241179068a324cc8207dc1ef07a41e807b01eb07981ee07b4647)) else (if page < 4 then 0x12fc91727509d32464a3c2454a3b116c8f027789e110c03f00fcc8a727ec9f60e703a10e7439e26c885726bc9c720b09c526cc9ac1f9c9ae0ac026c250493c24e8939089c910241c90406d80fd228c89b01e0852211c6df1b8c7561b90cd2326cc3b2fe46c014d053314c851814646b1 else (if page < 5 then 0x1b6095f258c95e258895d2584aeb1a9c93524c4acf24ccb0a2b346871974acb2ba0af32b20ae619088d9183860f18486101844add2b64ad62b545d11750aca217caa82a9cabc2ad4ab42aa4aaa25c4a1d2964a1b1490523148895a255450a142050729004e124b49ea24a0a5c13084bd else 0x99424308681f0000411d03a809b0170b322cccb342cd8b5d2cdcb5e2d947c01ef47bc1eec7ba2a30b5529f0a7e2c88a7f2c8cb522d2ca602988a6328a07501d2c74e1d6475d1d6875f1d9472f1cb8a272be8b452840a1228507071c189ee27ccad327c09f12b446f81b746d61b686d9))) else (if page < 9 then (if page < 7 then 0x6f4ce135200ae3380d47006ccdf157455b155c552154454d152c54a13d04130f683870a3c5610d48cda3360b5f2d6c7532a68a3611dc9a80cec7ca1f087a11e1873a1ca471d1c4c6e51afc6b21a9469319c865718a45ff16f454914c04f21354472113440d0f543bb0e0830e0b80283 else (if page < 8 then 0x228203005023608b00e002ec0b9015404900ac02800bc7c136187ae361479734b0d813600d2735f8715348cd7b1be4d2035dc6e735d46de1aa0d711a20d1835b464435ac61835a4d0d15bcd09358cd621434d073584d6034104923570d5a0fdcd5833d4319354c2b4354026e08a8d49 else 0x2968cd907707d12d009a7359cd4b2808ae4280cb412d10ae12534adf2c305ee255093e24bc92724949092420906248887821d887521a4820207881b202c8170f4c5fd0f487160df838016ec3580d705fb098c5fa1aac6a9086068e16e068904382710430252042c25008c8230022c205)) else (if page < 10 then 0x2c20ce83394af60b7cb2c1f7ca431dcccdb0ccc06601201221f88010190c40810306f62d987db1d180bd2664990195899626709df267899b2654cdc05007f501b001f06c078f06c813433d0035030416420186c10bd80762a3876a267447418dc42204a48c434c8d3134bcd2d1f30865 else (if page < 11 then 0x29946f504e82d8111814a29180c035bc14e1b7073f07445d311307f31f487ed1f5811f048043c09100ed14682d218247d01fc87eb1da412f1fbc1c219400c433ccd7824dccdd1f509781f4c64f33b403725dccf81eccd1e33c8cec25f47763438d163450d11346868534706741a68697 else 0x361c0cf09a05621ef84401ec043d14c406204e00bf153001e0a8815300d00c311041e00af80be150083e1fa015504d486825802991f341e100c81cd008c0b104fc9360b102bc2cfc839038c75805783a4291021e0794064))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 6 then (if page < 3 then (if page < 1 then 0x36c016a04f0a6f36c0db036c006236c0db036c01250408db036c0db00f88db00500db036c0db036c0db014b0db005c4db036c0db004f48442a8830236c006536c05880534db036c03c5270c9c4000014504f812b05441eb09a017c08081420eac24c0910130020814c19f80ef0480587 else (if page < 2 then 0x36c016236c013136c0db036c0db01f8492c36c0db036c014e050cdb036c015936c0db036c0db036c0db036c0db00338db036c062a36c0db036c0db007d8db036c0db004a01320300db036c020736c0db036c014136c016436c0db036c013b1bf80b136c016536c01230818db00b90db0 else 0x36c0db036c0db036c0db036c0db036c0db036c0db036c0db036c003100c8db036c0db036c0db036c012436c0db036c0db036c0db036c0db036c0db036c0db036c00ea36c0db036c0db002c8db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0670)) else (if page < 4 then 0x36c0db036c0db036c0db036c0db036c011f36c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c098236c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db0 else (if page < 5 then 0x36c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db01d60db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c056f36c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db0 else 0x36c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c025736c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db0))) else (if page < 9 then (if page < 7 then 0x36c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db00488db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c00be36c0db036c0db036c0db036c0db036c0db0 else (if page < 8 then 0x5bcdb036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db0 else 0x36c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db0)) else (if page < 10 then 0x36c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db0 else (if page < 11 then 0x36c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db0 else 0xdb036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db036c0db0))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 6 then (if page < 3 then (if page < 1 then (0xec05e02b005eb01780b4057780b405600bec05e02d015ca42232805401a007003001480980112805401a00700300148090011a4052025004e9014809c04b4809c04a009e4052027012c9c22f26053019806c028013808800d9c05e027003e701780a404f780a404e007a503280a404b84042019008e101080740230807c0320118403e01d008c7c2331f088c7c2171f083c7813c03e010007c03401600747813c05e01f008003e01a00747813c05e01f008003e0160074742231c04e017007802000e80680196c03e01b005f601f00d802ed807c03a01bec03e01d00dfc03a01b005c642231804c016007002000c80580110807c032017ae01f00b801eb807c032017f806402e00788842e2210788024006002000880380180088802400a002000880380180088802400a003000880380180088802400a0030010004401c00c8802400a0030010004401c008a204d0088036680b402200d9a01d0088036d00e804401b3402200d005da011006802fa011006802e1408a02500a803400e006002e8812402200992029008802648064022009a4032011004c9008802400f48044012007c804401200783021808c02600b0038010007,0xda40d770d490d1c0cef0cd90c750c110be30bb50b880b5b0b450ae10ab30a850a580a2909fb09cd09a00973095d09470931091b08b7085307ef07d907750747071a06ec06bf0693067d061905ec05be05900564054e053804d40470040c03a80344031602e802ba028d025f0232020601a201740146011800eb00bd009000640000) else (if page < 2 then (0x510278124023c40a204f024d10278134023c40a204f026d102781340934f097d3c23f4f088d3c2174e06701b80a004f025011801d4e06701b80bc050027812801d4e06701b80bc050027811801d6c09e04b005cf026812c017ac09e04d025d2425f49088d20190068028012408c04400452019006802c014009204600452019006802c014009204400467027811c00f5c09e047003e702b813c08f3c092047003e7027812408f5c09e049023ff01f80bc03ffc07e03b00fff01f80ec05ff80ec05e01ffa03d0168077d01d80b403bec07603300dfb01d80cc057d80cc05601bf603f01d80cff01d80cc037f80ec06602bf407603300dfa03b01980aff01e80ec067e407202900ce202f0148047880c405e02d97847e5e1199784465e10b97841e5c0ae01f00c005e02a013003a5c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003b780bc056027968446580ac03600f006002d0150092580ac03600f006002d0150033680b404a00dc405a025006da02b0128037d01680ac04bf80ec05e02bd602f015802f580ec05e02b,0xcdb0cad0c7f0c510c230bf50bdf0bc90bb30b9d0b390ad50a710a430a1509e709d109bb095708f3088f08610833080507d707a9077b074d071f06f106c406960669063b060d05e005b205850558052b04fe04d104a3047604480432041c040603f003da0376031202ae024a021c020601a2013e011000e300b60089005c002e0000) else (0x2f2111bc03e010007903b01d00d0058fe07903b815ff81e40ee067b885aee214fb884bee2129b88446e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c3c4102071018f882040e2051f103881bc0a3e208103881bfc40e206f034f881c40de06dfe06f02780bff81bc0ce02ffe06f03580bf881bc09e02ffe07103780bff81c40de04fe206f03380bf881bc0ce04fe206f03580bf881bc0d604fe206d02680b7e81c40da02dfa07103681aed40ea03d01b80d806b02500abc81a4092029e206902480a7c81c40d2029f20710348127881a40ce029b0853ec212fb0847ec2111b0038010006102f01700b0020b0038010006102f01600a0020c205f02b807f0817c0b601ffa06102e8077e81840ba05bf20590248067c81840b2019f205902b8067c81640ae049f206102c815eae14fab8526ac0d603b01780b0057023005b881840a2011e2051024804708144092011e205102680470814409a011a204d02480478814409e011c20510278047881840a204f,0xc160c000b9c0b6e0b400b2a0b140afe0ae80ad20a6e0a0a09a609770948091908ea08bb088c085e0830080207d407a60778074a071c06ee06c006920664063605d205a405760548051a04ec04d604c004aa0494043003cc039e03700342031402e602b8028a025c022e02180202019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0x1ec0be05c02dc14c09601b7b82dc166097f705b82cc14f7e0b7059829fdc1720b704bfb82e416e0b3b905b82cc12f7e0b905b82cfc01800b105702b0120030f105882a4123e20b105682a7c41620af054f702f81600af055029805dd80b005682a814808c0167602f01600ad0550230059620ad0528237ac1760af055f582bc15a0abb805802a414c0a404400a3a01700b00548298148028e805c02a414c0a404400a3a01700b00548298110028e905c82a414b720a90528226e41620a9052dc82dc1520a7b7054829c10f6e0af054829fa41ca0a9052d882b41520a5e405a02b01500a505102139415a0a9052ef02f814009f04d025803db80bc050027413408c00e6d82ec13e09bdb05d8274137b609f04e826eec13e09d04dec02e014009904b0220031ae0b704f825f5c16e09904bdb827c132097d0058028012208c0440042b0138090046822810800ccd056827411b9a09d0488237201300900448218108008c90548264113520990488226040f2071030c081fc0f20618103f81e40e30207f03e8186fe171bf853efe12fbf847efc0fe04001fc0f4076037017afc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafc0fe03f81e80ec06e02f00fbf81ec0d603bfe07d03d80eff81f40f605b,0xe9d0e470e180de90dba0d8b0d5c0d2d0cfe0ca80c790c4a0c1b0bc50b6f0b190aea0abb0a8c0a3609e0098a0934090508d608a708780849081a07eb07bc0766073706e1068b065c062d05fe05cf0579054a051b04ec04960440041103e2038c035d032e02ff02d002a10272025c02460230021a01b6015200ee008a005c002e0000) else (if page < 5 then (0x8003841bc0d806802800c1fa0dd0668277f41c20dd04ef0837419a09dfd06e836c13bba0db0668277841ba0db04ef083741b60cdfa06f03701b60ca04d016be41c20d904cf08364192099f90708364193c20d906b8267e41c20d906bf083641ae0c9f606f03601ae0c604b015bc01c00d10670320120050f10708344193e20e10688337c41c20d1067f8834419e0c9f1068833c19bdc0de068033c1940c602767832c18e08fdc06803341940c40460133b01a00cd065031011804cec06e034019a0ca0460133b01b80cd065031011804cec06e034019a0c40460133ac1b60cf065f5836c19a0cbeb0678334197b60cf066832fa01a00c90630310110048e806c03401920c40440123a41b20d1064ec832418e089e9064831c18bb20c906383179c1ae0cf063f3833c1920c7d7067832418fa20cd06483179419a0c9062ff82fc16e09fff05f82dc15ffe0bf05d82defc1760b7057fe030017a0ba05a02b0079f80c005e82e816809c01e7e030017a0b40560270079fa0bd05d8276f41760ad04efd02f81780bb0590268075f40be05e02ec15409a01d7d02f81760b20550268075f60bd05d82cfe01800b905a02a0130038f905c82dc133f20b905b82a6e416e0a904cff83dc17e0b7f605f02e016e0b205300dbd81700b7059029812c036,0xef40e9d0e6e0e3f0e100de10db20d830d540cfe0ccf0ca00c710c420c130be40b8e0b380b090ada0aab0a7c0a4d09f709c80972091c08c60870081a07eb07bc078d075e070806b206830654062505f605c705980569053a050b04dc04ad047e044f03f903a3034d031e02ef0299024301ed01be01680139010a00db00ac00560000) else (0x13601b9900ccb805e440231e00f8d006c5802e240130e0078083e41e20e18083f41e20e18083fc1e20e18083fc1f20e18083fc1f20f18083fc1fa0e18083fc1fa0f18083fc1fa0f98003fc1f40f607703780fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07eff07d03d81dc0de05f01fa020fd07a82f7f41f60f5076ff83ec1b60bbff07d83ac177fe0fb075836ffc1fa0fb05dff83f41f60dbff07e83ec1d7f20f707a83a7fc1ee0d705bff83dc1ce0b7ff07c83dc16f0007883b81d80e806802c2000f107703b01d00d00387883b81d80e806802c00e10007883b81d80d005801c3c41a20b1038c041e20b1038f883a4162071f107483440e30107883a40e3fc0f007783a819c0ae0377f03c01de0e606702b80ddfe0f107782bffc1e20ef067ff83c41de0e7f1076833415be20ed07282b7c41da0eb056fc03c01d20e607203200d1f00f007483981c80a80347883a41920a9f907883a4153f20f10748327c41d20e5054f883a41ce0a9f1074839c193ec0ee074039c18c0a60334001c20de06e03601a0060e106f03701b00d00500182000e106f03701b00a00304001c20de06e0340140060,0xda90d940d7f0d6a0d550d400d2b0d160d010cec0cbc0c8c0c5c0c2c0bfc0bcc0b9c0b6c0b150abe0a670a1009ba098a095b092c08fd08ce089f08700841081207e307b40785072e06d70681062a05fb05cb059c056d053d04e7049104620433040403d503a60377032102cb029c026d023e020f01e001b1015b010400ae00570000)))) else (if page < 9 then (if page < 7 then (0x1080240021550a7e20baa854182811400aa8052b103d3e295c0c08600352a102ff03000fc040fc06001f0081f00c003c0103c01800700207003000c0040c002a81033018004c020640300090040c005d0100075800ae02000bb001580400166002a0080028c004f010003d800850207a82cc14a0750198097e81b20d2f003641a4fa83d3e20f0f881c3820c0d982cb66032d282934a024808207fc0fff607bf703bf781bfb40dbd606be9034f08187740bbb605bd902ceb815f440a39e04fcd026e5812f1c08f7e03fbd01edc80e6dc06f62031af017d680b6ac05752029a7013d080867c03f3a01d,0x741071d06f806e006bc0697067f065b0643061405e505b6058705580536050704d804a9047a044b041c03ed03cb0382035f033c0326031002fa02e402ce02b802a2028c02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0xc805c0130806402f1604b015806c01800b801b500cf40332c05600b9600d005d600d005c7013801e700b801e7004801ee009003d801e7e07f01fbc91dfe7c07e01f3bf1dae7807c01e3b51d544e7d58e87d50e83d08e5a26be8472f9a81d406ae5c719133f2c38cccc0e603371838189978b1c0e640720193811bbe6007001825a06d016b6d1b1e5606b015b631ac44abac0d3b27033809da70d13260330099a20ceb978c92241900180040c9463511de4a31be4831ac740ba01d63631088df1b188f1a188711183446b1a02d0069830bf37e0bcb1602b0059790ba3740b76223888144022b745a787813c01eb4c59387013801c860130018ad0555,0x7dc07bd079d074607330721070006df06bf069e067e065e063f062e060a05f205ce05b60592056d0555053d0518050004dc04b7049f047b0456043e041a040203de03ba03a2037e03590341031d030502e102c902a40280025b0243022b020701e201ca01b2018d016901510139011500fd00d800b4009c00780060003c00180000) else (0xd982ec16ff00d25c01e008003881b80d80610168046bc1440910478213801b2072f001479d0cbf5f8ad3d60cb055fd83ac197da0eb055f783a41cfd60e7fb06d832f741b609bdd06d832f6c1afd40da066032c11404add05082777413a09bd905c826764142099b9050826764132097b904c825e841320979d04ce5823c1175608f045cd823c1171e08d045e3823c10f4e08f043cb823c10f1e089043c5821f781ac057bc0d604bda06b015ef03681af3811c04fbc0ce027de067023e50228097a819404bec0b604bbe05b00ddf02d812fd81740b77c0ba05bbe05700bf702f815ef815c08f7c0b2057f403a00df404201d8403a00df403a01be806c01b0807403764042019e404201984032009e4032017,0x88c0869085307e207a60783076d0755073d071b06f906d706b506a0067e065c063a062505dc05ba0598057605540532051004ee04cc04b7049504730451042f040d03eb03c903a7039203710350032f030e02ed02cc02ab028a026902480227020601e501c401a30182016101400120010000e000c000a100810060004000200000))) else (if page < 10 then (0x1b40d6b24219ad0211ff06f833f6381fc0be01fff070837ed01380980427e03e01ea0e405a7000e71a069780023aa852b03f817809e04902300c005e02000880225607f82f81700b7053007c02e007aa821c10c04400a0030014808002200ee105a028413e084aa800a00349c0f107703841bc0ca063013ba11c0c1680a505102100d4066016cc80e405a0294144084016f4238c81a80cdf507e83e7841680a10488212000f1077034019a0c905802880e10a045013c09a02a00d004401c00bf107503a41920a2f1076839815a0a29a84cc07f037813ffc1de0e4057828bfc1de0e4067828b4a0ad054ff83c41de0e40517883bc1c80cf0517883bc1c80af0517d03801b2a703380e406e02f01500a004f026812404400e8101092803400c00520260120022b80dc04601f00c005e02600b0038010007d0058028012208c0438042000f907b03c41c20c905c01e3401600a0048822c110010ee06e02f015c0a004f01f007c03400ec4457f111ee02f014009e03e013808003e00e003d701b80bc04b01f00c005e01f00b00380179c0ae04f024011e00ee605702a014e0a20437f03801be0ce04f017b801800a104f02400414806401e40d0057028013c0920088003fc1e20eb06f036c17d3901cba81cc0e40515d02d01660a20197703781a00cf063022c09ddc0be05802bc14c08604200ba3c05e010007c0340160076b0278130097047f9313ff7f13ef6b13cf57139d1022810c084da05d027013608a,0x10ed10d810c010a810861054103210030fc70fb10f9a0f840eea0e780df80dbc0d970d320cbf0c670c350c120bd60b650af40ab80a7c0a3e0a0209c609a30967092b08ef08cc0834081d07c6073c06e60682062c05b0058b050f0485043c03f303aa036102f0029902820253021701c1015e010700cb00b3009b0083006b003c0000) else (if page < 11 then (0x10007c83d81d00d805c74238b83940d4066aa825a12b04bc0dc04f01f008003e00e9684ac05f027807fa11c640de04f017f4238c955025c0ae03700f806002f014803b800b705adfc19c09003701780a004f018008002200e005eee358d5409702b80dc06701f00c005e02d0074001f80f107603a41c20de06d03601940c405882b414a0608003fc1f20f407883a01ce0e40560288108070aa80ae05401b80d004901f00e006002f01480980232403a01b00c60620220091d08e3207103780bf901980c504267828812208f0427f83b81d00e705f02dc1600af0426782bc14408f0425540b082400e206102f013c05e02000e804401d2d09582c00e004802000dc06102f014009e030010007402200ed2028013203f01d80be350f883fc1bc0be05d02cc14009903f010007802f00f006be210007f83781b60c005f02dc1660a004d826412c09004401f809e040018007401c00c8d03800b401dd540a703380e206e02f016c09e04900ff083641a00cd065026411808402651027c12208f04272032018a084d283c41d20c90560288109a507881c6aa047813c05e02d80f804001f00c803b841ba0d906682d010955023c09e02f00f803e01d00d00476381fc0be04fd8e14e03b81b80bc050027803801788845a223e80703fa05f02f01760b204d4c81c00d967828813e08f0427f837c13f5e0a204f823c109b1c0c205f027e22111887f6385380dc05e028013c09a00e003f0837c13f8804470007f83b81bc0be05b826c0fdbbc4c3888452223b4c21d8003841bc0cd0648283f01ea0e405a01d32589074e893f4489373a892763895f6381680adb6c4b72a0153e01c00d906b03200b1f00d906b0320130058,0x1369131f12e01260122211e311561133109b108310030f440eac0e050dad0d6e0d3f0d030c930c570bbd0af00aa609e608cc089b081b07ab076f074006e906c6064605fd058a055804e504c004a8045f043b03ff03dd03a1036f034a02d702b5029d0239022101fc01e4019a015e0146012e011600fe00e600c100a9009200490000) else (0x1c0cdde6b134e89044461c007c03c41de0c005c82dc1680ae054827413009004782100f206e02000bc039800be05a027c13409004781fc0f206e027810006002d00c802fc419c0c005c82dc15c09004781fc0f2071037010007c03000e7883b81800b905b82c015208f0207f83d81e20ee07082f80fd800a9037813c08002fff07883b81c20be05b82d013e09604201fbe01e20ee067830016808f03f010007e02ff106002e416e0b005702a412208f03881b808003e8802400c204f018006402200e0047883b81bc0c005f02e416e0ae04801f80f2071037013c08003e018007001db1cc941c007882dc13c07f03c81c40dc04f01f007002200e005e002d015207f037813c081b1c12006e02f014009e04d01800b402200e004001f8417c0b404f826812c08400f78834419c0c004881fc0f206e02f010007c00ed006002d01600ae054824411607903881b80bc04f02000f806001f00c803800f5504b425605701b80bc04f01f00ec06002f00f806401c00bc005a02a40fe06f02000be2c05480c405e011c9426012608283801b3078834016e0ae04e826012008f03c81b80bc03e01c00c005e01fc941c00d982dc15c06e02f00f806002f00f807002200e005e7830011e07f02000ffe41e20b705802a414c088f107202d01620af0528288109a50a7030014407b03701780a004f020003a1e08f02780bc03e010006801dd40da067032c1150007083781b00d004ec001fe0f107203841bc0d705f028814009f030007b601a00cc0648318110084e0053822007f03881780b604f01f00d805e011dc05002380f806002f010004401c007ce04802000fe071030813c07c03001780800239c06e02f014009e03e01800bc01c009003e701b80bc05002780f806002f0070034017b1c22208003701840bc050027808001d7c0bc05d82c815409a8e846c1b301f80bc03f6980c202100fe2211186941cbf20e105c028013209604453819c06e02f014009e046005ff0380180081038ec72aa053819c06e03581780a004f00762205400a32518343801b305a5a600e00622c11406940e2031008da62aa08b04501a508802400e2050010004401c008,0x18a11751168615bb154b14f514ac1422139812f41283119110c3106d0fc60f630ecc0dcd0d0c0cb60c780b5c0a9b0a5209fc0999090e08a9086d0823077e072806900614057d04f3046903e903a00355032302f1029b023701fb017b0156011700f200a70000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<754 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3463 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x80000800000000000000200002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000080000000000000000000000010000000000000000000000000000000000000000000000000102800000000001029042002101801002004000000000010000800010000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3464 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3464 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3464 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3464 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3464 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3464 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3464 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3464 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3464 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3464 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3464 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 50, refAt (704+i.val)<3464 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<754) : refAt i<3464 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_6 : i<384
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3464, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<754) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3464, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<754
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ab81ae806ae068201ab82f1806ae08fa01ab81a7806ae069201ab81a2806ae08fe01ab8158806ae03ea01ab80f8806ae074601ab80d580c56018a0315806380c5606ae031581f280c560a5a02d680d5c0d1c0357004f00d5c073c0357034100d5c0d3c0357034500d5c07c40357047d00d5c0d24035701e900d5c07b4035705e300d5c0d740357031100d5c15cc0357035500d5c081c035704f300d5c0c04035704ef00d5c12640357047500d5c13ac0357038d00d5c14840357039d00d5c0e94035703ab00d5c0eb40357047300d5c0ebc035703b300d5c0edc0357056f00d5c0f0c0357053500d5c0f5c035703db00d5c121c0357020900d5c0f74035702f700d5c0f7c035703e300d5c122c0357051100d5c06ac062b03b5018ac1294062b05d9018ac177c062b05cf018ac14b407c901ab81a3806ae009e01ab80e7806ae068201ab81a7806ae068a01ab80f8806ae03ea01ab823e806ae069201ab8158806ae056601ab80f4806ae03da01ab82f1806ae06ba01ab8188806ae09de01ab824c806ae08ea01ab8275806ae071a01ab8290806ae073a01ab81d2806ae075601ab81d6806ae08e601ab81d7806ae076601ab81db806ae0ade01ab81e1806ae0a6a01ab81eb806ae07b601ab8243806ae041201ab81ee806ae0ae601ab81aa806ae040e01ab8279806ae062a01ab81ef806ae07c601ab8245806ae0a3a01ab825c806ae06e201ab81ba806ae0a2601ab81d3806ae073e01ab8255806ae08e201ab81c0806ae06fa01ab81b2806ae0a0a01ab81dc806ae0a1e01ab8293806ae0a5e01ab81c4806ae01de01ab827b806ae0b7e05ba8077c0f9401df04f9016b4013e068e004f82b98013e06aa004f81038013e09e6004f81808013e09de004f824c8013e08ea004f82758013e071a004f82908013e073a004f81d28013e0756004f81d68013e08e6004f81d78013e0766004f81db8013e0ade004f81e18013e0a6a004f81eb8013e07b6004f82438013e0412004f81ee8013e05ee004f81e38013e06ca004f82828013e0772004f82898013e074e004f81cf8013e0956004f82388013e09f6004f81c08013e0a22004f82938013e0752004f82428013e07b2004f82ee8013e066a004f80778013e054a004f825f8013e0ab6004f82958013e08f2004f81b78013e08ee004f82c98013e076a004f81c48013e06fe004f829d8013e08fe004f82c38013e08fa004f81d18013e072e004f81a48013e0192004f81ca8013e020a004f82e68013e0722004f82708013e071e004f81778013e0716004f82c28013e00b2004f80178013e0006004f80248013e0952004f8027806ae01e601ab8000806ae0b1601ab806b815f201df05dd0077c0d1c01df04ef0077c126401df04750077c13ac01df038d0077c148401df039d0077c0e9401df03ab0077c0eb401df04730077c0ebc01df03b30077c0edc01df056f0077c0f0c01df05350077c0f5c01df03db0077c0f7c01df03e30077c122c01df05130077c0e9c01df039f0077c149c01df03a10077c0ea401df03550077c0d7401df05e30077c152401df03890077c03bc035700cb00d5c165c035703e500d5c11dc098500ef81b2803be0a0a00ef81a3803be08ea00ef8275803be071a00ef8290803be073a00ef81d2803be075600ef81d6803be08e600ef81d7803be076600ef81db803be077200ef81de803be0a0e00ef8285803be0a2200ef81aa803be0bba00ef82f1803be0abe00ef81da803be0a2600ef81d3803be073e00ef8293803be0a9200ef81c4803be0af200ef817c803be066a00ef82b9803be040e00ef8279803be060200ef8277803be093200ef82b7803be078600ef829a803be07ae00ef81ed803be090e00ef8104803be07ba00ef817b803be097200ef81b8803be06ea00ef8255803be08e200ef81c0803be06fa00ef82e9803be069200ef823e803be067e00ef81a0803be09da00ef82c9803be098a00ef80e8803be03a600ef81cd803be098600ef81ad803be072e00ef81b7803be072a00ef82e2803be072200ef81c7803be071600ef82c2803be01ca00ef8270803be06f200ef8017803be089200ef8222803be095e00ef8182803be09aa00ef822d803be009200ef81b3803be094200ef8098803be031e00ef80cd803be023e00ef8096803be031600ef819c803be083e00ef813780efa01cb036f0072c0d9401cb05050072c0d1c01cb04750072c13ac01cb038d0072c148401cb039d0072c0e9401cb03ab0072c0eb401cb04730072c0ebc01cb03b30072c0edc01cb03b90072c0ef401cb05070072c142c01cb05110072c0d5401cb055f0072c0ed401cb05130072c0e9c01cb039f0072c149c01cb05490072c0e2401cb05790072c0be401cb035d0072c0bdc01cb04b90072c0dc401cb04ab0072c11c401cb03810072c0dec01cb03770072c0f9c01cb007b0072c0dcc01cb04410072c039401df01ab0077c0c1401df04d50077c15ec01df03670077c026401df019b0077c022c01df00ef025dc14240977017b025dc00c409770189025dc063c009100ef8179803be01ce00ef8021803be0a8200ef80288004201cb02f30072c0d9401cb05050072c0d1c01cb04750072c13ac01cb038d0072c148401cb039d0072c0e9401cb03ab0072c0eb401cb04730072c0ebc01cb03b30072c0edc01cb03b90072c0ef401cb05070072c142c01cb05110072c0ed401cb05790072c0d5401cb04ef0072c0bd401cb01a50072c0d8c01cb05610072c039401df023d0077c048401df00f70077c12ec01df00ef02f2c045c0bcb001102f2c010c0bcb03bf02f2c14240bcb045f02f2c05ec0bcb003102f2c03340225023d811e80d820bc7035d02f1c0cd40bc7034702f1c15cc0bc7035502f1c081c0bc704f302f1c0c040bc704ef02f1c12640bc7047502f1c13ac0bc7038d02f1c14840bc7039d02f1c0e940bc703ab02f1c0eb40bc7047302f1c0ebc0bc703b302f1c0edc0bc7056f02f1c0f0c0bc7053502f1c0f5c0bc703db02f1c121c0bc7020902f1c178c07b9) (ReplayFast.packedGroup 4 0x5630158c02a4056303d30158c0f3c056302f70158c0d94056305050158c14840563039d0158c0e94056303ad0158c11cc056303af0158c0ecc056303b70158c0ee4056303bd0158c141c056303550158c12e4056303710158c0e040563037b0158c0ddc056303750158c0df40563050f0158c149c0563052f0158c13e4056303890158c0164056301ed0158c07c4056304e10158c0de40563002f0158c000c056304490158c0ac4062b05a3018ac0084062b04b5018ac028c062b0065018ac0264062b007d026c40ac6064202b181ae80ac6064602b1808780ac604a602b181b080ac6063602b1811780ac6096a02b1803280f2a03e3005900f8c0c8403e300a900f8c0bdc03e303e700f8c005403e3007b00f8c0dcc03e3009900f8c110403e300a700f8c028c03e3002900f8c008c03e303ff00f8c0c8c03e3010b00f8c013403e3025300f8c0ec403e3042300f8c08fc077d01ed802c807b6035601ed8270807b6005e01ed8001807b6009201ed8029807b6014e01ed8014807b60112009880d5c01640357001500d5c01ec0357009900d5c029c035700a300d5c0124035703ff00144013e068e004f82778013e0932004f823a8013e09d6004f81c68013e0a42004f81ce8013e074a004f81d58013e075a004f82398013e075e004f81d98013e076e004f82b78013e0786004f829a8013e07ae004f81ed8013e07be004f81f18013e0916004f82898013e0752004f8027806ae03d201ab80e7806ae03da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4750158c13ac0563038d0158c0eac056305130158c0e9c0563039f0158c12ac056304710158c13ec0563037f0158c13bc056304990158c1214056303d90158c0d740563) (ReplayFast.packedGroup 0 0x158c0d1c0563))))
def a0 : List (Nat × Nat) := [(39,0x3c41800b905b82a411e040), (114,0x7f03a01c80d006002d01600ae04e824411e08803c81b808003e016809403200b), (119,0x9f82000f6077033c17c07e), (213,0x15c09e04801b80bc03e01800bc05a01f00c804401c00b), (246,0x155015c09e04801b80bc03e01800bc05a02500f806402200e), (248,0x12d093040c0ee06f033c15c09e048023c0e206e02f80f805e02d00f806402200b), (286,0x74034018c0c40600220090040), (344,0xe320ff077033c1800ae048023c0e204001f00b404a019)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39100fbc0e3c03ef038b00fbc161403ef057300fbc13bc03ef049900fbc0edc03ef056f00fbc0f0c03ef053500fbc0f5c03ef03db00fbc0f7c03ef03e300fbc122c03ef036500fbc141403ef03b900fbc0ef403ef050700fbc0d5403ef04b900fbc0dc403ef038100fbc0dec03ef037700fbc147403ef037500fbc0df403ef03e500fbc14b403ef033500fbc14a403ef03c100fbc0bfc03ef037900fbc111403ef05c700fbc07dc083f01f3020fc0b5c083f0345020fc0b8c083f04bd020fc13c4069902ff818180bfe05ee02ff81f380bfe05e602ff800a80bfe00f602ff81b980bfe087a02ff820f80bfe0b8e02ff801180bfe05fe04a180db81286005a04a1800881286084203be819ac0bdc066b04a5019ac0d1c066b04ef019ac1264066b0475019ac13ac066b038d019ac1484066b039d019ac0e94066b03ab019ac0eb4066b0473019ac0ebc066b03b3019ac0edc066b056f019ac0f0c066b0535019ac0f5c066b03db019ac0f7c066b03e3019ac122c066b03e5019ac14b4066b0513019ac0e9c066b039f019ac12ac066b0471019ac13ec066b037f019ac1444066b03b5019ac0414066b0485019ac0f64066b0573019ac0d54066b0341019ac164c066b035b019ac136c066b03c9019ac0d74066b0563019ac02a4066b0301019ac13b4066b039b019ac0e5c066b0395019ac0e44066b038f019ac0e2c066b0585019ac1474066b04b9019ac0dc4066b0375019ac0e04066b037d019ac0d94066b0505019ac0ee4066b050f019ac14dc066b051b019ac116c066b04e1019ac0de4066b0003019ac1724066b0443019ac1114066b03b1019ac0cd4094305810250c03c40943058b0250c03a4094300d7026e4116e05ee045b82528116e077a045b82838116e0972045b81b88116e06f6045b81bb8116e09de045b824c8116e090a045b81ec8116e08ea045b81f38116e002a045b803d8116e06e6045b821e8116e083e045b80118116e0146045b80788116e0136045b82c78116e0b16045b821781372083f02f3020fc0c0c083f0305020fc100c083f01bf020fc0094083f02ff020fc06dc083f002d020fc0044083f00e701df408560632021581a3808560ae6021582778085609320215823a8085609d6021581c6808560a42021581ce80856074a021581d580856075a0215823980856075e021581d980856076e021582b78085607860215829a8085607ae021581ed8085607be021581f18085609160215828980856074e021581cf808560a4e021581d0808560752021581aa808560a5e021582db808560712021581f2808560b2e021580628085609f20215825e8085606be021581a68085609e2021581648085604320215816a808560582021580fa8085609fe021580dc8085206730347019cc11d4067304eb019cc0e34067303ab019cc144c067303a7019cc0e7c067304ab019cc11c4067304fb019cc0dfc067304ef019cc126406730485019cc0f6406730521019cc0e74067303a5019cc0eb406730473019cc0ebc067303b3019cc0edc0673056f019cc0f0c06730573019cc0d5406730341019cc164c0673035b019cc136c067303c9019cc0d7406730563019cc02a406730301019cc13b40673039b019cc0e5c06730395019cc0e440673038f019cc0e2c06730585019cc0cfc06730535019cc0f5c067303db019cc121c067303dd019cc0bdc06730365019cc1414067303b9019cc0e0406730511019cc149c06730339020fc0664083f0357020fc14bc083f03b5020fc0414083f03ff020fc0264083f056d020fc01f409b103ff81b280ffe0a0a03ff81a380ffe08ea03ff827580ffe071a03ff829080ffe073a03ff81d280ffe075603ff81d680ffe08e603ff81d780ffe076603ff81db80ffe077203ff829d80ffe067603ff807a80ffe032203ff82d88062a06af038901abc13dc03d9033981a380ce608ea0339827580ce6071a033981d580ce60a26033981d380ce6073e0339825580ce608e20339827d80ce606fe0339827780ce609320339824280ce607b20339829080ce6073a033981d280ce6075a0339823980ce6075e033981d980ce6076e033982b780ce60786033982b980ce606aa033981a080ce60b26033981ad80ce609b6033981e480ce606ba033982b180ce601520339818080ce609da033981cd80ce6072e033981ca80ce60722033981c780ce60716033982c280ce6067e0339817b80ce60a6a033981eb80ce607b6033981ef80ce607c60339824580ce60a3a0339825c80ce606e2033981ba80ce60702033981be80ce606ca0339828280ce607720339828880ce607ca0339815880ce6076a0339825280ce6020a0339818180ce60a5a0339811380ce6062a0339827080ce606f20339822180ce6088a0339819c80d5e0a52035781e080d5e0b8e035780fb80d5e03e60357816b80d5e068a0357817180d5e097a0357827880d3206730301019cc0d1c06730475019cc13ac0673038d019cc0eac06730513019cc0e9c0673039f019cc13b40673039b019cc0e5c06730395019cc0e440673038f019cc0e2c06730585019cc12ac06730471019cc13ec0673037f019cc000c06730521019cc0e74067303a5019cc0eb406730473019cc0ebc067303b3019cc1444067303b5019cc0414067304ef019cc1264067303b7019cc15bc067303c3019cc14d4067303d7019cc0f6c067303df019cc0f8c0673048b019cc0f9406730485019cc0f6406730573019cc0d5406730341019cc164c0673035b019cc136c067303c9019cc158c067300a9019cc147406730365019cc1414067303b9019cc0e040673050f019cc14dc0673051b019cc1724067303b1019cc0cd406730581019cc168c067300f1007440cd6044e0335829680cd606060335818080cd6068e033582b980cd6060a0335802e80cd6037e033581e080cd603ee033580d880cd604f20335816a80cd605ae0335827f80cd6037a0335817180cd6059e0335818b8087a062b0015018ac01ec062b0099018ac028c062b0025018ac100c0045) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1f78238807de09f601f781bf807de09de01f7824c807de090a01f781ec807de06d201f78290807de073a01f781d2807de075a01f78239807de075e01f781d9807de076e01f782b7807de078601f782b9807de06aa01f781a5807de08fa01f781a0807de0b2601f781ad807de09b601f781e4807de06ba01f782b1807de015201f78180807de09da01f781cd807de072e01f781ca807de072201f781c7807de071601f782c2807de0a6a01f781eb807de07b601f78243807de07ba01f7817b807de097201f781b8807de06ea01f781c0807de06fa01f781b2807de0a0a01f781dc807de0a2201f78287807de067201f7818c807de042a01f781da807de094a01f78082807de060601f780fb808ae018e022b829d808ae06be022b823f808ae036a022b825e808ae0bc2022b81a6808ae09c2022b81bc808ae09e2022b8001808ae0b92022b8221808ae0892022b8223808ae0432022b81d8808ae0b32022b8109808ae04fa022b80f9808ae05a2022b82e3808ae0496022b8124808ae0456025e80fbc0bdc03ef03ab00fbc144c03ef03a700fbc0e7c03ef034700fbc11d403ef04eb00fbc0e3403ef059300fbc0d7403ef033900fbc085403ef04a500fbc0c0c03ef04ab00fbc11c403ef04fb00fbc0dfc03ef052100fbc0e7403ef03a500fbc0eb403ef047300fbc0ebc03ef03b300fbc144403ef03b500fbc041403ef031900fbc0d6c03ef00a900fbc0c0403ef04ed00fbc0e6c03ef039700fbc0e5403ef) (ReplayFast.packedGroup 1 0x7de068e01f7823a807de09d601f781c6807de075601f78289807de074e01f781cf807de0956))))
def a1 : List (Nat × Nat) := [(251,0x7c03c01dc0c005c82dc15c0ac04e824011e040), (383,0x12d08181c20de05f02d013e09d048023c10805f028013c06002f016806402200b), (394,0x5702400dc05001f00c005e02d00c804401c00b), (427,0x363955043c0ae04f02400fe06e01f00c005e02d012806402200e), (511,0x69425e0c004001fc0dc050027810007c00e), (557,0x3819b1caa81c006f033817c0b4057029413a09004782100dc05e028013c06002f016806402200b)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3580f9800d60a92003582af800d6071200358065800d6006a00a981bc802a6042a00a98223802a6088a00a9818c802a60b2e00a98062802a6097a00a981af802a6069a00a98278802a6059200a9810c8084a006b033b001ac0d94006b0505001ac0d1c006b0475001ac13ac006b038d001ac1484006b039d001ac0e94006b03ab001ac0eb4006b0473001ac0ebc006b03b3001ac0edc006b03b9001ac0ef4006b0507001ac142c006b0511001ac0ed4006b0579001ac13bc006b0499001ac1214006b03d9001ac15bc006b03c3001ac15cc006b0355001ac136c006b03c9001ac0d74006b0563001ac02a4006b0301001ac1614006b0535001ac0f5c006b03db001ac121c006b03dd001ac12e4006b0371001ac144c006b03a7001ac0e7c006b04ab001ac11c4006b0381001ac0dec006b0377001ac1474006b050f001ac0e84006b03a9001ac0f9c006b007b001ac0dcc006b00350072c040401cb03190072c165c01cb00c50072c12f401cb035f0072c0d3401cb04f10072c0b2401cb02190072c069401cb00e50095c04cc025702db0095c13d4025703670095c0674025705950095c047c02550133819e804ce05c6013381b3804ce0b2a0133808f804aa01cb007b0072c13bc01cb04990072c121401cb03d90072c11d401cb01330072c04d401cb009b0072c163c01cb058b0072c10bc09b900cb81a38032e08ea00cb82758032e071a00cb82908032e073a00cb81d28032e075600cb81d68032e08e600cb81d78032e076600cb82888032e06aa00cb82af8032e076a00cb82898032e074e00cb81cf8032e0a4e00cb82a48032e071200cb82778032e093200cb82428032e07b200cb81db8032e0ade00cb81e18032e068200cb82c98032e098a00cb81ad8032e09b600cb81e48032e06ba00cb82b18032e015200cb81808032e09da00cb81cd8032e072e00cb81ca8032e072200cb81c78032e071600cb82c28032e067e00cb817b8032e06de00cb806580396033200e5810a8039600f600e58072808ae0132022b819180ffa042b0355010ac12e4042b0371010ac0dd4042b0347010ac11d4042b04eb010ac0e34042b03ab010ac144c042b03a7010ac0e7c042b04ab010ac11c4042b0381010ac0df4042b0379010ac1384042b0365010ac1414042b0521010ac0e74042b03a5010ac0eb4042b0473010ac0ebc042b03b3010ac0edc042b03b9010ac0ef4042b0507010ac142c042b0511010ac0ed4042b0579010ac13bc042b0499010ac1214042b03d9010ac0d74042b0563010ac02a4042b056f010ac0f0c042b05c3010ac0c8c042b01f7010ac03d4042b0099010ac15b4042b007d026c407de09de01f7824c807de090a01f781ec807de08ea01f782c5807de01d201f7806b81372034b02c100d2c07d4034b04ff00d2c06e40a650101817c8040606460101807c80406020201a581d880696078201a580d2807de09aa04b2801ac0d94006b0505001ac0d1c006b0475001ac13ac006b038d001ac1484006b039d001ac0e94006b03ab001ac0eb4006b0473001ac0ebc006b03b3001ac0edc006b03b9001ac0ef4006b0507001ac142c006b0511001ac0ed4006b0579001ac0d74006b0301001ac1614006b0573001ac15bc006b051d001ac144c006b03a7001ac0e7c006b04ab001ac11c4006b0381001ac1704006b0099001ac0d7c006b00f5001ac15ec006b047f001ac0c14006b0595001ac00d403ef04bd00fbc0f0403ef04a700fbc0d3403ef04f500fbc03ac03ef04f100fbc0c8c03ef02e300fbc09ec050101f381a3807ce09de01f3824c807ce090a01f381ec807ce06d201f3823a807ce09d601f381c6807ce0a4201f381ce807ce074a01f381d5807ce075a01f38239807ce075e01f381d9807ce076e01f382b7807ce078601f382b9807ce06aa01f381a5807ce08fa01f381a0807ce0a2601f381d3807ce073e01f382c9807ce06b601f3826d807ce079201f381ae807ce0ac601f38054807ce060201f38276807ce073601f381cb807ce072a01f381c8807ce071e01f381c5807ce0b0a01f3819f807ce05ee01f3828e807ce097201f381b8807ce06ea01f38255807ce08e201f381c0807ce06fa01f381b2807ce0a0a01f381dc807ce09f601f38288807ce0a1e01f3829b807ce0a3601f381bf807ce03ee01f3810a807ce076a01f38252807ce020a01f38181807ce04be01f38296807ce044e01f3813e807ce09c201f381bc807ce089201f38222807ce045601f38294807ce078201f382e3807ce036201f380f980a9e09fe02a781a280a9e065202a7813980a9e097a02a7813780a9e069a02a78163813c2045703010115c1614045700030115c0414045704ef0115c1264045704850115c0f64045705730115c0d04045704750115c136c045703c90115c158c045700a90115c1724045703b10115c08ac054f05810153c03c4054f058b0153c03a4054f00d7026e409f605ee027d8252809f6068e027d823a809f609d6027d81c6809f60a42027d81ce809f6074a027d81d5809f6075a027d8239809f6075e027d81d9809f60a22027d81da809f60a26027d81d3809f6073e027d8255809f608e2027d827d809f606fe027d81ae809f606ca027d8282809f6076e027d81dc809f6077a027d8283809f606aa027d825c809f606e2027d81c0809f606f6027d81bb809f60ade027d81e1809f608b6027d817f809f60a520366812fc0a9c04bf04670154408ae044e022b8296808ae0606022b82b9808ae060a022b802e808ae037e022b81e0808ae0362022b80f9808ae04f2022b827f808ae068a022b8194808ae097a022b8137808ae069a022b8163813c2042b0347010ac11d4042b04eb010ac0e34042b03ab010ac144c042b03a7010ac0e7c042b04ab010ac11c4042b04fb010ac0dfc042b035d010ac0bdc042b0365010ac1414042b0521010ac0e74042b03a5010ac0eb4042b0473010ac0ebc042b03b3010ac0edc042b03b9010ac0e04042b0527010ac0d54042b052f010ac131c042b036f010ac16dc06ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3581a3800d60ae6003581aa800d6040e00358279800d606020035823a800d609d6003581c6800d6075600358289800d6074e003581cf800d6009e003581a5800d608fa00358276800d60736003581cb800d6072a003581c8800d6071e003581c5800d60b0a00358290800d6073a003581d2800d6075a00358239800d6075e003581d9800d6076e003582b7800d60786003581a0800d60b2600358262800d606b60035826d800d60792003580e7800d603a6003580e8800d606d200358277800d609320035829a800d607ae003581ed800d6090e00358104800d607ba0035817b800d60972003581b8800d606ea00358255800d608e2003581c0800d606fa00358293800d60742003581d4800d606ba) (ReplayFast.packedGroup 2 0x20c0164008303bd0020c141c0083050b0020c15e4008304790020c0c3c008302f70020c1324008302250020c079c0083055d0020c0c2c008304470020c125c008303790020c077c008300150020c0e8c008300230020c0104015300530054c00b4015300110054c123c015300e70054c00c40a11))))
def a2 : List (Nat × Nat) := [(26,0x3001720b705702a411e040), (32,0x36388e84140ff074039016e0b0057829814408f042014009e030016807c032011), (128,0x9804980b4058027412208704201c40a204f), (210,0xff07d03dc17c0bc05d82e416e09d), (251,0x3819b1caa81c00a703381680a504201b80bc05002780b401c007), (303,0x1fc0f0077833815c06e), (318,0xde067030017c0b4057029413a09004781b80a004001800b403200b)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91829a8024607ae009181ed80246090e009181b2802460a0a009181dc80246077a00918283802460972009181b8802460702009181bd8024606ee0091828e802460a22009181ee802460122011d81c98047603d6011d8059804760906011d81b9804760886011d822480476005e011d8001804760256011d8099804760042011d802980476009a011d8024804760846011d805d80476077e011d828480476013a011d822f80476023a01358094804d6060e013581e0804d604b20135826f804d605d2013582d5804d60a020135814a804d6046e01d48099c0ecc026703b70099c15bc0267051d0099c143c026703230099c042c026701110099c0ec4026703c10099c0a7c026702790125402ce03d600b38151802ce09f200b3819d802ce064200b38184802ce039600b3821d802ce088200b380ed802ce03aa00b380e0802ce055600b38156802ce051a00b38129802ce092e00b38236802ce05ba00b3810280b62012303470048c13bc012304990048c11d4012304eb0048c0e34012305210048c0e74012303a50048c0eac012303ad0048c11cc012303af0048c0ecc012303b70048c15bc012303c30048c14d4012303d70048c0f6c012304870048c0f74012305130048c0e9c0123039f0048c12ac012304710048c13ec0123037f0048c149c012303550048c14bc012303890048c0c04012305730048c02a4012305430048c0d3c012305870048c0e5c012303950048c0e440123038f0048c0e2c012305850048c0164012303a90048c11fc012303a30048c0d74012303a10048c165c012303430048c0a8c012304f90048c14dc012305bd0048c00d4012302f70048c0d94012305050048c0ee4012303bd0048c141c012303c70048c12e4012303710048c0e040123037b0048c0ddc012303750048c0df40123050f0048c1214012303d90048c0c34012300790048c0394012304e10048c0de40123002f0048c000c012304430048c11240123012b0048c0274012300990048c10b4012305630048c058c012301610048c05740123015f0048c052c012303c90048c00840123017f0048c014c012300930048c0134012300490048c108c012300b30048c1424012300910099c0474026704190099c05f40267057d0099c109c0789012b8151804ae09f2012b81a3804ae08ea012b8275804ae071a012b81d5804ae0a26012b81d3804ae073e012b8293804ae0712012b8190804ae0956012b8238804ae09f6012b81bf804ae06ca012b8282804ae0a42012b81ce804ae074a012b81d6804ae08e6012b81d7804ae0766012b81db804ae0772012b81de804ae0a0e012b82b7804ae0a3a012b8287804ae014e012b8051804ae009a012b8024804ae0042012b8211804ae0646012b8085804ae021e012b8088804ae077e012b8129804ae0762012b81b0804ae0782012b813a804ae049e012b8174804ae046605aa8072c11d401cb052f0072c0c2401cb05730072c13bc01cb04990072c121401cb03d90072c0f9c01cb03730072c072c01cb043b0072c032c01cb014f0072c052c01cb04dd0072c075c01cb02af00ed4032e05ee00cb80f8806aa015303010054c0cec015303470054c11d4015304eb0054c0e34015303ab0054c144c015303a70054c0e7c015305270054c0d540153052f0054c0e24015305370054c0d74015304ab0054c11c4015304fb0054c0dfc015305bd0054c00d4015302f70054c15cc015304ef0054c1264015305210054c0e74015303a50054c0eb4015304730054c0ebc015303b30054c0edc0153056f0054c0f0c015305350054c0f5c015303db0054c0f7c015303e30054c122c015304890054c12e4015303710054c0e040153037b0054c0ddc0153051b0054c0e84015303a90054c1214015303d90054c0d2c0153047d0054c0cfc015303410054c13b4015305930054c13140153039b0054c131c0153035b0054c07bc015303970054c136c015303950054c0f24015303910054c158c0153038f0054c0e2c015305850054c0164015302b10054c0c64015305970054c0314015304bd0054c0d7c0153034d0054c0104015304830054c0dcc015304470054c1114015300030054c013c015303e10054c13c4015301450054c0af4015300ef0054c0cf4015302e70054c0d9c015301110054c11ec0153016f02c04013e0592004f810c8084a008304f90020c0c24008303130020c072c0083043b0020c10f4008301d50020c07fc008302c10020c0afc008302c30020c13fc008304970020c13c4008303290020c09dc008301b90020c0b3c008302450137400d605ee003581a3800d60ae600358277800d609320035823a800d609d6003581c6800d60a42003581ce800d6074a003581d5800d6075a00358239800d6075e003581d9800d6076e003582b7800d607860035829a800d607ae003581ed800d6090e003581b2800d60a0a003581dc800d6077a00358283800d60a16003581aa800d60972003581b8800d606ea00358289800d6074e003581cf800d6095600358238800d60702003581be800d609f600358288800d60a6e00358293800d60a36003581d4800d6039a00358103800d6041200358279800d607ba00358180800d6009e003581a5800d606d20035823e800d6068200358276800d60b2600358262800d603a6003580e7800d60736003581ad800d6072e003581ca800d60722003581c7800d60716003582c2800d6006a004182ad801060a560041823c80106076a004181c48010606fe00418082801060af20041802c801060b0600418020802a606de00a980a8802a6033200a980548032e09c200cb80018032e03ee00cb8078816020153036f0054c0d1c015304750054c13ac0153038d0054c0eac015305130054c0e9c0153039f0054c12ac015304710054c13ec0153037f0054c14840153039d0054c0e94015303ad0054c11cc015303af0054c0ecc015305110054c0ed4015303650054c1414015303b70054c0ee4015300150054c15c4015300230054c03c4015305b10054c14e40319) (ReplayFast.packedGroup 4 0x2930072c15fc01cb05130072c0e9c01cb039f0072c12ac01cb04710072c13ec01cb037f0072c149c01cb03550072c14bc01cb03890072c0c0401cb05730072c161c01cb03970072c0e5401cb03910072c0e3c01cb038b0072c161401cb00590072c0ea401cb047f0072c0e8c01cb035d0072c0e8401cb05970072c112c01cb04f90072c0c8401cb05370072c16f401cb03090072c0bdc01cb03650072c141401cb03b90072c0ef401cb05070072c12e401cb03710072c0e0401cb037b0072c0ddc01cb03750072c0df401cb050f0072c121401cb03d90072c01e401cb00e5008ec1384023b0379008ec0bbc023b002f008ec000c023b0443008ec1124023b012b008ec0274023b0099008ec10b4023b014b008ec1374023b01d9008ec075c023b02b3008ec068c023b0237012940246068e0091823a8024609d6009181c68024607560091828980246074e009181cf802460956009182388024609f6009181bf802460a4e009181aa802460a5e009181c4802460602009182b9802460152009182a180246069e009182c380246072e009181ca802460722009181c7802460716009182c28024600b20091829080246073a009181d48024608fe009181d18024606ba009181d0802460b2e009181a1802460546009182258024609f200918190802460a6e009182de80246006a009181848024605ee00918277802460932009181d280246075a0091823980246075e009181d980246076e009182b7802460786))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x34f0072c0d1401cb04ef0072c126401cb04750072c13ac01cb038d0072c148401cb039d0072c0e9401cb03ab0072c0eb401cb04730072c0ebc01cb03b30072c0edc01cb056f0072c0f0c01cb05350072c0f5c01cb03db0072c0f7c01cb03e30072c122c01cb02a30072c024401cb02e50072c0cec01cb02bd0072c03bc01cb01f90072c00d401cb) (ReplayFast.packedGroup 0 0x72c0d1c01cb00a90072c150c01cb))))
def a3 : List (Nat × Nat) := [(26,0x1800b905b82a411e040), (32,0x3fc1ea0e406782f81760b805b82d01600a9051027411e087), (39,0x7f83f417c0bb055027413403a), (72,0x7f83e019e0c005b82b815209d048023c0e2040), (84,0x7f83c019e0c005b82b815209d048023c0e2040), (89,0x3fc1e20cf05c02dc15a0a9051023c10e071), (101,0x12d093040c0ee06f033c15c09e048023c0e206e01f00c005e02d00f806402200b), (114,0x7f833c1800b705702a413a09004781c408002d), (153,0x689078832815a09d04601c40a2011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70025c014c009700470025c01340097004b00bec00cc02fb050900bec0eec02fb012700bec107402fb03c100bec011402fb025900bec137c02fb001b00bec08b402fb023100bec0ec402fb054700bec13340499000781a38001e08ea000782758001e071a000781d58001e0a26000781d38001e073e0007829b8001e0726000780f58001e0546000782558001e08e20007827d8001e06fe000782908001e073a000781d28001e075a000782398001e075e000782878001e0046000780108001e003600078003805f60762017d81b0805f604aa017d814f805f6052a017d815d805f603c6017d81708087202c303eb00b0c0fb402c3002100b0c014c0099015f80538057e0146015f80268057e07d2002080aec0d1c02bb047500aec13ac02bb038d00aec148402bb039d00aec0e9402bb03ab00aec0eb402bb047300aec0ebc02bb03b300aec0edc02bb056f00aec147402bb050f00aec0d5402bb032300aec042c02bb010f00aec044402bb011d00aec0ec402bb036100aec0f0402bb028f00aec08a402bb01a100aec152c04750151801e8054600ae0151803c8054600320151806080546026a0151804c805460152015180538054601460151827080546009a015181f4800a2026b030d009ac058c026b015d009ac008c026b0093004740396068e00e582b98039606aa00e580488039609e600e5817e8039609f200e5819d8039608ea00e5827580396071a00e581d5803960a2600e581d380396073e00e58293803960a5e00e581c4803960a6e00e581ae80396095600e582388039609f600e581bf803960b7a00e5801a8039605ee00e5827780396093200e5829080396073a00e581d280396075a00e5823980396075e00e581d980396076e00e582b780396078600e5829a8039607ae00e581ed8039607be00e581f180396091600e5824480396097200e581b880396070200e581bd8039606ee00e581ba8039606fa00e581b2803960a0a00e581dc80396090a00e581ec80396069600e5823e80396068200e58276803960b2600e5826280396073600e582638039606b600e581cb8039609b600e581ca80396079200e581c880396079a00e582b180396071e00e581ea80396071600e582c28039600ae00e5800c8039601ca0135815e804d60256013581bc804d6089201358222804d6023a01358011804d60146013580b7804d600fa0135818c804d6018a01358077804d605aa013581af804d6067a0135816f804d6059a013580b5804d607c2013580a180f42025702f70095c0c4c025703e70095c01ec0257003b0095c0dcc025700a90095c072c0257043d0095c0c6403fd00e581a58039608fa00e582628039606b600e581a38039608ea00e5827580396071a00e581d5803960a2600e581d380396073e00e582558039608e200e5827d8039606fe00e582b98039606aa00e580488039609e600e5817e8039609da00e581cd80396072e00e581ca80396072200e581c780396071600e582c280396003200e58293803960a5e00e581c48039600ae00e5827780396093200e582428039607b200e581ae803960a4200e581ce80396074a00e581d68039608e600e581d780396076600e581db803960ade00e581e180396068200e582c98039609b600e581e4803960ac600e582638039609f200e5819d803960a6e00e582de8039605ee00e5825c8039606e200e581ba80396070200e581be80396074200e581d48039601ca012b81bc804ae0892012b8223804ae088a012b808e804ae0046012b8051804ae00fa012b818c804ae0b2e012b8062804ae097a012b81af804ae069a012b8278804ae0592012b816c804ae05a60212803ec026400fb056d003ec01f409b1011d81a38047608ea011d82638047609f2011d81908047609d6011d81c6804760a42011d81ce80476074a011d81d580476075a011d823980476075e011d81d980476076e011d82b7804760a3a011d8287804760646011d808580476021e011d80888047604a6011d81d88047606c2011d81e080476045a011d81178047609fe011d824b804760652011d8138804760596026e8072c0d2c01cb047d0072c131401cb035b0072c0d1c01cb04750072c13ac01cb038d0072c0eac01cb05130072c0e9c01cb039f0072c12ac01cb04710072c13ec01cb037f0072c0bf401cb04ed0072c0e6c01cb03970072c0e5401cb03910072c0e3c01cb038b0072c161401cb00190072c149c01cb03550072c14bc01cb03890072c015c01cb05370072c0d7401cb05bd0072c07bc01cb05930072c131c01cb04f90072c0cec01cb03210072c00d401cb03090072c0bdc01cb05730072c0c4c01cb04b90072c0dc401cb03810072c0dec01cb03770072c0d9401cb05050072c148401cb039d0072c0e9401cb03ad0072c11cc01cb03af0072c0ecc01cb03b70072c0ee401cb03a10072c0ea401cb03e70072c01ec01cb003b0072c0dcc01cb01cb0072c10ec01cb043d0072c110401cb01d50072c0cbc01cb00a90072c0c6401cb05970072c031401cb01ff0072c12f401cb035f0072c0b0401cb02bf0072c0d3401cb04ff0072c125c01cb02990072c13c401cb02cf0072c091401cb02d90072c094c01cb02e30072c08e401cb049f00d9402a605e600a9804c802a6014e00a98050802a6009a00a98025802a6002200a9820d802a6084205088048c13e40123033b0048c0c84012300350048c0c24012303470048c13bc012304990048c11d4012304eb0048c0e34012305210048c0e74012303a50048c0eac012303ad0048c11cc012303af0048c0ecc012303b70048c15bc012303c30048c14d4012303d70048c0f6c012303df0048c0f8c0123048b0048c144c012303a70048c0e7c012305370048c0d540123044b0048c02a4012302a30048c150c0123034f0048c0d14012300910072c0b9401cb02bd0072c0a4c01cb00ef0072c15fc01cb01f90072c0394023b0393008ec07ac023b00b3008ec0754023b0483008ec0bc4023b01a3008ec1124023b0257008ec08dc04a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4730003c0ebc000f03b30003c0edc000f056f0003c0f0c000f03c70003c12e4000f03710003c0e04000f037b0003c0ddc000f03650003c1414000f03b90003c142c000f051d0003c1444000f050f0003c0e84000f03a90003c13bc000f04990003c1214000f03d90003c13e4000f00910003c13cc000f02fd0003c0394000f02a30003c150c000f034f0003c0d0c000f047f0003c161c000f05970003c0e8c000f03970003c0e54000f03910003c0e3c000f038b0003c1614000f00570003c00f4000f01510003c0e4c000f00b30003c120c000f03730003c110c000f04490003c111c000f04450003c0574000f015f0003c0584000f00970003c0274000f014f0003c052c000f00b10003c15f4000f) (ReplayFast.packedGroup 2 0x3c0d1c000f04750003c13ac000f038d0003c0eac000f05130003c0e9c000f039f0003c149c000f03550003c14bc000f03890003c0c84000f05370003c0d74000f04ab0003c11c4000f04fb0003c0dfc000f05bd0003c00d4000f02f70003c15cc000f05210003c0e74000f03a50003c0eb4000f))))
def a4 : List (Nat × Nat) := [(3,0x1fe0cf06002dc15c0a9048023c0e2040), (62,0x1d08e3255409702b80dc03e01800bc05a00e), (84,0xd8e0ae04f01b807c03001780a804001f00d003801800b), (142,0x1fe0e4067832818009a0388144080011), (149,0xd8e20607b02e016e0ae054827811e06e01800bc05a02000f807401800b), (154,0x7882400e206f01e00c005a02a010004401c00c), (168,0x36395501e20ae04f02400e203e01d80c005e02d00f807402200e), (175,0x97827812005001f00c004001f00d004401c007), (176,0x4f02400a003e018009c04001f00d004401c007)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf82388003e09f6000f81bf8003e0b7a000f801a8003e05ee000f825c8003e06e2000f81c08003e06f6000f81bb8003e06ea000f81be8003e0b0a000f81808003e00ae000f800c8003e01ca000f80288003e09c2000f81bc8003e0892000f82238003e088a000f80078019e0046006780518019e00d20067821b8019e00f2006780438019e07a2006781af8019e059a006781118019e05b2006781098019e05c2021a8007c0d1c001f04750007c1304001f035b0007c0394001f04eb0007c0e34001f03ab0007c144c001f03a70007c0e7c001f04ab0007c11c4001f04fb0007c0dfc001f00190007c149c001f03890007c015c001f04f90007c0c84001f035d0007c13bc001f04990007c1214001f03d90007c0c8c001f02530007c019c001f000f0049c01e40127009d0049c01a4012703eb00144003e068e000f823a8003e0982000f81ad8003e09d6000f81c68003e0756000f82898003e074e000f81cf8003e0956000f82388003e09f6000f81bf8003e0032000f80338003e0636000f81778003e01ca000f82938003e0712000f802b8003e0602000f827c8003e0676000f82778003e0932000f82428003e07b2000f81e68003e07aa000f81ae8003e0ae6000f81b28003e0a0a000f82908003e073a000f81d28003e075a000f82398003e075e000f81d98003e076e000f81dc8003e0a16000f81af8003e0446000f80078024e0052009380158024e00d20093821b8024e012a009381e88024e0002009381668024e09ce009381088024e03f602d48034c024c00d300530034c027400d3042d0034c0fb400d304d90034c013400d304310034c1034011d000f81af8003e09f2000f81ad8003e06ba000f81a38003e08ea000f8007801a607d6006981b0801a6013a00698116801a6045e00698043801a609fe0069824b801a6059e0069824d801a60426006981708086a00cf03470033c11d400cf04eb0033c0e3400cf03ab0033c144c00cf03a70033c0e7c00cf05270033c0e2400cf04ab0033c11c400cf04fb0033c0dfc00cf00570033c13e400cf033b0033c0d9400cf05050033c148400cf039d0033c0e9400cf03ad0033c11cc00cf03af0033c0ecc00cf03b70033c0ee400cf050b0033c15bc00cf051d0033c029c00cf00a30033c00a400cf000f0033c0fa400cf03610033c012400cf004d0033c08b400cf003d0033c13fc00cf03bb0033c0d7c00cf02cf0033c04a400cf02230033c0b6400cf02e901e04014600320051823a801460a5e005181c48014600ae005181908014606120051817b801460ae6005181898014609de0051824c80146090a005181ec8014609d6005181f38014605e60051803d801460076005181b98014603960051821e801460882005180288019e00220067818e8019e086a006781298019e09ba006781918019e085a006780118019e0146009c8028c0e2400a300510033c028400cf05af0033c013400cf009d0033c106c00cf03fb0033c10b400cf0069003340396068e00e5823a8039609d600e581c680396075600e5828980396074e00e581cf80396095600e582388039609f600e581bf80396003200e5829380396071200e5802b8039609f200e5819d80396064200e581ae8039606ca00e58282803960a4200e581ce80396074a00e581d68039608e600e581d780396076600e581db80396077200e58285803960ade00e5828e8039606aa00e5825c8039606e200e581ba80396070200e581be8039609de00e5824c80396090a00e581ec8039600fa00e5805380396014600e5801480396004600e5819180396001e00e581b080396012200e582708039606f200e581f480396092600e5802480396009a00e5811680396007a00e5827f80396077600e581af80396059e00e5809480396044600e5816c8039605d203c08048c01ec0123003b00544001e068e0007823a8001e09d6000781c68001e0756000782898001e074e000781cf8001e0a4e000781aa8001e0a5e000781c48001e0a6e000781ae8001e0956000782388001e09f6000781bf8001e0b7a0007817b8001e0ae60007825c8001e06e2000781ba8001e0702000781be8001e06ca000782828001e0a42000781ce8001e074a000781d68001e08e6000781d78001e0766000781db8001e0772000781d48001e000e009181b7802460b6e009182df8024609ee009180258024608fa009181a7802460696009181a18024608fe009182c3802460746009181cb80246072a009181c880246071e009181c5802460a320091804880396072600e5805980396070a00e582c2803960b7200e5802c8039609c200e581bc80396005e00e5800180396088600e5822480396009200e580998039600a600208059c0e24016700570059c00f4016705af0059c029c0167018f0059c0264016700970059c01fc016700bd0059c13840167018b0059c059402c10091823a8024609d6009181c6802460ae6009182c380246072e009181ca802460722009181c78024607160091829080246073a009181d48024608fe009181d180246074e009181cf802460a4e009181c4802460956009182388024609f6009181bf8024607020091803c8024602a20091804c802460b0a009182dc80246014e0091802c8024609c20091801780122009703650025c1414009703470025c11d4009704eb0025c0e34009705210025c0e74009703a50025c0eac009703ad0025c11cc009703af0025c0ecc009703b70025c0ee4009705130025c0e9c0097039f0025c149c009703890025c13dc0097035d0025c16fc009705370025c12ac009704710025c13ec0097037f0025c16f40097056f0025c0f0c009703810025c0d54009704ef0025c1264009704850025c0f640097033f0025c0d04009704ed0025c164c009704c50025c0e6c0097035b0025c0e5c009703570025c136c009703950025c0f24009703910025c01f40097038f0025c029c009700a30025c0e2c009705850025c015c009700190025c14f4009700490025c00a40097003b0025c0fa409c1) (ReplayFast.packedGroup 3 0x3230028c10ec00a304410028c002c00a304230028c094c00a303610028c0efc00a305450028c08fc00a30561011e4003e09f2000f819d8003e068e000f823a8003e09d6000f81c68003e0756000f82898003e074e000f81cf8003e000e000f81a48003e08fa000f82768003e0736000f81cb8003e072a000f81c88003e071e000f81c58003e09de000f824c8003e090a000f81ec8003e0a42000f81ce8003e074a000f81d68003e08e6000f81d78003e0766000f81db8003e0ade000f81e18003e0ae6000f81aa8003e0682000f82c98003e098a000f81ad8003e09b6000f81e48003e079a000f81ea8003e06d2000f82608003e067e000f82938003e0a5e000f81c48003e0a6e000f81ae8003e0956))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3550028c14bc00a303890028c07b400a300590028c164c00a304c10028c0c8400a303650028c141400a305210028c0e7400a303a50028c0eb400a304730028c0ebc00a303b30028c0edc00a303b90028c0ef400a305070028c12e400a303710028c0dec00a303770028c0f9c00a300150028c01ec00a303150028c0dcc00a300290028c02a400a3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4eb0028c0e3400a303ab0028c144c00a303a70028c0e7c00a304ab0028c11c400a303810028c0bdc00a3035b0028c0d7400a3033f0028c13ec00a3037f0028c149c00a3) (ReplayFast.packedGroup 0 0xa303470028c11d400a3))))))
def a5 : List (Nat × Nat) := [(3,0xcf06002dc15c0a9048023c0e2040), (7,0x3fc19e0c005b82b8152090047810007c018), (37,0x6941800b405702a413c09003f810007c00e), (40,0xd284401e20de067830015c0ac048023c0dc04001f00c003200b), (72,0xd8e0ae04f01b807c03001780b404001f00e803801800b), (89,0x155043c0fe07882b813c09003f81c40dc05e01f00ec066030017807402200e), (114,0x71907f83c41dc0cf06002dc15c09e04801b808003e01800b403a00e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4710007c13ec001f037f0007c00d4001f03090007c0bdc001f03130007c13bc001f04990007c1484001f039d0007c0e94001f03ad0007c11cc001f03af0007c0ecc001f03b70007c15bc001f03c30007c14d4001f03d70007c0f6c001f04870007c1474001f03550007c1614001f03830007c0064001f01ad0007c0094001f00230007c0bc4001f03050007c016c001f01bf0007c06cc001f03c10007c1114001f026b0007c09b4001f04830007c0d84001f03dd0007c072c001f01390007c07fc001f01d50007c0afc05310007817b8001e068e000782b98001e06aa0007823a8001e0a5e000780038003e0692000f823e8003e001e001181b7800460b6e004a8007c0d1c001f04750007c001c001f03690007c0eac001f05130007c0e9c001f039f0007c13ac001f038d0007c0d24001f047d0007c164c001f04c10007c0d74001f05730007c13bc001f04990007c1484001f039d0007c0e94001f03ad0007c11cc001f03af0007c0ecc001f03b70007c15bc001f03c30007c14d4001f03d70007c0f6c001f03df0007c0f8c001f048b0007c0cec001f000f0008c0c64002305d50008c0b94002302bd00774003e09f2000f81a38003e09de000f824c8003e090a000f81ec8003e07a6000f823a8003e09d6000f81c68003e0a42000f81ce8003e074a000f81d58003e075a000f82398003e075e000f81d98003e076e000f82b78003e0786000f82b98003e06aa000f80038003e0692000f823e8003e0682000f82898003e074e000f81cf8003e0b26000f82628003e06b6000f826d8003e0792000f81e78003e06d2000f82608003e067e000f82938003e0a5e000f81c48003e0642000f829b8003e06ba000f82558003e08e2000f827d8003e06fe000f82de8003e006a000f817b8003e0626000f81b28003e0a0a000f81dc8003e077a000f82838003e0a3a000f825c8003e06e2000f81ba8003e0702000f81be8003e0a22000f82878003e001e0011817e8004600b2001182798004600a2001180088010e09c2004381bc8010e05de004380178010e0006004382218010e0892004382228010e0086006980348021e0042008780298021e0056008780248021e009a008782118021e077e008782848021e08be0087820b8021e082a008780948021e091a008780008021e0782008781838021e085a0087812c8021e09be008781748021e04e6008781e58021e0b56008781378021e057e008781468021e045e008782808021e059e008781638021e0402008782b48021e0a2a008781a98125200d302ef0034c0d1c00d304750034c13ac00d3038d0034c0eac00d305130034c0e9c00d3039f0034c149c00d303890034c0c8400d304ab0034c11c400d304fb0034c0dfc00d3035d0034c0d9400d305050034c148400d3039d0034c0e9400d303ad0034c11cc00d303af0034c0ecc00d303b70034c0ee400d303bd0034c141c00d3056f0034c147400d3050f0034c0d5400d303230034c124c00d3031b0034c019c00d300290034c014c00d3002b0034c012400d3004d0034c000400d304230034c10b400d303bf0034c142400d303cb0034c04a400d3022f0034c0f0400d303610034c151c00d302730034c041c00d3024f01d84019e06460067800f8019e0112006781d88019e013a006782168019e0796006781178019e0462006782a38019e09fe0067813a8093a008704f90021c0c84008703bd0021c141c008700a70021c028c008700490021c0134008700290021c0084008704230021c007c008703230021c0efc008705090021c0ec4008704930021c04a4008702750021c0f040087024f0021c0ba4008705470021c08cc0b55001181a38004608ea0011827580046071a001181d5800460a26001181d380046073e0011829b8004606ba001182558004608e20011827d8004606fe001182de80046000e001181b48004606920011823e80046098a0011829080046073a001181d280046075a0011823980046075e001181d980046076e001182b7800460786001182b98004606aa001181a0800460b26001181ad8004609b6001181e480046001e0011817e8004609e600118028800460a4e001182978004607120011802c8004609f200118277800460932001182428004607b2001181e980046079e001182608004606420011817b800460972001181b8800460702001181bd8004606ee001181f380046002a0011803d8004606e6001180e5800460876001182208004600860011821680046013a001180518004600460011819180046002202528021c0f2c008702bf0021c0a3405110011818e8004606b6001181a38004608ea0011827580046071a001181d5800460a26001181d380046073e001182558004608e20011827d8004606fe0011800a8004605e60011802c800460b26001181b2800460a0a0011829080046073a001181d280046075a0011823980046075e001181d980046076e001181dc80046077a001182838004606aa0011805180046014200118014800460022004380058010e0086006781b08019e077e006782a28019e047e006782b0808f200a303470028c11d400a304eb0028c0e3400a303ab0028c144c00a303a70028c0e7c00a304ab0028c11c400a304fb0028c0dfc00a305270028c0d5400a3052f0028c0e2400a300590028c13e400a3035b0028c164c00a304c10028c0cfc00a303210028c0d7400a302f70028c0d9400a305050028c148400a3039d0028c0e9400a303ad0028c11cc00a303af0028c0ecc00a303b70028c0ee400a303bd0028c141c00a3056f0028c147400a304b90028c0dc400a303750028c0e0400a3037d0028c143c00a304ef0028c126400a304850028c0f6400a301ed0028c01f400a300a70028c028c00a300510033c138400cf03790033c00bc00cf00030033c110c00cf04490033c013400cf00290033c008400cf04230033c007c00cf03230033c0efc00cf05090033c0ec400cf04930033c04a400cf02750033c0f0400cf024f0033c0ba400cf05470033c08cc0b55) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1181818004606ba001181a38004608ea0011827580046071a0011829080046073a001181d2800460756001181d68004608e6001181d78004607660011828880046076a001182ec800460a26001181d380046073e0011829b800460956001182388004609f6001181bf800460b7a0011801a800460612001182b98004606ca0011828280046076e001181dc800460a16001182b7800460a3a001181e18004606aa0011825c8004606e2001181ba800460702001181be800460a1e0011828d8004609de0011824c80046090a001181ec800460696001181b48004608fa0011808280046067e001181a08004609da001182c980046098a001181cd8004606b6001180f780046072e0011826d80046072a001181e48004607220011803e80046071e001180518004602e6001181c580046001e0011817e80046062a001182708004606f20011817780046000600118222800460b02001182e880046004a001181828004607fa001181e080046003a0011804680046037e001181d88004602d6001180b68004603620011819e80046065e001181dd800460a2e0011806a8004603460011825a80046060e01d48007c0d1c001f04750007c13ac001f038d0007c0eac001f05130007c0e9c001f039f0007c0d2c001f047d0007c13b4001f039b0007c0e5c001f03950007c0e44001f038f0007c0e2c001f03870007c13f4001f04c50007c0d6c001f05930007c0da4001f02270007c14b4001f03030007c12ac001f) (ReplayFast.packedGroup 0 0x4605ee0011800380046094a00118113800460a5a))))
def a6 : List (Nat × Nat) := [(3,0x67830016e0ae054824011e040), (7,0x2200ff078030016e0b0054827c12008f0280100060018), (8,0x1fe0f006002dc15c0a9048023c08003e), (51,0x26612604b81c80cf065031c15c09d04602100de05101f00c005e02d012804401c00d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4381898010e0a42004381ce8010e074a004381d68010e08e6004381d78010e0766004381db8010e0ade0043828e8010e06aa004381a58010e08fa004382768010e0b26004382628010e0736004380f78010e072e004381ca8010e0722004381c78010e0716004381c38010e0b0a0043827e8010e00b6004381c18010e0782004380d68010e0b8e004382228010e0906004380e58010e0876004380ff8010e03aa004380d98010e0b220043815f8010e065e0043813580a62002302f70008c001c002304a50008c089c0023033b0008c0d74002303470008c11d4002304eb0008c0e34002305210008c0e74002303a50008c0eac002303ad0008c11cc002303af0008c0ecc002305110008c0ed4002305d90008c144c002303a70008c0e7c002305370008c12ac002304710008c13ec0023037f0008c16f4002300350008c15cc002303b70008c15bc002303c30008c0f1c0023051d0008c0d94002305050008c0ee4002303810008c0ea4002303550008c13bc002304990008c1214002303d90008c0044008700430046c021c011b008d004ac0d3c012b0345004ac11fc012b03a3004ac0254016300a10058c028c016300f10058c0264016300970058c01fc016300810058c1384016305a30058c0194016300e90058c15f4016305290058c130c016303c10058c176c016301fd02eb40286068e00a1823a8028609d600a181c680286075600a1828980286074e00a181cf80286095600a182388028609f600a181bf80286061200a181aa80286097200a181b880286070200a181bd8028606ee00a1829b80286004600a180108028605e200a1800180286001600a181b98028609c200a181b080286039600a1800a80286052a00a180ea80286072600a180e28075a012b0347004ac11d4012b04eb004ac0e34012b0521004ac0e74012b03ab004ac144c012b03a9004ac0bdc012b0007004ac1294012b035d004ac0e94012b03ad004ac11cc012b03af004ac0ecc012b0511004ac0ed4012b05d9004ac0044012b0043004ac15cc012b03a7004ac0e7c012b04ab004ac11c4012b04fb004ac0dfc012b0087004ac0234012b034f004ac11fc012b03a3004ac0d54012b02fd004ac13cc012b052d004ac14dc012b05bd004ac0edc012b056f004ac0f0c012b03c7004ac1474012b04b9004ac0dc4012b0375004ac0e04012b037d004ac13bc012b0499004ac1214012b03d9004ac0c14012b0403004ac0174012b0051004ac0f04012b02e9004ac024c012b0363004ac0074012b0025004ac028c012b0099004ac025c012b007f004ac0204012b04e1004ac01940af9001d817a80076003a0095800b802560726009581bc8025603d6009580e080256053a00958223807920127025b0049c09e40501008d81a38023608ea008d827580236071a008d81d5802360a26008d81d380236073e008d829b8023606ba008d82558023608e2008d827d8023606fe008d82de802360ae6008d829080236073a008d81d280236075a008d823980236075e008d81d980236076e008d82b7802360a3a008d81e1802360702008d81aa8023609de008d824c80236090a008d81ec802360682008d82c980236098a008d81ad8023609b6008d81e48023600fa008d80518023600a2008d818a802360042008d800181382010f052d0043c0d1c010f04750043c13ac010f038d0043c1484010f039d0043c0e94010f03ab0043c0eb4010f04730043c0ebc010f03b30043c0edc010f056f0043c1474010f050f0043c0d54010f01030043c03fc010f00fb0043c0f04010f03610043c0ec4010f04e30043c0ba40a2d0051826180146044e005182968014606760051818180146060a0051802e80146078200518174801460b52005182ed8014605b20051827f80146057e005181658125a008702270021c14b40087033b0021c0c0c0087035d0021c0d1c008704750021c13ac0087038d0021c14840087039d0021c0e94008703ab0021c0eb4008704730021c0ebc008703b30021c1444008703b50021c1764008705130021c0e9c0087039f0021c14dc008704ab0021c11c4008704fb0021c0dfc008705bd0021c15cc008703650021c1414008703b70021c0ee4008703810021c0ea4008703550021c010c00a3047d0028c0d3c00a303490028c0d0c00a303450028c11fc00a305870028c041400a303a30028c0e5c00a3054f0028c0e5400a303910028c0e3c00a3038b0028c0e1c00a305850028c13f400a303830028c0144010f00870046c028c011b00f10046c0264011b00bb0046c01fc011b00b10046c154c011b04e10046c138c011b05a30046c0d9c011b052900744021e0606008782968021e068e0087823a8021e09d6008781c68021e0a42008781ce8021e0756008782898021e0752008781d18021e0a9e008780288021e074e008781cf8021e0956008782388021e09f6008781bf8021e074a008781d68021e08e6008781d78021e0766008782888021e076a008781a48021e020a0087819d8021e06ca008782828021e076e008781dc8021e0702008781aa8021e0046008780108021e0026008782098021e0816008782708021e0aa6008782cf8021e09c60087829480d9a00d300790034c006400d300990034c028c00450051819d80146060a0051820480146082205528021c089c0087033b0021c0d74008705d90021c0d1c008704750021c13ac0087038d0021c0eac008705130021c0e9c0087039f0021c14dc008704ab0021c11c4008704fb0021c0dfc008705bd0021c15cc008705210021c0e74008703a50021c0eb4008704730021c0ebc008703b30021c0edc0087056f0021c0f0c008703810021c0d54008704ef0021c1264008704850021c0f64008703410021c13b4008705930021c13140087039b0021c130c0087035b0021c0e5c008704db0021c0e54008703c90021c0e440087007d0021c0e3c008700a30021c0e2c008703870021c1614008704fd0021c0064008703830021c06b4008705d70021c0d9c008701030021c016c0045) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4381d48010e06aa004381828010e00860095804680256069e0095823f802560b0e009581d180256072e009582aa80256072a009582798025607220095818080256071e009581c581612011b02270046c0cec011b05730046c11d4011b04eb0046c0e34011b04ed0046c164c011b039b0046c130c011b03970046c0e54011b03910046c0e3c011b038b0046c0e1c011b05850046c13f4011b005b0046c0e0c011b03c10046c06b40bad004381828010e05ee004380038010e094a004381138010e0606004381a38010e08ea004382758010e071a004381d58010e0a26004381d38010e073e0043829b8010e06ba004382558010e08e20043827d8010e06fe004382de8010e006a004381848010e0ae6) (ReplayFast.packedGroup 2 0x4380088010e05ee004380038010e094a004381a38010e08ea004382758010e071a004381d58010e0a26004381d38010e073e004382558010e08e20043827d8010e06fe004381ae8010e0ae6004382908010e073a004381d28010e075a004382398010e075e004381d98010e076e004382b78010e0a3a))))
def a7 : List (Nat × Nat) := [(8,0xff06002dc15c0a9048023c08003e), (14,0x22c10503c41ca0a9047813402200d), (33,0x1fe0c005b82b81520900478100042018), (40,0x4c00ff078839016e0a204f8084032011), (52,0xae04801b80a003e01d80c005e02d010007402200e), (67,0xff078830016809f028813c080011), (70,0x31109803801a507f83c416e09f0420084030011), (73,0x8003c41c20de066828013a060), (80,0x11007883001700b705482400a0040018008003200e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f70058c00d4016303470058c11d4016304eb0058c0e34016303ab0058c144c016303a70058c0e7c016305370058c0d74016304ab0058c11c4016304fb0058c0dfc016305bd0058c010c0163000f0058c15cc016305210058c0e74016303a50058c0eb4016304730058c0ebc016303b30058c1444016300070058c0ed4016304a50058c021c0163001d0058c0284016300f10058c0d54016302fd0058c13cc016302270058c14b40163033b0058c0c0c016305d90058c0edc0163056f0058c1474016303c30058c0d94016305050058c0ee4016303810058c0d04016305930058c1314016304c30058c0d6c0163027d0058c1384016301f70058c14a4016303c10058c138c016302e90058c16a4016305db0058c0b64016304ff0058c0afc016302cb024b40076068e001d82b98007608ea001d827580076071a001d81d5800760a26001d81d380076073e001d82558007608e2001d827d8007606fe001d829080076073a001d81d280076075a001d823980076075e001d81d9800760a22001d800380076076a001d817b80076094a001d802180076010e001d81aa80076001e001d817e8007609e6001d8008800760a5a001d81ae800760bb2001d829b800760b7a001d81db800760ade001d81e180076078e001d828e800760972001d81b88007606ea001d81c08007606fa001d81d48007609de001d824c80076090a001d81ec80076060a001d82018007600ba001d8028800760782001d823b8007605d2001d8049800760686001d823f8007606c6001d81d180076003a00b18042802c6016e00b18012802c6005a00b18051802c601e200b1804d802c6015e00b18270802c607de00b18032802c601da00b18071815f2015f02f302684010e068e0043823a8010e09d6004381c68010e0756004382898010e074e004381cf8010e0ae6004380078010e07f2004381cc8010e0736004381cb8010e072a004381c88010e071e004381c58010e06aa0043817e8010e09e6004381fb8010e05ee004380038010e094a004381138010e0a5a004381818010e06ba004382908010e073a004381d28010e075a004382398010e075e004381d98010e0a22004381da8010e0bb20043829b8010e0956004382388010e09f6004381bf8010e0b7a004381db8010e0ade0043828e8010e07860043825c8010e06e2004381ba8010e0702004381be8010e06ca004382828010e07720043828d8010e0696004381b48010e08fa004380828010e0682004382628010e06b60043813e8010e09c2004381bc8010e0006004382218010e0892004382228010e008600af82c0802be01e200af80fb802be0a5200af81e0802be09c600af82e3802be036200af827f802be065200af8139802be037a00af8137802be062e00af8167802be058e021e8021c0fdc008702270021c14b4008703030021c0d1c008705730021c0c140087005d0021c06fc008703c10021c06c4008704ff0021c0ca4008702730021c06f40087026f0021c0c5c008702cf0021c0b1c043d000f80088003e05ee000f80038003e094a000f81138003e0a5a000f819d8003e0606000f81ae8003e068e000f823a8003e09d6000f81c68003e0a42000f81ce8003e074a000f81d58003e075a000f82398003e075e000f81d98003e0a22000f81da8003e0bb2000f82898003e074e000f81cf8003e0a6e000f82558003e08e2000f827d8003e06fe000f82de8003e006a000f82b98003e06ca000f82828003e076e000f81dc8003e077a000f82838003e0a16000f81c08003e0752000f81aa8003e0086000f8007802be010e00af804a802be08fa00af81a7802be069200af81a1802be068a00af823f802be0b0e00af81d1802be072e00af82a7802be016e00af8057802c6072a00b181c8802c6071e00b181c5802c6070e00b182c2802c609fa00b181c1802c60aa600b18271802c608aa00b181b3802c60a5200b182ac802c60aae00b1819e802c6033a00b181b5802c6057a00b18149815fa012b0347004ac15cc012b0475004ac13ac012b038d004ac0eac012b0513004ac0e9c012b039f004ac12ac012b0471004ac13ec012b037f004ac1484012b039d004ac0e94012b03ad004ac11cc012b03af004ac0ecc012b0511004ac0ed4012b0087004ac089c012b033b004ac0edc012b056f004ac0f0c012b0365004ac1414012b03b9004ac0e04012b0355004ac13bc012b0499004ac1214012b03d9004ac0d04012b04ed004ac164c012b04c5004ac0e6c012b04c3004ac0d6c012b0397004ac0e54012b0391004ac0e3c012b038b004ac0e1c012b0585004ac13f4012b0019004ac0e0c012b0023004ac06b4012b00f1004ac175c012b0367004ac14a4012b058b004ac03a4012b01f7004ac03ac012b04dd004ac034c012b04e1004ac039c0a11000f817b8003e000e000f82528003e044e000f81818003e06ba000f81a38003e08ea000f82758003e071a000f82908003e073a000f81d28003e0756000f81d68003e08e6000f81d78003e0766000f82888003e076a000f82ec8003e0a26000f81d38003e073e000f829b8003e0956000f82388003e09f6000f81bf8003e0b7a000f801a8003e0ae6000f82778003e0932000f81db8003e0ade000f81e18003e0a6a000f81eb8003e07b6000f82438003e06aa000f825c8003e06e2000f81c08003e06f6000f81bb8003e0a3a000f81b28003e0a0a000f81dc8003e0a1e000f81a58003e06d2000f823e8003e020a000f81a08003e09da000f82c98003e098a000f81cd8003e06b6000f80f78003e072e000f800780256072a009580788025602de009581c880256071e009581c580256070e0095827e802560706009580d680256012a00b18241802c606e600b18222802c603ee00b182e3802c60a520366804ac089c012b052d004ac0c24012b0313004ac072c012b043b004ac07fc012b01d5004ac0afc012b02bd004ac0cbc012b0299004ac0f74012b0169004ac05b4012b033d004ac0674012b0147004ac0f04012b03b1004ac138c0a2d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3b30007c1444001f00070007c0ed4001f05d90007c0bdc001f04a50007c144c001f03a70007c0e7c001f05370007c12ac001f04710007c13ec001f037f0007c16f4001f00350007c15cc001f03b70007c15bc001f03c30007c0f1c001f03650007c1414001f03b90007c0e04001f03a90007c0d54001f04ef0007c1264001f04850007c0f64001f033b0007c14b4001f02270007c0044001f000f000ec0bf4003b04f3000ec010c003b0087000ec007400cb00a10032c00b400cb00a30032c03c400cb00b10032c11f400cb034f0032c0d2400cb03430032c0d1400cb047f0032c0e8c00cb00850032c02dc00cb009b0032c019401770367005dc14a40177059b005dc03a40177058b005dc0cf40177019d005dc10bc0177057d005dc0dac017704c3005dc0af405ad006581a3801960ae60065823a8019609d6006581c6801960a42006581ce80196074a006581d580196075a0065823980196075e006581d9801960a22006581da80196010e00658113801960a5a0065819d8019606060065817b80196076e006582b7801960786006581e38019606aa0065825c8019606e2006581ba801960a26006581d380196073e006582558019608e2006581c08019606fa00658277801960932006582428019607b2006581968019609c600658174801960126006581b180196015e006582708019606f2006581f78019600ca00bb8222802ee01da00bb82e3802ee01c600bb80fe802ee0afa00bb82618176a0163) (ReplayFast.packedGroup 1 0x1f035d0007c0d1c001f04750007c13ac001f038d0007c1484001f039d0007c0e94001f03ab0007c0eb4001f04730007c0ebc001f))))
def a8 : List (Nat × Nat) := [(7,0x7f830016e0ae054824011e040), (74,0x6941fe0f1067030016e0a904f82400dc040018008003000e), (87,0x85013c09a02a00d004401c00b)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b100d14038e06ca00e382828038e068e00e3823a8038e09d600e381c68038e0a4200e381ce8038e074a00e381d58038e075a00e382398038e075e00e381d98038e076e00e381dc8038e0a2200e381da8038e0a7600e382ec8038e0a2600e381d38038e073e00e3829b8038e095600e382388038e09f600e381bf8038e0b7a00e381898038e070200e380518038e01ea00e380508038e0b4a00e380748038e080600e382848038e004a00e3806a8038e0b3a04e0803cc031c00f3053b003cc01e401c703150071c026401c704e10071c028c01c700f50071c169401c700e90071c03540a110089817b80226068e0089823a8022609d6008981c68022607560089828980226074e008981cf802260956008982388022609f6008981bf802260a42008981ce80226074a008981d68022608e6008981d78022607660089828880226000e008981da80226001e008982b98022606aa0089801a80226094a008980218022605fa00898279802260a4600898271802260162008981fb8022606ca0089828280226076e008981dc8022606de0089829d802260606008981ae802260bb20089829b802260b7a00898189802260a16008982b78022607860089825c8022606e2008981ba802260702008981be802260a1e0089819f802260682008982c980226098a008981ad8022609b6008981e48022601760089818c80226018e0089813e8022606be008982708022606f2008980da802260006008982e48022603ee00898221802260892008982e3802260762008980788022601ea0089808b8022605f6008980d88022604f20089801080226004a0089827f802260776008980de80226080e008980448038e065200e3806a8038e013600e381378038e022600e381838038e041e00e3819b8080a017704ef005dc126401770485005dc0f6401770315005dc01f4017704e1005dc03d403ed00b18196802c606ca00b18282802c6068e00b1823a802c609d600b181c6802c60a4200b181ce802c6074a00b181d5802c6075a00b18239802c6075e00b181d9802c6076e00b181dc802c606de00b1829d802c606ba00b182ec802c60a2600b181d3802c6073e00b1829b802c60b7a00b182b9802c609de00b1824c802c60ade00b181e1802c60a6a00b181eb802c607b600b18243802c60a1600b18255802c608e200b181c0802c60a1e00b181d4802c606aa00b18242802c607b200b18191802c601fe00b18082802c601f600b181b0802c6069200b181b4802c6076200b1823e802c604f200b1828b802c6068200b182c9802c6098a00b18142802c6067a00b18175802c605da00b181ad802c604c600b18278802c607ba00b1826d802c6077600b181a6802c6079200b180bd802c606a200b1823f802c6074600b18063802c600fa00b180c880622008703650021c1414008703470021c11d4008704eb0021c0e34008705210021c0e74008703a50021c0eac008703ad0021c11cc008703af0021c0ecc008703b70021c0ee4008705110021c0ed40087036f0021c14ec008705130021c0e9c0087039f0021c14dc0087035d0021c12ac008704710021c13ec0087037f0021c16f4008705730021c0ea4008700430058c0d9c0163007b0058c11f40163034f0058c0d240163047f0058c161c0163058d0058c0e8c016303970058c031c016303950058c1684016303910058c016c0163038f0058c0e2c0b09007b81a3801ee08ea007b8275801ee071a007b81d5801ee0a26007b81d3801ee073e007b8255801ee08e2007b827d801ee06fe007b8290801ee073a007b81d2801ee075a007b8239801ee075e007b81d9801ee0a22007b81da801ee0206007b81ae801ee0bb2007b829b801ee0b7a007b81db801ee0ade007b81e1801ee06ca007b8282801ee0772007b81c0801ee06aa007b8277801ee0932007b8242801ee07b2007b81a0801ee09da007b8262801ee0736007b81ad801ee072e007b81ca801ee0722007b81c7801ee0716007b82c2801ee00b6007b800c801ee0046007b8051801ee01e2007b8074801ee0b16007b80fb801ee09ba007b8270801ee085e007b803d8026a008703650021c1414008703470021c11d4008704eb0021c0e34008705210021c0e74008703a50021c0eac008703ad0021c11cc008703af0021c0ecc008703b70021c0ee4008705110021c0ed40087053b0021c0d74008705d90021c144c008703a70021c0e7c008705370021c12ac008704710021c13ec0087037f0021c16f4008705730021c0c4c008703810021c0ea4008703550021c12e4008703710021c138c008700430058c11f40163034f0058c0d240163047f0058c161c016301050058c0e8c016303970058c031c016303950058c0e440163038f0058c0e2c016303870058c1614016304fd0058c0e0c016301ad0058c0044016303610058c0194016300990058c025c0163007f0058c13840163059f0058c0fbc016300e90058c03c4016304e90058c103c004900658082801960a76006580518019601ea006582d28019601d20065806681422008703550021c0d1c008705730021c138c008703650021c1414008704750021c13ac0087038d0021c14840087039d0021c0e94008703ab0021c0eb4008704730021c0ebc008703b30021c0edc008703b90021c1444008703b50021c14ec008703030021c0d74008705d90021c144c008703a70021c0e7c008705370021c12ac008704710021c13ec0087037f0021c16f40087056f0021c0f0c008703810021c13bc008704990021c1214008703d90021c0d04008704ed0021c164c008704c50021c0e6c0087035b0021c0e5c008704db0021c0e54008703c90021c0e440087038f0021c0e2c008703870021c1614008704fd0021c0064008703830021c06b4008700110021c0d84008700ff0021c0074008700f10021c03d4008700250021c01f4008702f10021c0c64008700c70021c06cc008705c70021c0d7c008702670021c06ec09fd001d8074800760b16001d806781362002301a10008c09ac0365) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x37f005dc017401770521005dc0e74017703a5005dc0eb401770473005dc0ebc017703b3005dc1444017703b5005dc040c01770365005dc1414017703b7005dc0ee40177053b005dc0d74017705d9005dc14dc017705bd005dc15cc0177056f005dc0f0c01770381005dc0d5401770341005dc164c017704c5005dc0d6c017704db005dc0f24017700bb005ec031c017b035f005ec11fc017b04bd005ec0224017b059b005ec066c017b0197005ec0dac017b04d701b64022600ba00898081802260ba2008980118022600060089800a8138200f30347003cc15cc00f30355003cc0bdc00f30035003cc001c00f304a5003cc003c00f30043003cc0bf400f304f3003cc0d9400f30505003cc11d400f304eb003cc0e3400f30521003cc0e7400f303a5003cc0eac00f303ad003cc11cc00f303af003cc0ecc00f303b7003cc0ee400f30511003cc0ed400f3036f003cc14ec00f3035d003cc176400f30513003cc0e9c00f3039f003cc14dc00f304ab003cc11c400f304fb003cc0dfc00f305bd003cc0c4c00f30381003cc0ea400f30523003cc138c00f300b1003cc022400f3047d003cc0d3c00f30349003cc0d2c00f30343003cc11fc00f303a3003cc031c00f30079005ec0e4c017b01eb005ec038c017b0099005ec025c017b007f005ec02f401db03070076c138401db02ef0076c000c01db03ef0076c03a401db01930076c062c01db01870076c0cf401db01990076c0cdc01db036b0076c16d401db) (ReplayFast.packedGroup 1 0x5dc0d1c01770475005dc13ac0177038d005dc0eac01770513005dc0e9c0177039f005dc12ac01770471005dc13ec0177))))
def a9 : List (Nat × Nat) := [(8,0x7083241700a9050026412c018), (14,0x3a11c64d8e5540a703380dc05e028013c09200e), (33,0x7f03381800b805b82b815209f048010003000e), (50,0xd8e1c009783380fe071037013c09203e01b00bc02200e), (60,0x70830016e0ae054824011e040), (61,0xd283381800b405702a412006102f010003000e), (68,0xaa8110048018409e030016806402200e), (88,0x1fc0e106f030016e0ae054828013a051027810002200e), (93,0xd283381800b705702a412007f030810003200e), (113,0x9783c419c0c005c02dc15209003f81c40a004001f00bc03200e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4eb005dc0e3401770521005dc0e74017703a5005dc0eac017703ad005dc11cc017703af005dc0ecc017703b7005dc15bc017703c3005dc14d4017703d7005dc0f6c01770487005dc0d9401770505005dc0ee40177050b005dc0c9c0177026b005dc09b401770267005dc0d84017703dd005dc0eec0177000d005dc04fc01770417006d4020e0676008381a38020e0ae60083823a8020e09d6008381c68020e0a42008381d58020e0a26008381d38020e0742008381ce8020e07520083818c8020e0b2e008380628020e097a008381af8020e069a0083801f8020e09e20083815e8020e05ce02d6801fc0cec007f02c9001fc0b8c05b1001b81968006e09f2001b81a38006e08ea001b82758006e071a001b81d58006e0a26001b82b98006e00f2001b81cb8006e072a001b81c88006e071e001b81c58006e070e001b827e8006e0706001b81d38006e073e001b82558006e08e2001b827d8006e06fe001b82908006e073a001b81d28006e075a001b82398006e075e001b82878006e0646001b801f8006e089a001b822a8006e00360083823e8020e0692008381a58020e0216008380878020e0546008381748020e0762008381b08020e050e008381388020e01da00838116813fa00370347000dc11d4003704eb000dc0e34003703ab000dc144c00370573000dc01e400370397000dc0e5400370391000dc0e3c0037038b000dc0e1c003704fd000dc0e0c003703a7000dc0e7c003704ab000dc11c4003704fb000dc0dfc0037003f000dc11540037044d000dc0c8c0037032d000dc13e400370355000dc14bc00370585000dc0d7400370007000dc0d64003700ab000dc0bdc003704b9000dc0dc400370381000dc0dec00370377000dc14840037039d000dc0e94003703ad000dc11cc003703af000dc0ecc003703b7000dc15bc003703c3000dc143c0037033f000dc0d0400370593000dc017c003704c7000dc070c003703c5000dc0f24003700bb000dc020c00370369000dc0ba400370287000dc02f4003700ed000dc110400370251000dc120c00370373000dc110c00370005000dc01840037001b007bc0ec401ef029f007bc0ae401ef024d007bc08d40a8d001b81aa8006e0972001b81b88006e068e001b823a8006e09d6001b81c68006e0756001b82898006e074e001b81cf8006e0956001b82388006e0702001b81bd8006e06ee001b81b98006e0636001b827d8006e06fe001b82938006e0712001b802b8006e06ca001b82828006e0a42001b81ce8006e074a001b81d68006e08e6001b81d78006e0766001b81db8006e0772001b82858006e003600f78083803de005200f781b0803de00a600f78015803de045a00f78019803de000200f7820d80eea01db04f90076c0c8401db02530076c118401db04ff0076c0c9401db02c10130402f6067600bd81a3802f60ae600bd818c802f60baa00bd815e8176a010703470041c13bc010704990041c1214010703d90041c0f34010703d50041c11d4010704c70041c0c8c010704f90041c13ac0107038d0041c0eac010705130041c0e9c0107039f0041c149c010703550041c14bc010703890041c0c840107035d0041c0c4c010704b90041c0dc4010704ab0041c11c4010703810041c0dec010703770041c0dd40107037d0041c0d94010705050041c14840107039d0041c0e94010703ad0041c11cc010703af0041c0ecc010703b70041c0ee40107050f0041c042c010705630041c0ec4010700a90041c120c010703790041c11040107043f0041c020c017b0253005ec0c64017b023f005ec07fc017b02c1027f402a6089200a9822280472010700570041c0c84010702f70041c0f9c010700130041c00ec010700a90041c0dcc01070083005ec1104017b03d1005ec090404a5003f8191800fe065a003f827c800fe068e003f82b9800fe06aa003f801f802f606d200bd8174802f6050200bd813f802f604d600bd829f802f606c200bd808380d8a007f0323001fc0cb4007f04f9001fc0d1c007f0475001fc13ac007f038d001fc1484007f039d001fc0e94007f03ab001fc0eb4007f0473001fc0ebc007f050f001fc042c007f010f001fc0ec4007f0361001fc09ac007f0285001fc09c4007f04ff001fc0c94007f02c1001fc06bc007f022d0130400ce0712003382d7800ce00920033801f800ce007600338284800ce006604e0805dc0eac01770513005dc0e9c0177039f005dc0d1c01770475005dc13ac0177038d005dc164c01770323005dc0cb4017704f9005dc15cc01770521005dc0e74017703a5005dc0eb401770473005dc0ebc0177050f005dc082c01770453005dc113c01770457005dc09fc01770285005dc0ba4017702e3005dc0da4017704f1005dc042c0177010f005dc0d34017703b1005dc0d8401770351005dc09c401770345005dc13fc017701f5005dc0c940177022d0130401e6074e007981cf801e60b0e007981cd801e609da034e8007c0c8c001f04f50007c0d1c001f05730007c0d54001f04d50007c0cb4001f019f0007c003c00f301af003cc114400f304ff003cc09fc00f30285003cc0ba400f30271003cc0da400f300f901b14003e0646000f827a8003e065a000f81a38003e08ea000f82758003e071a000f82908003e073a000f81d28003e0756000f81d68003e08e6000f81d78003e0a1e000f81aa8003e0366000f80088003e06c2000f807e8003e01ee000f81b48003e0762000f81748003e0a7e02808003c0d74000f00350003c0bdc000f03650003c1414000f03470003c11d4000f04eb0003c0e34000f05210003c0e74000f03a50003c0eac000f03ad0003c11cc000f03af0003c0ecc000f03b70003c0ee4000f05130003c0e9c000f039f0003c12ac000f04710003c13ec000f05110003c14dc000f037f0003c16f4000f00070007c0ed4001f04a50007c1764001f000f003cc0dbc00f3053b003cc010c00f30079005dc0d9c01770103005dc0174017700bb005ec11f4017b0349005ec0d2c017b058d005ec166c0141) (ReplayFast.packedGroup 3 0x9d81ce80276074a009d81d68027608e6009d81d7802760766009d81db802760772009d8285802760ade009d81e18027609de009d824c80276090a009d81ec80276067e009d81a0802760b26009d802f80276098e009d80e180276078a009d81e480276079a009d81ea802760106009d8019802760aea009d82b18027606d2009d81748027604b2009d805d80276050e009d813f80276089a009d8076802760636009d82208027604a2009d81b980276000a009d8030802760002009d804e80316083600c5821b803160a1200c581dd8031607a200c5819480316058200c5811680316053600c5816e803160a8e00c5815c80316056a00c58162815aa01770347005dc13bc01770499005dc11d40177))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9d81c5802760b0a009d81d380276073e009d82938027606aa009d8297802760712009d802b802760956009d8238802760702009d817b80276070e009d827e802760a32009d8272802760146009d80158027600a6009d806f80276065a009d827c802760676009d81c1802760972009d81b88027606f6009d81bb8027606ca009d8282802760a42) (ReplayFast.packedGroup 1 0x27606b2009d81ae802760156009d81a38027608ea009d827580276071a009d81d5802760a26009d82b98027600f2009d81cb80276072a009d81c880276071e))))
def a10 : List (Nat × Nat) := [(3,0x30016e0ae054824011e040), (7,0x7f83841800b805b82a4132091028813c080018), (13,0x3fc1c20cf06002dc15c0900478144080018), (25,0xd8e55410f047813c05e01f008003a00e), (31,0x3fc1fa0ee070837817c0bb), (60,0x32518343800b4), (65,0x3fc1dc0e407083781800b702000fc05e01f), (78,0x1a507f838419e0c005b82b815008f0280100030011), (84,0x1fe0e4067830011e08b0388144080011), (93,0x2900e106c830013205f0280100052011), (94,0x3fc1e20ee070833c1800b7047810007e02f), (118,0xff07703741b00d0067831816e096)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfd82b2803f608d202968036c0cfc00db00ab0036c0cf400db02e70036c0b8c00db03dd0036c13c400db013b0036c0d3400db01690036c0d4400db016f0036c05cc00db047f0036c009400db03a30036c01b401fb0085004d403e6068e00f9823a803e609d600f981c6803e6075600f98289803e6074e00f981cf803e6095600f98238803e609f600f981bf803e606aa00f9825c803e606e200f981ba803e6070200f981be803e606f200f98009803e6067600f98180803e608fa00f981a7803e6069600f981a2803e608fe00f98174803e60aa204808046c0d54011b03470046c15cc011b03030046c089c011b04750046c13ac011b038d0046c0eac011b05130046c01e4011b03970046c0e54011b03910046c0e3c011b038b0046c0e1c011b04fd0046c0e0c011b01ad0046c171c011b04e30046c0e9c011b039f0046c12ac011b04710046c13ec011b037f0046c021c011b052d0046c0cec011b035d0046c0d64011b00ab0046c1464011b05210046c0e74011b03a50046c0eb4011b04730046c0ebc011b03b30046c0edc011b056f0046c1474011b03c30046c0e04011b050d0046c13bc011b04990046c1214011b03d90046c0cfc011b05930046c017c011b03c90046c15dc011b05750046c028c011b01730046c1394011b00250046c023401f30071007cc003401f30369007cc05a401f30361007cc0cf401f3026b007cc145c01f3051f007cc06cc01f30561007cc082c01f30565007cc11a4052d008780828021e010e0368800dc0d1c00370475000dc13ac0037038d000dc0eac00370513000dc15cc00370079000dc0e5c00370395000dc0e440037038f000dc0e2c00370585000dc0e9c0037039f000dc12ac00370471000dc13ec0037037f000dc0d7400370007000dc0d64003700ab000dc0bdc00370387000dc13f400370519000dc14840037039d000dc0e94003703ad000dc11cc003703af000dc0ecc003703b7000dc15bc003703c3000dc0d9400370505000dc0ee400370381000dc149c003703a9000dc0d54003704ef000dc126400370485000dc0f640037052f000dc0e2400370057000dc006c01f3036f007cc16dc01f304f7007cc00cc01f30053007cc029c01f304e5007cc027401f303c9007cc14c401f30343007cc11fc01f303a3007cc017c01f3047d007cc0d2401f3034b007cc058c0165005f819f8017e0682005f82c98017e00be03c4804ec15d4013b0159004ec055c09b1001b81a38006e08ea001b82758006e071a001b81d58006e0a26001b82b98006e00f2001b81cb8006e072a001b81c88006e071e001b81c58006e0b0a001b81d38006e073e001b82558006e08e2001b827d8006e06fe001b82938006e06aa001b82978006e0712001b802b8006e06ba001b80038006e06b2001b80558006e05ee001b81c38006e09fa001b828c8006e0a42001b81ce8006e074a001b81d68006e08e6001b81d78006e0766001b81db8006e0ade001b81e18006e06ca001b82828006e0772001b81c08006e0742001b81d48006e0676001b827c8006e0036009d81b380276007a009d804e803e609ca00f98029803e6014600f980b7803e6006600f9818c803e60b2e00f981a7803e60a6200f9823b803e6067e00f981e4803e6098e00f9807b803e60baa00f98172803e6057a02d6807bc0cec01ef035d007bc0d1c01ef04ef007bc126401ef0485007bc0f6401ef0369007bc037401ef033d007bc067401ef02d7007bc0af406d500dd82b18037602d600dd80b48037600de00dd809b80376013600dd821981362013b0365004ec1414013b0347004ec11d4013b04eb004ec0e34013b0521004ec0e74013b03a5004ec0eac013b03ad004ec11cc013b03af004ec0ecc013b03b7004ec0ee4013b0513004ec0e9c013b039f004ec149c013b0355004ec14bc013b0389004ec0d9c013b003d004ec13e4013b033b004ec15cc013b0079004ec0e5c013b0395004ec0e44013b038f004ec0e2c013b0585004ec015c013b0387004ec13f4013b0383004ec0bdc013b04ef004ec1264013b056f004ec0f0c013b0535004ec0f5c013b03db004ec0f7c013b0489004ec121c013b050b004ec12ac013b0471004ec0e04013b050f004ec0c8c013b0111004ec0424013b010d004ec0d24013b0369004ec0ec4013b0361004ec11f4013b02a3004ec0d04013b0593004ec070c013b00c5004ec0b94013b009d006ec175401bb0131001940316053e00c581a48031608fa00c581a080316064200c5826980316057200c580f080316099e00c581208031604a600c5811a80932013b04f9004ec0cf4013b02e1004ec0b94013b03e1004ec0f74013b0125004ec04b4013b0327004ec0464013b03bb004ec0b04013b01af004ec08b404c1003d8094800f6024e0508800dc13e400370347000dc11d4003704eb000dc0e34003703ab000dc144c00370573000dc01e400370397000dc0e5400370391000dc0e3c0037038b000dc1614003703a7000dc0e7c003704ab000dc11c4003704fb000dc0dfc00370527000dc0d540037052f000dc0e2400370057000dc0e1c003704fd000dc0e0c0037035d000dc001c00370359000dc02ac003702f7000dc146400370521000dc0e74003703a5000dc0eb400370473000dc0ebc003703b3000dc0edc0037056f000dc0f0c003703c7000dc12e400370371000dc0e040037037b000dc0ddc00370365000dc1414003703b9000dc142c003703a1000dc0ea4003704ef000dc126400370485000dc0f640037032d000dc006c007b04e5001ec037c007b0053001ec01dc007b00a3001ec0274007b047d001ec0d3c007b0349001ec0d2c007b047f001ec165c007b02a3001ec0ba4007b0259001ec0e8c007b0033001ec00f4018b00bb0062c0134018b02870062c0bec018b041b0062c03b4018b03bb0062c0c6c018b04410062c08b4018b03730062c0d84018b00050062c0184018b013d0062c025c018b04b70062c0374018b05630062c053c018b014b0062c10a4018b03c90062c15f40789) (ReplayFast.packedGroup 3 0x6d8055801b60a6a006d81eb801b607b6006d8243801b606ca006d8282801b60772006d81c0801b60752006d81b4801b600da00fd828f803f601fa011980128046601be0119808b804660176011981418046608c60119827f80466064a0119816080982022f00f1008bc028c022f0577008bc162c022f00eb008bc1364022f03f5008bc018c013500fd81a3803f608ea00fd8275803f6071a00fd81d5803f60a2600fd82b9803f600f200fd81cb803f6072a00fd81c8803f6071e00fd81c5803f6070e00fd827e803f6070600fd81ac803f60a4200fd81ce803f6074a00fd81d6803f608e600fd8286803f606aa00fd8038803f6001a00fd81b0803f604d600fd828b803f6036600fd82b0803f60416))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6d8288801b6076a006d81db801b60ade006d81e1801b60a26006d81d3801b6073e006d81ac801b600be006d81e4801b60aee006d82c9801b6067e006d82b9801b600f2006d81cb801b6072a006d81c8801b6071e006d81c5801b60b0a006d8255801b608e2006d827d801b606fe006d8009801b6065a006d819d801b6070e006d827e801b60706) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6d8277801b60932006d8242801b607b2006d81ae801b608ea006d8275801b6071a006d8290801b6073a006d81d2801b60756006d81d6801b608e6006d81d7801b60766) (ReplayFast.packedGroup 0 0x1b6068e))))))
def a11 : List (Nat × Nat) := [(13,0x67830016e0ae048023c080018), (30,0x36381840be01f), (47,0x622132088c34a029), (54,0x6941fe0f0070837819c0c606002f816e0ae054028013609604802200a004001f806001c00b), (67,0x7f830016809f028813c080011), (70,0x1a507f838418c0c005b82b815009f048022009e04001f006001c00c), (78,0x1d08e3255409702b80fe03e01800bc05200e), (98,0x8003c41dc0de068033c19a0c905682880e004c), (110,0xe847190b804b81e00ae04001c40a003001780a404a00e), (123,0xe3217009703fc1e00ee06f030017c0b705701840a004001800a404a00e), (124,0x6901fe0e106f030017c0b7050026c132096048022811004f02000c003a00e), (139,0x1d08e326c72aa044419c0ae02f014009e03001780a401c00b)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b81d68006e08e6001b81d78006e0766001b81db8006e0ade001b828e8006e0a1e001b82898006e074e001b81cf8006e06aa001b81a58006e06d2001b823e8006e0216001b80878006e0222001b82c98006e0762001b81b08006e0782001b82638006e0152001b82418006e087a001b82208006e04a6001b81208006e047e001b824b8006e09fe001b815f8006e064a001b813180982000b03470002c11d4000b04eb0002c0e34000b03ab0002c144c000b03a70002c0e7c000b04ab0002c11c4000b04fb0002c0dfc000b035d0002c001c000b03590002c02ac000b02f70002c15cc000b00790002c0e5c000b03950002c0e44000b038f0002c0e2c000b03870002c13f4000b05190002c0c4c000b03650002c1414000b05210002c0e74000b03a50002c0eb4000b04730002c0ebc000b03b30002c0edc000b03b90002c0ef4000b05070002c0e04000b05110002c0ea4000b03550002c1614000b03830002c006c000b03b50002c1294000b006d0002c0dbc000b015b0002c14ec000b00f90002c001400b7047d002dc0d3c00b70349002dc0d2c00b7047f002dc0e8c00b700c7002dc03f400b700a3002dc03d400b70065002dc139400b70071002dc03a400b705a5002dc0d8400b702f1002dc0c6c00b703bf002dc045c00b7005b01b34045e065a011782918045e09c6011781358045e04ba011782d38045e04e20284807ec025c01fb0099007ec018401fb007f0270401c6070e0071827e801c60a3200718272801c6081e00248006c14ec001b015b0006c02ac001b04ef0006c1264001b04850006c0f64001b008d0006c15d4001b00f50006c03a4001b058b0006c1694001b04d90006c034c0a110005817b80016068e0005823a8001609d6000581c68001607560005828980016074e000581cf800160956000582388001609f6000581bf80016000e000581ac800160ae60005803c80016072e000581ca800160722000581c7800160716000581c38001609fa000581c1800160a42000581ce80016074a000581d68001608e6000581d780016076600058288800160036000581da80016094a000580368001601f2000581b2800160a0a000581db800160772000581b7800160a76000581ae8001602b6000580d6800160b0a00058055800160a3200058277800160932000582b78001607860005829a8001607ae000581ed80016090e000581aa800160972000581b8800160702000581bd8001606ee0005828e80016090a000581ec80016067e000582c98001600be000581e480016011a0005827280016060a0005802d80016081e000581e080016004a000582918001605e20005803880016000a000d8006803f606e600fd8270803f606c200fd8220803f604d600fd80d9803f6041600fd81ee803f601fa0117812e8045e0b4e0117813f8045e050a011781758045e04e2011782788045e09fe011781a68045e064a011781308045e06a2011780fa80d1201fb0365007ec141401fb0347007ec11d401fb04eb007ec0e3401fb0521007ec0e7401fb03a5007ec0eac01fb03ad007ec11cc01fb03af007ec0ecc01fb03b7007ec0ee401fb036f007ec14ec01fb0369007ec066401fb0169007ec05d401fb0195007ec16c401fb053900c6403e606ca00f98282803e6068e00f9823a803e609d600f981c6803e60a4200f981ce803e6074a00f981d5803e6075a00f98239803e6075e00f981d9803e6076e00f981dc803e606de00f9829d803e606ba00f980ad803e6015600f982b9803e609de00f9824c803e60ade00f981e1803e60a6a00f981eb803e607b600f981ef803e6091200f981de803e60a0e00f9828e803e60a2600f981d3803e6073e00f98255803e608e200f981c0803e60a1e00f981d4803e606aa00f98242803e607b200f98191803e6020600f9807f803e6020a00f9807d803e6078200f981b0803e6069200f981b4803e6076200f98291803e609c600f98135803e608fa00f9828b803e6050a00f982c9803e600be00f9819e803e605d600f98176803e604e200f981e4803e607c200f98278803e6077e00f981a6803e6030200f981a8803e608fe00f981d1803e6018e00f982ba803e60322018a8036c0d1c00db04750036c13ac00db038d0036c0eac00db05130036c15cc00db00790036c0e5c00db03950036c0e4400db038f0036c0e2c00db03870036c13f400db03830036c0bdc00db001b0036c129400db01ad0036c148400db039d0036c0e9400db03ad0036c11cc00db03af0036c0ecc00db05110036c0ed400db05850036c0e9c00db039f0036c12ac00db04710036c13ec00db037f0036c0d7400db00070036c0d6400db00ab0036c146400db03130036c0d9400db05050036c0edc00db03b90036c0ef400db05070036c142c00db056f0036c0f0c00db03810036c13bc00db04990036c121400db03d90036c0cec00db052d0036c089c00db00870036c01b401f30367007cc14a401f3005b007cc139401f3012f007cc023401f303c9007cc017c01f3047d007cc0d2401f3034b007cc055401f30557007cc0cf401f3019d007cc0dac01f302bd007cc082c01f302d7007cc07fc01f302a1007cc10fc0945008d8078802360aee008d808b802360b16008d80748023609c2008d806b8136200db03470036c15cc00db04750036c13ac00db038d0036c0eac00db05130036c0e9c00db039f0036c12ac00db04710036c13ec00db037f0036c148400db039d0036c0e9400db03ad0036c11cc00db03af0036c0ecc00db05110036c006c00db03b50036c0bdc00db04a50036c021c00db02270036c14b400db033b0036c01e400db03970036c0e5400db03910036c0e3c00db038b0036c0e1c00db04fd0036c0e0c00db01ad0036c0c0c00db05850036c0d7400db00070036c0d6400db00ab0036c0d5400db04b90036c0dc400db03750036c0e0400db037d0036c138c00db05c70036c111400db04830036c0de400db043b0036c110400db00130036c03e400db05930036c023400db006d007ec130c0bad) (ReplayFast.packedGroup 3 0x1f81d28007e075a001f82398007e075e001f81d98007e076e001f82b78007e0786001f829a8007e07ae001f81ed8007e090e001f81b28007e0a0a001f81dc8007e0a16001f82878007e0682001f82c98007e0a86001f80e18007e003e00298014801b60072006d8032801b606c2006d82a3801b6020e006d81d8801b604f2006d80d3801b6053e02468032c0c9c00cb02fd0032c09a400cb02630032c0f7400cb03bb0032c02b400cb0031001b4016e0a82005b80248016e00620508800fc0c8c003f02f5000fc007c00b703b1002dc09e400b700c5002dc0a7c00b7054701234006e0646001b827c8006e0642001b81a38006e08ea001b82758006e071a001b82908006e073a001b81d28006e0756))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1f81c68007e0756001f82898007e074e001f81cf8007e0956001f82388007e09f6001f81bf8007e00b2001f81ac8007e0012001f82778007e0932001f82908007e073a) (ReplayFast.packedGroup 0 0x1f81918007e06aa001f817e8007e09e6001f82d58007e068e001f823a8007e09d6))))
def a12 : List (Nat × Nat) := [(2,0x30016e0ae048023c080018), (6,0x38c9b1caa81c006702b80fe071028013c07c03601780a402200e), (13,0xff078033c1800b70478144080011), (15,0x1a508003c41dc0e106f033c1800b405402400a2040018007c03200e), (45,0xd8e55408f02780bc03e010007c03200e), (50,0x9e04ac1180708364192029010007c032008), (56,0x1698aa8110048014006002900e804401c008), (70,0xe8471936395502220ce05701780a004f01800bc05200e), (124,0x7f030016e0ae04f82640a204f02000a402200e), (126,0xaa812e05701b807c03b01800bc05200e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35d001bc0da4006f0155001bc02ac006f02f7001bc12e4006f0371001bc12ac006f0471001bc0e04006f037b001bc0ddc006f0365001bc1414006f03b9001bc143c006f04ef001bc1264006f0485001bc0f64006f0575001bc0384006f00f5001bc05cc006f0001001bc0ec4006f0279001bc145c006f0361001bc151c006f001d001bc04f4006f0567001bc036c006f016d001bc0184006f0063001bc105c006f0333001bc0dcc006f04d9001bc1424006f0249001bc10e4006f0331001bc0ca40b590001807a80006013e000181818000605ee00018285800060972000181b88000606ea000181be80006002e000182708000606f2000181778000600c20001829280006000200378222800de082e003782e3800de036203ba8015c0cec005702d70015c0b64005702c10015c0afc005704ff0015c0b2c092d002981a5800a608fa00298004800a601560029819e800a605ce00298171800a607ba002981f0800a609e200298056800a60276002981a6800a602d2002981a8800a602de002980b9800a602e2002980bb800a606860029823f800a6004a002982ba800a600ea002981d1800a6010a0029805c800a600c200298031800a609c20029826c800a607e600298198800a602860140800dc0cec00370007000dc0d6400370347000dc11d4003704eb000dc0e34003703ab000dc144c003703a7000dc0e7c003704ab000dc11c4003704fb000dc0dfc00370005000dc00240037035d000dc02ac003702f7000dc15cc00370079000dc0e5c00370395000dc0e440037038f000dc0e2c00370387000dc13f400370519000dc13bc00370499000dc14840037039d000dc0e94003703ad000dc11cc003703af000dc0ecc003703b7000dc15bc003703c3000dc14d4003703d7000dc0f6c003703df000dc0f8c0037048b000dc0d9400370505000dc0ee400370381000dc149c00370355000dc14bc00370389000dc01640037001b0014c1394005300df0014c014c0053002b0014c00e4005300770014c028c0053016f0014c007c005302a30014c00a4006f0367001bc00f4006f005b001bc0c64006f05d5001bc0b94006f02bd0077400a60546002981a3800a608ea00298275800a6071a002981d5800a60a26002981d3800a6073e00298293800a606aa00298297800a607120029827c800a60ae60029817e800a609e6002981ac800a606ba0029817b800a609de0029824c800a60a42002981ce800a6074a002981d6800a608e6002981d7800a60766002981db800a60ade002981e1800a60a6a002981eb800a607b600298243800a6078e002981b2800a60a0a002981dc800a60a1600298255800a608e2002981c0800a6075200298242800a607b200298174800a6017a0029812c800a60b560029802d800a6064e00298032800a606c200298014800de08fa003781a7800de06920037823f800de027a003781d1800de01b20037806d800de01fa00378215800de082e003782b1800de0296003782be800de0a12003781e4800de078a00378211800de085200378026800de080200728014c0964005304f90014c15cc005302fd0014c13cc005302e90014c16ac005303270014c0a8c005304750014c13ac0053038d0014c149c0053052f0014c0e24005304b90014c0dc4005304ab0014c11c4005303810014c0dec005303770014c0cfc005303410014c164c005301c30014c151c005300370014c00a400ab031f002ac09e400ab01a7002ac0a7c048d0037817b800de063600378220800de01b6003781b9800de00de0037801780002005303270014c13e4005303210014c0cec005302530014c124c00530029001bc117c006f0465001bc1404006f02bd016e400a6063a0029819d800a609fe0029822e800a605820029823680b72003f04f9000fc0d74003f0347000fc11d4003f04eb000fc0e34003f0521000fc0e74003f03a5000fc0eac003f03ad000fc11cc003f03af000fc0ecc003f03b7000fc15bc003f03c3000fc144c003f03a7000fc0e7c003f04ab000fc11c4003f0381000fc13bc003f0499000fc1214003f03d9000fc0d2c003f0369000fc11f4003f033f000fc164c003f005f000fc131c003f03c9000fc158c003f0575000fc0c64003f0083000fc03dc06cd001b81a38006e08ea001b82758006e071a001b81d58006e0a26001b81d38006e073e001b82558006e08e2001b827d8006e06fe001b80028006e0a4e001b81aa8006e0a5e001b81c48006e00b2001b827c8006e0676001b80038006e06b2001b80048006e05fa001b81ae8006e05ee001b82b98006e09de001b824c8006e0a42001b81ce8006e074a001b81d68006e08e6001b81d78006e0766001b81db8006e0ade001b81e18006e0a6a001b81eb8006e07b6001b81ef8006e0912001b82438006e06ca001b82828006e0772001b81c08006e0a1e001b81918006e0036001f81518007e003e002981b3800a6007a00298088800a6021200298086800a60692002981d8800a606c20029823e800a60682002982c9800a6038600298062800a6067a00298170800a605ca002981f0800a607ba002982ea800a6015a0029808f800a600b600298098800a600aa00298096800a6006e00298091800a600620508800fc0d1c003f0475000fc13ac003f038d000fc0eac003f0513000fc0e9c003f039f000fc12ac003f0471000fc13ec003f037f000fc006c003f02a3000fc0c8c003f0005000fc149c003f0355000fc14bc003f0389000fc0164003f04f9000fc15cc003f02fd000fc13cc003f0007000fc0d64003f0009000fc0d74003f00ab000fc0bdc003f04ef000fc1264003f0521000fc0e74003f03a5000fc0eb4003f0473000fc0ebc003f03b3000fc0edc003f056f000fc0f0c003f0535000fc0f5c003f03db000fc121c003f0365000fc1414003f03b9000fc142c003f0381000fc0ea4003f02e9000fc02f4003f05ab000fc007c0053047d0014c0d3c005303490014c11fc0053010f0014c058c005303a30014c0d84005300fd0014c029400c9) (ReplayFast.packedGroup 3 0x3981bb800e606ca00398282800e6077200398287800e609de0039824c800e6090a003981ec800e601c20039807a800e602e600398000800e607620039813c800e60a2e003981b0800e60a8e0039800e800e6027a0039806d800e602da0039820b800e6019e00398068800e6066600398284800e609b2003981b9800e6049200398194800e606620039821c816b2006f02f5001bc0d54006f0347001bc15cc006f04e3001bc11d4006f04eb001bc0e34006f0521001bc0e74006f03a5001bc0eac006f03ad001bc11cc006f03af001bc0ecc006f03b7001bc15bc006f03c3001bc144c006f03a7001bc0e7c006f0359001bc0d2c006f047d001bc017c006f03c9001bc164c006f0511001bc0ed4006f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3981c6800e60a42003981ce800e6074a003981d5800e6075a00398239800e6075e003981d9800e6076e003982b7800e6078600398289800e6074e003981cf800e606960039823e800e600be003981e4800e60b2600398288800e6076a003981b4800e602aa00398055800e605ee0039825c800e606e200398255800e608e2003981c0800e606f6) (ReplayFast.packedGroup 0 0xe605ea003981aa800e6068e003982b9800e609c60039823a800e609d6))))
def a13 : List (Nat × Nat) := [(0,0x363955025e0e105f02dc16809f04782100dc050027813405e02900b004401a008), (13,0x7f833c1800b7057024011e040), (15,0x2e012e07f83c019e0c005b82b80a004001800a403e00e), (20,0x3a11c64aa827c13c08e82020ff07803901c20b705a02b815009003881b80a002f014806402200e), (21,0x8003fc1dc0e406f02f816e0a2), (27,0x2000f0070837819c0c005f02dc15c0a804f827411e058028010007c03800b004401a008), (28,0x12f08003c01c20de067030017c0b704f827411e058028010005e02900b004401a008)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x181ac80006068e0001823a8000609d6000181c68000607560001828980006074e000181cf800060956000182388000609f6000181bf80006000a000180048000606ba000180558000605ee000182b9800060a42000181ce80006074a000181d68000608e6000181d7800060766000181db800060ade000181e180006078e000181b2800060a0a000181dc8000607020001828880006075200018277800060932000182428000607b20001819d800060036000181da80006094a0001829680006044e00018043800060052000180008005e06ce001782948005e00ba001782e88005e011a001780518005e01e2001781e48005e0a620017802f8005e08fe0017823e8005e0746001781a48005e02aa001782cd8005e0b160017807e8005e067a001780ce8005e010a001781b58005e01360017815e8005e00c60017816b8005e0afa04c28000c00a4000302f70000c006c000304a50000c089c0003052d0000c0d1c000304750000c13ac0003038d0000c14840003039d0000c0e94000303ab0000c0eb4000304730000c0ebc000303b30000c1444000303b50000c15cc000303550000c0014000302fd0000c13cc000300070000c0d64000305130000c0e9c0003039f0000c12ac000304710000c13ec0003037f0000c0ba400030001000bc00b4002f00a3000bc005c006f0349001bc11f4006f0593001bc130c0055001782968005e06aa001781a38005e0ae6001782718005e065a001781748005e0126001781b18005e06ba001780558005e05ee0017823a8005e09d6001781c68005e0756001782898005e074e001781cf8005e0956001782388005e0702001782908005e073a001781d48005e0a86001780aa8005e069e001781a18005e08fe001781d18005e01fa001780268005e010a0017805b802ba000302f70000c006c000304a50000c14b4000300290000c0d1c000305730000c0d54000300050000c0bf4000304f30000c138c0003032d0000c0ba4000300930000c0d8c000304750000c13ac0003038d0000c0eac000305130000c0e9c0003039f0000c12ac000304710000c13ec0003037f0000c14840003039d0000c0e94000303ad0000c11cc000303af0000c0ecc000305110000c0ed4000300870000c089c000300070000c0d64000300090000c0d74000300ab0000c01e4000303970000c0e54000303910000c0e3c0003038b0000c0e1c000304fd0000c1464000303b70000c15bc0003051d0000c0d94000305050000c0ee4000303810000c1394000300250000c0ff4000300510000c005c000305930000c13840003047d0000c0184000303490000c055400030001001bc0134012d002981a3800a60ae60029823a800a609d6002981c6800a6075600298289800a6074e002981cf800a6095600298238800a609f6002981bf800a60a42002981ce800a6074a002981d6800a608e6002981d7800a6076600298288800a60036002981da800a605ee00298252800a6010e00298003800a606b200298002800a60012002981ae800a60156002981db800a60ade002981e1800a606ca00298282800a60772002981c0800a609de0029824c800a6090a002981ec800a606960029823e800a600be002981e4800a60052003781b3800de0a520037804681742005303470014c11d4005304eb0014c0e34005305210014c0e74005303a50014c0eac005303ad0014c11cc005303af0014c0ecc005303b70014c15bc005303c30014c144c005303a70014c0e7c005300070014c0d640053034b0014c11f40053005f0014c0f24005305930014c0cfc005305110014c006c005303b50014c0d74005303690014c0554005305730014c12ac005304710014c13ec0053037f0014c0bdc005304a50014c021c005302270014c14b4005303030014c0d54005300050014c0bf4005304f30014c02ac005303130014c13bc005304990014c14d4005303d70014c0f6c005303df0014c1224005304870014c12e4005303710014c0e040053037b0014c0ddc005303a90014c1214005303d90014c0cb4005304e30014c00a4006f0037001cc028c00730575001cc0134007303e7001cc0dcc0073043d001cc10fc007301bf001cc06d400730459001cc06dc007303a3001cc0a0c007304ff001cc01fc007302c1001cc09940073009b001cc07fc0073006b0106400de068e00378277800de093200378242800de07b20037823a800de09d6003781c6800de0a42003781ce800de075600378289800de0752003781d3800de073e00378255800de08e2003781c0800de074a003781d6800de08e6003781d7800de0766003781db800de0ade003781e1800de0a6a003781eb800de07b600378243800de07be00378244800de0ae60037817b800de09f6003781bf800de06ba00378003800de06b200378002800de0a220037800d800de076a00378252800de010e003781b4800de02aa003781a5800de08fa003782c9800de00be003781e4800de0052003781aa800de09c600378196800de07a6003781e7800de044e00378296800de06060037817e800de09e600378004800de01560037803c800de072e003781ca800de0722003781c7800de0716003781c3800de09fa0037828c800de06260037825c800de06e2003781bd800de06ee00378287800de09ca00378012800de080e003781fe800de080a0037801b800e60072005580268015607ce0055800b8015607e2005581b98015607620055804d80156087a0055821f8015604f20055803180156037e00558141801560796005580db80156057e0055827f8015603fe0055813280832009b02270026c14b4009b03030026c0d74009b02f70026c0d1c009b05730026c0d54009b04b90026c0dc4009b03750026c11d4009b04eb0026c0e34009b03ab0026c144c009b03a70026c0e7c009b04ab0026c11c4009b03810026c0df4009b04e10026c0de4009b00610026c1124009b04450026c026c009b05c70026c0214009b01b10026c0d7c009b04ff0026c0ca4009b02730026c0b3c04dd) (ReplayFast.packedGroup 4 0x2f0001000bc0dbc002f0347000bc15cc002f0355000bc0014002f02fd000bc13cc002f0007000bc0d64002f0475000bc13ac002f038d000bc0eac002f0513000bc0e9c002f039f000bc12ac002f0471000bc13ec002f037f000bc0024002f035d000bc02ac002f02f7000bc0c4c002f0521000bc0e74002f03a5000bc0eb4002f0473000bc0ebc002f03b3000bc0edc002f056f000bc0f0c002f0365000bc1414002f03b9000bc0e04002f0511000bc13bc002f0499000bc1214002f03d9000bc0d2c002f0369000bc11f4002f0341000bc164c002f005f000bc070c002f03c9000bc005c005303b50014c12940053053b0014c04140053000d0014c0234005303190014c031c005300250014c0d7c005302f50014c06d4005302170014c006c005305d101b34006e0606001b817e8006e09e6001b81fb8006e09c6001b82e38006e037a001b80d88006e04e604fe800bc0d1c002f0475000bc13ac002f038d000bc1484002f039d000bc0e94002f03ab000bc0eb4002f0473000bc0ebc002f03b3000bc0edc002f056f000bc0f0c002f0513000bc0e9c002f039f000bc0d2c002f047d000bc017c002f03c9000bc0d74002f0369000bc054c002f00ab000bc0bdc002f0365000bc1414002f03b9000bc12ac002f0471000bc0e04002f0527000bc0d54002f04ef000bc1264002f0485000bc0f64002f052f000bc16dc002f0389000bc15d4002f0059000bc13dc002f00a7002d40006000e))
def a14 : List (Nat × Nat) := [(0,0x3fc1800b7057024011e040), (11,0x3c01800b7057024011e040), (13,0x1c20be05e02dc16809f04d0230108019)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5130009c0e9c0027039f0009c149c002703550009c00040027052b0009c0e24002704ab0009c11c4002704fb0009c0dfc002705730009c01e4002703970009c0e54002703910009c0e3c0027038b0009c1614002700570009c0e1c002704fd0009c0e0c002705890009c0724002700350009c0c3c002703130009c13bc002704990009c14840027039d0009c0e94002703ad0009c11cc002703af0009c0ecc002703b70009c15bc002703c30009c14d4002703d70009c0f6c002704870009c0d94002705050009c0ee40027050b0009c0894002700130016c0c44005b00170016c0a94005b04910016c10ec005b043d0016c076c005b05b50016c0754005b01ff0016c0f74005b02950016c071c005b02c10016c0d84005b03bb0016c046c005b00290016c127c005b050300d9400a609ea00298174800aa002f0347000bc11d4002f04eb000bc0e34002f03ab000bc144c002f03a7000bc0e7c002f0537000bc146c002f034b000bc0da4002f0583023e4004e068e0013823a8004e09d6001381c68004e0756001382898004e074e001381cf8004e0a4e001381aa8004e0a56001381c48004e0956001382388004e09f6001381bf8004e00ae001381808004e0b12001381b28004e0a0a001382908004e073a001381d28004e075a001382398004e075e001381d98004e076e001381dc8004e077a001382838004e0a16001382888004e0ab6001381da8004e0af2001381878004e05ee0013825c8004e06e2001381ba8004e0702001381be8004e0a1e001381d48004e0012001380f48004e054a001382488004e03ce0013821c8004e0876001381858004e06f2001380ed8004e03aa001380098005e00760017814a8005e038e001781468005e06c2001782a38005e092e0017807f8005e03ba001782378005e08d6001780ef8005e0046001781ad8005e0352001781d18005e005a001780238005e0182001780578005e008a001781d88005e065602488004c0d1c001304750004c13ac0013038d0004c14840013039d0004c0e94001303ab0004c0eb4001304730004c0ebc001303b30004c1444001303b50004c144c001303a70004c0e7c001304ab0004c11c4001304fb0004c0dfc001303b70004c15bc001303c30004c0d94001305050004c0ee4001303810004c0d54001304ef0004c1264001304850004c0f640013034b0004c0da40013047d0004c0414001303410004c164c001304c50004c0d6c001304db0004c0064001303c90004c008c001300f10004c001c0013058b0004c03ac001300e90004c07dc001304d90004c1384001300d30004c039c0a11000780a48001e029a04d88002c13d4000b002b0002c0b9c000b02e30002c13c4000b03e10002c0d34000b00c30002c0514000b03510002c023c000b03430002c11fc000b00b501d140006068e0001823a8000609d6000181c68000607560001828980006074e000181cf800060956000182388000609f6000181bf8000605ee0001829080006073a000181d280006075a0001823980006075e000181d980006076e000182b7800060786000181b2800060a0a000181dc8000607020001828880006075200018277800060932000182428000607b2000181ae80006000e000181ac80006015600018002800060012000180008005e06de0017800b800a60052003781da800de094a0037829d800de004a003781b3800de0206003782e8800de007200378046800de0692003781e4800de00be047c8012c0d94004b05050012c0d1c004b04750012c13ac004b038d0012c1484004b039d0012c0e94004b03ab0012c0eb4004b04730012c0ebc004b03b30012c0edc004b03b90012c0dbc004b05110012c0ed4004b053b0012c0d74004b015b0012c15cc004b03550012c0bf4004b04f30012c0d64004b05130012c0e9c004b039f0012c12ac004b04710012c13ec004b037f0012c0024004b00ab0012c15bc004b03c30012c0e04004b03a90012c13bc004b04990012c1214004b03d90012c148c004b04e30012c00dc004b00390012c0d24004b047d0012c0d04004b05930012c017c004b01c30012c0f24004b008d0012c0094009b02f50026c013400a303190028c031c00a3035f0028c06d400a30217000d401360aea004d82ce8013601ea004d8270801360b16004d80748013601ae04d8801cc14ec0073015b001cc02ac00730313001cc150c0073034f001cc11fc007303a3001cc031c007300fd001cc028c007300f5001cc0094007305a5001cc03a40073059d001cc1424007300d50270400de065a003781b2800de0a0a003781a3800de08ea00378275800de071a00378290800de073a003781d2800de0756003781d6800de08e6003781d7800de0766003781db800de0772003781b7800de0a76003781ae800de02b6003781ac800de0156003782b9800de0ade003781e1800de0a1e00378289800de074e003781cf800de0752003781aa800de09de0037824c800de090a003781ec800de064600378082800de01fe0037807d800de0692003781b0800de07620037823e800de0a2e0037813c800de0682003782c9800de00be0037819e800de05d600378176800de050a003780e1800de079200378278800de04c60037814f800de034e003781e6800de069a0037827f800de0496003781ea800de06a200378121800de08fe003781e8800de074600378040800de030a00378063800de0132003780c88062a0053035d0014c02ac005302f70014c0d1c005304750014c13ac0053038d0014c14840053039d0014c0e94005303ab0014c0eb4005304730014c0ebc005303b30014c0edc0053056f0014c0f0c005303650014c1414005303b90014c144c005303a70014c0e7c005304ab0014c11c4005303810014c149c005303a90014c0d54005304ef0014c1264005304850014c0f640053052f0014c16dc005303890014c0164005304f70014c016c005300a70014c0274005303c90014c14c40053005f0014c11fc0053047d0014c0e8c005303490014c054c01f9) (ReplayFast.packedGroup 4 0x3810009c0ea4002704ef0009c1264002704850009c0f64002705850009c0e0c002700570009c004c0033036f000cc172c0033003b000cc0c4400330017000cc00b400330361000cc03fc00330037000cc0d240033047d000cc0d0400330593000cc1314003304bf000cc0d6c003304db000cc0064003b03c9000ec0074008b00f30022c03c4008b00330022c009c008b03190022c0324008b02f10022c079c008b035f0022c0754008b01df0022c0a34092d003b81a3800ee0ae6003b81d5800ee0a26003b81d3800ee073e003b82c4800ee08ea003b8275800ee071a003b8290800ee073a003b81d2800ee075a003b8239800ee075e003b81d9800ee0a22003b81da800ee0b96003b8293800ee0712003b8255800ee08e2003b827d800ee06fe003b802b800ee0392003b81b2800ee0a0a003b81db800ee0772003b81de800ee0a0e003b8285800ee0af2003b82b7800ee0786003b81c0800ee0752003b81aa800ee09de003b824c800ee090a003b81ec800ee0012003b80f4800ee005a003b81b0800ee01fe003b801b800ee0692003b823e800ee0682003b82c9800ee098a003b81ad800ee09b6003b800c800ee0792003b8011800ee01e2001c801bc0ef4006f0507001bc142c006f0389001bc15e4006f0543001bc0d3c006f047f001bc0e8c006f00c9001bc00cc006f00f3001bc1534006f00e9001bc03340a11002d814a800b6034201d48009c0d1c002704750009c13ac0027038d0009c0eac0027))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3af0009c0ecc002703b70009c0ee4002703bd0009c141c0027050b0009c1444002703550009c156c002703b50009c149c0027052b0009c0e24002705790009c0c3c002704ab0009c11c4002704fb0009c0dfc002702f70009c15cc002700790009c0e5c002703950009c0e440027038f0009c0e2c002703870009c13f40027056f0009c0f0c0027) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3a70009c0e7c002705890009c0724002700350009c0d94002705050009c0d1c002704750009c13ac0027038d0009c14840027039d0009c0e94002703ad0009c11cc0027) (ReplayFast.packedGroup 0 0x9c0004002703ab0009c144c0027))))))
def a15 : List (Nat × Nat) := [(0,0x1800b7057024011e040), (2,0x9f04741a509603fc1dc0e407082f816e0b405602880e203f01800b403a00c), (3,0x74238c81c40de04f), (4,0x7803381800b405482400bc040018008003a00e), (9,0x30016e0900478100050018), (11,0xf00600100062011), (18,0xfe078838419c0c005b82b815009f048010003200e), (20,0x7f83c41dc0e407082f816e0a2), (22,0x7883241700b00548298132028), (28,0xd8e55411d07001e20ce05b82b812007f038814009e02f014804401c008)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2182428008607b2002181a58008606d20021800b8008608fa002180828008600be002182728008607920021807880086000e0018800ec0164003b005702c24006601d2001982c58006601d60019826c8006601ae001980698006609c20019807381422002703650009c1414002703470009c11d4002704eb0009c0e34002705210009c0e74002703a50009c0eac002703ad0009c11cc002703af0009c0ecc002703b70009c0ee4002703bd0009c141c0027050b0009c1444002703550009c00040027055b0009c0ed4002705130009c0e9c0027039f0009c149c0027052b0009c0e24002705790009c0c3c002704ab0009c11c4002704fb0009c0dfc002702f70009c15cc0027056f0009c0f0c002703810009c0ea4002704ef0009c1264002704850009c0f64002705890009c00d4002701c90009c004c00330059000cc007400330311000cc005c003300190010c0084004f036f0013c172c004f00230013c0d24004f047d0013c0cfc004f03410013c164c004f04c50013c12fc004f035b0013c136c004f008b0013c0f24004f03cd0013c0f54004f000b0013c009c005f00530017c03c4005f005b0017c162c005f03190017c0324005f03d10017c079c005f01df01af4002e0756000b82898002e074e000b81cf8002e0b12000b81788002e0016002f80ea800be052a03608011c0ef4004705070011c142c004705790011c150c004701670011c0d3c004703430011c11fc004703a30011c03240047005b0011c03cc0047018f0011c03ac0047018b0011c0624004704250011c02fc004704ad028440086068e0021823a8008609d6002181c68008607560021828980086074e002181cf800860956002182388008609f6002181bf80086003a0021800b8008600320021818880086002600218000800860b12002180e480086006a002181b2800860a0a0021829080086073a002181d280086075a0021823980086075e002181d980086076e002181dc80086077a00218283800860a16002182888008606aa002182ad80086076a00218293800860a56002181c4800860af20021818780086062600218277800860932002182b78008607860021829a8008607ae002181ed80086090e0021811280086054a002182488008608760021821e800860b6a002180ea8008603fe002181ee80086065e0021814a80086066e002181608008606c2002181dd800860016002180908008600620021806680086093a0021808a8044a003b0347000ec11d4003b04eb000ec0e34003b03ab000ec144c003b03a7000ec0e7c003b04ab000ec11c4003b04fb000ec0dfc003b0527000ec0d54003b0001000ec14ac003b0389000ec004c003b0059000ec1624003b01c9000ec00d4003b0365000ec1414003b0521000ec0e74003b03a5000ec0eb4003b0473000ec0ebc003b03b3000ec0edc003b03b9000ec0ef4003b0507000ec142c003b0511000ec156c003b03b5000ec15e4003b030f000ec0bdc003b0573000ec15bc003b03c3000ec0e04003b04ef000ec1264003b0485000ec0f64003b0015000ec07a4003b0019000ec0284003b0053000ec03c4003b005b000ec0c64003b001d0010c0dbc004305cb0010c03240043058b0010c0d7c0043047f0010c14c4004304770010c0f24004304bf0010c0f34004301e70010c0f54004301df01e840076068e001d823a8007609d6001d81c6800760756001d828980076074e001d81cf800760956001d8238800760702001d81b2800760a0a001d829080076073a001d81d280076075a001d823980076075e001d81d980076076e001d81dc8007605ee001d81de800760a0e001d8285800760a22001d81aa800760002001d82ad80076076a001d8293800760a56001d81c4800760af2001d827d8007606fe001d80098007600b2001d82c480076006a001d82b980076002a001d800c800760142001d80298007600b6001d818c8007601be001d80f4800760392001d8187800760626001d8277800760932001d82b7800760786001d829a8007607ae001d81ed80076090e001d8152800760922001d821d80076087a001d82da8007603aa001d80ff8007607ba001d819780076052a001d81608007606c2001d81dd800760016049c800cc0004003303ab000cc144c003303a7000cc0e7c00330589000cc07a400330347000cc11d4003304eb000cc0e34003304ab000cc11c4003304fb000cc0dfc00330527000cc0d540033052b000cc0e2400330013000cc0164003301c9000cc00d400330365000cc141400330521000cc0e74003303a5000cc0eb400330473000cc0ebc003303b3000cc0edc003303b9000cc0ef400330507000cc142c00330511000cc156c003303b5000cc15e40033030f000cc0bdc00330573000cc13bc00330499000cc15bc003303c3000cc14d4003303d7000cc0f6c003303df000cc1224003304b9000cc0dc400330381000cc0dec00330377000cc14740033050f000cc0ea400330323000cc040c00330105000cc03fc003300fb000cc0f0400330349000cc0d84003303b1000cc11f400330295000cc164c003301d5000cc12fc0033043b000cc134c00330373000cc12440033033d000cc0ba4003302eb000cc00bc00330319000cc08840033036f000cc0f8400330049000cc0e8c003305cb000cc060c0033018f00c540056068e0015823a8005609d6001581c6800560a42001581ce80056074a001581d580056075a0015823980056075e001581d9800560a22001581da800560a26001581d380056073e001582558005608e20015827d8005606fe001581db800560ade001581e18005606ca00158282800560772001581c08005606aa00158277800560932001582428005607b2001581a58005606d20015823e80056020a001581a0800560b26001582628005606b60015826d80056079200158003800560006001580788005601d2001582c58005601d6001580fb8005609ba001582708005601a60015807381422000700230001c0084000700150001c000c09c1) (ReplayFast.packedGroup 3 0x3410013c164c004f005f0013c070c004f05b30013c12fc004f03c90013c0a7c004f02b70013c134c004f03cd0013c0f3c004f028b0013c0a44004f033d0013c0ba4004f02eb0013c0f54004f03cb0013c0f74004f036f0013c13c4004f04cb0013c05e4004f034d0013c0d44004f047f0013c0e8c004f00c90013c0624004f018f0013c00cc004f005b02c240086068e0021823a8008609d6002181c6800860a42002181ce80086074a002181d580086075a0021823980086075e002181d9800860a22002181da80086070e0021827e800860a32002181db800860ade002181e18008606ca002182828008607720021828980086074e002181cf8008609560021823880086070200218277800860932))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3bd0013c141c004f050b0013c15e4004f04ef0013c1264004f056f0013c0f0c004f05350013c0f5c004f03db0013c121c004f051d0013c12ac004f04710013c0e04004f050f0013c0ea4004f03550013c1214004f03d90013c0f4c004f03230013c040c004f01050013c03fc004f00fb0013c0f04004f03490013c0d84004f03b10013c11f4004f) (ReplayFast.packedGroup 1 0x4f05050013c1484004f039d0013c0e94004f03ad0013c11cc004f03af0013c0ecc004f03b70013c0ee4004f))))
def a16 : List (Nat × Nat) := [(1,0xaa8110048014006002d010006402200e), (5,0x1e20c005c02c014c0400140064022009), (9,0x1800b7048023c080028), (10,0x7803381800b405482400bc040018008003200e), (12,0x1d08e326c72aa053819c06e02f014009e00e), (14,0x2d3008403e011), (16,0xb4c0f006703000bc040014808002200e), (17,0x1b1caa823a0e003f81e20ce05b82780fe071037014009e031010007c03200e), (19,0x3251888b4c24111188783800f106002dc1680af054028813c054028813c080029010007c02200e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<755 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<755 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<755 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<755 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<755 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<755 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<755 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<755 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<755 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<755 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<755 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<755 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<755 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<755 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<755 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<755 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<755 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<755 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<755 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<755 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<755 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<755 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<755 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<755 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<755 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<755 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<755 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<755 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<755 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<755 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<755 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<755 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<755 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<755 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<755 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<755 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<755 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<755 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<755 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<755 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<755 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<755 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<755 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<755 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<755 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<755 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<755 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<755 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<755 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<755 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<755 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<755 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<755 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<755 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 48, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<755 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3504) : outRef i%2≠0 → outRef i/2<755 ∧ newAt (outRef i/2)=i := by
  by_cases he0_27 : i<1728
  · by_cases he0_13 : i<832
    · by_cases he0_6 : i<384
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
        · by_cases he3_4 : i<256
          · have h := routePg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases he4_5 : i<320
            · have h := routePg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := routePg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases he6_9 : i<576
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
            · have h := routePg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
    · by_cases he13_20 : i<1280
      · by_cases he13_16 : i<1024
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
        · by_cases he16_18 : i<1152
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
            · have h := routePg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
      · by_cases he20_23 : i<1472
        · by_cases he20_21 : i<1344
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
  · by_cases he27_41 : i<2624
    · by_cases he27_34 : i<2176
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
            · have h := routePg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
      · by_cases he34_37 : i<2368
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
    · by_cases he41_48 : i<3072
      · by_cases he41_44 : i<2816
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3504 → wantedMask (newAt (0+i.val))=get4 s17 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3504 → wantedMask (newAt (64+i.val))=get4 s17 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3504 → wantedMask (newAt (128+i.val))=get4 s17 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3504 → wantedMask (newAt (192+i.val))=get4 s17 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3504 → wantedMask (newAt (256+i.val))=get4 s17 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3504 → wantedMask (newAt (320+i.val))=get4 s17 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3504 → wantedMask (newAt (384+i.val))=get4 s17 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3504 → wantedMask (newAt (448+i.val))=get4 s17 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3504 → wantedMask (newAt (512+i.val))=get4 s17 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3504 → wantedMask (newAt (576+i.val))=get4 s17 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3504 → wantedMask (newAt (640+i.val))=get4 s17 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 51, newAt (704+i.val)<3504 → wantedMask (newAt (704+i.val))=get4 s17 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<755) : newAt i<3504 → wantedMask (newAt i)=get4 s17 i := by
  by_cases he0_6 : i<384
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
