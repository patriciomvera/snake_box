import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x720297072c1ca087425c2b00a9605a416a07ac16e05b416c2afc13b091023b0914126049423c0488abe0348ad229f81f8080c0b607e81f92a9ca9403300cd033813a034019202c00ae02b4120047811d04641530018007002011704541130448111043c0f003b8002000c0eb028009c else 0xda41d207583af07543650740364076c3df0d9c1d10d981d40eb0b022b0ca980f7417205cc17705d81750f78ac20eb813c04f413e050013f0c4815c0c4430e0e1412e04b03802b04368034c0d403540d70c280f70c243040c08330025c0bf0cc4305002c00c003400e0c5430d07381c5) else (if page < 3 then 0x2d28b3f2cb0b052becac60ac42b50ad02b310184d20b3440411fc4ba0a742a00f8c29a0a883e50a6c2a30a704670a7c3e2129c2a10f90af209542660ed44a509903b308d42340e242470e20426092842508542270dbc222089846207bc20b081820a0cf42091080422108c41c07701d3 else (if page < 4 then 0x9a458f09a060d2ec823608bc22a15645ee155c1f12bd4ae52b74a8a07a458b15401e8079c5af154c55207905891620baa2e78b4d2cbcb082b24ab02a7052005e017c05ec52f14b8ac816281410508145051013604d4132159cb402b1c0d803640dc2a200c703180c314a45282de0b6b else 0x11b85f411bc5f61104b8f0fcc3f81024414103466e19a8413174869319b06840fac5b70fa43ea0fc05ba0fb03ee0ee03b70ef059316403710dd855e0dcc55d0cac2fc2f00b262a38bb32eb0ba02e30b0b2b305bc0ae42bd0af02bb0ae861d0aa02aa0a942ac0ab42a716d42a90aac26a))) else (if page < 7 then (if page < 6 then 0x1ea47391cd878f1e307341e287891ed0148052414b1ec87ae1eb47821e0410e1d8c0de03847611d747291ca0727026c4f413d44f913d84fa190464313dc4fb19086451aa86e32fd0be72f6cbb92e48b572c44ad113204c71318bda2ebc4b112c04ab12b86142f64b9011d0be0113446c else 0x22e47bd22d47bb22d037c1e788f91e7479c23d88f41e688f30d6c3600d7035e1db88b123248aa1dac8a9233c32e1d248d01d207472320746231474523102ff0c983250c8c8ad22b02be0afc2c20b007fa21c07f81fdc8710a2c79406e81bb06f01c006f81bd1d7c7b01ebc7581d5c75c) else (if page < 8 then 0x21dc91a25e0879247095b26084b5242c8602428976218c909253049e12708fd213894521488fc251085123ec94325a847823a48e425648382398948116c8d42508824234c940208c8d224fc42d20148e124187fc20109171ff48000f4c3da0f503d80f587e223303a20ea03a30e987be else (if page < 9 then 0x21a086b28ac9ed210883d274884028609d0170c811202c9ce203880d27ac9c9272081027d89cb20309e916905a716989bc161457e15fc58016047c31e949d9153054615205491dd07781d4074c26d488513ac4f013b84ed13b088c223850e223c50a246c8722474873246491e21d095e else 0x1ac46b828306b428206ae1ac86b928346b528246b72960923248092527f4921249c92224a0a0024909fc295492627f8a62299c67f244090d243c914244491219cc66323b08f127588ee23ac8f023bc9d42948656191c63718ec63a18e4638225089a224ca3a18a462518a0626220886d)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x147c4d9130c4af122447010543f10ef438f0ddc3450b602af094821207a819e05a0102266499d290499e2908a4429bc99f290ca702918a711c006ff1bf86fd1bd86f31bc06f129e497c25f897f1b846de1b6c6dd1b709622590965295c9291a8869e1a846a01aac6af1acc6b01ad8a0a else 0x17942f80bb04a011742e70e9c35f0b88293070807901e007701d8075022c00001980640188059015c04b0120044021c034006c4280c5cbf92fe0bf629c86c929b86a626604f324e841a229c3011c307041be06ec1b906d51a5c68919c8653191862e188c60817505bb1650573157c538) else (if page < 13 then 0x3204c8031fcc7e0d8cc123044c10303c2df31e0c7731d8c753020c0731ccc0631c8c710968c04300cc6f31b821a31a0c672ff4c66319410d2fecc640268bfa00486d61c046f51b806c41a9063e16ac58615d854d13c449712504a2114845f0f6c3a90d5c3621bec2f51bbc6d90bcc8a2 else (if page < 14 then 0x3124cb932e0c4332d8cb519d0c3f30f8cb2195cc3b32b864832b0cab30dcca932a060b30d4ca630d0ca517b0c3330c8ca332885d63284ca03278c2d3274587326cc9a3254c943090c9232444a33088c8f3084c8e1180c203230c1f322c433306cc893068c883064c873214c84320cc82 else 0x15b42110838534084020f17bc53217b45f8175461317c05de17645d70428098003c01000442e60b842e008f810503d01fe07f40f102505e6002843f01b405609ac26300bc22c089021b04c4129049c11f04400c202e80b80298063010c015004c139032c07a029c042005070332f8cbd))) else (if page < 17 then (if page < 16 then 0x159456015885631498521148c524144c51422848a0227c89e21987ba212423a20ec76520501f61c409501c8486a218883f20dc82e1e807901e3878b1e1877f1d2c73a1ce072f1cb472a1c987191c5c7311c7438b15c834114dc65d19f466119502dd19242510938250184056e093c60e else 0x313cc4a1c340041df09561f2c7641df4caf05f495d1c5020d0014bf71c4c9a31c3c70e0c88c98325cc6b31a88ff24089e724049e6298c90027948d723689c623649c529588d82710a5329448c026c4a54228ca4a291ca2e278ca2c2788a2a286c9c22864a1728509af284ca112848a10) else (if page < 18 then 0x11980220084023081408601841de0d1c1df28581cc0374009201c3d720b471113f0a5e3038300143c43c1aec6e91b9c6e51b986d21b406cf2274a0e2270416105c8e813a089b179c41127e4886283c444251c94d03249551cec3d10a602ae17a46ba0b784341d4c16b024486e1f287d4 else (if page < 19 then 0xec03c01b804500d808800e4037014c07301b002b020408901a4080016004701fc07001a804e00f8049009402c00a801613a898001c80350a3828800f404c014008401ac06701f004100e0083023007b0194040018002600c40280090085009c03f00cc030014404a00a401e007c020 else 0xcbf020805c00b4071016c05f00c804d01a001d00700170154046016801a006405d01f404f022805e006003a015006f00b805201d007e)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x218c6f80e5476910f0cc411cccc414806f90530cc40928cc4236439702b0745093c766054ccc409800cd1dac55d0020cc40878cc40c500a505e01831cf038f043c40b0f2867d33107f73310cc424403d909a011d023008d02380c920e400f03006140f680d40f6c002000c0b6008801d else 0x331039b3310cc43310cc4098ccc42fe8cc43310cc4331002c331010d0a4c4e70578cc43310244006ccc43310cc404701f433100d7217c09023f07c21d308da1f1ccc41b4442a0440897105005b0174cc41578cc4331058e22547410524cc4042031f0a3828f0a402910108945132c398) else (if page < 3 then 0x3310cc43310cc43310cc43310cc43310cc4331019d100ccc4005c0943310cc4026ccc43310cc40024cc430441603310c101aeccc402481c10a64cc40584cc43310cc41d3ccc433103210428cc4171487d0710cc43310cc41468cc43310cc40a5c470304ccc400b487e3310cc4285ccc4 else (if page < 4 then 0x3310cc433108783310cc43310cc4331051933105551cdccc433105700380cc433105613310cc43310cc4064c5563310cc43310cc42270cc43310cc43310cc43310cc433100411ee435a331000a05a4cc40c40cc43310cc4331000b331034c0ae0cc421f0cc43310cc433100653310cc4 else 0x33103993310cc400a8cc43310cc43310cc4331000e0030cc413b44e813986fa331009633101c01ce410b25e84ca3310cc40aac02e21e439a331053518dc18802dc95f3310cc421dccc43310cc43310cc410d0cc41378cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc4))) else (if page < 7 then (if page < 6 then 0x3310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc433108933310cc43310cc41e58cc402accc43310cc43310cc43310cc43310cc4 else 0x3310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc4) else (if page < 8 then 0x3310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc4 else (if page < 9 then 0x3310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc4 else 0x3310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc4)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x3310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc4 else 0x3310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc4) else (if page < 13 then 0x3310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc4 else (if page < 14 then 0x3310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc4 else 0x3310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc4))) else (if page < 17 then (if page < 16 then 0x3310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc4 else 0x3310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc4) else (if page < 18 then 0x3310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc4 else (if page < 19 then 0x3310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc4 else 0xcc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc43310cc4)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x20808403a011c2041010807f0808403e0118202100f80470808403e019c202100f80763e1118f841e3c09e01f008003e01a00b003a3c09e02f008003e01a00b003a3c09e02f00f804001f00d005a3c09e02f00f804001f00d003a3c09e02f00f804001f00b003a3c09e02f00f803e01a00b003a3a1118e02700b803c010007403400cfc07601f00dc201f00e806ed80ec03e01bb601f00d802fb00f806c017d807c03a01bf807403600b8c84463009802c00e004001900b00222e1158b840e100f806402f5c06e01f00bee01f00b801eb807c032017dc03e01900bc4421711083c40120030010004401c00c004440120050010004401c00c004440120050018004401c00c004440120050018008002200e006440120050018008002200e0044f017807c01f3c05e00f003cf00f803c00f7807c01e0079e02f007802e7807c01e00bbc03e00f005fc02200f005e202d00880361808c016007002000d00500121808c026007002000d00500121808c02600b003800d0050012680b401a00b9a01d006802e6804401a00bb402200d005f402200d005c2811404a015006801c00c005d10248044013880a4022009840220050018008002400c00484022009002800c002400c0049201900880264804401200783021808c02600b0038010007,0xee60eb80e8a0e5c0e2e0e000dd20dbc0da60d420cde0c7a0c160bb20b4e0b380ad40aa70a7a0a4c0a1e09f109c409980982091e090808f208c50897086a083c080f07f907e3077f071b06b7065305ef05c1059305650538050a04dc04af0483045603f2038e032a02fc02ce02a00273024701e301b50188012400c0009200640000) else (0x7102080c405304062029008f101880b4023c4082031016c101880b4023c406202d014e202d0148046080c405a029e203101780478810406202fe203101780a7101780a40230406202f014e202f0168046080c405e02d97847e5e11197841e080fc06202f9701b807c03001780a804c00e9702b807c03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e9702b80dc03e01780a804c00ede03f01880be5a1118203d01880b65806c01e00c005a02a0120032580ac01e00c005a02a0120032580ac03600c005a02a0120032580ac03600f006002d0150032580ac03600f006002d0120033680c405a025c405a025006fa0310168097101680ac04bf80ec05e02bec05e02b005f602d015802fb01780b405729088c101c80c40532803400e006002901300900112805400e006002901300900112805401a006002901300900112805401a00700300148098011a4062029012e20290128027901880a404ba4052027012e20290138097101780a404f26053019806c02e013808800db80bc04e007dc05e029013e202d01480964806401a00b00500250110012480a401a00b00500250110012480a403200d00500250110012480a403200d00580250110012940ca02d012d28194052025c2041010804608084032011,0xefb0ecd0e9f0e710e430e150de70dba0d8c0d5e0d300d020cd50ca70c7a0c4c0c360c200c0a0bdc0b780b140ab00a4c09e809ba09a40976091208ae084a07e607820754072706fa06cd06a0067306460619060305d50571050d04a90445041703ea03bd038f0362033502d102a40277024a01e60182011e00ba008b005c002e0000)) else (if page < 3 then (0x28212fa084b682129a0847e8211da08446800c002080f80780380180082800c0040010407c03c01c0082800c0040010407c03c0180082800c0040010407c038018008304102041018e0820408203fc102080fc0438204101f80c70408203f01ce0810407e03dfe03f017807ff80fc06e01ffe03f01b80bff01b80bc03ffc07e03b00fff01f80ec05ff80ec05e01ffe04101f807e080fc05e01ffe04101f80de080fc06e01f8203f01b80bff810407e03b8203f01d807e080fc07602f9e846e780bc03e010007a03a01a0073e810407a01dfa04101e80b7e810407a03b8203d01d8076080f407602d9d02e80f403e01e00ec06401a9d02e80f403e01e00ec05401af603b01980afb01980ac037f80ec06602bf603d01d80cfd01d80cc037f80f40760339c02e00f003901b00d0050018f204101c8067c8104072029820390148067c80e406e019f204101c80de6c0b603b00f8070037013005bb80dc066017dc06602700bfe037019805ff01b80cc04fc80dc066017fc072037019fe03b01b80cecc076037019d980dc06a033e20410188047880c4052011,0xcba0ca40c8e0c780c620c4c0c360bd20b6e0b0a0aa60a770a480a1909ea09bb098c095e0930090208d508a70879084c081e07f007c2079407660738070a06dc06c606620634060605d805aa057c051804b404860459042c03fe03d103a40340031202e402b60288025a01f601c8019b016e0141011400e700ba008b005c002e0000) else (if page < 4 then (0x30817409a01dfa06102e8136e816c09a01dfa06102e816eb614fad03680f405e02e016c09401af206102c806708164092019f206102c8127c81840b2057c205902b8126ac0d603b01780b0057023005aa611ba9845ea6115a9840f881840a2011e206102881370814409a049e205102780470814409e011e2061028813f8814409e049c205102781268813c09a011e205102781370814409e04da785369e149a784be9e129a7847e9e111a7842e9e107a703380dc05e028013c094046a703380bc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ede04f025811ef813c096047a68447081740a204da603300b8050026812808800ca603300d8050026812808800ca603300d805c028013409400ca603300d805c028013408800cd604f025802ed813c09600b9e04d025802ed813c09a04ba484b692111a403200b00500248118088008a403200d00500248118088008a403200d0058028012408c008a3840f3813c08e007ae04f023801e7812408e007ce04f024811eb813c092047a084ee82137,0xc760c480c1a0bec0bbe0ba80b440b160ae80aba0a8c0a5e09fa09e409ce09b809a209740946091808ea08bc088e08600832080407d607a80792077c07660750073a0724070e06f80694063005cc0568053a050c04f604c804640400039c0338030a02dc02ae0280026a025401f0018c0128011200e400b60088005a002c00160000) else (0x7f03b819c06ffc0ee06702bff03c81dc06ffc0f207702bfd03a819406b710a0dc010007103701b00d00500185c01e008003881b80d80680187881c40a2031f104081c4063e207103480c7c4102071034f881c40da069f103881bc063e20710378147c4102071037f881c40de069f103881bc0dbfc0de04f017ff037819c09fbc0d604f017f1037813c05ffc0e206f017ff03881bc09fc40de067017f103781ac05ff40da04d016f1036813405bf40e206d016fd03881b409bc40da065026f10348124053e40e2069014f903881a4093c40d2065014f9034819c0936607301d80dc068033811804d6407201d00d80680328110049630a9d8c24f63081d8429f610a6d84293610a0d8423f61088d801c008003081780b80580285801c006102f01700b00500105801c008003081780b80580105801c008003081780b80500105801c008003081780b00500105801c008003081700b00500104081840be05dfe05f027807ff817c0ae01fbe057027807ff817c0b601ffe06102f807f0817c09e01ffe06102f813f0817c0ae01fc205f02d807fe817409a01d,0xcb70c890c5b0c2d0bff0bd10bbb0b570af30ac40a950a660a370a0809d909aa097b094c091d08ef08c1089308650837080907db07ad077f0751072306f506c70699066b063d060f05e1057d0519050304ed04d704c104ab0495047f0469045303ef038b032702c3025f01fb01cc019e01700142011400e600b8008a005c002e0000)))) else (if page < 7 then (if page < 6 then (0x50824411e08dcf057823c10f5e09f047821f3c15e08f045d7827c11e08bcf048823c10f9e091047822e7c12208f045e8833412208dac04e024011a08a042003330138090046822810800ccc056027011a08a04200333415a091046e6827412208dad04e824411b9a091046822eb412208d045e502a813408e046022c015a20c90488226a01300900448218108008c80540260112086042002324152091044d48264122089c9048822410f52091044821e64122089043e3029812c08e044021c00d020710308106040f2061020c081e40e20418103e81840830207d0388106040fa071030c081f40f20618103f81840830207f0388106040fe071030c081fc0fa0618103f81f40e30207f03e81e6fe179bf859efe161bf853efe141bf84befe11fbf8446fc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafa161be8536f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3f81ec0b603bfe07d03d80eff81f40f605bbc8586f2141bc03e010007903b01a00b0038bb858eec0f603f01dc0e406602b00dbf81dc0ae037,0xcfb0ccc0c9d0c6e0c3f0c100be10bb20b830b540afe0aa80a520a2309f409c509960967091108e2088c0836080707d807a9077a074b06f506c6069706680639060a05db05ac057d054e051f04f004c10492047c04660450043a0424040e03f803e2037e031a02b602a0028a022601c20194016601380122010c00a80092002e0000) else (0x3b417a0ad052de82b414a08ded05682ac14b5a0ab0528236f415a0ab052f502e81580ab0510228055d60af055822fac1760af055dd82bc15608beb05682ac117d60bb05682afac15e0ad055d782b415608bbb05782b4157700b005482981480880147402e01600a90530290051d00b005482981480880147402e01600a90530220051d20a90528227a41720a9052f482e41520a7e9054829c14b520a70528226e41520a7052df82dc15e0a7e605b02a014e0a2043009b9c15e0a7043f382dc15e0a7b7057829c10fce0a9053821f9c16e0a9053db82a414e087e705782a414f5e0a9053821edc15e0a9053f202d01580a50510210049ca0ad0528097941520a5012d682a414a025e505682a414b6a0ad05482970014209e04e0260120020e005082781380980480083801800a104f0270130020e006002841380980480083841820a1048f0830414209fe1050827c123820a104f8247841be0a104fef02f813e09a04b023803d7609f04d822ec01400910470230110010d0050024411c08c0440043401600910470230110010d0058028012208e0460043401600a00488238110010d0058028012208c044004344142091044e8828412208db1050824411b6209104682268412208d044e8824411e089,0xe7e0e4f0e200df10dc20d930d3d0d0e0cdf0cb00c810c520c230bf40bc50b6f0b190ac30a6d0a3e0a0f09e009b109820953092408ce089f08700841081207e307b407850756072706d106a206730644061505e60590053a04e4048e045f0430040103d203a3034d031e02c80272021c01c60170011a00eb00bc008d005e002f0000)) else (if page < 8 then (0xc105f82dc13f820bf05b82bffc1820bf05de082fc17609fc105f82ec15f820bf05d82de020fd06082f7f017a0ba05a02b013803cfd06082f415b820bd0568277f417a0bb056fe830417a0bbc105e82ec13b820bd05d82b70417a0bb05afd02f81780bb0550268075f40bc05d82c815409a01d7d82ec1660abbb05982ac137f60bf05d82cefc1760b304ddf82ec1660abfb05e82ec1677a0bb059826ef41760b3055df82f41760b38083e41820b9f805c82d81680a804c00e3e41820b9054e082e416a0a9f906082e416f820b905b8267041720b7054e082e416e0b5f605f02e016e0a604b00dbdc16e0b3053fb82fc16e0b3bf05b82cc12f7e0b7059829fdc1720b7059dc82dc166097b905b82cc14f7e0b905b82ceec16e0b3019f88304162091f106082c4153e20c105882b6c415a0a9048f882c415e091f106082c415f620af0548246c415e0ad048df02c015e0aa053023805ddc0be05802bc1540a60177702c015e0aa053023805ddc0be05802bc15408e0177702f81600af053023805dde0af053823fbc15e0ab053de02c015a0aa0520230059d80bc05802b41540a40167602c015a0aa0520230059d80bc05802b415408c0167682b414a08d,0xde40db50d860d570d280cf90cca0c9a0c440c150be60bb70b880b590b2a0afb0aa50a4f0a2009f109c2099309640935090608d708a80878082207f307c4079507660737070806b206830654062505f605c705980569053a050b04dc04ad047e044f042003f103c20393033d02e70291023b01e501b60187013100db0085002f0000) else (if page < 9 then (0x3841ba0cd04ef083741b609dfd07083741b7c20dd06d8337e41c20d904cf08364192099f90708364193c20d906b8267e41c20d906bf083641ae0c9f0070034419c0cc0640143c41c20d1048f88344192091f10708344193e20d10668247841a20cd048f883841a20cdf10688334193c20d10668327c41a20cf048f883841a20cff1068833c193a20cf0668247c41a20cf066f7034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809dde0cf065831fb01b80d0066832818804cdc06803341940c40460133b01a00cd065031011804cec06e03341940c40460133b01b80d0066831011804cdd066831411bd60cf065822fac19e0cd065f403601a00c90630310091b00d006483181880880247403601920c60620220091d00d806803241880880246c832418a089e9064831c113ce0cf063821f3c1920c7043f3833c1920c780030417c0bc05c02c0141820be05e02e01600a00204001820be05e02e016004080030417c0bc05802800810006082f81700b00500102000c105e02e01600a00204041820b9050c041820bd050c041820bf020c041820bf050e082fc172041ff05f82dc15f7e0b7057827ffc17e0bb057df82ec15e09fbf05d82dc15ffe0c105f82bf0417e0af04fff830417e0b7,0xeae0e7f0e500e210df20dc30d940d650d360d070cd80c820c530c240bf50bc60b970b680b390b0a0adb0aac0a7d0a4e0a1f09c90973091d08ee0898084207ec07960740071106e206b3065d060705b1055b052c04fd04ce049f0470041903c3036c031502be02670237020701d701a701780149011a00eb00bc008d005e002f0000) else (0x3c41da0d1038c041e20ed038c041e20ed068f883b41d2071f107683a41a3e20ef05881c7c41de0d1038c041e20ef038c041e20ef068f883bc1d2071f107783a41a3e20ef07681c7c41de0ed074ff83bc19e0afef073833c15ffe0ef07382bffc1de0e7067f783ac19e0afff07783ac15fe20ef06782bffc1e20ef057ff83c41de0cff1077839c15fe20ef073833ffc1e20ef073f883bc1d60aff107783ac19ffe0f107783ae020fd07883b7f01da0ea072033015806cfd076833415bda0e506682b7c41da0cd056fe83c41da0adf1076839415be20ed07582b7e81dc0ec075832815406af807483981c80c805401a3c41d20c9054fc83c41d20a9f907883a4193e20e907282a7a41ce0c9054fc83a41ce0a9f1074839c153e20e90738327e41e20e9073fb03b81d00e706302980cde80ec07403941880a40327083781b80d806802800c10007083781b80d80500182000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c101070834414301070837c143c20df0688286020ff070837ff81c00df06d035819c05ee006f83681ac0ce04f017bf81c00df06d035813c05efe06f83681ac0ce04f017bfc1be0d704ffe83841ba09d,0xdee0dbf0d8f0d5f0d300d010cd20ca30c730c430c140be50bb60b870b580b290afa0acb0a9c0a6d0a3e0a0f09e009b109820953092408f508c608960840081107e207b307840755072606d0067a064b061c05ed05be058f05600531050204d3047d042703d1037a032302cc02750245021501e601b60160010a00b4005e002f0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x31408b7e03fbd01edd80eee40736e037b1018d780beb405b5602ba9014d3809e840433e01f9b00dcb805e440231e00f8d006c48026020f10708306020f90788306020f90788386020fd0788306020fd0788386020fd07c8386020fd07c83c6020ff0788306020ff0788386020ff07c83c6020ff07e8386020ff07e83c6000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fa000fd07d03d01d80dc03e4001fa0fa07a037017807cfd07d03d01d80dc05e01f2000fd07a03b01b80bc03e4041fe0fd07dff83ec1b60bbff07d83ac177fe0fd07d82ee000f907b03d01d00d803c4001f20f607a0360170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f40740360170078ff07b835c16ffe0f707382dffc1f20f705bff83e41ee0e78003c41dc0ec07403401610007883b81d80e805801c3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b81d00d005801c3c41a20b1038c041e20b1038c041e20d1038f883a41a20718083c41d20718083c41d20d1,0xc960c810c6c0c570c420c2d0c180c030bee0bd90bc40baf0b9a0b850b700b5b0b460b310b1c0b070af20ac20a920a620a320a0209d209a209720942091208e208b2085b080407ad075606ff06a8065205fb05cb059c056d053e04e70490043a03e3038c035d032e02ff02d00279022201cc0175011e00ef00bf008f006000300000) else (0x146055d5011d5011dd028c0756c0a301b5b00d8047580a301654028c05150028011ea827803daa0900087f01f800bf807c002fc01e000bcc00bc0060002ea80173809c005cc026001720090005c00200016e8074005b601b0016b805c005ac0160016a0050005a3002cf007800b20010002f8830416607102080cfc41660a503880cc04bf00e0fd03641a5e006c8349f507a7d40e9f10787c40e1c1060704081b30596cc065a505269404901040ff81fff40fbf607bf903cfb81dfbc0dfda06de9034f28197840c3be05fdd02eec8167440a39e04fcd026e5812f240938e047,0x6f906e406cf06bb0699067706550633061105ef05cd05ab0589056705450531050f04fa04d804b6049404720450042e040c03ea03c803b30391036f032602dd02c702a40281026b0255023f0229021301fd01e701d101bb01a5018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)) else (if page < 13 then (0x2f41756f3174ef21746f1173e2805400a2ea16fc447748b7a223ba05bb111dce2dc888e22051008adf16aede16a6dd169edc1696d5165443b6a0b2621db50595b4c59110eda62c9da42c8c3809c00e5942bf8866c915f4433648aff640afb0c02600315a0aab598aa7550a7e20baa8541aa453f82811400aa8052b103d3e295c0c08600352a102c080840027e03e00f8078fe06a81fbf01aa07cf806a81e3540e7e00d50387003540c1aa0ce0276a8330099980550266a8320091aa0c00207f02e80fc03aba03980eb5417403ab603980db5416c036d505700bb5415802cf805401e0051aa0a80147f028c0fdfc07e011fe028c0f9f00a303c7c01e0047aa0a3,0x7fe07e607ce07b6079e077a07550730070b06e606c206aa0692067a0662063d0618060005db05c305ab05870562053d0525050d04e904d104b90494047c04640440041b040303df03c703a3037403520330030e02f902d702b502930271024f022d020b01dc01ba0198017601540132011000e100bf009d007b0059003700150000) else (if page < 14 then (0x76a3aa89cfab1d0faa1d07a11cb44d7d08e5fd00e5b3503a80d5cb8e32267e58717133f2c38cccc0e603371838189978b1c0e640720193821bc7811bbf781b6c4b7bc0dbbbb8db72d03680b5b70d8e257db86c9db46c512beda363cac0d602b6c83598957631ac44abb18d67b10d632a03500a9ac8d3fac0d3ba78d17a70d0e24dd3868993019804cd14677d10675cc064dcbc64bc9863711de4c31ce4a31bc740ba01d63831188df1c18971b188446f8d8c471b02d806d890c1e235c48611c4460d11ae22307c680b401a6102fd88bf0817f70717e445f838bf7830bee22fc185f9bf85e9bf45e7bf05e5bec5e3,0x76f074a0732071a06f506dd06c506a1067c0657063f061b05f605de05ba05a2058a0565054d0535051104ec04d404af04970473044e0429041103f903d503bd03a5038d03680350032c031402fc02e402cc02a7028f02770253022e021601f101d901b5019001780153013b011700f200da00b5009d007800600048003000180000) else (0x1740b604bee05700bd7023805fb815c08f7c0ae017b205700bf702c815ec815c08f7c0b2057d702bd480e405a02b01539816ed815f98156d8156b8156940ca035016809804b00551818c06602b012008e006a203100a804c02401140094406201900a80480228012880c40320150098045002660239c0472808e100e806e3409a02d00e803801b00572019004d900c805f900c805f2017004c5812c05601b006002e006d502ac500a803400e00600095406b5400ba8016a8077500ef400b54033a8067a0199602b005cb00d802eb00d802eb007802fc01a00b8e027003c700b801e700b801e3802400f1400b28017400b20058b005c3801e1400b60078c00b60059f81fc07ef2477fefc76b,0x8590838081707f607d507b40793077207510730071b06de06ca06b606a2068e067a062305cc0575051e04c704b404a1048e046e041703f703d603b603970340032b02e102cd02b902a60292027f026d025902460234021301f201d201b20194017301520132011100fd00ea00d900c800b3009e0089007800650054003000180000)))) else (if page < 17 then (if page < 16 then (0x3a81b40ce066032c095b40ce066032c11404aea06d033019608a02575036819c0cb045012b981ac0ce064031c08dac0ce064031c10c046e606b032018e08602373035819c0c7043011b901a80c80628210089c80d40660314108044b3051d5828e9c1474a0a3dd05e82777413a08ddd04e826f6817409e04e026c035b20b904ccc825c1134209904beb02d813c09804b805b5016809c04c02135416baa085d504eda8277541336a0999d04ce582ac1179608f045d5823c1173608f045d582341171e08d045e3829c10f8e08f043d3823c10f8e089043d3822410f2e089043c7822410f1a08589042c5821e8c10bac09602bf606b025e7023809fb819c08fdc0de067eb035f3819f940cb6203901a80cc06401167032fb02d806ed812c0377c0b601bf605f02ddf02d812ee816c037ec0ba05b,0x9920949090008b7086e082507dc0793074a070106b806a3068e067906640642062005fe05b505930571054f050604ca04b504a0048b04760461044c0437041503f303d103af038d036b03490327030502e302c1029f027d02680253023e0229020801e701c601a50184016f015a014500fb00e700c600a500840063004200210000) else (0x79313ff57139d1022810c0848100880140060026d027813809b0455a82bf82d6f81600af055029811dac09e04c025c113b40ba04e026c115d08e0b2d095829c06e02f01740b2050027803b660bb05bf083501820b40508213901980b4054024011c02f4e06701c80dc05e02d01500a004f011006c02e00e0030013e01a48003841bc0db06a03401920b40500213a01b00d00648318189a80c105a0284122084af051024411e084d505602a014a025cec661ce865fafc569af8567eb06582afec1d60abfb075832fbc1d60abef075832fec1de0ebed07582afb41d60cbe7063829fdc1ce0a7f7073831fbc1ce0a7ef073831fdc1de0e7e9073829fa41ce0c7f7074839fbc1d20e7ed0728297b41ca0c5eb073f2828fac1cbce0e5fb06f836f7c1b60cbfb06e836f741b60cbdf06e836fdc1be0d7df06b831fdc1b20d7df06c835fd41abaa0c5dd06aec83576c1abae0d5,0xa7f0a670a4f0a2009e309a70982093908fd08c108a9082a080707be076906aa0694061605cd05840548050c04f404dc04c404ac048a046804460424040203e003be039c037a03580336031402f202d002ae028c026a02480226020401ef01da01c501b0018e016c014a0128010600e400c200a0007e00690054003f002a00150000)) else (if page < 18 then (0x36603b01bdf028011c05e02700f805c02000b804400b4209e047017809c03e017008002e011002f7038017c0a104f02380bc02e010005c022005d2050018008002080f806e030010005f8414209f002d0827c080005ff070837c1aa031008c001dc0d506082f81660b0056829808002e014780354062011d8e0d5b5057d04e026004201f008d20190079034015c0a004f02480229c0ce03901b80bc054028013c09a04901100380090007883841aa0c1048f7035417c0b0053023805dec0f107383581820be05b82a413c0988003841bc0db06a03401820b404c02134a0c103a8107a01c0c1d5880afa223fe07b83581820b905b0294049f40d28304083660a201d80d6720397f03f01f60ea06d01ebf81f80fb06d02e80f5f80fb075036817407afe07d83a81b40ba03d7f03e01ee0e606b01dbf81f00f706b02d80edfc0f7073035816c076ea0730390145b40d606a5d02d81680b30515b02d01660a20195d02d01660a20194001f20f407883601700a980030417c0b80580274081820bf05a02cc15e0a2b5057f02afc40da031ff06f835019f0007083781a80cd0648283fc1c20df06a69406b888afe22305a6cc1760b5a701b80bc050027812800f698afa0b5d006782c01520a0048821fb817c0b0057829810c0840175a82be8270130041010807f781b1c0fe05f00fef036381680adf40d283c40e36203f81c80e206f032008b1215fc45222301a7402e01600a905202223c05e010007c034016007554295802800d1a086013b7c0a004f826812c08ed604f026012e08f,0x11d211af1125109b10040f860f570f280edf0e470e180e000da70d360c910c470bf10b740af60ac60aa10a7c0a1909e909ba09a3095a091108c8087f083607ed07a407750753071706db069f064805f105a805830560053104da04ab04950463044003e903c4036e030b02b202730241021101ba017b013200db00a90085003c0000) else (if page < 19 then (0xa0833813c06e02f014007c0370100017801800ae04f017809e03e01d808000bc20dd06c82c015209104782340dc05e002f083741b20ad04882340dc05e02780a400ba2091020807c00b6a0058003fc17c0af02f807c00b7c09e01f002c402000ff05f0240082030002e082f80fe05f002d2019006802c014000bdc0be05802bc08202100880173c13e08f002c001fe0e406782f81760058003fc1a00be047013800b9e0910478016b815006e02080f806e005ef05e02c014009104600b000b3e0910478017820bc05c02dc15e0a002f00170817c09e0058003fc17c0b703780bc00bfe0ee07002f816e0b0057827812205e020808000b5c06e02080f807602d002e082bc04001e0088016fc14e07f033810006e02f00f8022005cf05f02c015e041010004400be0058003041780b705802800810007e83d01d80dc05e7f030817c00b800af055829c100037010007c00b0007f83b81a80be050027c11c01ebe05b028013e09a04c023810c01e8083f818206e03081780a003e01d808000b6e07f01f80bc00b980c105e82ec0c205001e00c000bc20b4050824400bfc0be04f002c001f40ec05e01840ba04d002e482d012208d04480173c1960c704001f40f206102f008000b840be01f002da028413e091002e22002f703781a00cf04702341120058003d81d00b80308164092005c804001840bc057027808000b0006082f81600a004d810000bdc0be058023805c02100f004400b0006802f811c060027007800bdc0de06002f811c04e0178080022005c004700b804001e0088016d4030414209f002f703781820be047013808202f010004400b6007f83ec1ee0e004001780a004d024808000b820be05e82ec1720b3050023803c005d983b817c0b0050023805c01e002cb01760af05580f00600059604a01dc0be05802380820300170017b81bc0d0047013806002000880170411c04e017008003e0160088017660fe05782ac14e061018008003e01600880170411c05e02700f805c02000f805c022005,0x170c168e1611158714fd14c114ac1455142713c31387133d12da12ab125411fd11ce1178111510e6108210540ffd0f590f030eba0e3c0dd90dc80d710d270cf90c890c180ba80b1d0ae10a710a350a0709a3095a08dd08af0873085b07f80794073106cd065d05f9057c052604e7045d03c5034802d70280020201920122008a0000) else (0x2220f107702f815e08003601a009c04101f00c005c024006002000b9e0af0478017f81a006e02f010407c005ee070834014008e0270104022005fe06802b80bc0058003e41600ae05001b808003e002ecc1fc0ae030817807c005ee06f034014008e027007800bfc0e002f010405e005ee07083401820a0047013800bfc010002f7034015e0a00080016bc080010002e082e416e09104681b80bc04f02480c000b600ae05602a014006e034010007c02a002c0016c0b005702800dc04001f0017401600ad0500238020005d005802a414008e0080017660b105702440dc04101f00177816e0a004f823811a0059403041720b701c00c000b7e005bf03f810006e02f01740b203e002c001c20de05e82e81600a00370178020005a6050023c100070830013c05f02080f8076030015808000b1007f837812004101800169c0e106881b80bc0058003841bc0a0028804400bfc09004001b80bc04f01f00c000b2208f02f8017fc1c20d0058024411c005,0xb7a0aa10a720a1c09ac097008ff08a8084507fc07990777072e06ff067505eb057a052404ce046a041403bd03a8033702ac01ed0196014c00f5008500560000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1247 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3263 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x200000002400000000000400080000000000100001100000040024001401000001120
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3264 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3264 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3264 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3264 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3264 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3264 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3264 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3264 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3264 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3264 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3264 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3264 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3264 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3264 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3264 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3264 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3264 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3264 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3264 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 31, refAt (1216+i.val)<3264 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1247) : refAt i<3264 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_10 : i<640
  · by_cases he0_5 : i<320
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
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := seedPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := seedPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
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
  · by_cases he10_15 : i<960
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
        · by_cases he13_14 : i<896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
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
        · by_cases he18_19 : i<1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<3264, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1247) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3264, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1247
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19983678066601820199811e80666033208e68128c177c04a301470128c229c04a305c70128c1c5c04a305a90128c218404a305b70128c0e9c04a305490128c264c04a309750128c1c3404a305d50128c263c04a309510128c109404a3095d0128c173c04a307db0128c0b8c0fa5015b80a38056e0b4a015b84c98056e0bbe015b829d8056e0a72015b840c8056e101e08bc80a3c264c028f073b00a3c177c028f06c500a3c249c028f06a100a3c1aac028f06b100a3c214c028f06b500a3c1aec028f06c100a3c1b2c028f05e300a3c233c028f087d00a3c1bf4028f086d00a3c1b8c028f071700a3c16a4028f086100a3c16dc028f05b500a3c17a4028f09a900a3c051c02b7096d00adc250c02b7089500adc24cc02b705d700adc178402b705c900adc177402b708f500adc115c02b7096700adc26dc02b704f1048d4051e1352014782f48051e0e2e014782d48051e04c6014781288051e02b6014782e88051e028e025382d88094e0bae025381508094e0b7a025382b38094e0566094e80adc056c04a7093902e94094604c6025182c5809461352025182af809460bd2025184ba8094612920251839d809460bbe0251836280946124e02518350809460d56025183588094610a60251835a809460d7602518360809460d96025182f180946119e0251843e809460dfa02518436809460dc60251838b809460b5202518430809460b6a0251838a809460e26025183868094604a60251812880ade0bae02b7815080ade0ace02b7847980ade10ce02b7801c80ade129e02b782f080ade00e602b7811180ade00ce02b7815b80ae6043602b9810c80ae600d202b983ba80ae60f0608928150c1c5c054305a90150c16c4054305bd0150c16bc054305d70150c2184054305b50150c16dc0543050b0150c141c0543058b0150c157c054309930150c25d4054309490150c172c054307150150c1c4c0543041d0150c107c054305770150c15ec054309b90150c00dc054300af0150c0334054309950150c22ec054303e50150c0fa4054305cf0150c179c0543024700604094604a60251838b809460b5202518430809460b6e025182da8094604c602518279809460a16025182c5809461352025182af809460bd2025184c98094612920251838a809460e260251815c809460206025184b480946006e025184a580946037e02518150809460bba025181288253204a702630129c162c04a709a90129c157c04a705e90129c252404a707170129c16a404a708610129c16d404a707150129c1c4c04a705d10129c094c11f700ef047dc00dc11f701bf047dc262411f705e1047dc26b411f709b1047dc16c40b79026384d48098e0bd2026384c98098e0e2e026382d48098e10c2026382db8098e0b6a026384da8098e0ae202638131823ee028e08fb82d8823ee0bae08fb82de823ee073a08fb8159823ee0b9208fb84a7823ee029a08fb848e823ee09e208fb847980ebe0b9203af838b80ebe0b5203af82d880ebe0b7a03af82d780ebe0bae03af84c980ebe12ea03af82e580ebe123e03af820e80ebe083e03af844180ebe121e03af81d7822ea0567015d0159c055c056705d30159c21a40ba9014d82e5805360e1a014d817d8053605ee087a80a3c26a4028f05e900a3c1c5c028f05a900a3c0534028f015100a3c051c056705d30159c1754056708690159c16f4056705b30159c059c129d026384da8098e0ae2026384d48098e0bd20263838b8098e0b52026384308098e0b6a0263813180ace0bae02b38159823ee04a208fb82ee823ee137608fb847e823ee0ace08fb8479823ee11f6090184828253a11fb09b5047ec1c5c11fb05a9047ec218411fb05b7047ec098c11fb05d7047ec0e7411fb0571047ec0acc11fb059b047ec264c11fb05b5047ec17a411fb0251047ec177411fb09bb047ec0e3c11fb0391047ec099411fb05b1047ec16f411fb09a9047ec26ac11fb090d047ec178411fb007b047ec2404120502b3813180ace0bae02b384d480ace0abe02b382f480ace12ea02b384a480ace0e2e02b382d480ace10c202b382da80ace0bbe02b3838a80ace0e2602b3838680ace056608fd82b3823f610ce08fd82f0823f6056e08fd80ef823f6007208fd8111823f6054208fd810c823f61322021a8159c26d4056707170159c16a4056708610159c16dc056702630159c175c0567039d0159c16c4056705bd0159c15c4056709a90159c264c056702b3047ec177411fb04d9047ec26ec11fb09ab047ec243411fb05e1047ec01ec11fb08fd048240ace0e2e02b382d480ace0b6202b382de80ace0b5e02b3843080ace0b6e02b382eb80ace073a02b382b880ace135202b382af80ace132602b384ba80ace0b6a02b382e580ace03b202b38159824ee0b4e093b8278824ee09fa093b8281824ee0aae093b84c2824ee0bc2093b8080824ee01f6093b82e6824ee0b9e093b84df824ee0baa093b845d824ee127609c184de8270600f6091c84dfc15c4137f03e504dfc0d94137f042304dfc0e54137f035101c3426f60b9a09bd838b826f60b5209bd8430826f60b6e09bd81ce826f60ae209bd84c9826f60e1a09bd81df826f6067609bd81ae826f60f5608988159c26a4056707170159c16a4056708610159c16d4056701d90159c16c4056705bd0159c16bc056705d70159c157c056705e90159c264c056709750159c2524056705cb0159c1c54056707130159c10740567041f0159c15dc056709b90159c2614056700370159c0acc137b00af04dec179c137b099504dec0fa4117509b9838b826e60b5209b982d8826e60b7a09b982d7826e60bae09b984ba826e610c209b982da826e60b9609b98080826e601f609b982e6826e60b9e09b981df826e607ca08ba8131c26d404c705710131c26a404c7055f0131c17a404c709930131c252404c707170131c16a404c708610131c16dc04c705b50131c1c5404c707130131c0ae404c701030131c26e404c7059b0131c097404c7025f0131c098c137b025104dec26f4006d) (ReplayFast.packedGroup 3 0x6c500e1c249c038706a100e1c1aac038706b100e1c214c038706b500e1c1aec038706c100e1c1b2c038706d100e1c1b7c0387070d00e1c06640387042500e1c1f6c0387099500e1c1f4c038708dd00e1c070c04a7047f0129c1b6404a701b50129c066c0bb5019984ba806660bc6019984678066610fa0199837e8066610da01998371806660dba0199839d806660bbe0199836280666124e01998350806660d56019983588066610a60199835a806660d7601998360806660d960199836b806660e2e019982d48066610c2019982da806660e2a01998389806660e1a019983f18066607ca019981f4806660fa6019982e7806660bce0199823a8066608ee0199823880666048e019982ec806660bca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1cd8453807360e2e01cd82d48073610c201cd82da8073603a601cd80e68094e0bb2025384548176a0387071700e1c16a40387086100e1c16dc0387014700e1c15240387059300e1c177c038708a700e1c125c0387049900e1c17740387099300e1c25d40387094900e1c178c038708cf00e1c21f4038706fd00e1c21b4038706e300e1c1cec0387) (ReplayFast.packedGroup 0 0x1cd82ef80736028e))))
def a0 : List (Nat × Nat) := [(163,0x1fc005), (166,0x57827c11e005), (173,0x2000ee06f03741b2005), (204,0x3841ba0d906082f417605002780f0060005), (225,0x3841a00ce06082ec16e0b005001b80bc05001e00e0060005), (230,0x2000e1050014409e005), (296,0xef07083641820ba05702800dc05e02080f8020005), (336,0xd10500100022005), (471,0x4001600a0047010003c005), (1244,0x17a0b902000c4022005), (1246,0x7703a01820b7057823c050005)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a383658068e0da201a3836f8068e0dba01a3836b8068e0bc201a381648068e010601a3810d8068e10d6021880adc051c02b705df00adc164c02b708a700adc126402b7015b024b40666028e0199839d806660bbe0199836280666124e01998350806660d56019983588066610a60199835a806660d7601998360806660d9601998368806660db601998370806660dce019982f180666119e0199843e806660dfa0199838b806660b5201998430806660b6e0199826480666099e01998379806660dd60199837c81bba00fb0147003ec264c00fb0975003ec1c5c00fb05a9003ec218400fb05b7003ec16d400fb05df003ec172c00fb070d003ec171c00fb007d00ccc15c40333039f00ccc2164033309a500ccc135c0333039100ccc0e3c0333098100ccc269c033305e100ccc159c0333085b00ccc24a4033302c900ccc254c033305c900ccc25040ba5007d82e3801f6028e007d84c9801f612ea007d838b801f60b52007d8430801f60b6e007d82da801f60bbe007d8386801f60ba2007d803e806660bae019982a480666074e0199842d8066602760199812a806660bba019984b08258a02770993009dc175c02770717009dc16a402770861009dc16dc02770147009dc15240277041f009dc1074027705b1009dc16f4027705d1009dc25d4027705b5009dc177c0277070d009dc267c027709b3009dc21a4027703c1009dc0efc027705e5009dc1754027707d3009dc1734027703ed009dc08fc027705cf009dc02c41341007d82e3801f6028e007d84c9801f612ea007d838b801f60b52007d8430801f60b6e007d82da801f60bbe007d8386801f60276007d82b3801f6126a007d842d801f61252007d82f0801f600fa01998164806660bba0199826a806661156019984b080666089a019982258066612c6019982a0806660a8a019982f380666125a05e4809dc171c02770147009dc264c02770717009dc16a402770861009dc16dc027705b5009dc177c0277013b00ccc1774033304d500ccc22ac0333096100ccc258c0333050900ccc0c3c033309250188404ee02760199838b806660b52019980cc8068e0b6601a382de8068e0ba201a382e38068e10c201a382da8068e04aa01a384cc8068e00fa01a384ad8068e133a01a384cd8068e0b9e01a384af8068e12a201a382e98068e10d205d4803ec1c5c00fb05a9003ec218400fb05b5003ec178400fb01d5003ec174400fb0255003ec162400fb02c9003ec16cc00fb05bd003ec03b400fb0949003ec172400fb007d00d1c25f4034701a300e6c1754039b006700e6c21a4039b05d300e6c25fc11ed013b838b804ee0b52013b80cc804ee0b66013b82de804ee0b8e013b80a3804ee1326013b84ba804ee0bc6013b8467804ee10fa013b837e804ee10da013b8371804ee0e76013b82ef804ee0d8a013b8493804ee0d42013b8355804ee0d62013b8429804ee0d6a013b835d804ee0d82013b8365804ee0da2013b836f804ee10c2013b82db804ee0b6a013b82e5804ee0e32013b838a804ee0e1a013b82c9804ee0a8e013b8453804ee0932013b824b804ee0b1e013b80ad804ee0b36013b827a804ee09aa013b84c0804ee0bba013b80e6804ee04a6013b82bc804ee10d2013b82e9804ee12be013b84bd804ee061a013b83d5804ee05a6013b843d804ee0fa6013b83df804ee0f7a013b83f1804ee08fa013b823f804ee0902013b81f0804ee12ba013b836c804ee0bb6013b82f3804ee0b42013b8124804ee0336013b80d4804ee0582013b809d8098e052e02948129c051c04a707170129c16a404a708610129c16dc04a705470129c177c04a708a70129c056c04a704d50129c177404a705b50129c13d404a7059b0129c171c04a705d50129c263c04a709510129c257404a705cf0129c25ec04a7097902e6406660e2e019982d48066610c2019982da806660ba201998076806660b8e019980a3806661326019984ba806660b6e019982ef806660b9601998386806660a92019981d3806660332025384b18094e133a025381878094e0622025384cd8094e13020253812a8094e0b9e025384978094e12be025382f08094e12a2025382ec8094e0ba6025380ea8094e0baa025384d18094e084a025382bd8094e07ce0253849b8094e0fa6025381708094e059a087a80ccc1744033305c700ccc25240333073b00ccc177c033306c500ccc249c033306a100ccc1aac033306b100ccc214c033306b500ccc1aec033306c100ccc1b2c033305e300ccc233c0333087d00ccc1bf40333086d00ccc1b8c0333071700ccc16a40333086100ccc16d40333095b00ccc2584033305c900ccc17740333025500ccc066404a705e10129c0b2404a701d50129c01f404a701a30129c01a404a700670129c094404a708930129c1dd404a7077b0129c086404a7022d00d9409460f06025183c580946043602518116806d20347071700d1c16a40347086100d1c16d4034705e100d1c07540347094900d1c178c034708cf00d1c21f4034706fd00d1c21b4034706e300d1c1cec034705df00d1c1b140347092700d1c1a84034706ab00d1c1ac40347085300d1c1ad4034706bb00d1c1b04034706cb00d1c1b44034706df00d1c1b74034706d700d1c07040347022500d1c086c0347086b010c406660ba20199838b806660b5201998430806660b6a019982ee8066604aa019982e3806660b6e019981d380666028e019982a48066601da019984c98066612ea019984a4806660bc6019984678066610fa0199837e8066610da01998371806660e76019982ef806660d8a01998493806660d4201998355806660d6201998429806660d6a0199835d806660d8201998365806660da20199836f806660e320199838a806660e1a019982c980666114e0199824c80666092e019982c78066602b60199812880666039a019980cc8068e084a01a383ed8068e0fa601a3846e8068e0fc201a3823f8068e0db201a384ae8068e0bb601a381248068e033601a380d18094e039201b480ccc15ec0331) (ReplayFast.packedGroup 3 0x5c900e6c01a4039b006700e6c1e0c039b077504494056e028e015b838b8056e0b52015b84308056e0b6e015b82a38056a0333007d00ccc1c5c033305a900ccc2184033305b500ccc1744033300ef00ccc157c0333014700ccc2524033305b700ccc1c540333071300ccc1624033301d900ccc09540333003700ccc037c033301bf00ccc088c033300d300ccc0354033301b500ccc06cc033307a100ccc1e740333019900e6c068c039b054700ad4068e0e2e01a382d48068e10c201a382da8068e03b201a384a48068e0bc601a384678068e10fa01a3837e8068e10da01a383718068e0e7601a382ef8068e0d8a01a384938068e0d4201a383558068e0d6201a384298068e0d6a01a3835d8068e0d82))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x92700ccc1a84033306ab00ccc1ac40333085300ccc1ad4033306bb00ccc1b04033306cb00ccc178c033308cf00ccc21f4033306fd00ccc21b4033306e300ccc16dc0333019900e6c1774039b04d500e6c22ac039b098b00e6c01cc039b022300e6c056c039b05e100e6c0b24039b008300e6c077c039b021b00e6c0864039b090700e6c259c039b) (ReplayFast.packedGroup 1 0xccc01f40333071700ccc16a40333086100ccc16d4033305d100ccc03bc0333055f00ccc051c0333094900ccc1cec033305df00ccc1b140333))))
def a1 : List (Nat × Nat) := [(62,0xd002f00f8020005), (157,0x2c015c0a0037010007c005), (173,0xee0708340140005), (204,0x34015c0a002f010407c005), (209,0x1600a703800dc05e0278104022005), (296,0x70033810006e03081780b6050027808003600e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71700ecc16a403b3086100ecc16dc03b305b500ecc01f403b304f300ecc141c03b3058b00ecc051c03b3099300ecc177c03b300ed00ecc024c03b305c700ecc25bc03b3007300ecc06fc03b3022300ecc049c03b305e100ecc0b2403b3008300ecc086403b3021b00ecc093403b305c900ecc24fc03b3096700ecc177403b3025500d14049e0e2e012782d48049e10c2012782db8049e0b6a012784c48049e08ae0127812a81772012707170049c16a4012708610049c16dc012705b50049c13cc012705070049c051c012709930049c177c012709770049c17240127095b049f401f6028e007d84c9801f612ea007d84a4801f60e2e007d82d4801f610c2007d82db801f60b6a007d82ef801f60e2a007d8389801f60e1a007d803e8024e0abe009380498049e0ae20127826b8049e04a6012782b38049e024e01d982eb8076611e601d9843380766129e01d982f08076603be01d9801c8076600e601d980df80766044601d980348076600ce01d9847c80766137601d982ee8076604c601d9813080766043201d981268086a024f02530093c159c024f00930093c01f4024f055f0093c25d4024f09490093c1c5c024f05a90093c2184024f05b70093c16d4024f05df0093c1c54024f07130093c1c34024f01030093c093c024f003b0093c0664024f08670093c23d4024f00730093c05d4024f01bf0093c0764024f05b30093c1724024f05bd0093c01a4024f00670093c16b4024f02630093c0984024f016f0093c23dc024f0127014bc174c052f086902ea4098e0b12026384a48098e0e76026382ef8098e0d8a026384938098e0d42026383558098e0d62026384298098e0d6a0263835d8098e0d82026383658098e0bc6026384678098e10fa0263837e8098e10da026383718098e036a026380d98098e0f16026383bd8224a04a707170129c16a404a708610129c16dc04a701470129c024c04a704d70129c01f404a7055f0129c264c04a709750129c252404a705b50129c172c04a707150129c1c4c04a7015b0129c178404a701df0129c093c04a705b10129c175c04a705bd0129c152404a7039d0129c16bc04a7041d0129c107c04a705770129c15ec04a709b90129c00dc04a700af0129c033404a709950129c22ec04a703e50129c0fa404a705cf0129c179c04a7024700604093e0e2e024f82d48093e10c2024f82da8093e00fa024f82f08093e03be024f80498093e0ae2024f82af8093e1292024f838a8093e0e26024f80818093e0592024f80418093e006e024f80398093e0446024f810c8093e0436024f81268093e0b92024f84a78093e029a09168126c2524049b073b0126c177c049b06c50126c249c049b06a10126c1aac049b06b10126c214c049b06b50126c1aec049b06c10126c1b2c049b05e30126c233c049b087d0126c1bf4049b086d0126c1b8c049b05650126c01a4049b00670126c1e0c049b07750449406660e2e019982d48066610c2019982db80666028e0199826b806660bbe019982ee806661156019984dd8241a0127007d0049c157c012701470049c2524012707170049c16a4012708610049c16dc012705b50049c1c54012707130049c1744012700ef0049c0664012705b10049c175c012705bd0049c1524012705af0049c02c4012700930126c159c049b08f30126c00ec049b05c90126c01cc049b00df0126c01a4049b012d00334024e0ba20093838b8024e0b52009384308024e0b6e009380a38024e0bae009382a48024e0b62009382de8024e0b5e009380588024e0b6a009380778024e0abe009384a48024e0e2a009383898024e04a6009380498093602b6024d806f809360bc2024d80ef800da016301470058c264c016309750058c1cec016305df0058c1b14016309270058c1a84016306ab0058c1ac4016308530058c1ad4016306bb0058c1b04016306cb0058c1b44016306db0058c1b84016306e70058c178c016308cf0058c21f4016306fd0058c1c5c016305a90058c2184016305b50058c172c016302550058c09340163024f0058c2554016305dd0058c22ec016309650058c207c016308210058c1bac016306f30058c1be40ddd0093838b8024e0b52009382d88024e0b7a009382eb8024e0ba2009384a48024e10c2009382db8024e0276009380698024e01aa009381d28024e0746009382e68024e0b9e00938049802c60162026382e98098e10d205d48129c1c5c04a705a90129c218404a705b70129c16d404a7059b0129c13d402750199803e806660e2e019982d48066610c2019982da806660ba201998077806660abe019980a38066612920199839d806660bbe0199836280666124e01998350806660d56019983588066610a60199835a806660d7601998360806660d96019982f180666119e0199843e806660dfa01998436806660dc6019982db806660e2a01998389806660332025382b38094e0076025380398094e01be025380ba8094e0446025380e68094e0bba0253826a8094e1156025384838094e12ce025382e48094e00d2025380338094e04a6026382f08098e0592026380ef8098e04360263810c8098e0f06026383ba8224a04a705670129c174404a701470129c264c04a709750129c1c5c04a705a90129c218404a705b70129c16d404a705df0129c1c3404a705470129c219c04a705b30129c16f404a7012d0129c098404a709550129c23dc0ba5012d82d6804b60ba2012d84a4804b601a6012d806a804b60226012d80968094e0ba60253843481752039b071300e6c2524039b055f00e6c1c5c039b05a900e6c2184039b05b500e6c03bc039b071500e6c159c039b003b00e6c088c039b01bf00e6c01cc039b073b00e6c177c039b06c500e6c249c039b06a100e6c1aac039b06b100e6c214c039b06b500e6c1aec039b06c100e6c1b2c039b05e300e6c233c039b087d00e6c1bf4039b086d00e6c1b8c039b058900e6c0764039b025500e6c06d4039b01b300e6c068c039b08f500e6c1724039b006900e6c019c039b078b00e6c1dec1125) (ReplayFast.packedGroup 3 0x1b18279806c60a1601b182c5806c6132601b184a4806c60e2a01b18049806c60b8e01b18081806c612d201b1801a806c6129601b18039806c6015e01b18066806c6032e01b180d6806c6037e01b18111806c60bba01b18484806c6029a01b182e4806c600d201b18033806c604c601b18130806c6032601b182f0806c6043201b181268086a0327071700c9c16a40327086100c9c16d4032705b700c9c097c0327025d00c9c162c0327071900c9c1c540327071300c9c11940327045f00c9c17640327019300d8c176c036301b100d3404ee0e2e013b82d4804ee10c2013b82da804ee0b6e013b803e804ee0a16013b8283804ee0ba2013b80ec804ee0b62013b809d8093e0b7a024f8058816ba03b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x14700e6c1694039b099300e6c177c039b01cd00ecc177403b3012700ecc22ac03b3045500ecc114403b305e100ecc14e403b3053b00ecc176403b305db00ecc0b24122101b184ba806c612ee01b18494817220277007d009dc04ec036301b100ecc0a84134901b1809d806c60ae201b1838b806c60b5201b18430806c60b6e01b182da806c600fa) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7d00e6c162c039b01b100e6c171c039b094900e6c1c4c039b003900e6c088c039b01bf00e6c1c5c039b05a900e6c2184039b05b700e6c16d4039b04f300e6c141c039b) (ReplayFast.packedGroup 0 0xe6c1c54039b013b00e6c159c039b))))))
def a2 : List (Nat × Nat) := [(62,0x68017807c005), (73,0xd10500244082005), (88,0x10005981bc05e005), (147,0x29c0e1068817805e005), (150,0x1b309702b80dc03e018006c02e005), (157,0x50017807c005), (201,0x5302900e106881bc09e005), (204,0x34015e04e0180080022005), (216,0xd10508244082005), (230,0x5e02080f805e005), (294,0x8f01780ba05901f008003e005), (305,0xa701b80bc050027806c02e005)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e300b4c1b7402d3073b00b4c1b1402d3092700b4c1a8402d306ab00b4c1ac402d3085300b4c1ad402d306bb00b4c1b0402d306cb00b4c1b5c02d301b500b4c06cc02d3077b00b4c224c02d306cf00b4c1dfc02d3051d00b4c086c02d303bb00b4c09a402d3056900b4c0cec02d300a702e6402de0e2e00b782d4802de0b6200b782de802de0b5e00b78430802de0b6e00b780a3802de0bae00b782a4802de132600b784ba802de129200b782da802de0b9600b7838a802de0e2600b780a9802de0abe00b780b1802de0bc200b780ef802de016e016982e8805a6073a0169820e805a6083e016984dc805a6006e01698057805a6019a016980b3805a6018208ba805bc054c016f055f005bc1c5c016f05a9005bc16c4016f05bd005bc16bc016f05ad005bc2184016f05b7005bc051c016f05d7005bc1524016f0993005bc25d4016f0949005bc16d4016f05cb005bc1c54016f0713005bc03bc016f0037005bc02bc016f00cd005bc02dc02d305d300b4c22ec02d3010b00b4c043c02d300c100b4c107c02d303a500b4c02a40b9900c1838b803060b5200c18430803060b6a00c1838a803060af600c181f28030607d200c182e7803060bce00c1812380302016f0153005bc1c5c016f05a9005bc2184016f05b5005bc03bc016f05b1005bc16f4016f05ad005bc16dc016f0147005bc175c016f0549005bc264c016f0715005bc21a4016f05d5005bc0494016f00b700b4c059c02d3041d00b4c0e8c02d300c702e74059e0aee099480b1c1c5c02c705a900b1c218402c705b700b1c051c02c705d700b1c152402c7099300b1c25d402c705b500b1c177c02c7070d00b1c164c02c708a700b1c125c02c7015b00b1c126402c704f500b1c107402c7041f00b1c1f6c02c707e303e94054e0e2e015382d48054e10c2015382db8054e028e015382eb8054e0a92015382d88054e0b7a015382e38054e134a015381d38054e0ba20153809d8054e0b92015384ad80eba02770153009dc0564027705d5009dc21a40ba5012d803e804b61292012d838b804b60b52012d8430804b60b6a012d838a804b60e26012d8096804ee0ace013b809d8058e0b8e016380818058e0076016380578058e019a016380a18058e0ba2016380b08058e0b92016384a78058e029a091680b0c1c5c02c305a900b0c218402c305b700b0c051c02c305d100b0c135c02c3099300b0c1c4c02c3014500b0c052c02c305d500b0c174c02c3086900b0c16f402c305b300b0c0e7402c3016300b0c058402cf090b00b3c0e5402cf056900b3c0cec02cf00a902e64050e0b96014383848050e0cda0143839d8050e0bbe014383628050e0bc6014384678050e10fa0143837e8050e10da014383718050e0dba0143836a8050e0d9a014383618050e0d7e0143835b8050e10aa014383598050e0d5a014383528050e0e72014384ba8050e0d2a0143834e8050e0d1a014383428050e0cfa014383398050e0cd20143838b8050e0b52014380a48050e029e014380a18059e0ba6016782e48059e0baa0167848a8059e10d2016782d9816f202770975009dc1c5c027705a9009dc177c0277070d009dc216c02770929009dc16cc027705c9009dc16f402770145009dc052c027705ad009dc16bc027705d5009dc0ea40ba5012d80a3804b61292012d838b804b60b52012d8430804b60b6e012d82da804b60e2a012d8096804ee0ba2013b826b804ee134e013b80ad804ee0abe013b8081804ee0bc2013b80ef804ee0106013b801a804ee0332013b8057804ee019a013b80df804ee0446013b80d1804ee04ba013b809d8059e0b92016784a78059e029a0916809dc01f402770717009dc16a402770715009dc05140277014b009dc1754027705d3009dc21a4027705bd009dc16cc02770163009dc058402770995009dc2564027703e5009dc03040b9d012d803e804b6028e012d84c9804b60e2e012d82d4804b610c2012d82db804b601b6012d80a4804b6029e012d80a1804b60ba6012d82e4804b60baa012d8434804b60b7a012d82d9804b60a92012d80b1804b602c2012d80b3804b602d2012d84aa804b6025a013b82af804ee12de013b80df804ee0446013b809d8064e0346019382ee8064e12ce0962809dc1c5c027705a9009dc2184027705b7009dc051c02770869009dc16f4027705b3009dc1524027705b5009dc177c027708a7009dc056c02770987009dc13d4027704d500e1404b60e2e012d82d4804b610c2012d82db804b6028e012d82a4804b61326012d84ba804b60bc6012d8467804b610fa012d837e804b610da012d8371804b60dba012d839d804b60bbe012d8362804b6124e012d8350804b60d56012d8358804b610a6012d835a804b60d76012d8360804b60d96012d836b804b60b8e012d84ad804b6074e012d84c0804b6061e012d8188804b612c6012d82f0804b6125e012d84cb804b61242012d824181b3a00fb0993003ec25d400fb0949003ec1c5c00fb05a9003ec218400fb05b7003ec16d400fb05df003ec1c5400fb0713003ec1c3400fb007d0096c162c025b05070096c13cc025b013b0096c159c025b01930096c16c4025b05d70096c23cc025b05bd0096c216c025b08670096c1724025b05c70096c00e4025b05e10096c01cc025b00df0096c06fc025b02230096c01a4025b00670096c04b4039b057100e6c23e4039b09bb00e6c1774039b026300e6c0984039b021b00e6c09340431012d82d7804b60e2e012d82d4804b610c2012d82da804b60ba2012d8058804b601de012c80c9c04ec0327056700c9c1c5c032705a900c9c2184032705b700c9c16d40327007d00c9c13cc0327050b00c9c162c0327099300c9c25240327071500c9c1c4c032701b100c9c171c0327003900c9c01cc032700af00c9c03340327019700c9c06b4032701bf00c9c088c032701cd00c9c040c0327090900c9c1744032709bb00c9c0534032705dd00c9c17240327006900c9c019c0327026300c9c09840327019300ecc178403b3021b00ecc09340431) (ReplayFast.packedGroup 4 0xc9838a8032600fa00c9809680326016e00c982b3803260e1a00c982eb803260bbe00c984ba8032610b600c982e380326129200c98389803260e2e00c982d48032610c200c982da8032610ce00c982f08032603be00c9801c80326044600c9806680326015e00c98039803260b6e00c982d8803260b7a00c98479803260b9200c9809d803260ba200c981ce803260b5a00c980a3803260a9200c984c9803260e7600c9836280326124e00c98350803260d5600c983588032610a600c9835a803260d7600c98360803260d9600c982f180326119e00c9843e803260dfa00c98436803260dc600c984348032602ce00c982ea80326084200c980928032600be00c980958032600da00c980b48032604c200c9812e80326043600c9810c803260192019383ba8064e0b9e019384498064e07de019380fc8179a02d3007d00b4c04b402d300b700b4c177c02d3097500b4c1c3402d305d700b4c1c5c02d305a900b4c218402d305b700b4c16c402d305bd00b4c23cc02d305c900b4c04ec02d305d100b4c0e7402d3099300b4c051c02d3054900b4c1c5402d3056700b4c216c02d305c700b4c252402d3071300b4c16d402d3086700b4c178402d301df00b4c00e402d300af00b4c059c02d308b300b4c1f4c02d307d700b4c01cc02d3086900b4c175402d3005f00b4c01b402d3057500b4c066402d3058900b4c088c02d301bf00b4c178c02d308cf00b4c21f402d306fd00b4c21b402d3))
def a3 : List (Nat × Nat) := [(62,0x17807c005), (91,0xd0050010007e005), (96,0x2580c105e82ec060005), (100,0xd005b8178060005), (150,0x680178082005), (157,0x1b301f80bc03e005), (161,0xa102080fc05e005), (169,0xa002000fc020005), (176,0x9604a008203f01800b803e005), (177,0xe10680280080005), (179,0x2500c105c82dc060005)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9bb0482401b61292006d838a801b6016e006d82c5801b60e1a006d8064801b60bae006d82ef801b612ea006d806d801b610b6006d82b3801b60e26006d82e3801b60072006d8039801b611e6006d82e4801b600fa006d838b801b60b52006d82d8801b60b7a006d82d6801b600be006d82e9801b60222006d8444801b6019a006d82e5801b60b5e006d845d801b60182006d8111801b6037e006d8433801b60bc2006d8430801b60b6a006d82db801b609fe006d8283801b6028e006d82f1801b6119e006d843e801b60dfa006d8436801b60dc6006d839d801b60d8a006d8493801b60d42006d8355801b60d62006d8429801b60d6a006d835d801b60d82006d8365801b60da2006d836f801b60b12006d80da801b60366006d83c5801b61126006d836c801b60ee2006d80c2801b60a5a006d810f801b60bb2006d8498801b608ba05da802fc1c5400bf00b7002fc162c00bf070d002fc032400bf05d7002fc177c00bf0975002fc036c00bf085b002fc159c00bf0949002fc1c4c00bf05c7002fc00e400bf0223002fc02bc00bf0073002fc01f400bf0717002fc16a400bf05b1002fc16f400bf08f3002fc172400bf013b002fc174400bf0867002fc178400bf0861002fc16dc00bf05b5002fc13cc00bf050b002fc141400bf0507002fc051c00bf0993002fc178c00bf08cf002fc21f400bf06fd002fc21b400bf06e3002fc1b7400bf073b002fc1b1400bf0927002fc1a8400bf06ab002fc1ac400bf0853002fc1ad400bf06bb002fc1b0400bf06cb002fc1b5c00bf0575002fc059c00bf0869002fc22cc00bf05d5002fc1f4c00bf005f0036c1f5c00db006d0084c23e4021309bd0084c15ac021301090092c0984024b025f0092c0864024b00a70092c1dd4024b05690092c1b3c024b051d01dd4042600fa0109838b804260b5201098064804260b62010982de8042601b601098479804260b920109809d804260ba201098430804260b6e010982da80426016e01098279804260ace010982eb804260bbe010983868042612ea010984338042610b6010982e38042613260109838a804260b16010984a4804260e260109801c8042600e601098434804260baa0109802f8042600da0109847c804261376010982ee804260446010980df804260bc201098282804260a0e010980a3804260bc6010984678042610fa0109837e8042610da01098371804260dba0109839d804260d8a01098493804260d4201098355804260d6201098429804260d6a0109835d804260d8201098365804260dae010980da804260366010983bd80426112601098367804260efe010980cd804260a3a0109810f804260bb6010984918042608ba05d8806dc032401b700b7006dc01f401b702a100a940326016e00c980648024e036200928064c032401b705d1006dc1c5c01b705a9006dc218401b705b7006dc16d401b700b7006dc13cc01b7050b006dc162c01b7007d006dc264c01b70949006dc1c5401b70713006dc171c01b70103006dc00dc01b700af006dc033401b70161006dc242401b7014d02e4403260e2e00c982d48032610c200c982db803260b6a00c9805b8032609e600c982838032600fa00c980a380326132600c982ef8032601b600c980a480326029e00c980a1803260ba600c982e480326127e00c980498032612aa00c984b3803260b8e00c984b7803260bba00c980df80326044600c980938068a016f007d005bc051c016f0993005bc25d4016f0949005bc178c016f08cf005bc21f4016f06fd005bc21b4016f06e3005bc1cec016f05df005bc1b14016f0927005bc1a84016f06ab005bc1ac4016f0853005bc1ad4016f06bb005bc1b04016f06cb005bc1b44016f06df005bc1b74016f06d7005bc1c5c016f05a9005bc2184016f05b7005bc16d4016f0715005bc1c4c016f070d005bc04b4016f05b1005bc175c016f05bd005bc1524016f00b70064c159c019308f30064c216c019308670064c1724019305c70064c17840193013b0064c077c019305d10064c00e4019301bf0064c088c019300c90084c09b4021302650084c086c021302190084c21ac021305dd0084c26ec12c500c9838a8032600fa00c9809680326016e00c982b3803260e1a00c982eb803260bbe00c984ba8032610b600c982e380326129200c98389803260e2e00c982d48032610c200c982da8032610ce00c982f08032603be00c9801c80326044600c9806680326015e00c98039803260b6e00c982d8803260b7a00c98479803260b9200c9809d803260ba200c981ce803260b5e00c982d680326028e00c982a480326132600c9839d803260d8a00c98493803260d4200c98355803260d6200c98429803260d6a00c9835d803260d8200c98365803260bc600c984678032610fa00c9837e8032610da00c98371803260b9600c98064804260ba60109845d8042602220109808580426021e0109806080426111201098210804260212012581308049604be0125810d80496043201258055804960f06012582e6804961126012581e38049603da05e48084c2524021307150084c01f40213012d0084c02dc021305670084c1c34021305d70084c177c021309750084c216c021305c70084c1c4c021307170084c16a4021308610084c16d4021308670084c1784021301df0084c00e4021300730084c23cc021305c90084c16c4021305bd0084c16b4021300c90084c174c021301110084c2224021305630084c0334021305cb0084c16bc021308bb0084c0304021301090092c04ec024b05d10092c0664024b05890092c088c024b01bf0092c051c024b09930092c178c024b08cf0092c21f4024b06fd0092c21b4024b06e30092c1cec024b06c50092c249c024b06a10092c1aac024b06b10092c214c024b06b50092c1aec024b06c10092c1b2c024b06d10092c1b7c024b07390092c1ccc024b07070092c06d4024b01b30092c1e2c024b08930092c1b64024b074d0092c1dc4024b052d0092c0504024b02190092c0f84024b02bf0092c04fc1215) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5f82db8017e0a16005f82838017e00fa005f84c98017e0e76005f83628017e124e005f83508017e0d56005f83588017e10a6005f835a8017e0d76005f83608017e0d96005f82f18017e119e005f843e8017e0dfa005f84368017e0dc6005f82e58017e00be006d82e9801b61176006d8088801b60216006d8087801b60182006d8444801b60842006d8084801b600da00ab8130802ae04be00ab810d802ae043200ab8055804960f06012582e6804961126012581e38049603da05e48084c01f4021307170084c16a4021300c90084c16c4021305bd0084c036c021308f30084c17240213013b0084c17440213070d0084c175c021305df0084c25d40213085b0084c171c021305670084c17740213) (ReplayFast.packedGroup 2 0x17e0e2a005f805b8017e0b16005f83868017e0192005f82eb8017e0bbe005f84ba8017e01b6005f842d8017e0ace005f84a48017e0e26005f82e38017e0072005f81118017e019a005f80578017e00e6005f84338017e0bc2005f84798017e0b92005f838b8017e0b52005f82d88017e0b7a005f82d78017e0b5a005f84308017e0b6a))))
def a4 : List (Nat × Nat) := [(47,0x178060005), (73,0x688244082005), (91,0x3400bc005), (100,0x178082005), (109,0x2800bc005), (132,0x2f013802c005)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a9001bc2184006f05b7001bc16d4006f006d001bc142c006f04f3001bc024c006f05c7001bc00dc00fb0567003ec01f4010705e10041c24ac010709570041c1724010705dd0041c24540107094b0041c259c0107091902e8401f6006e007d838b801f60b52007d8430801f60b6a007d8036801f60126007d82e3801f60206007d847a801f60156007d803e8020e0b92008380a58174a006f0717001bc16a4006f0861001bc16dc006f05b5001bc01b4006f04f3001bc141c006f005f001bc051c006f0993001bc177c006f00370041c17840107092b0041c255c010705c90041c24fc0107096702ee400de0e2e003782d4800de10c2003782da800de00da00378049800de0b8e00378081800de0b160037838a800de129200378389800de006e008380d68020e0b6e008382838020e00be008382c88020e0e76008382ef8020e0d8a008384938020e0d42008383558020e0d62008384298020e0d6a0083835d8020e0d82008383658020e0bc6008384678020e10fa0083837e8020e10da008383718020e0e32008382c98020e08be008382ed8020e010600af82c6802be0ede00af824d802be112600af82c7802be0f0a01a88041c01b4010707170041c16a4010708610041c16dc0107045f0041c176c010704650041c1764010704570041c1774010705b50041c024c010705c70041c040c0107058b0041c1c54010709490041c1c4c010700370041c06b4010701970041c017c010707190041c25ac010701950041c099c010701af00d3401f60e2e007d82d4801f610c2007d82db801f600da007d8232801f60bb2007d822b801f60bba007d82da801f60126007d82e3801f60206007d82c5801f60e2a007d84a4801f60e26007d801b801f6032e007d84c9801f609e6007d80a3801f60b4a007d802f801f60b22007d8283801f60a72007d82f1801f6119e007d843e801f60dfa007d8436801f60dc6007d836e801f60e76007d82ef801f60d8a007d8493801f60d42007d8355801f60d62007d8429801f60d6a007d835d801f60d82007d8365801f60dae007d828e801f60a32007d8367801f60bca007d811e8239a00db005f0036c164400db01470036c1c5c00db05a90036c218400db05b50036c01b400fb05c7003ec040c00fb007d0041c02c40107098b0041c159c010701430041c02bc010700cd0041c1744010701610041c253c010705c90041c0534122d006d8041801b20163005f0058c1644016301470058c264c016305cb0058c1c240163066d0058c1cec016305df0058c1b14016305e30058c233c0163087d0058c1bf40163086d0058c1b8c016306dd0058c1b54016306cd0058c1b0c016306bf0058c1adc016308550058c1acc016306ad0058c1a94016307390058c25d4016306950058c1a740163068d0058c1a140163067d0058c19cc016306690058c1c5c016305a90058c2184016305b70058c01f4016305670058c020c016305c70058c02ac016305e10058c24ac016309570058c1724016305dd0058c0664016309150058c1354016309670058c24640ba100ab802f802ae0b2200ab80a3802ae010600ab84c5802ae035a00ab80ba802ae01be00ab8039802ae0ace00ab82d2802ae132600ab84ba802ae129200ab82f1802ae119e00ab843e802ae0dfa00ab8436802ae0dc600ab839d802ae0bbe00ab8362802ae124e00ab8350802ae0d5600ab8358802ae10a600ab835a802ae0d7600ab8360802ae0d9600ab8368802ae0dbe00ab838b802ae0b5200ab8430802ae0b6e00ab82da802ae0e1a00ab82a3802ae10ce00ab847a802ae0b6600ab82e4802ae0b7a00ab84b9802ae12e200ab82d7802ae0ba200ab82ee802ae016200ab806a802ae09aa00ab84c6802ae0a7600ab82ea802ae0a5a00ab8294802ae10d200ab836c802ae0bce00ab82e9802ae0f1200ab8160802ae11ee006e8041c017c010709750041c24d4010709290041c17840107092b02e4401f600be007d82c8801f6028e007d84c9801f60e2e007d82d4801f610c2007d82db801f600da007d82e3801f61316007d80cb801f600fa008382f08020e1256008384ab8020e010600ab82e4802ae0bba00ab80cc802ae09aa00ab84b3802ae0ba200ab84898246200fb006d003ec171c00fb005f003ec164400fb0147003ec178c00fb08cf003ec21f400fb06fd003ec21b400fb06e3003ec1b7400fb073b003ec177c00fb06c5003ec249c00fb06a1003ec1aac00fb06b1003ec214c00fb06b5003ec1aec00fb06c1003ec1b2c00fb06d7003ec1c5c00fb05a9003ec218400fb05b7003ec16d400fb0719003ec1c4c00fb0593003ec151c00fb0497003ec056c00fb0987003ec163400fb04d5003ec177400fb007d0055c17640157096b0055c0654015701850055c08f4015706cf0055c11bc0bc9007d802f801f60b22007d80a3801f60e2e007d82d4801f610c2007d82db801f60a8e007d82c9801f6092e007d84ba801f60bbe007d8386801f610be007d8236822f200db005f0036c164400db01470036c1c5c00db05a90036c218400db05b70036c260c00db006d003ec178400fb092b003ec255c00fb05dd003ec1354135d006d802f801b61306006d80a3801b60e2e006d82d4801b610c2006d82db801b60b6a006d80ad801b609ea0980802fc264c00bf0975002fc252400bf05e3002fc233c00bf087d002fc1bf400bf086d002fc1b8c00bf073b002fc177c00bf06c5002fc249c00bf06a1002fc1aac00bf06b1002fc214c00bf06b5002fc1aec00bf06c1002fc1b2c00bf06d1002fc1b7c00bf06dd002fc1b5c00bf0717002fc16a400bf0861002fc16dc00bf05b5002fc1c5400bf0713002fc1c3400bf007d002fc02dc00bf058b002fc13cc00bf00c9002fc16c400bf05d7002fc16f400bf00db002fc159c00bf08f3002fc216c00bf0867002fc172400bf05c7002fc178400bf013b002fc00e400bf05d1002fc06fc00bf0223002fc017c00db026d0036c099400db021b0036c086400db086b0036c177400db01090036c26ec11f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x993001bc051c006f005f001bc00dc00db05d70036c152400db006d003ec178400fb092b003ec255c00fb05c9003ec177400fb08f3003ec135400fb0967049f401b6006e006d82eb801b612ea006d838b801b60b52006d8430801b60b6e006d82ef801b60e1a006d8433801b602c6006d8234801b6054205c6801bc017c006f0591001bc264c006f05cb001bc1c24006f066d001bc1cec006f05df001bc1b14006f05e3001bc233c006f087d001bc1bf4006f086d001bc1b8c006f06dd001bc1b54006f06cd001bc1b0c006f06bf001bc1adc006f0855001bc1acc006f06ad001bc1a94006f0739001bc25d4006f0695001bc1a74006f068d001bc1a14006f067d001bc19cc006f0669001bc1c5c006f) (ReplayFast.packedGroup 2 0x24e0af2009382ba8024e01a60093806a8024e0226009382b68024e117203de8041c1714116d007d8240801f608f6007d83e9801f608e208bc8036c15fc00db082703f64017e0aca005f83948017e0e56005f80328017e01c200d4801bc1c5c006f05df001bc16a4006f0861001bc16dc006f))))
def a5 : List (Nat × Nat) := [(27,0x5), (47,0x2b80dc05e02580f806002f00f805801c00b), (54,0xed06a033018a084), (62,0x3f41c20dd06c8350168084), (65,0x7883041740b405982880e2041), (73,0x4b81f40bc05d82d015c0a204d01b807c03701800bc02e00e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6150139c22ec04e7027b0139c0dc404e708c30139c22fc04e707950250400de006e08e48134c00dc10c50267801b821e204c7003703ab40986006e0758800fc00dc003d001d801b8007200370037000d4097e006e075a8047c00dc011d008b801b8022a000f0037000340976006e0636812ac00dc0e7d0009801b80022011b0037004640226006e00888120c184c048307cf0120c090404ab08e1012ac0bec113102418309809060c02024183e8809060f9e0241819d80906067a0241845d8090610f6024181b78090605ee0390811ec0904047b023d03074094e0ad6025381e28094e065e03628127c1694049f03fb0127c14a40a79024d816280936058206348123c17bc048f023f0301409160b120245844f809160366024580cd80916031608928121c0fec048703e30212408ee0dce023b837a808ee11b2023b8377808ee104a06ea811ac1694046b0401011ac14640a79022f8200808be077e04248111c0464050d021f84698087e11b605b880fcc0f8c03f303bd0212407b6115201ed82c9807b6092a01ed823c807b6087a01ed845e807b61022043480f4c22a403d3059300f4c125403d3018f00f4c10bc03d308bd00f4c206c088901e782b58079e0966035e80f0c166403c3024900f0c0914035901df82c38077e033601df83c08069202c7077900b1407660c4601d9835c807660d8a01d9835e807660d9606c080e6c110c039b043f00e6c1614039b081703fc4070e104601c383d18070e0afe07ee8053c15ac014d01b182c4806c6005a01b180c4806ca035f057100d7c134c035f033f01c9406b60fca01ad83f4806b60be601ad8303806b607de038680d4c00dc0353087900d4c0664035301e100d4c09f40ed5018582c180616030a01a983b980642034f031100d3c0c34034f07a7042c4068e0fca01a383f38068e0c0a01a382f88068e078e03608062c15bc01890199801b8066610f20199811781e42032b055b00cac1ea4032b087b00cac0ba4032b07e500cac1fa4032b05f900cac0f94070d004b801b8012e0ac2004b83b48012e0ece004b843c8012e009601958117806560e860195813f81e420293064f00a4c19640293066500a4c19bc0293067900a4c1a040293068b00a4c1a5c0293014900cac1a64032b068f00cac1cd4032b069500cac1a0c032b089d00cac19ec032b067103334064e0b2a023480c7c164c031f049500c7c20340931016982c9805a60eda016980f4805a6117a016982c6805a6092e0169840a8125202cf05a300b3c09dc0525016382c08058e0f36075c8091c15dc024500dd801b803760afe075a8069c1c3c01a700d3006ec03740001016182b181d3202b7079f00adc16140ebd0153801b8054e0b02015383ae8054e031e087880a7c1a6c029f069300a7c1a14029f067d00a7c19cc029f066900a7c197c029f065100a7c21d4029f065500a7c196c029f066100a7c199c029f067100a7c19ec029f068300a7c1a3c029f069d00a7c1a54029f088500a7c1cd40cad013383ec821c200b70579002dc016c026702910099405360622014d83d580c320293064f00a4c19640293066500a4c19bc0293067900a4c1a040293068b00a4c1a5c0293069900a4c1a3c0293068300a4c19ec0293067100a4c199c0293065b00a4c19740293065300a4c22140cad014782578051e08e6052080a1c158c0287078d00a1c1dac028701e703a6405060cbe01418328805060caa01418330805060c9a014183e28195a027f0705009fc182c027f087f009fc19b4027f0703009fc043c027f0701009fc1a84027f06ff009fc1aac027f06fb009fc1ac4027f06f5009fc214c027f06ed009fc1ad4027f06bb009fc1b04027f06cb009fc1b44027f06db009fc1b84027f06e7009fc2364027f06e9009fc1bbc027f0821009fc2094027f06e5009fc1e3c0dd5013b8187804ee0f72030c8096c08ec025b02430139404ae0aca012b82c4804ae0efa012b83bc804ae00ca012b80e0806ca01b707ab006dc0b3401b70311006dc0b940fa500d580188035601a600d5806a8036e021600db806d8221a024f05fb0093c17fc024f066d0093c1d8c024f07610093c1d94024f08cf0093c21f4024f06fd0093c21b4024f06e30093c224c024f06c90093c1b0c024f06bf0093c1adc024f08550093c1acc024f06ad0093c1a94024f069b0093c1a44024f06870093c19fc024f06750093c19ac024f073d0093c1cdc024f07310093c22bc024f06690093c19cc024f067d0093c1a14024f068d0093c1a74024f06950093c1f1c024f07cb0093c1934024f06570093c198c0ca9012582c9804961026012584078125a022705f90089c04440227066d0089c1a84021d0111830d804460d5201118467804460d5e0111843e804460d660111837e8044610aa01118436804460d6e01118371804460d7e0111836e804460d860111836a81b32021f06970087c228c021f068d0087c21d4021f06850087c19a4021f067d03394042e0aca010b82c48042e0e42010b838e8042e0366010b80e08019a021305930084c207402130819024c403860aca00e182c480386054600e181548038600d200e183c5806d201bf07a7006fc19b401bf087b006fc223401bf02cf033b4036e0aca00db82c48036e0e5600db83938036e036a00db80e0801a20193005b0064c1e340193029d030e40306006e00c1838f803060e8600c18025821e2015307510054c1d4c015300a902f7402de0f7a00b783ef821da016305f70058c1a7c016305f50058c185c0163066d0058c233c016306730058c21f40163067d0058c1bf4016306850058c21b40163068d0058c1b8c016306970058c1b74016306a70058c1b54016306ad0058c1b34016306b30058c1b0c016308550058c1afc0d6d00af83a9802be0c1200af8069802be054a029a8055c17dc0157069f0055c17d4015706170055c19b4015708cf0055c235c0157087d0055c1a8c015706fd0055c1aac0157086d0055c1ac4015706e30055c214c015708930055c1ad4015706cb0055c1b040d75) (ReplayFast.packedGroup 3 0x39013bc01cc00cd007b8300801ee0fa2007b82d4801ee0b56007b8199801ee0c22007b8072801ee0c26007b8405801ee0b76007b82df801ee0b5e007b807b801ee0c3e007b8458801ee066a007b8314801ee11da007b82b9801ee0abe007b83e7801ee0f9a007b83e4801ee09f6007b8277801ee0a02007b82aa801ee0482007b82f6801ee00f602778195809de04e60277819d809de067a027781a8809de067e0277845d809de10f602778211809de117e027781b7809de07a6027783cb809de0722027783e0812da04e7062f0139c180404e707d10139c184c04e708b10139c15ac04e706330139c200404e707cf0139c0e5404e708e10139c226404e707b50139c1eac04e7035d0139c0efc04e7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x23783e4808de083a02378210808de0656023781f2808de07d202378232808de0c2202378318808de0c4202378010808de01f602378158808de0b6a02378289808de10c202378414808de0b520237845f808de010e023783cb808de04ee023780cc808de04b20237811c808de030e0237811b809f6055a029a813bc157c04ef0003013bc011404ef) (ReplayFast.packedGroup 1 0x8de0c660237813d808de0bda02378109808de02ba023782c5808de11da023782b9808de0abe02378316808de0c02023782fe808de0f9a))))
def a6 : List (Nat × Nat) := [(3,0x4201100480140060012006), (4,0x42011002800c0040012006), (13,0x43011804c016007001a00a), (14,0x43011804c00e004001a00a), (15,0x43011802c00e004001a00a), (27,0xa703380e406e02f01500a004f026812404400e), (37,0xfe07703501900b602200c005c014006), (45,0x9d01fc0b603e01e00ec06401f), (61,0x1a508083f81c00d506882a4062011), (68,0x49014806401a00b004a022), (69,0x49014806401a00a004a022), (70,0x49014803401600a004a022), (71,0x4900c803401600a004a022), (83,0x4a00d00300148098048008), (84,0x2500a801c00c0046008), (85,0xafa25505b01680ac036), (87,0x3f815c08003b01b80bc03e01800bc04600e), (88,0x2de895416c036), (91,0xdd06d027813608f), (96,0x4b015808e036011006002e00a), (98,0x4b00d803001680a804800c), (100,0x2fc0fe05d02000dc05e02d80f803e01b), (105,0x2b80dc04601f00c005e02600b0038010007), (106,0x55429584b815c06e02f014009e03e01800bc04001f), (109,0x3501a00cd05a02c0140091044821c108010), (110,0x14402a0130090045), (111,0x6242bf828812208a04480d0050022), (112,0x2fe06e02f016c0a004f01f008003e00e), (132,0x2000fb070836c1a00a0), (133,0xdc05e028013c07c027010007c01c007), (135,0x1888afe223), (136,0x31b895417403a), (137,0x57f12a82e8074022), (145,0x4e00f003901b00d0050018), (146,0x2000f7070835c1a00a0), (147,0xafe055), (149,0xee06e02f015c0a004f01f007c03400e), (150,0x17004001c40dc0650280134060029), (153,0x6b027812e089), (157,0x3401600a0048822c110010), (159,0xafe27312a83f80fc022), (160,0x2d415fc038018), (161,0x3d81c80ac05401d007003600a), (163,0x8003e41ec0f10708324170078), (164,0x31115f445e223), (166,0x3401600a0048823010e010), (167,0x31215fc45e223), (169,0x1980ac0480238088014006), (173,0x29407b02d013009600a), (176,0x23405a01d007003600a), (177,0x14603b812008e006), (179,0xbe02000fa06c0328170078035), (180,0x5582000e106a034014007602f015c08c016), (194,0xa401dc0d0057028013c092008), (199,0x2000e106e035c1a00a0), (201,0x5900e806c0340194088024), (202,0x1d80cc06082c013808d045021807402c), (204,0x1c80d40660320088014006), (209,0x1d00c1058028c0f0028), (211,0x6802c015e0a20500244118010), (212,0xfe07703901a80c805a02a0088014006), (214,0x1d80c1058028c0f802c), (215,0x3c41ce0b005782a815208e), (216,0xa701b80bc050027812403e007), (225,0x6a032018a0a3), (230,0xec075034019c0cd062023011404c), (236,0x6c6343835019804c), (239,0xa601ec0d805b028013c09a00c), (240,0x1820b005181c40da04d), (243,0x3c41920b00548298148088), (244,0x4001c20dc06a034019a0c9050023011204c), (246,0x4001c20d806a034019a0c90500234110048), (252,0x80030417c0bb05b82d41600a0), (271,0x694182041), (273,0x17807c02000f20760340160082037), (279,0x8003fc1820bc05b82c01520a0), (282,0x4001fe0fa07c83781820b7), (283,0x4001fc0ee07403981aa0d106082f81760b805282780f204f02000dc062026010004401c00a), (285,0x1d00e06066), (286,0xf805401c40d2049), (288,0x77035417c0b305802a413e02e), (289,0x8003fc1820bb05c02d41600a0), (290,0xde06c70a701b80bc050027813401c007), (291,0xf805401c40d2023), (294,0xfc07c02040e2041), (295,0x4001fe0fd07b03781820bb), (297,0x30416a0b005682a414c088), (298,0x11402a00d0038018), (302,0x408084), (303,0x2880c402a0130090045), (304,0x2880c40320150090045), (305,0x2880c40320150098045), (307,0x810088014006), (308,0x29c0ce03901b80bc05a02a014009e02200d805c01c006), (313,0x7f03e01dc0e807203541820b305802a414c02e), (315,0x4f01780a004901f00dc04001f0088038018007)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x573014bc09f4052f00fd014bc184c052f056f014bc03dc052f061f014bc23b4052f080b014bc16ec052f0601014bc200c052f07cf014bc21ec052f0899014bc0d9c052f07c1014bc1ee4052f02f9014bc0cec052f0349014bc1834052f0101014bc16d4052f0861014bc16a4052f05ab014bc16fc052f0337014bc16bc052f08bf014bc0ee4052f0797014bc12e4052f04b7014bc0e0c052f05a1014bc0fbc052f08cb014bc1694052f0549014bc09fc0a71027d8309809f60c02027d83e7809f60722027d81c7809f606ce027d81a3821ea01fb0613007ec180401fb07cf007ec00e401fb087b007ec0d9c01fb02f701c8400e605f6003981a380e3a001706010005c1f440017080b0005c16ec001705bf0005c16bc001700fd0005c22ec001706190005c162c001700f70005c187c001705ab0005c16a4001703330005c1834001700e90005c184c001708b10005c002c007307cf001cc097400730639001cc17f40073066d001cc23ac007306c9001cc1b0c007306bf001cc1adc00730855001cc1acc007306ad001cc1a94007308a5001cc1a540073069d001cc1a3400730685001cc19f400730673001cc19a400730103001cc21440073064b001cc19140073063f001cc23b400730573001cc157c0073063d001cc190c00730649001cc213c007307cd001cc1f24007305ed001cc23a400730259001cc1c2c00730711001cc015c0073063b001cc0d1c007308e1001cc0e540073056d001cc0ddc00730947001cc0cac0073045f001cc189400730015001cc0bf400730627001cc067400730023001cc00e404fb003f0007409660c02025983e8809661016025982dd809660b7e025982d78096611760259830f809660c2602598458809660b52025982d580966066e025983e78096604ba0259831c809660c7a025982fe809660cda02598475809660d9202598361809660d7e0259835b8096610aa02598359809660d5a0259835280966114a0259834a809660d3a02598346809660d0a0259833e809660ce60259833480966020602598428809660c9602598323809661006025983e6809660f9202598443809660c82025983878096606ce0259844c809660722025981a4809660772025981d6809660f820259845f80966083a02598210809660f2e0259825c809660656025981f780966096e02598247809660b4202598465809660b4a05388081c197c020707cd0081c1f24020706510081c1954020706610081c19340207072d032b403f60c0200fd83e8803f6101600fd82dd803f60b7e00fd82d7803f601ee00fd830f803f60b5600fd82d4803f6066600fd8306803f601d200fd8309803f6116200fd82b7803f60bfa00fd8336803f611d600fd8364803f60d8600fd835f803f60d6e00fd842a803f60d6600fd8356803f60d4a00fd8452803f60d2a00fd834e803f60d1a00fd8342803f60cfa00fd8339803f60cd200fd8476803f60ae600fd83e7803f604ba00fd831c803f60c7a00fd8321803f60c9200fd8427803f60f9a00fd83e4803f610d200fd81f2803f606ca00fd830a803f6072200fd81ca803f60aba00fd83d9803f610f600fd8388803f60f7200fd817c803f605ee00fd81c1803f60c4e00fd82f6803f609f600fd8474808da00f700f7003dc187c00f708ed003dc15cc00f7055f003dc202c00f705bb003dc180400f707d1003dc1f3400f707c9003dc141c00f70557003dc152400f70555003dc16d400f7032b003dc218400f705a9003dc16ac00f705bf003dc01ec01fb05af007ec183401fb0857007ec22ec01fb009f007ec0f9401fb03c90211403de020600f7807e803de01ee025982da809660c1a025983088096610c2025982d480966066605aa811bc202c046f05bb011bc08e4046f05b1011bc08dc04b30619012cc23fc04b305bf02de408de0472023782c4808de0aea023782b9808de1016023782dd808de0c02023783e8808de0f920237812c808de046e027d82d2809f604fa029782d480a5e0b7e029782d780a5e04fe0297829d80a5e0a720297829580a5e07a6029781ee80a5e08420297814980a5e0aee0297819980a5e066e029781e480a5e0a2e08be8149c15cc052706010149c1844052708570149c0394052703350149c184c052708bf0149c0cfc0729027f8401809fe1002027f82c8809fe11e20488813ec08e404fb0573013ec218404fb027d013fc16d404ff0421013fc03ec04ff03e503084096611da025982b9809660b5602598430809660b6a025980778096601f60259827f809660c26025983088096606ca025981f280e1a046f0239011bc15d4046f08ed011bc15cc046f055f011bc1f3c046f07cd011bc1f24046f0237012cc09f404b305a9012cc096404ff04f7013fc0d6404ff060d013fc215c04ff00e9013fc03cc04ff03e5013fc184c04ff041f013fc0d9404ff032b013fc0e4404ff0383013fc117c04ff055b013fc1ee405d502598405809660b760259813e809660b7e025982d78096611da02598448809660b52025982bb809660ae602598402809660fa2025983e48096604b2027f8289809fe103e027f8139809fe0c1a027f842b809fe0792027f8074809fe06f6027f82cf809fe0a4e027f8309809fe107603948139c15cc04e703c70139c0d4404e703330139c09cc04ff00e50308409f60472027d82d8809f60ae6027d8430809f60b7a027d82da809f60b5e027d8080809f601de027d807d809f60c1a027d8308809f606a208ee812cc23b404b30573012cc202c04b305bb012cc180404b305a9012cc224404b305bf012cc144c04b305af012cc20a404b308bf012cc12e404b30611012cc215c04b300e5012cc0f1c04b303510139408de047202378476808de0ae602378405808de0b7602378402808de0842023781f2808de0c2202378072808de01f602378079808de0c26023782da808de0c1a02378430808de116a023782df808de0c5e023782d7808de079e023781ca808de0ad20237819f808de06aa0236811cc040c0473021f011cc16d410c1) (ReplayFast.packedGroup 3 0x6390005c18f4001706430005c19240017084f0005c1804001705fd0005c19b40017080b0005c16ec001707d10005c1f34001707c90005c16d4001708610005c16a4001705ab0005c2294001705bf0005c0cdc001703770005c0dec001706950005c16bc001708bf0005c1a74001707950005c1a34001706850005c19f4001706730005c19a4001701030005c23a4001708510005c192c001708870005c015c0017000b0150c169c054305570150c1524054305550150c18a40543032b0150c18cc0543062f0150c082c054301d70150c108c054301570150c0ec4054300690150c1284054302250150c1294054302190150c07bc0c41000b82da8002e10c2000b84768002e0ae6000b80058143a052f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb83d58002e05fa000b81ca8002e0c4e000b81b48002e001602a1844880a86020202a182de80a860c1a02a182d780a86077e02a1847780a860a06035c8005c17b4001700f70005c187c001708ed0005c15cc0017055f0005c23ac001706c90005c1b0c001706bf0005c1adc001708550005c1acc001706ad0005c1a94001707cf0005c09740017) (ReplayFast.packedGroup 1 0xb830c8002e01ee000b830f8002e0b62000b84768002e0ae6000b84058002e0b76000b83098002e01fa000b813e8002e0aba000b814b8002e0e1e000b81a38002e0f6a))))
def a7 : List (Nat × Nat) := [(5,0xee06a82f81740b705680c405c011), (28,0x7702f816e0b0057827c10e02e), (61,0x10106a834417c0b604f00c4040011), (123,0x6a8104062011), (126,0x77035417c0b705802b413e02e), (129,0x16a0afe0d5), (283,0x2000ee06a83441820be04f013c06e031010004401c00a), (284,0x608104062011), (300,0x6942000f107703541a20ba05802b413c09002000b804000a), (313,0xfe07703a01c80d506082e41660a905280c404a011), (318,0x77035417c0b705802b411c02e), (319,0x3fc1be0d50670278062011), (329,0x1dc0ea06a82f81580aa05280c404a011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c10020c2184008308e70020c03bc008305a90020c2294008303330020c1a54008306110020c0dd4008300130020c021c008308690020c1854008300510020c003c00830041002cc014c00b30059008dc046c033f076b00cfc078c04a900518316801460bfa005183a0801460342005180cf801460f220051811981daa009f07950027c01cc009f06270027c15b4009f056b0027c18b4009f06010027c17f4009f07d10027c1f3c009f07410027c0d74009f05770027c1284009f03b10027c1854009f08b90027c22ec009f01050027c0d94009f06950027c1844009f03390027c004c009f00870027c0104009f07290027c0684009f019f0027c1e44009f02330027c1dac009f020f0027c011c111100418300801060bfa004183368010611d600418364801060d860041835f801060d6e0041842a801060d6600418356801060d4a0041834e801060d1a00418342801060cfa00418339801060cd2004180df8010600a20041801f801060c4e004183e78010604ba0041831c801060c7a00418321801060c9200418427801060c9e0041831680106119e0041843e801060dfa00418436801060dc600418401801061002004183e6801060f92004180078010600a60041802c801060cae0041836c801060cba00418330801060dbe00418333801060ca600418338801060c9a0041833d801060082004f83418013e009e02a5834480a960d3202a5835080a960d5602a5835880a9610a602a5835a80a960d7602a5836080a960d8e02a5836980a960d9e02a583b780a960ee201b6814bc2024052f0807014bc161c0881029382b680a4e10120293840380a4e06e2029381b480a4e10820293830c80a4e0c220293802b80a4e00260293800780a4e033a0293822081892046f0809011bc201c046f0829011bc0cc4046f0335011bc1844046f05a9011bc004c046f0861011bc0314046f05b5011bc0924046f044103124040e0c02010382fe8040e0cda010384758040e0d92010383618040e0d7e0103835b8040e10aa010383598040e0d5a010383528040e0d36010383488040e0d0e0103833f8040e0cea010383358040e0fa2010383e68040e0f9201038081808de0cd202378339808de0cfa02378342808de0d1a0237834e808de0d2a02378397808de0e6a02378326808de0cae0237833181952007b055d001ec157c007b08eb001ec1b24007b06c3001ec1afc007b06b7001ec2154007b06b3001ec1ab4007b06a5001ec1f3c007b025d001ec18e4007b063d001ec190c007b0649001ec213c007b0601001ec17f4007b066d001ec2024007b0805001ec1f44007b07cd001ec1f24007b0569001ec0cec007b033d001ec0cfc007b0353001ec0d54007b0615001ec22e4007b087b001ec0414007b0711001ec1f04007b07b9001ec0be4007b0695001ec189c007b069d001ec1a34007b0685001ec19f4007b0673001ec19a4007b0103001ec23a4007b0851001ec192c007b0887001ec0114007b0003001ec073c007b0033001ec00f4046f0001011bc1604046f0189011bc10cc0c4101cf84048073e100e01cf82c58073e039e0237822281892000708090001c2014000708010001c000c046f071b011bc1884046f07f10219403ce0b4e00f382ab803ce0aa600f3830f803ce0c5e00f3808c805b201cb055f0072c162c01cb04650072c00cc01cb00030310401ee0c26007b8300801ee0fa2007b83e7801ee0722007b81c7801ee0676007b819e801ee1176007b81b7821ea004307cf0010c0974004306390010c16bc004307eb0010c16b4004307550010c19b4004308a10010c1854004301050010c1a54004308eb0010c1b24004306c30010c1afc004306b70010c2154004306b30010c1ab4004306a50010c1a740043068d0010c1a140043067d0010c19cc004306690010c040c004308510010c192c004306450010c18fc0043063d0010c190c004306490010c213c004308090010c2014004307cd0010c1f24004305730010c23b4004300f70010c187c004302970010c184400430021003dc039400f700fb003dc03cc00f70613003dc16d400f7060d003dc22c400f70861003dc16a400f705ab003dc0cd400f702a1003dc090400f705ed003dc23a400f70273003dc0dc400f70391003dc0e5400f7055d003dc1ecc00f70353003dc0d5400f7087b003dc18ec00f70711003dc0be400f70627003dc08dc00f70557003dc152400f7007b0149c18a4052706330149c082c052701d70149c0574052702770149c10c40c410237807b808de0c3e02378476808de0ae60237811b8143204e705730139c184404e700f30139c183404e700e50139c1fac04e708ed0139c184c04e700fb0139c16d404e708610139c16ac04e705a90139c0cd404e702a10139c090404e700f70139c187c04e707cf0139c0a4c04e708bf0139c0dbc04e703dd0139c0cfc04e704a70139c21ec04e708e10139c1eac04e702fd0139c0d7404e702730152c1694054b05490152c09fc0a7502a1826680a8609a608be814bc03dc052f061f014bc23b4052f0573014bc16bc052f07eb014bc2284052f056f014bc03a4052f03e5014bc184c052f08b1014bc0d94052f000b014bc1334052f04d3014bc22fc052f04bb014bc0e1c052f0331014bc0cdc052f060d014bc16a4052f0101014bc16d410c1000b80748002e0c26000b82b78002e1016000b82dd8002e01ee000b82d88002e01de000b82d78002e0c3e000b84768002e0ae6000b83008002e1006000b83e88002e0f9e000b800580a5e0c2a0297845d80a5e11fe029781f280a5e06ca029781c880a5e072a029783d980a5e10f60297817b80a5e0f72029783de80a5e05f2029781c480a5e0706029781f080a5e10520297825c80a5e097a029782d080a5e117e0297846680a5e1076029782d280a5e0a920297813f814e2001700e90005c202c001705bb0005c03dc001705b10005c03bc001708690005403be0b7e05bc8074c03bc01d300e9014bc16d4052f060d014bc2184052f05a9014bc0ccc0b55) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5bb0023c1f44008f07cd0023c1704008f08610023c03bc008f05a90023c2294008f03330023c1a54008f06110023c0dd4008f069d0023c004c008f00870023c21a4008f068d0023c1854008f06850023c19f4008f06730023c19a4008f06610023c195c008f00530023c003c008f00510023c083c008f004704444046e1012011b84028046e0c42011b8255810ca00b307cf002cc1f3400b3055b002cc0de405d9004f82c28013e109a07f88020c065c008300cd0020c00fc008306270020c15b40083080b0020c16ec0083062d0020c1804008307d10020c1d04008302370020c0a4c008308bf0020c1e540083004f0020c165c008304a70020c12ac008304a90020c16dc008306210020c18bc0083) (ReplayFast.packedGroup 2 0x8783ca8021e0ad6008783008021e0fa2008783e78021e0b6a008782db8021e094e008781ae8021e0942008781d88021e11720087845d8021e0b86008781b280ce2008f056d0023c23ac008f06c90023c1b0c008f06bf0023c1adc008f08550023c1acc008f06ad0023c1a94008f06010023c17f4008f066d0023c202c008f))))
def a8 : List (Nat × Nat) := [(1,0xe8073035419c0880430044012007), (5,0x1dc0d505f02b4062011), (16,0x3660d505d82d8062011), (30,0x1aa0b305782a414e0a504780c003e011), (32,0x8883b81aa0ce06503181660b005782ac1520a6052823011408802800c004001f0088038016008), (35,0x5930f804782140ea06a82ac1520a5045019809e02000f804401c00b), (39,0xda067032c15608a), (40,0x3540cc06402b013c09600b), (44,0x1aa0ab052824011a08a), (61,0x77035417c0b305802a411c02e), (67,0x3e20ee07383901aa0c605982c015e0ab054829814a088), (114,0x2200f107083541a2030010004401c007), (116,0xd505680c405e011), (119,0x7d03801b2), (121,0x14008083c41c20d501f00dc060020), (129,0xafe0d5), (141,0x1ce0d506302a4110048), (231,0x1aa0ca046014409e011), (283,0x4b01ca0d506502a414a08c01800a802200b), (313,0x75035417c0bb05982b0062011), (329,0x10a07583541940af055823011404f00f804401c00b), (331,0xec06a833419408c), (336,0xf1077839015e0a2)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5650002c1f44000b080b0002c16ec000b05b30002c03bc000b00350002c1a54000b063d0002c190c000b06490002c213c000b064f0002c1804000b05fd0002c19b4000b08070002c2014000b07cd0002c1f24000b055f0002c03dc000b00230002c0044000b032d0002c194c000b064d0002c1cb4000b06570002c1974000b06670002c19c4000b067b0002c1a0c000b06890002c1a64000b06a10002c1aac000b06b10002c214c000b06b50002c1aec000b06c10002c1b1c000b003b0002c0034000b055b0002c0054000b00130002c1894000b06110002c0014006705a70019c018c006701790019c01a40067006f0019c1644006700530019c1d14006706290019c00cc00ff058b024e4018e0c4a0063830f8018e01ee006382af8018e1012006384038018e02da006380b78018e0e960063809c8018e0066006383188018e0b1600638261810fa000b061f0002c0514000b00f70002c1594000b07cd0002c1f24000b055f0002c0cb4000b003b0002c1f44000b080b0002c16ec000b05b30002c03bc000b00350002c1a54000b06010002c17f4000b066d0002c1f3c000b025d0002c18e4000b063d0002c190c000b06490002c213c000b064f0002c1cb4000b06570002c1974000b06670002c19c4000b067b0002c1a0c000b06890002c1a64000b06a10002c1aac000b06b10002c214c000b06b50002c1aec000b06c10002c1b1c000b05790002c16bc000b08bb0002c2014000b00630002c01a4000b01790002c001400ff0629003fc01cc00ff016f003fc05cc00ff02c7003fc0aec00ff0577003fc18bc00ff0633003fc14640a4900738405801ce100e007382bd801ce027200738318801ce098609448002c157c000b08070002c2014000b05930002c1254000b058b0002c116c000b00330002c00140c41006384038018e100a006382c88018e00a60063824d818a200a7062d0029c233c00a7087d0029c1bf400a7086d0029c1b8c00a708030029c200400a702050029c080c00a706cf0029c1b6400a706df0369400ee0fa2003b8405800ee0b76003b82d9800ee01de003b801a800ee0d2a003b8300800ee0bfa003b8336800ee0f9e003b812e800ee0c72003b831e800ee0c86003b8324800ee109e003b8327800ee0f9a003b8396800ee0cae003b832e800ee0cce003b8338800ee0cf6003b8341800ee0d12003b834c800ee0d42003b8355800ee0d62003b8429800ee0d6a003b835d800ee0d82003b8363800ee0aca003b830f800ee0c5a003b8467800ee10fa003b837e800ee10da003b8371800ee100e003b8402800ee1006003b8400800ee00e6003b80ba800ee00d2003b8037800ee0b22003b83bb800ee0e8e003b8367800ee02da003b8369800ee0b4e003b836f800ee0db2003b8101800ee093606288008c1594002307cd0008c1f240023055f0008c0cb4002300230008c187c002300f70008c1f3c0023025d0008c18e4002301030008c21440023064b0008c19140023063f0008c1c2c0023063b0008c1804002305fd0008c19b4002308eb0008c1b24002306c30008c1afc002306b70008c2154002306b30008c1ab4002306a50008c1f440023080b0008c16ec002305b30008c03bc002300350008c1a540023069d0008c1a34002306850008c19f4002306730008c19a4002308070008c20140023065b0008c199c002306710008c19ec002306830008c1a24002306990008c1a84002306ab0008c1ac4002308530008c1ad4002306610008c1aec002306570008c1b04002300530008c0044007706c7001dc003400770063001dc01cc00770175001dc00ec00ff0619003fc051400ff0137003fc01a400ff0061003fc05bc00ff0591003fc169c00ff0215003fc126c0c51003b82b2800ee1016003b82dd800ee0b66003b8077800ee0b5a003b830f800ee0c5a003b8467800ee10fa003b837e800ee10da003b8371800ee100e003b8401800ee1002003b8434800ee0c2a003b80a5800ee00d2003b8037800ee0eee003b8086800ee0d9e003b80b9800ee02da003b8369800ee0af6003b809e800ee0b4e003b836f800ee0c62003b829a800ee0db2003b8294800ee041a0632801ac16bc006b05ad001ac1804006b08d1001ac0414006b0619001ac21a40c29000d82af800361012000d840380036100a000d8401800361002000d801d80036006a000d82ac800360b16000d8006801fe0c42007f821a801fe0852007f8313801fe03ae007f8314801fe093a007f824a801fe0b22007f82468121200f30803003cc1f3400f303db04374011e0bda004783e68011e0f92004784418011e06360047818e80c9a007f07cf001fc0974007f0639001fc18f4007f0643001fc1924007f084f001fc1f34007f07c9001fc01fc007f0081001fc195c007f064d001fc19840ca5003d8309800f60206003d8428800f60c96003d8475800f60d92003d8361800f60d7e003d835b800f610aa003d8359800f60d5a003d8352800f60f9e003d812e800f60c72003d831e800f60c86003d8324800f6109e003d8300800f60bfa003d8336800f61016003d82dd800f60fa2003d83e6800f60f92003d8120800f60bda003d803d800f60aba003d801e800fe1132003f81ca800fe0e1e003f83d2800fe0f6a003f83d5800fe05fa003f8443800fe007e0047803c8011e11d2004782d88011e0cd2004780778011e0ce6004782d68011e0cfa004783428011e0d1a0047834e8011e0d2a004784688011e020a0047830c8011e10d20614801fc200c007f004f001fc157c007f0059001fc0104007f0627001fc073c007f003f001a4010610120041840380106002a00418009801060c4a004183088010606f60440801fc200c007f004f001fc189c007f055f001fc0164007f01cf001fc15b4007f07cf001fc0974007f0639001fc18f4007f0643001fc1924007f084f001fc1804007f07c9001fc00fc008300730020c0334008302370020c0a4c008308bf0020c1e540083011b0020c021c008300410023c0014008f004700cbc194c0c99) (ReplayFast.packedGroup 4 0x9c09d40027017f0009c05e4002706250009c169c002700050009c17ac002707cf0009c0974002706390009c040c002708510009c192c002706450009c18fc0027070b0009c18ec002700570009c1c440027061f0009c0514002705650009c1804002708090009c201c002708030009c1f34002707c90009c0b9c00270013000ac0ca4002b0493000ac1244002b0445000ac10fc002b0585000ac20fc002b0599000ac1304002b04bf000ac22fc002b07f9000ac16dc002b062b000ac10ac002b0589000ac0bd4002b0861000ac112c002b05a9000ac16ac002b059b000ac138c002b0333000ac09c4002b0613000ac1834002b009d000ac0094002b00b5006c4004e0c4a001382f58004e05ce001383e78004e04ba0013831c8004e0206001384288004e0c96001383228004e0c7e001383858004e0c76001382b28004e00260015803480056004a00158013800560c26001583138005607320015822980532002706250009c17ac002702e70009c1804002708090009c201c002705910009c00440027020b0009c0824002706330009c189c002702f50009c114c002704450009c10fc002703150009c10e4002704c10009c1ec4002708bf0009c137c08950011840380046100a001183148004608c2049c8002c1f3c000b025d0002c18e4000b01030002c2144000b064b0002c1914000b063f0002c1c2c000b063b0002c015c000b061f0002c0514000b))
def a9 : List (Nat × Nat) := [(2,0x35418003b010007c02200b), (6,0x2200d5050027810e030010004401c00c), (8,0x1bc0d50668280122060), (9,0x5042020d506002b409803b018008003e00b), (26,0x6cc1aa035), (30,0x1dc0d505f02cc1600a905280c005c011), (31,0x5a806a8104042011), (32,0x6a83281560a5046004401a00b), (35,0xd506002f8134096048023804001e), (41,0x6c506a81840be01f), (57,0x4001aa0cd056810407a03b), (60,0xd505982ac13608a)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x430019c18c40067003b0019c18ac006700190019c00cc00fd001983088006604920019809a8006601660019800c8030a008700050021c17ac0087061f0021c05140087080b0021c16ec008705b30021c03bc008701390021c010c00c706110031c02cc00c700190031c092c01850043802b8010e0aca004383008010e0fa2004382bc8010e0b5e0043845d8010e0c5a004384678010e10fa0043837e8010e10da004383718010e1006004384008010e0f9e004380218018e0262006382b68018e0e4a0063805a8018e00d2006380378018e0c26006383bb8018e10b2006381cc8018e072e006383678018e081e006383698018e0c660063836f8018e041a06d88021c015c0087070b0021c1f44008700350021c1a54008706010021c15e4008705af0021c22ec008708ff0021c00540087028f0021c1574008700250021c009c008706330021c184c008706270021c0e640087040f0021c139411c1003383e8800ce1016003382dd800ce0b6600338077800ce006a0033834a800ce0c02003382fe800ce0cda003383e7800ce04ba0033831c800ce0c7a00338321800ce0c9200338427800ce0c9e003383e6800ce0e5a0033832b800ce0cba00338333800ce0ce20033833d800ce0d0600338344800ce0d3200338350800ce0d5600338358800ce10a60033835a800ce0d7600338360800ce0d8e003382bc800ce0b5e0033845d800ce0c3e003380a2800ce020600338428800ce0c9600338322800ce0c7e00338385800ce0c7600338002800ce0bd600338011800ce02fe00338040800ce054e00338113800ce02f6003380bc800ce00260033802b800ce0aca0033847f800ce0c5a00338467800ce10fa0033837e800ce10da00338371800ce100600338400800ce0066004382a68010e0a86004384308010e0c5e004383198010e0b52004382d58010e0242004381998010e00c6004381488010e0db20043836f8010e0da6004383678010e008600878108801aa010307cf0040c0974010306390040c040c010308510040c192c010306450040c18fc0103070b0040c18ec010305690040c0d1c010306130040c0094010300b5006b401fe0aca007f8314801fe03ba007f8029801fe0432007f83a4801aa00c7003b0031c18ac00c700330031c218400c705a90031c16ac00c7060d0031c021400c705a70031c18b400c708cf0031c21f400c706fd0031c21b400c706e30031c200c00c708010031c08fc00c70063003fc150c00ff0633003fc01fc010302110040c0834010306cf0040c1b64010306df0369401fe0c66007f8306801fe0e16007f82b2801fe0c5a007f82fe801fe00d2007f8035801fe053e007f814e801fe004a007f83a2801fe0f32007f8447801fe014a007f81188025a00c706290031c077400c700530031c07cc0431003b82d3800ee0a9e003b82a5800ee0c52003b8317800ee00a6003b80f9800ee0432003b80d580872006705a70019c16d4006705b70019c153c0067054b0019c18a40067062f0019c0774006700530019c07cc0431002382d38008e0c02002382fe8008e0cda002384758008e0d92002383618008e0d7e0023835b8008e10aa002383598008e0d5a002383528008e0fa2002384058008e0b76002382d98008e01de0023801a8008e0d2a0023834e8008e0d1a002383428008e0cfa002383398008e0cd2002382bc8008e0b5e0023845d8008e0c3e002383e78008e04ba0023831c8008e0c7a002383218008e0c92002384278008e0f9a002383e48008e02da002380b78008e0aee0023809c8008e026a0023809b8008e0c62002383088008e0cae002383308008e0ca6002383268008e023a002380908008e0c1a002383178008e0742002381678008e0682002381b18008e0a96002381998008e0b6e002382d482182002705a70009c0014002705eb0009c187c002701450009c202c002705bb0009c16cc002700ef0009c16b4002705790009c201c002708030009c1894002700130011c05bc0047057b0011c04e4004701350011c04a4004706310011c1844004704c30011c0b9c004705330011c0a5c0047052f0011c2124118d001383128004e000a001382f58004e0f9e0013812e8004e0c72001380818004e10a2001383258004e0c8a0013831f8004e0e160013831d8004e00ae001383888004e0c3e001380a28004e0aca001383e88004e1016001382dd8004e0b66001380778004e006a0013834a8004e0c02001382bc8004e0b5e0013845d8004e11fe001384048004e100e001380bc8004e02fa001380c18004e0026002383088008e026a002380598008e02620023800a8008e0aba002380128008e004e002383918008e0c26002383138008e018e002380618008e068e002382cc8008e004600338229800ce087e00338223800ce0872003381ba800ce0066003b8187800ee073e003b81cd800ee0b6e003b842b800ee0b5608608019c184c006703050019c0b3c006703930019c215c006704d90019c16ac006705b704304008e0c02002383e88008e1016002382dd8008e0b66002380778008e0b5e0023845d8008e0f9e0023812e8008e0c72002380818008e10a2002383258008e0c8a0023831f8008e0c76002383098008e068e002383128008e1012002384038008e0f9a002383e48008e0652002382498008e087e002382238008e060e002381818008e0872002381ba8008e10e6002381c98008e076a0023822480b2a002b0565000ac1f3c002b025d000ac18e4002b063d000ac190c002b0649000ac213c002b064f000ac18b4002b08cf000ac21f4002b06fd000ac21b4002b06e3000ac1804002b05fd000ac19b4002b0803000ac2004002b07cd000ac1d04002b0069000ac01bc002b0787000ac1584002b0777000ac1b64002b076b000ac1b3c002b06df000ac0794002b06d3000ac1d0c002b06c7000ac1cb4002b06c1000ac195c002b06bb000ac1974002b06b5000ac199c002b0853000ac19c4002b06b1000ac19ec002b06ab000ac1a0c002b06a1000ac1a640d11) (ReplayFast.packedGroup 4 0x1383168004e119e0013843e8004e0dfa001384368004e0dc6001384018004e1002001383e68004e0f9200138009800ce0046003380bb800ce02f2003380be800ce051200338019800ee0c9a003b8329800ee0cb6003b8330800ee0cce003b832b800ee0ce2003b809b800ee002e003b833d800ee00c2003b8341800ee03f6003b80ff800ee0402003b8344800ee0db2003b8314800ee0c62003b834c800ee0dbe003b82a6800ee0a86003b82a7800ee0d42003b8317800ee0c66003b82db800ee0c56003b8355800ee10c2003b800c800ee0d62003b82d4800ee0b56003b8429800ee0666003b835a800ee0c1a003b835d800ee023e003b811f800ee0d82003b8363800ee0da6003b8367800ee0422003b813c800ee00d6003b83ba80a1a006706010019c1f44006705790019c202c006705bb0019c16cc006700ef0019c16bc006708bb0019c187c006701450019c1f3c0067025d0019c18e4006701030019c21440067064b0019c19140067063f0019c1c2c0067063b0019c0014006705eb0019c008c0067017f0019c0204006702270019c060c0067017d0019c05e4006700130019c169c006700570019c00d4006706950019c18f4006706430019c19240067084f0019c193c006705fd0019c19b4006707cd0019c1cb4006706570019c1974006706670019c19c40067067b0019c1a0c006706890019c1a64006706a10019c1aac006706b10019c214c006706b50019c1aec006706c10019c1b1c0067))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13830f8004e028a001382b28004e0c02001382fe8004e0cda001384758004e0d92001383618004e0d7e0013835b8004e10aa001383598004e0d5a001383528004e0fa2001384058004e0b76001382d98004e01de0013801a8004e0d2a0013834e8004e0d1a001383428004e0cfa001383398004e0cd20013831e8004e0c86001383248004e109e) (ReplayFast.packedGroup 1 0x1382d38004e000a001382f58004e0f9e0013812e8004e0c72001380818004e10a2001383258004e0c8a0013831f8004e0e160013831d8004e00ae))))
def a10 : List (Nat × Nat) := [(9,0x80835418003b018008003e00b), (10,0x8d423c0d503d80f806c02000f806801c006), (12,0x12c06a82b00e204d02080ec06000b), (17,0x28010106a830012208701f00ec060020)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b82bb800ee0232003b8090800ee0c2a003b8326800ee080e003b81d9800ee0ca6003b830c800ee06ba003b8330800ee059e003b832b800ee0c76003b802a800ee005a00688019c00ec0067060d0019c00cc008706130021c03b4008705b50021c2184008705a90021c0ccc0b55003380198010e0076004383068010e00c6004383008010e0ae2004381508010a00c7080b0031c202400c707930031c0cc400c704ad0031c12ec093d004383008010e0f9e0043807b8010e0bd6004383098010e10b2004380198010e0076004383068010e00de004382b98010e1016004382dd8010e100a004380218018e0b5e006382df8018e0b7a006384308018e0b66006382da8018e02ca006380b58018e04ca006381358018e00c60087820a8021e07fa008782088021e080a0087845a8021e11c60087830a8021e0c66008783178021e0c520087813d8021e0806008780f78021e0bda008781118021e04160087815780a6a00df08090037c201400df06210037c119c00df02d50037c12cc0861006383098018e0c02006383e78018e11c2006381c88018e067a006381b3821ea00c303650030c0fdc0721004383008010e0f9e004383098010e10b2004383068010e0ade004383e88010e010200438021801861176006181b280186079a006181eb80186035e006181c980186067a0061843d801860e220061816f8018605ba006181c18018607120061841f80186105208be8021c1804008707cf0021c184c008708590021c02040087060d0021c0eac008703b50021c0ecc008703930021c0da4008703670021c21ec0087070f0021c0b3c008702cb0021c0d740087082f0021c12b4117d003b8019800ee01ee003b82f5800ee0ae6003b8475800ee0d92003b8361800ee0d7e003b835b800ee10aa003b8359800ee0d5a003b8352800ee0f9e003b812e800ee0c72003b831e800ee0c86003b8324800ee109e003b8300800ee0bfa003b8336800ee1016003b82dd800ee0fa2003b83e6800ee0f92003b82b5800ee01fe003b8073800ee015a003b82da800ee0c26003b82e0800ee10c2003b842c800ee01de003b82d4800ee0b56003b8452800ee043e003b82d7800ee066e003b8050800ee0146003b804d800ee0d2a003b8150800ee0d3a003b8346800ee0d0a003b833e800ee0ce6003b8334800ee00c2003b8031800ee0102003b803f800ee0bda003b844b800ee0076004381948010e0086006f80378021e0726008782808021e06ca008781b48021e06f20087845d8021e117e0087818b8021e076e008783ca8021e0f6204a08040c184c010306010040c1f440103027d0040c0e4401030365045d401fe0c02007f83e8801fe081a007f8204822ea00c706010031c184c00c705b50031c218400c705ab0031c16a400c703370031c0a8400c7080b0031c16ec00c705c10031c03bc00c705af0031c1f3c00c705eb0031c216400c704690031c01ac00c7050f0031c01bc00c705670031c0c8400c7006302f6401be0c02006f8309801be0542006f83e7801be0bd6006f842c801be0622006f8021801be06f203928035c0e0400d7037b0035c0c4c00d707af01c94018e0f9e0063812e8018e0c72006380818018e10a2006383258018e0e1e006384438018e0c02006383098018e0b6a006384308018e0b56006382d48018e066e006381508018e043e006384048018e100a006382d38018e0a9e006382a98018e0a8e006383188018e0c6600638031801ae0726006b81a5801ae0f6e006b83d7801ae117e006b825c801ae0a22006b825a801ae0b0604348031c054400c7056d0031c0d9400c706190031c015c00c701390031c0a3c00c701710031c060c026100618300801860bfa006183368018611d600618364801860d860061835f801860d6e0061842a801860d6600618356801860d4a006183e8801860b6a0061843080186114a0061834a801860d3a00618346801860d0a0061833e801860ce600618334801860c26006182d5801860b520061819b80186054200618405801860b76006182e08018601de006182d780186043e006183e7801860bd60061842c801860ade0061812e801860c720061831e801860c860061832480186109e00618401801860f9a006183e48018610f6006183888018605be006181b3801860726006181c880186069e0061845d80186069a006181e6801860812006181eb80186104a0061841e801861062006181c1801860bda0061816e80186097e0061844b801860b0a006183ff801860b120061822c80186089600618188801860a1a0061824880ca200770601001dc1f3c007705eb001dc184c00770859001dc16d400770861001dc16a4007705ab001dc0ccc0077021f001dc18a4007707cd001dc1f2400770329001dc00ec00c3087b0030c0b7c00c303110030c0c5c00c30467016b400ee0bda003b8300800ee0b6a003b8430800ee0b56003b82d4800ee066e003b8309800ee0542003b83e7800ee0bd6003b842c800ee1016003b82dd800ee0b82003b8077800ee0b5e003b810f800ee0206003b8428800ee0c96003b812e800ee0c72003b83e8800ee0e1e003b8443800ee007600618318801860586006180218018611c2006181c9801860afa006181b28018606f60061830c801861176006182878018600ae0061809c80186081e0061822c8018602e200618319801860c4e006180bc80186041600618013801a2008707cf0021c0974008706390021c040c008708510021c192c0087070f0021c221c008707a50021c1804008706130021c0a84008705eb0021c2164008708030021c1f44008703470021c0d2c008707af0021c22ec008708bf0021c0c3c008703650021c1e5c008704b90021c1164008704630021c0e44008706270021c1894008703d90021c0674008707fd025b400ee0c26003b8300800ee1016003b8403800ee0fa2003b825e800ee128a003b81f5800ee06ee003b845d800ee068e03928019c16dc0067062b0019c2184006700ff0019c16a4006705ab0019c0ccc0c19) (ReplayFast.packedGroup 3 0x647001dc201400770801001dc144c00770511001dc169c0077058b001dc11a400770459001dc118c00770629001dc189c00770625001dc08240077003b0021c18bc0087054b0021c1514008706310021c18cc008701fd0021c086c008702270021c08ac008702990021c05c4008701a50021c0a54008705770021c06740087028f0021c148c008706410021c18640087059d0021c0edc0087036f0021c06bc1181003b803f800ee0bda003b8314800ee0412003b83e6800ee0f92003b83e7800ee04ba003b831c800ee0c7a003b8321800ee0c92003b8427800ee112e003b82be800ee0c1a003b8081800ee10a2003b8325800ee0c8a003b831f800ee03de003b810c800ee044a003b8113800ee02e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6c9001dc1b0c007706bf001dc1adc00770855001dc1acc007706ad001dc1a94007707d1001dc2184007708a5001dc1a540077069d001dc1a3400770685001dc19f400770673001dc19a400770897001dc15f40077062b001dc16ac0077060d001dc16a400770335001dc0a840077021f001dc21640077006f001dc040c00770851001dc192c0077) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5c1001dc03bc007705af001dc01fc007705ed001dc1f3c0077025d001dc18e40077063d001dc190c00770649001dc213c00770601001dc17f40077066d001dc23ac0077) (ReplayFast.packedGroup 0 0x1dc1f34007707c9001dc202c007705bb001dc16d40077))))))
def a11 : List (Nat × Nat) := [(25,0x6a82b4082031), (29,0xec074035417e0b005782440e006c02080f005000c), (48,0x7703041760b005782b411c02e), (49,0xf1072835415a0a9), (53,0x7703b41a00b005782b414a091047021c05c010), (55,0xf106a82a4122048), (63,0xd505f82cc15e09f), (64,0x77035417c0b305802b411c02e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7cf001dc097400770639001dc040c00770851001dc192c00770645001dc18fc00770809001dc00ec00ab04d7002ac136400ab02a1002ac189c00ab0793002ac12b400ab00550043c021c013b0615004ec22ec013b0021004ec17ac013b0097004ec0cf4013b063b004ec0274014b05ab0052c127c014b08610052c13a40b69009d8037802760c66009d82cd802760066009d830f802760ae6009d840580276100a009d819a8027606a2009d82d48027610c2009d82da8027604da009d81378027609e2009d820e80276116a009d847180276063e009d8317802760c52009d82f68027604f6009d8103802760362009d80ae802760552029a804bc17ac012f060d004bc1804012f02a1004bc018c012f04ad004bc1364012f0809004bc201c012f0803004bc1f3c012f07cd004bc21cc012f036f004bc21ec012f004f004bc0b3c012f035f004bc20a4012f0335004bc16a4012f0861004bc16d4012f04f3004bc0c4c012f055b004bc0ba4012f058702234021e0c1a008783008021e0076008781508021e00c6008782568021e099a0087826b8021e0fa2008780198021e0c3e008784058021e0b76008782d88021e01de008782d78021e1162008782b98021e100e008784018021e0f9a008784348021e077e0087819d8021e06c2008784148021e066a008782d48021e10c2008782da8021e09e2008782108021e0af6008781f88021e0b460087829b8021e0b4208c6802ac183400ab0601002ac00ec00ab02a1002ac018c00ab0611002ac12b400ab04cd002ac1f4400ab0033002ac187c00ab080b002ac16ec00ab05b1002ac03bc00ab05af002ac22c400ab0573002ac1f3c00ab0859002ac0e3400ab05eb002ac09cc00ab00fb002ac22ec00ab05b5002ac0efc00ab0861002ac0d8400ab033502d4400ee0c1a003b8300800ee0fa2003b8019800ee0c3e003b8405800ee0b76003b82d8800ee01de003b82d7800ee1162003b82b8800ee0ae6003b83e7800ee00f6003b842c800ee0bd6003b801d80156008600558010822ea008705710021c0efc0087033b0021c2264008707ab01ae400ee0c02003b83e7800ee0fa2003b8019800ee0c3e003b8405800ee0b76003b82d8800ee01de003b82d7800ee1162003b82b9800ee0ae2003b803d800ee10b2003b82f5800ee0016003b8308800ee01f6003b82da800ee10c2003b82d5800ee0b52003b819a800ee0f92003b8120800ee1002003b8440800ee0962003b8253800ee06b2003b81aa800ee117e003b844c800ee072a003b8425800ee05fa003b81b8800ee0c32003b845d800ee11fe003b81dd800ee0b3a003b8462800ee0b4a003b82a4800ee04fe053a8019c15cc006708eb0019c1b24006706c30019c1afc006706b70019c2154006706b30019c1ab4006706a50019c1f3c0067025d0019c18e40067063d0019c190c006706490019c213c006706010019c17f40067066d0019c202c006705bb0019c2004006707d10019c1f34006707c90019c03dc006705eb0019c00cc00770611001dc03e4007700f1001dc038c007700cb001dc16d40077062b001dc183400770613001dc170400770861001dc01bc00770859001dc03bc007705a9001dc16ac007708a5001dc087c00770583001dc16bc007700bf001dc02e400770335001dc02f400770695001dc0a840077069d001dc01ec0077068d001dc01fc00770685001dc17b40077067d001dc19cc00770669001dc225c0077003b0021c0d6c008704a70021c0d54008708bf0021c0e4c0087084d0021c0dc4008708410021c0dcc008708bb0021c21ec008703b50021c1c3c008702cb0021c1604008707f70021c1624008704590021c143c0087030f0021c1134008704910194400ee0f9a003b83e4800ee0c26003b8405800ee0b76003b82da800ee0b82003b8077800ee0b5e003b8300800ee0f9e003b82f5800ee10b2003b8306800ee0c56003b8430800ee0b56003b82d4800ee066a003b8150800ee00f6003b803f800ee0bda003b812e800ee0c72003b831e800ee0c86003b8324800ee109e003b82fe800ee0cda003b8475800ee0d92003b8361800ee0d7e003b835b800ee10aa003b8359800ee0d5a003b8352800ee0fa2003b8452800ee0d2a003b834e800ee0d1a003b8342800ee0cfa003b8339800ee0cd2003b844b800ee043e003b8404800ee100e003b801d8010e008600558043801560c5200558234801560a1a005582d380156098e005582a3801560c660055804b80156080e005581d58015607660055802a802760726009d81ae802761082009d81818027606ea009d8262802760f86009d82c381112012f0613004bc01ec012f007f004bc17b4012f057d004bc1f3c012f025d004bc18e4012f0103004bc2144012f064b004bc1914012f063f004bc1804012f07d1004bc1854012f08bb004bc0464012f027b004bc0f54012f0171004bc0e4c012f0181004bc15a4012f033d004bc045c012f0045031d4021e0c26008783008021e0f9e008782f58021e10b2008783068021e05420087803d8021e00fe008782f68021e0afa0087812e8021e0c72008780818021e10a2008783258021e0c8a0087831f8021e0fa2008783e68021e0f92008782c98021e0652008781638021e00aa0087830a8021e11760087808c8021e07aa008782058021e02e2008781c98021e0c66008780c08021e0ad20087819e8021e04f60087808b8021e008a063a802ac180400ab07cf002ac17ac00ab0613002ac216400ab060d002ac0a8400ab007b002ac01bc00ab0583002ac200400ab0407002ac0eac00ab03b7002ac0ecc00ab0393002ac0d7400ab0841002ac0b3c00ab0375002ac22fc00ab07bb002ac1e5400ab0311002ac128400ab0459002ac16040fe90043803d8010e1016004384028010e0c5e00438021801560756005581db8148a0087062f0021c01ec008706130021c18040087080b0021c2014008708010021c1f44008708bb0021c0f540087040b0021c06bc008703930021c0d44008705230021c16741181) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5730016c15c4005b07cf0016c00ec005b08ed0016c17ac005b08590016c01ec005b059b0016c16dc005b08610016c16a4005b05ab0016c0cd4005b062b0016c0974005b06390016c040c005b08510016c192c005b06450016c18fc005b07c90016c0cf4005b033f0016c0e2c005b03550016c0d44005b03530016c21ec005b063b0016c22fc005b07110016c136c005b08450016c1374005b06330016c189c005b00550016c169c005b009d0016c00b400bb05ed002ec0c7c00bb0319049e400b60c4e002d8319800b60aca002d8109800b6005a005d80228017600ba0086804ec2024013b0805004ec162c013b01d3004ec10c40c41005d8319801760bda005d80ae801760c5a005d83a0801760382005d81548017600ca005d803380176053a005d814d8017600ba009d81408050a010f06270043c00b4010f08090043c2014010f01b10043c06cc010f06210043c1604086500558388801560c02005583e8801561016005582dd801560066005582d88015601de005582d78015611760055830a801560c3e005582b98015608420055820e8015607d2005581e8801560ace0055819280156063e005583188015605ba00558314801560bda0055815f8015605c2005581038015603aa005580168015602ba00558022801560c4a005580338015603fa005581128086a0077060d001dc1804007707d1001dc00cc0077061f001dc202c007705bb001dc16c4007700ef001dc16bc007708b1001dc15cc0077) (ReplayFast.packedGroup 1 0x16c202c005b05bb0016c00cc005b05b10016c03bc005b05ad0016c16bc005b06150016c041c005b06010016c1f44005b08bb0016c1834005b061f0016c22c4005b))))
def a12 : List (Nat × Nat) := [(22,0x1aa0b6057829c062028), (25,0x354082031), (29,0xf106a82bc062028), (33,0x3b81d00c105f02dc1600af054823c108028), (67,0x29c0e806a833811006e02f014003e007), (75,0x3c41de0d505f02ec1600af0530238050010), (78,0x1d00d504401c40a204f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x270010c15ac004306010010c1f44004300330010c187c0043080b0010c16ec004305b10010c03bc004305af0010c22c4004305710010c16b4004305730010c200c004307cf0010c1f34004307c90010c1854004308bb0010c041c004303650010c0084009b03e50026c17ac009b08590026c0204009b03970026c20dc009b08bf0026c0d34009b08430026c1e94009b03e10026c21dc009b031f0026c108c009b041f0026c0f2c07910049800780126005a00498048801260c22004982b5801260c02004983e88012600660049830f801261016004982dd801260b6200498077801260b5e00498458801260ae2004982b980126101200498402801261002004983e7801260f92004982da801260b6e00498080801260bd60049842c8012601020049826b801260542004982748012609e2004982798012609da004983c980126093e0049818980126066e0049816f8012606f2004981be8012610f6004981cb801260842004981a3801260aee004981e48012611aa004982cf8149a001f002d0007c0244001f06110007c15ac001f06010007c1f44001f00330007c187c001f080b0007c16ec001f05b10007c03bc001f05af0007c22c4001f05710007c15cc001f08090007c201c001f08030007c1f3c001f07c90007c1564001f005d0007c003c009300810024c15a4009307af0024c20dc0093038b0024c21ec009302d90024c0b5c0093034d0024c1c44009302df0024c157c009302db0024c21a4009303110024c0c7c009300170024c0b74009305850024c2114009308bf0024c009c009308610024c16d4009305b70024c1364009304e90024c1ffc00930587021f4009e0b520027819b816aa002f0803000bc1f34002f056303ee4003e005a000f82b58003e00ba000f80488003e0c22000f83008003e0fa2000f80198003e0c3e000f84058003e0b76000f82d88003e01de000f82d78003e1162000f82b88003e0ae6000f84398003e06ca000f845d8003e04fa000f84058003e0b76000f80198003e0b62000f80778003e0ae6000f83008003e0fa2000f830f8003e0b5e000f84588003e005a000f82b58003e00ba000f84398003e0122000f83088003e06ca000f830c8003e11fe000f83e78003e06ce000f843d8003e0e1e000f845d8003e04ba000f831c8003e0c7a000f80818003e10a2000f83258003e0c8e000f83208003e0ada000f82ac8003e006a000f83168003e0bfa000f84018003e1002000f83a08003e0b36000f802a8003e108e000f82f68003e0266000f802b8003e014a000f84308003e0b52000f82d58003e0146000f819b8003e06f2000f81bd8003e0542000f845f8003e0c56000f84768003e09c6000f82708003e1066000f82f58003e0c4e000f80278003e0c66000f81dd8003e05a2000f80138003e052e000f81098003e02ae000f81e18003e0c42000f83128003e0c5e000f80e98003e033a000f801b8003e037a000f80e08003e038e000f80078005e00ca001780348005e11ce0017800b801260092004d83a180136009a02548052c17b4014b002d0052c0244014b06110052c0d94014b06190052c1f3c014b025d0052c18e4014b063d0052c040c014b08510052c192c014b06470052c0d9c014b06410052c015c014b059b0052c1804014b07d10052c202c014b05bb0052c00cc014b05b10052c03bc014b05af0052c22ec014b061f0052c15cc014b08090052c201c014b05b50052c16dc014b026d0052c135c014b04d90052c0a84014b04e90052c13c4014b04ed0052c18cc014b06270052c1e4c014b049f0052c084c014b01570052c009c014b03770052c2514014b09470052c18c4014b05670052c0a3c014b00690052c0a8c05390091807a80246012200a582da802960b520860802ac15cc00ab0601002ac1f4400ab0033002ac187c00ab080b002ac16ec00ab05b1002ac03bc00ab05af002ac22c400ab002d002ac15ac00ab005d002ac21cc00ab07cf002ac0154014b036f0052c0f6c014b08690052c0084014b087b0052c17ac014b07ad0052c0c7c1105005d82ac801760c02005d83e7801760f92005d842c801760f5602d8802ac159400ab0559002ac00b400ab056b002ac180400ab07d1002ac00cc00ab061f002ac202c00ab05bb002ac16c400ab00ef002ac16bc00ab08b1002ac15cc00ab0803002ac200400ab07cf002ac1f3400ab07c9002ac21cc00ab0055002ec17ac00bb02d9002ec23b400bb07a5002ec1eb400bb04d7002ec136400bb086f002ec00ec00bb031b002ec0c8c00bb05910245401560ab200558016801560ad600558300801560fa200558019801560c3e00558405801560b76005582d88015601de005582d7801561162005582b9801560f9e005583e4801560abe0055818f801560076005583d2801560f760055816b8015605b60310801dc180400770803001dc1f3c007707cd001dc21ec0077086f001dc1eb41105002d8300800b60fa2002d8019800b60c3e002d8405800b60b76002d82d8800b601de002d82d7800b61162002d82b8800b60ae6002d8400800b60f9e002d83e6800b60c1a002d801d800b60b6e002d8476800b610c2002d82f5800b60b52002d82d5800b610b2002d8199800b6066a002d803d800b60c22002d805d800b6005a005582ba8015610d2005581df8015606760055843980156108e0055845f801561056005584198015606ba005581dd8015602660055818f8015608460055820e8015607e603f08016c00ec005b05b70016c2184005b05a90016c1834005b05ab0016c0ccc005b06110016c02f4005b06010016c1f44005b00330016c187c005b080b0016c16ec005b05b10016c03bc005b05af0016c22c4005b05730016c15c4005b07cf0016c23b4005b05eb0016c2164005b007b0016c0cd4005b08010016c1f34005b07c90016c22ec005b002d002ac21cc00ab0371002ac0dbc00ab08bf002ac21ec00ab0835002ac1c3c00ab02cf002ac0b2c00ab0561002ac1f5400ab031f002ac0c3c00ab0317002ac0bbc05d1) (ReplayFast.packedGroup 3 0x2d0005c0244001706110005c0124001708610005c009c001706010005c1f44001700330005c187c0017080b0005c16ec001705b10005c03bc001705af0005c22c4001708ed0005c0a84001500218405800860b7600218019800860b6200218077800860042004d843480136005a004d8048801360c22004d80248013610c2004d801380136001e004d8300801360fa2004d830f801360b5e004d8458801360ae2004d82b9801360f9e004d804080136072e004d815080136106e004d81a38013611da004d845f8013610f6004d82f580136108a004d83888013605be004d816e80136062e004d818f8005a0043002d0010c0124004308610010c16a40043009f0010c026c004300910010c18440043))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb84588002e005a000b80488002e0c22000b80078002e0092000b84308002e0b56000b80138002e0016002182f58008610b200218040800860042004d815080136108e004d81b38013606f2004d81bd80136117e004d818b801360626004d8271801361056004d841a80136064a004d82c580136009e004d814b8013608d6004d82c1810ca0017) (ReplayFast.packedGroup 1 0x2e1016000b82dd8002e0066000b82d88002e01de000b82d78002e0c3e000b82b98002e0c02000b84048002e100a000b84018002e0fa2000b83e78002e0ae2))))
def a13 : List (Nat × Nat) := [(5,0x35415e031), (11,0x6a82e813c09b), (19,0x6941ca0ad), (29,0x6a82f81740a004f8238114089), (46,0xd505782a011e089), (72,0xc405a029)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb8179802ee0876044e805cc00cc0173061f005cc003c01730573005cc002c01730613005cc03a4017305eb005cc028c01730049005cc202c017305bb005cc22440173050f005cc15540173062f005cc152401730633005cc16a4017305ab005cc0ccc0173060d005cc0284017305a7005cc14440173002d005cc18a4017300b3005cc07f401730065005cc168c0173056f005cc180401730809005cc201401730803005cc1f3c01730627005cc096c017301cb005cc081c01730055005cc160c017304a5005cc22fc017300a5005cc1e5c01730435005cc0b440173087b005cc0db401730383005cc0f9401730417005cc186401730311005cc0a3c017307c1005cc232c096d00a384048028e100e00a383128028e05ce00a3825f8028e08c6043e8024c01940093000b0024c184c009300490051c028c017300eb005cc0284017305b5005cc16a410c100a380328028e009200a382ac8028e001600a383098028e01d200a382f58028e006600a3830f8028e001e00a380168028e0c5200a380598028e03fa00a383008028e013600a383138028e039600a380568028e0c6600a3815a8028e040e00a382cd8028e0ae600a383168028e0bfa00a383a08028e0c1a00a380378028e014600b98199802e60b5200b98430802e60b6a00b98456802e609e600b9805a802e6062600b98186802e60aba00b982b3802e6006e00b981168086a016b0587005ac189c016b07cf005ac0974016b0639005ac18f4016b0103005ac2144016b064b005ac191c016b062d005ac17f4016b0741005ac156c016b02df005ac1904016b0029005ac0674016b0037005ac0724034900a383068028e001e00a382b78028e101600a382dd8028e006600a382d88028e01de00a382d78028e0c3e00a382b98028e0c0200a383e88028e0b5600a384308028e0b6a00a382748028e09da00a381af8028e111600a3841b8028e075a00a3845f8028e117600a384238028e07ca03868032c003c00cb026b0032c16d400cb08610032c16a400cb05ab0032c028c00cb03330306401260c020049800780126015a00498319801260016004983098012601d2004982f58012600660049830f80126005a004983148012601660049815a8012601360049831380126040e004982cd801261016004984028012600ca004982778012608ce004982758012600aa0049831780126009200b584198149a0167080b0059c201c016706310059c12f4016703ef0059c15440a6100ad8264802b6099e08be8032c003c00cb00330032c187c00cb080b0032c201400cb00650056c18bc015b05550056c0124015b082b0056c20cc0a4d00498019801260c3e00498007801260c5e004982aa801260b4a00498405801260b76004982d88012601de004982d780126100a0049840080126009200ad8293802b60a3e00ad82ce802b6076208c08024c18040093000f0024c026c009306270024c002c009306130024c03a4009305eb0024c00cc0093061f0024c00b4009306290024c081c009301fd0024c072c0093059b0024c17f40093066d0024c23ac009306c90024c1b0c009306bf0024c1adc009308550024c1acc009306ad0024c1a94009307d10024c202c009305bb0024c16c4009300ef0024c00d4009306950024c1a740093068d0024c1a140093067d0024c19cc009306690024c1f3c0093025d0024c18e40093063d0024c190c009306490024c213c0093062d0024c233c0093087d0024c1bf40093086d0024c1b8c009306f70024c200c009308010024c1f34009307c90024c12c4009304ed0024c12bc0093060d0024c16d4009306210024c0124015b08610056c07ac015b01f10056c16a4015b05ab0056c1b3c015b064d0056c0214015b06530056c1b94015b065b0056c1984015b06670056c195c015b06710056c19ec015b06830056c1a24015b06990056c1a84015b06ab0056c1ac4015b08530056c1ad4015b06bb0056c1b04015b06c70056c1b4c015b06db0056c1b7c015b06e10056c1b64015b06e90056c066c015b028d0056c1bc4015b06eb0056c061c015b01b90056c07dc015b022d0056c07d4015b074f010d401960c020065800780196013600658313801960016006583098019601d2006582f58019600660065830f80196005a0065831480196040e006582d28019603fa006580e5801960b36006582b7801960ae6006583e78019604ba0065831c80196020600658428801960c9600658322801960c7e00658316801960bfa0065840480196100a006583a08019600ca00ad802a802b609ce00ad8415802b609da00ad82c1802b6096600ad845f802b60b6a00ad8306802b60f2e00ad8423802b610c200ad82d4802b60b5600ad8042802b6014a00ad821a802b605a200ad843d802b60c7600ad816f802b6005e00ad81c1802b607ca00ad830c802b602aa00ad8147802b6053a00ad8154802b6036600ad80da802b6031600ad80c6802b6033600ad83c8802b60466076a8052c189c014b000b0052c184c014b00e90052c17ac014b00330052c187c014b000f0052c00b4014b06290052c15cc014b01030052c2144014b064b0052c1f3c014b025d0052c18e4014b08010052c1604014b042d0052c1fc4014b070f0052c1ed4014b08870052c0c3c014b00290052c159c014b01b30052c08b40435009b82658026e09a208be8032c166c00cb06290032c202400cb08050032c200400cb06270032c081c00cb00550032c160c00cb085d0032c10c400cb05810032c1ec400cb083503f8401560c52005583108015603de00488026c2024009b08070026c1894009b02e7021f401260c5200498313801260c42004980e880126020600498428801260c96004983e78012604ba0049831c801260c5a004982fe801260e82004980fe8012604420049811480126045a004980c880126006e004980c480126005208868016c155c11c50021810380086039601b48007c002c001f06130007c16dc001f062b0007c2184001f00eb0007c16a4001f05ab0007c0ccc0c19) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc382c48030e006600c3830f8030e001e00c380168030e0ae600c384018030e100200c382278030e089a00c382c08030e0b2200c383f98030e090e00c384178030e0a920514805cc002c01730613005cc03a4017305eb005cc003c017300a3005cc012401730587005cc00cc0173061f005cc00b401730629005cc15bc01730573005cc202c017305bb005cc200c01730801005cc22440173050f005cc152401730633005cc02e4018705890061c02f4018703110061c0c7c018704170061c17b4018703830061c02fc0187020b0061c121c089900bf82c2802fe0f8600bf842681fea017b0601005ec1f3c017b02f5005ec0bcc10f500bb82c4802ee0c0200bb83e7802ee05a200bb8216802ee10f6) (ReplayFast.packedGroup 2 0x187000f0061c002c018706130061c03a4018705eb0061c01bc018705830061c15bc018700330061c187c018705730061c1804018707cf0061c02f4018703130061c0c44018702cf0061c0c7c0187087b0061c030c018f07c30063c0e14018f03830063c0d6c018f0417028a4030e001600c383098030e01d200c382f58030e017a))))
def a14 : List (Nat × Nat) := [(7,0x78035415a031), (16,0x14e06701fc0dc061027813409400e), (22,0xf10708354182091), (36,0x1de0e406a82b409a031), (38,0x1d80d506802b412204c), (42,0xe006a833819008003e81e40dc06802f013405e008), (50,0x6a82b40d2031), (77,0xf1077839019e0a2), (81,0xf106a82b412204c), (82,0x1d20e606a834019c0c906382b410006e02f01700a0031), (86,0xff07883bc1c80a2), (89,0xf106a830415a07c), (90,0xd506702b412208d03701b00bc05c028013409202f), (92,0xd283b01c80d506802b4118031), (93,0xee07583a41aa0d00678324122089), (94,0x6a833c12208f), (95,0x6d03301960ab), (97,0xee07603541a00cf05682a4118031)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1030015c21440057064b0015c19140057063f0015c1804005700b90015c12e4005708bf0015c0214005700bd0015c0c4c005703110015c15640057031f0015c17b4005700990015c0b3c0057063b0015c00ac008b07cf0022c0974008b06390022c040c008b08510022c192c008b06450022c18fc008b063b0022c002c008b06130022c03a4008b05eb0022c00cc008b061f0022c0c7c008b05ed0022c159c008b00bd0022c1624008b000f0022c00b4008b06290022c202c008b05bb0022c16c4008b00ef0022c16bc008b06010022c1f44008b00cd0022c112c008b05810022c20e4008b00450033c082c00cf06330033c152400cf05390033c030c00cf03fb045d401160f9e0045812e801160c72004580818011610a200458325801160c8a0045831f801160c7600458005801160c2600458074801160bd600458019801160c3e0045800780116005a00458314801160146004580378011603b60045825380116063e004582f6801160ace004580598011603fa00458405801160b76004582d88011601de004582b9801161002004583e48011600020045830a8011610d20045846f8011601860045830c801160afa00458209801160c6600458147801160a1a0045815a8011604ca0045810d801160556029c8000c0254000300450000c0564000300010033c01c400cd00cd8005803360c2600cd8074803360bd600cd8019803360c3e00cd800780336005a00cd831480336014600cd80378033603b600cd8253803360bda00cd80598033603fa00cd82b980336100600cd8400803360b2200cd8243803360a9200cd82868033604da00cd810d80336044a00cd8061803360c2a00cd80228033602b200668061c2004018707c90061c10040187051b046f402660ab2009982c480266101200998402802661006009983e7802660f920099804c8030e089e00c382c28030e0ff600c383d28030e05ae00c382528217201330559004cc1f3c013307c9004cc109c0133042b016b402160016008583098021601d2008582f58021600660085830f80216001e00858016802160c52008582b9802160c4e0085804c8021606260085818880216063e008582f68021600620085810480216010a00c38061818320133000b004cc184c013300e9004cc17ac0133000f004cc028c01330033004cc187c0133002d004cc18a401330627004cc072c01330795004cc02cc013301fd004cc15cc0133055d004cc0264019b05670066c0c7c019b00c70066c0214019b060d0066c01bc019b04a70066c1434019b026d0066c09940195008583ca802160ace00858005802160c2600858074802160bd600858019802160c3e0085818f80216018e0085831380216001e00858016802160c52008582f680216041200858051802160396008580598021603fa00858032802161016008582dd802160b6200858077802160b5a008582b9802160c5a008582fe8021601d6008582da8021610c2008582d4802160b560085804280336013e00cd8050803360a1a00cd825180336105a00cd8252803360c5e00cd831080336057a00cd80658033603de00cd810d8033604ae00cd80678033604b600cd811280336045200cd8145803360f2200cd80338033611ce00cd814380336050a00cd808a80a0a018f06270063c002c018f06130063c03a4018f05eb0063c00cc018f061f0063c003c018f002d0063c18a4018f05ed0063c0824018f00a30063c072c018f00b30063c07f4018f062d0063c17f4018f07410063c169c018f05490063c086c018f06330063c0894018f022d0063c057c018f025b0063c019c018f00690063c00dc018f01b30063c094410c9009982ae802660016009983098026601d2009982f580266001e009980518026600660099830f80266005a00998314802660c4e009980e5802661016009982dd802660b6200998077802660b5a009982b9802660f9e0099812e802660c72009980818026610a200998325802660c8a0099831f802660c020099840480266100a009983e480266029a009981868026610f60099831d802660ab2009983df8026605e2009983de802660bda00998104802660186009983068026605ae0099807580266013200c782c18031e094a00c782da8031e0a1a00c7821b8031e10c200c782d38031e0a9200c782c08031e0b5600c783198031e06fe00c780af8031e04b600c780d98031e037600c780e28031e055200c780008031e01a200c7814e8031e008a00c782d08031e025e00c7830a8031e0c3200c781fa80f82018705590061c003c0187000b0061c184c018700e90061c17ac018704a70061c0b54018700c30063c16d4018f08610063c16a4018f033302d54030e001600c383098030e01d200c382f58030e001e00c380518030e00ca00c380198030e0c3e00c380598030e005a00c384058030e100a00c381368030e04ca00c3827e8030e00aa00c383178030e078e051e805cc002c01730613005cc03a4017305eb005cc003c017300a3005cc012401730033005cc187c0173002d005cc18a4017300b3005cc07f401730065005cc15bc01730573005cc1804017307cf005cc02e4018708610061c16d40187026d0061c09940187026f0061c03ac0187060d0061c01bc018705830061c030c018f06270063c031c019b055d0066c032c019b014d0066c0c34019b087b0066c1564019b07bf0066c0bc4019b03850066c17b4019b035b0066c0824019b05150066c0154019b055503174032e0c4e00cb83148032e0c5a00cb82fe8032e0e8200cb82b38032e063e00cb82f68032e041200cb810d8032e045a00368063c189c018f000f0063c002c018f06130063c03a4018f05eb0063c01bc018f00330063c187c018f002d0063c18a4018f00b30063c028c018f01fd0063c15cc018f07cf0063c0974018f06390063c040c018f08510063c192c018f06450063c18fc018f03130063c0c44018f02cf0063c159c018f031f0063c18ec018f05ed0063c00bc018f01890063c0824018f01b30063c08b40435) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x45843d801160e2200458185801160602004582ac801160b160045805180116009200458019801160c3e00458016801160c52004580598011603fa004582b7801160bfa004583368011611d600458364801160d860045835f801160d6e0045842a801160d6600458356801160d4a004583e8801161016004582dd801160b620045807780116006a0045834a801160d3a00458346801160d0a0045833e801160ce600458334801160ae6004582f68011604120045803380116000200458022801c60c2a0071845f801c610d20071825c801c606da0071800b801c6070a0071816e801c60666007182c2801c60b52007180db801c610c200718116801c60b6a007181368086a00cf07cf0033c097400cf06390033c18f400cf06430033c192400cf084f0033c1f3400cf07c90033c01d400cf00770033c195c00cf064d0033c19840ca50045800780116094e004583ca801160c4e00458005801160c2600458074801160bd600458019801160c3e00458016801160c52004582f6801160412004583e78011604ba0045831c80116020600458428801160c9600458322801160c7e0045831d80116005e00458405801160b76004582d88011601de004582d7801160ae60045800080116018e0045830a80116077e004581a180116083a004581db812820057000b0015c184c005700e90015c17ac0057000f0015c028c005700490015c161c005700330015c187c005705730015c1f3c0057025d0015c18e40057) (ReplayFast.packedGroup 2 0xbe1002002f8007800be0016002f8309800be01d2002f82f5800be0056002f8233800be08b2002f8167800be0c42002f8313800be0f9e002f812e800be0c72002f8081800be10a2002f8325800be0c8a002f831f800be0c76002f80c4800be0fea002f8017801160c02))))
def a15 : List (Nat × Nat) := [(0,0x27810c05e02300dc05e02000f8038010007), (21,0x1c80d506802b4118031), (23,0x72035415a0a904f0230112031), (51,0x5a806a818404201f), (76,0x3c41dc0ea07383541a00cf06602a011c089), (97,0x7f83c41ce0d506082dc15209e), (101,0xe006a83381820a104882000dc05c028013409200e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x718007801c6014600718024801c61016007182dd801c60066007182d8801c601de007182d7801c60c3e007182b9801c60c02007183e8801c60a9200718017801c6006200718075801c60c1a00718038801d60702007581be801d60a2a007581ac801d6084200758200801d607f608ba8038c002c00e306130038c03a400e305eb0038c180400e307cf0038c00ac00e302df0038c21ec00e305730038c003c00e300a30038c012400e300330038c187c00e305490038c00bc00e300310038c03ac00e3060d0038c0b3c00e3056f0038c202c00e305bb0038c16c400e300ef0038c16bc00e307d10038c011400e305150038c129c00e308bf0038c01c400eb0363003ac0efc00eb08bb003ac0f9400eb036b01c3401c6001e00718019801c60c3e007182a4801c61016007182dd801c60b6200718077801c60b5e007182b9801c60c02007183e8801c60682007181ab801c61176007181f2801c607f604208022c12e4008b04f90022c22fc008b034501af400c60b6a00318287800c610c2003181c0816aa005f000b0017c184c005f00e90017c17ac005f00330017c187c005f05730017c00c4005f03090017c107c005f00710017c0df4005f060d0017c16ac005f00eb0017c16d410c1002b8005800ae0c26002b8074800ae0bd6002b8007800ae0146002b8024800ae00ca002b8019800ae0c3e002b8059800ae0b46002b8016800ae1016002b82dd800ae0b62002b8077800ae0b5e002b82b9800ae0c02002b8401800ae0fa2002b8015800be08b2002f8233800be005e004583068011601d6004582da8011610c2004582d4801160b560045805080116008a0075804a801d600620075820e801d6083e007581f2801d606fe0075845d801d60a26007581e1801d607620075825a801d60c5e00758412801d600aa00758319801d60a7e007582d08232200ab0629002ac0af400ab0627002ac081c00ab025b002a400c6001e00318005800c60c2600318074800c60bd600318233800c60c420031822c800c60c4e003182c5800c600660031830f800c6005a00318314800c6016600318051800c603fa00318300800c60bfa00318336800c611d600318364800c60d860031835f800c60d6e0031842a800c60d6600318356800c60d4a003183e8800c61016003182dd800c60b6200318077800c6006a0031834a800c60d3a00318346800c60d0a0031833e800c60ce600318334800c60b5e00318316800c60e820031803a800c61176003181fd800c607f200318319800c60bda0031815a800c6040e0031812d800c60062009f80338027e0436009f8116800da012b002b004ac00bc012b060d004ac002c012b0613004ac03ac012b05b5004ac2184012b05a9004ac0284012b0045004ac027c012b000f004ac03a4012b05eb004ac119c012b0621004ac1164012b0627004ac162c012b00a3004ac0124012b0033004ac187c012b002d004ac18a4012b00b3004ac07f4012b0065004ac202c012b05bb004ac16c4012b00ef004ac16bc012b0601004ac200c012b0801004ac1f44012b0567004ac0c7c012b00950063c17b4018f06330063c0824018f04890063c031c019b00750066c0fec117500c783198031e0c5200c7829d8031e0a7200c782ce8031e010a00c783178031e057a00c7803b8031e0516021a8042c1804010b07d10042c145c010b05190042c22fc010b052b045d401de0b3e007780f780a1a005f000f0017c002c005f06130017c03a4005f05eb0017c00ac005f04670017c1884005f04590017c189c005f058b0017c00cc005f061f0017c00b4005f06290017c02cc005f00a30017c07f4005f002f003bc01dc010b00850063c0c7c018f05ed0063c00c4018f00b90063c2184018f05b50063c09b4018f02650065402e60b5200b98199816aa012b000b004ac184c012b00e9004ac17ac012b000f004ac1164012b0627004ac00cc012b061f004ac0c7c012b05ed004ac00c4012b0467004ac1884012b058b004ac00b4012b0629004ac02cc012b00a3004ac07f4012b02b5004ac096c019500858313802160016008583098021601d2008582f58021600660085830f80216001e00858016802160c5200858059802160146008580fe802160ae600858316802160bfa008583a080216062e008582ae8021600e2008582d3802160a92008582aa802160c660085831780216040e0085812d8021603de0085801b80216045a0220803bc003c00ef056f003bc202c00ef05bb003bc00cc00ef05b1003bc03bc00ef05af003bc187c00ef0573003bc180400ef07d1003bc01d400ef08bb003bc0f5400ef03e5003bc0e2400ef0383003bc0ccc00ef04ff003bc16a400ef05b50430401d60afa00758005801d60c2600758074801d60bd600758007801d608b200758313801d60b1600758019801d60c3e00758016801d60c5200758059801d60146007580fe801d60c02007582fe801d60cda00758475801d60d9200758361801d60d7e0075835b801d610aa00758359801d60d5a00758352801d60fa200758405801d60b76007582d8801d601de0075801a801d60d2a0075834e801d60d1a00758342801d60cfa00758339801d60cd200758434801d607fe00758200801d60c32007582f6801d60c6600758104801d600ce0075815a801d604b600758147801d604360075815580a72005f002b0017c002c005f06130017c03a4005f05eb0017c202c005f05bb0017c00cc005f05b10017c03bc005f05af0017c187c005f06010017c1f44005f05590017c0c2c005f002f003ac011400eb0071003ac0fe400eb03ff045d401c61016007182dd801c60066007182d8801c601de007182d7801c60c3e007182b9801c60c02007183e8801c6083a0071820f801c6077e007181f2822ea008b000b0022c184c008b00e90022c17ac008b000f0022c1164008b06270022c119c008b00a30022c0194008b00330022c187c008b00b30022c00b4008b06290022c169c008b05490022c1554008b06330022c18bc008b02070022c096c00a9) (ReplayFast.packedGroup 3 0x25845f8009601720025843080096115a002580518009603b6002580598009600e20025831980096056a002583e78009604ba0025831c800960c7a002580818009610a200258325800960c8e002580158009605be00258320800960ab6002580248009603fa00258405800960b76002582d88009601de002582d7800960ae6002583e88009600ea0025830c800961176002580aa80096128e002582b380096063e0025810b800960bda00258112800960416002580128015e00ae0068803ac1e5c00eb0587003ac15bc00eb036b003ac0e1c00eb0359003ac106c00eb0421003ac159c00eb03d9003ac085c00eb04b7003ac08ac00eb058500d2401c6005600718005801c60c2600718074801c60bd6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x87b002bc183400af02cf002bc202c00af05bb002bc00cc00af05b1002bc03bc00af05af002bc187c00af0573002bc1f4400af03e5002bc0df400af08bb002bc0efc00af034101b1400960016002583098009601d2002582f58009600660025830f80096001e00258016800960c5200258037800960962002583178009603de0025830080096094e) (ReplayFast.packedGroup 0 0x2bc002c00af0613002bc03a400af05eb002bc180400af07cf002bc0b7c00af))))
def a16 : List (Nat × Nat) := [(18,0x10007603a41c80d505e02b4152031), (21,0xe406a82b4118031), (23,0x2000d506882b411a031), (24,0x8003c41dc0d005802b411a070), (34,0x7883b41c80b005682a41480a2044021c0e2028), (42,0x3801aa0ce06401fc0fa079034013405e008), (43,0x1aa0bd0568234062028), (56,0xff072035415a031), (59,0xbc02000f20760340184092038), (66,0x3fc1f60f907b83901aa0b3), (92,0x69415a0a9)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2d1002bc0c3c00af07b5021a401160ae600458005801160c26004580128011601d600458074801160bd60045800780116014600458024801160056004582da8011610c2004582d580116070200458288801160b52004580508011600660045830f801160062004582aa801160ad60045805980116005a004583148011600e20045831980116056a00458300801160f9e0045816f8011610f6004580fe8011600ca0045840480116100a004584018011610020045818f8011605fe00458181801160bda0045810580116090e004580228015e0b06005782528015e086a005782148015e0c4e005780e58015e04b600a48022c18bc008b00550022c12d4008b05890022c20bc089500258038800960c6600258300800960f9e00258005800960c2600258074800960bd6002580158009605be0025843d80096001e0025805180096009200258019800960c3e00258016800960c52002580598009603fa002582b980096100600258400800960c1a00258037800960172002581678009610c2002582da80096115a0025813280096008a002580128015e0a060057802b801a60b120069805e801a611360069818f801a60832006982f6801a606ba00698105801a60f6e006982438112a00af01db002bc189c00af0207005a40116017200458430801160b6a004581c080112004b002b0012c015c004b060d0012c002c004b06130012c03a4004b05eb0012c003c004b00a30012c0124004b05730012c00940a29) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6330012c0ad4004b00250014c162c005304590014c119c0053002f0014c189c005306210014c1554005300290022c081c008b025b0022c00dc008b062f0022c08b4008b01ef01104009600e200258319800960c02002583e7800960016002583098009601d2002582f58009600560025816f8009610f60025800780096014600258024800960b0e002580328009600660025830f80096016600258016800960ae600258012801160ad600458075801160b6a004580188011610c2004582aa801160b52004582d5801160c5e004580508011607020045828880116008a0055802b801560b060055802a801a6096a0069805e801a6104a0069804c80c3a00af05eb002bc202400af0805002bc188400af) (ReplayFast.packedGroup 2 0x12c002c004b06130012c03a4004b05eb0012c00cc004b061f0012c003c004b002d0012c18a4004b00b30012c028c004b01fd0012c1f3c004b025d0012c18e4004b063d0012c040c004b08510012c192c004b06470012c18b4004b05fd0012c1d04004b002b0012c0b7c004b06410012c01c4004b))))
def a17 : List (Nat × Nat) := [(18,0x72035415a031), (43,0x3541a00b0050021c090010)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1249 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1249 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1249 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1249 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1249 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1249 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1249 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1249 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1249 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1249 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1249 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1249 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1249 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1249 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1249 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1249 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1249 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1249 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1249 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1249 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1249 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1249 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1249 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1249 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1249 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1249 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1249 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1249 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1249 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1249 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1249 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1249 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1249 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1249 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1249 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1249 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1249 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1249 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1249 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1249 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1249 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1249 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1249 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1249 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1249 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1249 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1249 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1249 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1249 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1249 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1249 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 4, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1249 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3268) : outRef i%2≠0 → outRef i/2<1249 ∧ newAt (outRef i/2)=i := by
  by_cases he0_26 : i<1664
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
    · by_cases he13_19 : i<1216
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
      · by_cases he19_22 : i<1408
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
  · by_cases he26_39 : i<2496
    · by_cases he26_32 : i<2048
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
      · by_cases he32_35 : i<2240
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
    · by_cases he39_45 : i<2880
      · by_cases he39_42 : i<2688
        · by_cases he39_40 : i<2560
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
        · by_cases he42_43 : i<2752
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3268 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3268 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3268 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3268 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3268 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3268 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3268 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3268 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3268 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3268 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3268 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3268 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3268 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3268 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3268 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3268 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3268 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3268 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3268 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 33, newAt (1216+i.val)<3268 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1249) : newAt i<3268 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_10 : i<640
  · by_cases he0_5 : i<320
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
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := newPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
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
  · by_cases he10_15 : i<960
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
        · by_cases he13_14 : i<896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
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
        · by_cases he18_19 : i<1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
