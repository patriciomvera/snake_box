import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0xe9026009842630e8838a0e2447d0e20358087c2200d5843e07d43840f281f40fe83820f20b582d14b1d2b7018b063c18e2d10b1c2b6c156055c1580e78b0b04843a10e6cb1b2b680ed03b80ef2bf80af02c03540d2cafd06e81e70ac01e4078cad906081870618185097821c03940e7 else (if page < 2 then 0x8081fc15c01ff1698201172856e1690bc62ee8ba62da4b4b2c8cae206501932d74ae1056815b057015d2c3caff1608b672d24ae003c40f203d40f4150cb662d6cb482c80adf0b2440d0b342cc0b782e20b942df0b9841f12683fe0af040112082b80ff44c20ffc3d013003ce0988265 else 0x121c48a1844bdf2c4c44c2d80b4e103842410bc5ee10a05e81a245eb1a8468510b85ed1ab86871a7c405102c5d5101c5d110245d31a4c3d20f5c5ae0e3039115e438e15d4b272b983152f70b422c48b022f20ba82db0b4c2c98ae5175c2d50b502be0afc5aa18a05a82d0423115d0609)) else (if page < 5 then (if page < 4 then 0x1dcc7711dd0770066c19a1d4c7511d407a91e9c7a61d387a405907cc1f207c71e7079b1e6812703e877b1de07771d0c7421d040b4143c514145451619746c41b14c113040c0c2fdcbd52f30bc02eb8b732d8cb512cb0aeb13904e313884e113304d8136c4c6132462f2efc490123c48e else 0x20f0957256481e20608f9206c91e207492f23dc91c0fb83ef0fcc3f10ef43c30f043c01f607d71f647d524403960e5c7b924447b724387b40dd437b0dd83781e20785239c3481d8c762237475f23703170c608c923188c50b602a30a982a509c8864217423220ac1d307541d9075c1d6) else (if page < 6 then 0x1488525260452726648a6251097f26984e513a84e6224489325d088f225093622349762240932264089224d0973133c4d021e892321e4966248087d21e098e21f0921259098d12d84ba12e495d21ac914256c495213c901213896223f097121448fe258097711cc47411d895a20f48eb else 0x249c92c282c92924a8a091a389042424906241c6711960655195065328cc63618d08862204a072210a442814625216c85627a885928c09e820a88242798827280c8292838a0117145bf17085c116747bf1ef87bd1eec9f0159c5621d9889e1418509142050714a051d148452414a451e))) else (if page < 10 then (if page < 8 then 0x163855313d04de13284a4122c43010303d80ea83920d7c2f10b2026b08ac20326c49b529689b6296c9b7297071d1c647181c3c70e1c3499426586fa1be46f725e8a3625e496b29989411b186ce1b2c6d11b306d31b3c6c91b346d41b406d21a9893a2500a1824f0a1429b893e2858a7b else (if page < 9 then 0x3168cce19c8c5733286633320cc7314ccc533106263144cc1181cc4e17c4cbc32e4cb632c0cad32a8091024008f023808d029008201f807b01e407001ac000016805602800390064513110cc122a1c6c126c050e25484350c687271c7c7071bc06b21a9068d198464918f862317bc5d6 else 0x1cac87b21408471ee87aa1ea07a51e8079d1e6475b1d507521d3c7471d107401d2c3a60ea435b1a6067c19bc2f609a8267162826918ac58909a0629162062708a8227153c22908a060a153460818c4613048c11e02b408601a803100c007a01500160050092014c015004ccd5317c68f)) else (if page < 12 then (if page < 11 then 0x289c5bc1d287550de42c718106c20bdc76d22587e431987281e587e50760ccb06549751cbcc131ab49bb1ca872932cc91727fc91823bc8f227788d9298ca6027eca4527e8a43276ca342768a312764a2f15f452f2358956234c87f1f507d321d47d121887d021507841e0c84a1e04830 else 0x13804702600a50b3c09401f404824b403d0104642021404616cc07716f408000e00730aa402400cc02b00f8021027409e0aa002601b80742268065017002800bc06700a40a2021c02012040630078a100b680550160025087809c225c9a51cb04841b588b628988b510c88b4284489f) else (if page < 13 then 0x26409f020c02c023006200b405b022002300b802a0124017141405f26600a30110075019806012d44b41e60035022c03a2690097141003b0a9c2a1015c04201c895100d806101b005d01bc05e019006d013c09a01a408402040520060050014407100d007c01fc093025403c111404c else 0x336c04d012805902280a101a009600fc089))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x32fccbf00f0cbf32fccbf32fccbf32fccbf32fccbf32fc16f32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf00accbf32fc05b32fccbf011805f006005a00c808832fc04d0070cbf006401a017805d32fc05532fccbf005c07d32fc001013c02d0208068007408a0170071 else (if page < 2 then 0x32fccbf32fc05432fccbf32fccbf32fccbf01f805232fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf0114cbf32fccbf32fccbf00eccbf32fccbf32fccbf01b0cbf32fccbf32fccbf32fccbf32fccbf32fc07300e4cbf32fccbf32fccbf32fccbf else 0x32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fc06f32fccbf32fccbf32fccbf32fccbf32fc05332fccbf32fccbf32fccbf32fccbf32fc03a32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf01d0cbf32fccbf32fccbf00dccbf32fccbf32fccbf32fccbf)) else (if page < 5 then (if page < 4 then 0x32fccbf0224cbf230818332fccbf32fccbf0204cbf32fc08032fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf00b806e32fccbf32fccbf32fc03632fc058 else 0x32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fc72401a4cbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf) else (if page < 6 then 0x32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf else 0x32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf))) else (if page < 10 then (if page < 8 then 0x32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf1fe4cbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf else (if page < 9 then 0x32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf else 0x32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf)) else (if page < 12 then (if page < 11 then 0x32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf else 0x32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf) else (if page < 13 then 0x32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf32fccbf else 0x32fccbf32fccbf32fccbf32fccbf32fccbf))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 7 then (if page < 3 then (if page < 1 then (0x3d80ec06602bec06602b00dfa03b015806fd01d80cc037e80ec06602bf204101c80a7c80e406e029f204101c80de080e406e029ee037019809f7019809c02fc80dc04e017e406e033013d980ec06e033e2041018804788104062029e204101880b7880c405e011e204101880bf880c405e029e203101780b65e12d9784a65e11f9784465c0ae01f00c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003a5a12996847e5a1119602b007803001680a804800c9602b00d803001680a804800c9602b00d803c01800b404800cda03d01680ae5611b9502a80d403a01600ac04400ad603b01780afb01780b40572908fca42232805400e006002901300900112805401a006002901300900112805401a007003001480900112708bc9814c06601b00a004e02200349814c06601b00b804e0220036701b80bc04fb80bc05202790845e400a0030010004201c00c004308104042011c2041010807f0808403e0118202100f80463e1118f027807c02000f806802c00e8f02780bc03e010007c03400e8f02780bc03e010007c02c00e8f02780bc03e00f806802c00eb603b00f806eb80dc03e01788024006002000880380180088802400a00300088038018008,0xe420e140de70dba0d8d0d600d320d040cd60ca80c7a0c4d0c200bf30bc40b960b680b3a0b0c0ade0ab00a820a6c0a560a400a2a09c6096208fe08e808d208bc085807f407900762074c06e806ba068d0677066105fd05990535051f04bb0457042903fc03e603820354032602f802ca02b4025001ec0188012400f600c800640000) else (if page < 2 then (0x3881840a2011e20510248047881840a2049e20510268047881840a204de20510278047881840a204fe205102781278814409e04da785369e149a785069e12fa784a69e11fa784469c0ce03701780a004f025003a9c0ce03701780a004f023003a9a12da68446980cc02e014009a04a0220032980cc036014009a04a0220032980cc036017009a04a0220032980cc03601700a004d02200329611ba5845ed813c09a04ba484be92129a48446900c802c01400920460220022900c803401400920460220022900c803401600a00490230022900c803401600a00490220022b813c092047a084be8212da084a68211fa084468008002080f80780380180082800c0040010407c03c01c00c2800c0040010407c03c0180082800c0040010407c038018008304082031010e08104072021c102080f40430407a039010e0810407e021c102080fc0638204101f80e7f80fc06e02ffe04101f807ff810407e02ffe04101f80de080fc06e01f8203f01b80bff810407e03b8203f01d80bfe810407a02dfa04101e80ee080f407602df603b015806fd80ec06601b,0xcb20c840c560c280bfa0bcc0b9e0b700b420b140afe0ae80ad20abc0aa60a900a7a0a1609b2099c0986092208be085a07f607e007ca079c07860770075a06f60692062e05ca059c05860570055a0544052e04ca04660402039e036f0340031102e302b402850256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (0xfe07702b80dff81e40ee037fe07903b815eea153ba846ee80f403e01e00ea07202a00d2e212db884a6e008003881b80d806802800c3c40e2051018f882040e2031f104081c40a3e207103480c7c40e2069028f882040e2069f103881b40a3e208103881b7c40e206d034f881c40de031f103881bc0a3e208103881bfc40e206f034f881c40de06de206f02780bff81c40de02ffe071037813f881bc0ce02fe206f033813f881bc0d602fe206f035813ff81c40de06be206d02680b7e81c40da02dfa0710368137881a4092029f207103480a7c81c40d2049e206903280a7881a40ca049b2847eca111b203900e806c0340194088024b1854ec6127b1846ec6117b08536c2141b084bec2129b0847ec2111b0038010006102f01700b0050b0038010006102f01700a0020b0038010006102f01600a0020be057027807ef816c09e01ffa06102e8137e81840ba05bc205d02d8136b2127ac03600f006002c81580a8018f206102c8127c81840b2057,0xb700b420b140ae60ad00aba0a560a400a2a09c6099709680939090a08db08ac087d084e081f07f007c1079207630734070606d806aa067c064e062005f205c405960568053a050c04de04b004820454043e042803c403ae03980382036c03560340032a031402fe02e80284022001bc018e01600132010400d600c0005c002e0000))) else (if page < 5 then (if page < 4 then (0x68824411a089a104882341134209104782264411e08d044e702b813c090047822801d9c0ae04f024011e0860076782bc11e087cf04f823c10f5e09f047821f3c15e08f045e7827c11e08baf04f823c1179e091047821f3c12208f045e602b013808d04502100199a0ad04882373413a091046d6827412208dcd04882341175a091046822e7412208d045e502a813408e046022c015900a804c022410c0840046482a4122089c904c824411352099048822724122089043d4824411208799048822410f8c0a604b02381100870034081c40c20418103c81c40830207d0388106040fe071020c081fc0e20618103f81e40e30207f03e81c6fe17dbf85e6fe171bf8586fe14fbf8536fe149bf8506fe12fbf84b6fe129bf847efe111bf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebe03f010007d03d01b00b803cfa07502e80f7e81ec0da03dfe07b02d80eff81f40f603bfe07d03d816ef2149bc03e010007903b01d00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038,0xcef0cc00c910c620c330bdd0b870b580b290afa0acb0a9c0a6d0a3e0a0f09b9098a095b092c08fd08ce089f084907f307c4079507660737070806d906830654062505f605c705980569053a0524050e04f804e204cc04b604a0048a0474045e04480432041c03b8035402f0028c022801fa01cc019e01700142012c00c800640000) else (0xb905b82cc12f7e0b905b82cefc1760b7059f88304162091f105882a4123e20c105882a7c41620ad048f883041620adf105882bc123e20c105882bfc41620af054f882c415e0adbe05802bc1540a604700bbb81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02ebc05802b41540a404600b3b01780b005682a814802cec05e02c015a0aa04600b3b01780b0056829011802ced056829411b7a0ad0528236f415a0ab046d682ac14a08dbf05d82bc157d40ae05602ac14408a0157502e81580ab0510228055d60bb055822fac1760af055dd82bc15608beb05d82b41575e0ad055822ee01600a90530290110028e805c02c01520a605200a3a01600a90530290110028e805c02c01520a604400a3a41520a5044d4829c14a089bf05b82bc14fcc0b6057029c1440860137382bc14e087b7057829c10fce0af054829ebc1520a7043db82bc1520a7e405a02a014a0a20420093901680ac0528288108024e505a82a414bca0ad0548296d415a0a9052f0028413c09c04c0240041bc0a004f826812c08e00f6f02f814009f04d023803dbc0be050027c12c08e00f6e02f014009d04d02300397e0bb04f826eec13e09d04dec02e014009904b02200316e09f04c825ec01400910470230110010d0058024411c08c0440043401600a00488238118010d0058028012208e0440043401600a00488230110010,0x10040fd50fa60f770f480f190eea0ebb0e8c0e5d0e2e0dff0dd00d7a0d240cce0c780c220bcc0b760b200af10ac20a930a640a3509df0989095a092b08fc08cd089e084807f2079c0746071706e806b906630634060505d605a70578052204cc049d046e043f03e90393033d02e702910262023301dd01ae0158010200ac00560000)) else (if page < 6 then (0x6082fc162041c105f82e40830106082fc173820bf05e8106020c105f82f70417e0bd050e082fc17a0b1c105f82f41730107f830417f800bf05d02d815c09e01f7f030017e0ba05b02b807dfc0bf05d02d815c09e01f7f82fc16e09fff05f82ec13ffe0bf05d82defc1760b704fff830417e09fff06082fc15f820bf057827ffc1820bf05be082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb04fe082fc1760afc105f82ec16f800bd05d02d015809c01e7e02f41740b40560270079fa0bd0568277f41820bd056e082f415a09dfd06082f416b820bd05a82b7f417a0bb04ede82ec15a09dfd06082f4177820bd05d82770417a0bb056e082f41760b5c105f82f41777c0bc05d82c815409a01d7d02f81780bb0590268075f40be05e02ec15409a01d7d82fc1760b3bf05d82cc1377e0bb05982aefc17a0bb059fc03001720b605a0260071f20b90548267e41820b9054e082e4152099f906082e416b820b905a82a7e41820b905be082e416e099c105c82dc153820b905b82d7fc1ee0bf05bdf02e016e0b2053025806dec0b805b82c814c09601b7b02f81700b7053025806dee0bf05b82cefc16e0b304bdf82dc1660a7,0xd970d680d390d090cda0caa0c7b0c4c0c1d0bed0b970b410aeb0abc0a8d0a5e0a2f0a0009d109a209730944091508e608b708880859080307ad077e074f072006f106c2069306640635060605d705a80579052304cd04770448041903ea03bb03650336030702d802a9027a024b021c01ed01be018f013900e3008d005e002f0000) else (0x1e20ed06682b7f41e20ed056fe83c41da0cdf1076839415be20ed07582b7c41da0eb066fd03b81d80eb06502a80d5e20e906482a7e41e20e9054f883a41ca0a9f1074839c153ec0ee074039c18c0a60334001c20de06e03601a00608003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a00307f83841be0d7fc07003741b40d404e0173f01ba0da06a033013805cfd070837413bc20dd0668277f41c20dd066f083741b609dfd07083741b7c20dd06d8337e81bc0dc06d832813405af90708364133c20d90648267e41c20d9064f083641ae099f907083641afc20d906b8327c41c20d1048f88344192091f10708344193e20d10668247c41c20d1066f8834419e091f1070834419fe20d10678337b81bc0d0067832818c04eee068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013bb01b80d0066832811804ceb067832c117b60cf065822fac19a0cb045e7833419608bdb0678334197d00d8068032418c0c40247403401920c606202200919e0c9063821e000c105f02f01700b00506082f81780b805802800810006082f81780b00500102000c105f02e01600a00204001820bc05c02c014004080830417a041c105e8284083820bd05881070417a0b9020c041820bf020e082fc142041,0xefd0ece0e9f0e700e410e120de30d8d0d5e0d2f0d000cd10c7b0c240bcd0b760b1f0af00a9a0a440a1509e609b709880959092a08d408a508760847081807e907ba078b075c072d06fe06cf06a00671064205ec0596054004ea049404650436040703d803a9035302fd02ce0277022101ca0173011c00ec00bd008e005f002f0000)))) else (if page < 10 then (if page < 8 then (0x32c0978e047bf01fde80f6ec07772039b701bd880c6bc05f5a02dab015d480a69c04f420219f00fcd806e5c02f220118083c41c20c18083e41e20c18083e41e20e18083f41e20c18083f41e20e18083fc1e20c18083fc1e20e18003fc1f40f607703780fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f4001fa0fa07a03b017807c8003f41f40f406e02f00f90007e83e81d80dc05e01f3fc1f60db05dff83ec1d60bb8003e41ec0f407402e00f10007c83d81e80d805c01e2000f907a03a01b00b803c7f83dc1ae0b7ff07b839c1aff20f706b82dff41f20f505afe83e41ea0e58003c41dc0ec0740340161e20d105881c6020f106881c7c41d20d1038c041e20e9038f883b41a20718083c41da071f107683a40e3e20ef05881c7c41de0d1038c041e20ef038f883bc1d2071f107783b40e3fc0ef075039819c0ae0377883bc19e0afff07883bc15ffe0f1077833fc41de0e7057f883bc1ce0cfff07883bc1cfe20ef07582bfc41de0eb067ff83c41de0eb,0xbae0b990b840b6f0b5a0b450b300b1b0b060af10adc0ac70ab20a9d0a880a730a5e0a490a340a0409d409a409740944091408e4088d083607df0788073106da06ab067c062505ce05770548051904ea04bb048c0435040603d603a703770348031802e902ba028b025b022c01fd01a701780149011a00eb00bc008d005e002f0000) else (if page < 9 then (0x3961c5c4cfcb0e333303980cdc60e06265e2c7039901c8064e086f1e046efde06db12def036eeee36dcb40da02d6dc363895f6d1b1e5606b015b631ac44ab2a03500a9ac0d3ba70d13a20ceb978c97928c6f8d8c47fc07e002fe01f000bf0078002f3002f0018000baa005ce027001730098005c8024001700080005ba01d0016d806c005ae0170016b0058005a801400168c00b3c01e002c8004000bea0f106081d40e2041f106082cc0e2041019f003641a4f883c3e2070e0830382040d982cb66032d2809202081ff03ffd81efdc0efde06fed036f481a7840c3be05fdd02eec8167440a39e04f,0x742071d070506e106bc06a4068006680650062b061305fb05d705b2059a05760551052d051504fd04e504cd04b5049d047b045904370423040103ec03ca03a8038603640342032002fe02dc02ba02a502830261021801cf01ac01960180016a0154013e0128011200fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x6a02d01380980425a8276d41333a099cb055822f2c11e08bab047822e6c11e08bab046822e6c11a08b8f046822e9c12e087c7047821e9c11e08797047821e9c11208797044821e3c1120878b043eb02580afd81ac0579c08e027eb035f3819f940cb6203901a80cc0640117b02d806ed812c037ec0b604bbe05b00dfb02f816ef816c097740b601bf605d02ddd02d812ef81740b7dc0ae017ae04700bf702b811ef815c02f640ae017ee05902bd902b811ef81640afb605bd702bd2819406a02d013009600a8d02680b403a00e006c0151604b015806c01800b801aa80175002f400b9002c5002ca005d002c80161400b18016c00bc00bd58e87d08e5a26b9a81d406a,0x81707db07c607b1079c077a07580736071406f206d006ae068c066a06480626060405e205c005ab058a056905480533051e050904bf049e047d045c043b041a03f903d803b70396037503540333031202f102d002af028e026d0258024301ec0195013e012a0117010500f300df00cc00bb00aa0095008200710061004900240000))) else (if page < 12 then (if page < 11 then (0xff070837c1a9dc0de068033c18c08b02777034019e0ca044821f4019e0b00548280122087ef075033c1700b505802a414c0a20146f036381fc0be01fde06c702d015b800f507881d40e36203f81c80e206f032008ba01700b005482901110007083601a00cf060827ef814009f04d025811dd5c4e74408a04302136813c09c04d822af81600af055029811da00cd058028013e0910458043a11c165a12b05380dc05e02e81640a004f0076cc1760b7e106a03041680a10427c0349d08e2e0ea07301fc0e206fe806c03401920c60626a03041680a10488212bc14409104782133a197fac1960abfb075832fb41d60abe7063829fdc1ce0a7f7073831fb41ca0a5eb072f383977c1b60cbfb06e836f741b60cbdf06e836fdc1ae0c7f706f835f7c1ae0c7f706c835f641ae0c7df06c835fa81b40cc0658228095c80d40660314108044f505a8297d416a0b3b505982977417a09ddd04e8236f413a08dbd05082768413a08ddd04e826e7413608dd905c826764132089b904c8226e4142099a104c822764132097,0xc340c050baf0b660b100a930a540a2209e5098e094508ee08a5088d085e082207d90776075e06df06bc0673065d060405bb05720536051e04fc04da04b80496047404520430041b040603e403c203a0037e035c033a031802f602d402b20269022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x68824410006101000173019008003081780a004f0100016d014209f0488017110017f810007f03701840bc05b028013407c03b0107703781a00cf04702341120058003d81d00b80308164092005c804001840bc057027808000bb306f835019e0c005f82bb0015008001f00dc04c020002e002bc15608b04000f8076020002ff03801be0ce04f017a4411a089030814400b600a904001fc0ee06f83401780ba05c02d811c08d030814009c020002c001dc0e106f03501a00cf05002380c004ed106082f814009b0200017b81bc0d4068033c136097047013a220ee06f034012e08e028013800bc20cf06082f811c01e002c001d80e507083741b20bc03f81ec0760058003841a80d006082f813e08e00f7702f816008e017008403c011002c001a00be047018009c01e002f7030017e09f0470138040011002d0018008001f00c005a0290100017b817c08e02700c005c02000f004400bb305f82bc13e005d9830417e09f002c001c20de06a03401820be04f823803ddc0de06082f811c04e02080bc040011002c001d00e507083781b20d006082e00fe07701b8016000ec06e02f00fe07b01d8017841be0d404fcb01760af05580f00600059604a01dc0be05802380820300170017b81bc0d004701380600200088016fc14008f03f818008002f017406002000f805800b2c05782ac1160410180017b81c208e02700c0040011002ecc1fe0bf0578016000fe06b033c18e0b805b01840b2057002f0030017e0af02f00f804001700880176603b01bdf825010007f03b81be0d806302f017008e03c01840bc05d027010407c0370180016f814008e02f013807c02e010005c022005e106f835019fc00c005082781200209402a0082037018009800b2c05601040760300150016dc14009b04b023809c02100f004400ba40a0030010004101f00dc06002000bf0828413e005df06a033c13f0007f83c41d60de06d82fa000e106f036c1a80d006082d0130084bf02000fe076038817809e04101bce4072ea0730390145b40d606a5d02d81680b30515d02d01660a20196082fc1680b3057828bfc1be0d4067c001c20de06a03341920a0,0x1887183e17ce1792177a16e31680161c15b9156214ff148f144613fd1317128c123611c6115510ff107410030f930f2f0ebf0e4e0dd10d940d570cd90c4f0baa0b460b170ac00a4209d2092d08d60873083607ab072e070b05fe0574054504fc04a5044e03d10353032402f5029e022001af019801690147010b00cf008600570000)) else (if page < 13 then (0xee06802f816e0b00578280122005bc05b82d4142005c205f0278017820be05802bc0be02000880170414209102f8016000ff05f02dc0de02f002f042c014e07f828413e08d037017805e011002d701b808203e01d80b400bc107f02bc14209002f00170415e02000f004400b7e0a703f819c080037017807c011002e782f81600af0208080022005bf838010006e02f013c040005f002c001820bc05b82c01400409402a008203701800bc00b0007e83d01d80dc05e6cc16a005ef06082f016c0b50578184082020002f783041680af0500234112040002f7830416c0b5057828010005e02080c000bde0e505c02a411004101f00ec05e005be05e02ec1640aa04f027011a03abe05e02ec16408d04580eba81740ae05582881157c0b6050026011c08d043007800bfc0c205f002e002bc1560a704000dc04001f002c001fe0ee06f03501960c705f50827c12200580030417c0b305802ac14e0a2050010344122061020807c00b0007f83b81a80be050027c11c01ebe05b028013e09a04c023810c01eb4048823411608904001b808203b01780a400bfc0cf065822c0dc06102f00f8040005bf04041fc08003701780ae03e01d80177c1ae0be05c02dc1657c0ba050025811c08d045007800b6e07f01f80bc00bfc0af05582a014e08002f00f8076037002ff03b817c0b0054823810005e01f00dc05c005e1050824406e005ee05f02c011c08d04480b800b980c105e82ec0c205001e00c000b0007602f81760a004f827411c08d03f81840a004f0268124082037002c001fc0cc064030417c0b0030814009e03b01b80bc042005e105a0284122005910468224082031002ff02f813c00b00077034014008e030013800bfe0bf030808400bfc0d005a027c11a089037018409e03e01d80c00520210080017f81980c803701a00c204f01f00ec060021002ff03300dc06102c813c09203e01d808400bfc0fc03701840bc04d01f00f0076005cc05e028013a096047023011608003081780b0050027807800b0007f03b019c0cc06002fc16c0ae03081400920058003e81d80bc030817409a005ee07603981be0cc05c02d01540a905282801380960468228110005c905a024411a089002e102f807c00bfc0c005f82cc15c09e019e7831c10e0800308178040005,0x1a1019a01964193618d21896183f17a7175116fa16b1163315d0156c155b150414ad1463144013c3135312c9124c11dc1186113d10cd109f102f0fcb0f9c0f1e0ed50e640df40d5d0ce00c620c190ba90b6d0ae30a4c0a1009ad093d08570798075c071306e506810645057a04e3045903dc0311026c0208013000e700b900630000) else (0x1a407f02f016a0b0057028012208c02f010407c03b010004000bde0bc05b82d412205e01000178012208904382000bc057028008000bde0bc058028012208c0160016f81780b705a817800b1107f82f81780b705a82b800bc1080824010005e01800167c12208f002ff02f81700b705902b813c08002f00c0040005e082f01700b705782800bc005,0x43d0371030e0291022e01e50181012a00fb00640000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<842 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3291 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x1000000000000000000000000000000000000000004000000000000000102140010002100000000000400000024800000100010020
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3292 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3292 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3292 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3292 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3292 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3292 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3292 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3292 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3292 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3292 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3292 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3292 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3292 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 10, refAt (832+i.val)<3292 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<842) : refAt i<3292 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3292, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<842) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3292, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<842
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31982b380c66090a031982ae80c6608e60319833880c66051e031980cb80c66032a031980c680c6602fe05728147c10dc051f04930147c106c051f05550147c1094051f065d0147c10a4051f04210147c10e4051f005b0147c020c051f043b0147c1994051f04270147c0684051f01a50147c1984051f00490147c012c051f03e90147c0874051f03e70147c0fac051f023d0147c0e7c04b9028981ee80a2608a20289824980a260836028982aa80a26084e0289821980a26091a0289819f80a2607860289810280a260406028980cb80a2603b2028980d080a26039605648041c124c0107041b0041c1974010704290041c108c010704210041c1994010705550041c109c010704250041c111c010704910041c123c0107028f0041c19f4010700830144c1024051301350144c1144051302d90144c0f44051303150144c0fc40513039d0144c09b4051302790144c09c4051303cb0144c0f24051304390144c1a240513042f0144c10dc051303b70144c19d4051300030144c162c0513009f0144c0f0405130671021e404d6093a01358223804d608be013582fc804d608a60135822a804d608ae013582a5804d608b20135822d804d608ba01358230804d60896013582c7804d60ace01358242804d60aba01358239804d6086601358246804d60c96013582ba804d60c3a01358224804d6086201358222804d605ae013582ed804d603e2013580f5815920107067d0041c124c0107041b0041c1974010704290041c108c0107028f0041c1084010706650041c1554010704250041c12440107048f0041c1a04010704390041c016c0107068b0041c0fec010702d70041c0b34010702d90041c10c40107043d0041c1144010701bd0041c053c010701350041c10bc010700130041c000c010700110041c013c0107019d0041c00340107004b0041c020c032d01358249804d608360135832e804d6085201358210804d6084601358345804d6059a0135821e804d607f601358147804d60cfa01358340804d60872013582aa804d6084a0135816c804d608a2013580a7804d60ce20135821b804d6037a0135816b804d608620135817f804d606060135802d804d60cca0135824e804d6088e0135822f804d60bf201358229804d608aa0135822b804d60a960135822c804d608b60135822e804d608c201358225804d60b1e013582b3804d6090a013582ae804d608e601358213804d608660135824a804d6091a013581ee804d605120135800b804d6014a01358224804d6067e013581e1804d6032e013580d0804d6034a013580d6804d60096013581f5804d6006a0135809a80c6603b2031980f080c660aca0319822180c6608ea031980e580c660406031980f380c6609ce0319822280c6601de0319806e80c6601be0319806580c660ae60319805d80c6608820319823c80c66075a0319818c811f606f20520823cc124c08f3041b023cc155408f30427023cc123c08f3040d023cc0dc408f30029021a4072e092601cb820d8072e0aaa01cb82128072e091e01cb80e5811e6039204798220811e6086a0479809d800a208eb0437023ac124c08eb041b023ac155408eb0427023ac109408eb048f023ac0e5408eb0397023ac097408eb021d023ac147c08eb0435023ac00a408eb013b023ac04e408eb0441023ac113408eb034701dc404d6086e0135824e804d6088e0135822f804d60bf201358229804d608aa0135822b804d60a960135822c804d608b60135822e804d608c201358232804d608d601358238804d60896013582c7804d60ace01358242804d609260135820d804d60aaa01358213804d6084a01358247804d604b60135812f804d606ee013581bc804d6043a01358240804d6086a01358014804d609060135809a811d608fa0475823c811d2051304930144c106c0513065d0144c10a4051304210144c108c0513068b0144c0b340513043d0144c0fec0513028f0144c19f4051306810144c10e4051305550144c1094051302d90144c11440513014f0144c19c4051304370144c06f4051302d70144c10c4051302ff0144c0c0c051306650144c1274051304470144c117c051305f90144c114c051304550144c115c0513054b0144c11640513045b0144c1174051304610144c112c0513058f0144c159c051304850144c1574051304730144c109c051304330144c1234051306910144c1a4c051301d90144c0784051305650144c110c05130289028ec102c0a3b033f028ec0f0c0a3b0197028ec067c0a3b01ad028ec002c0a3b000d028ec001c0a3b0573028ec12d40a3b03c7028ec11140a3b01e7030d40f1e0cca03c7824980f1e083603c782aa80f1e084a03c7820080f1e01de00dc81e1c112c0787058f01e1c159c0787048501e1c15740787047301e1c12740787044701e1c117c078705f901e1c114c0787045501e1c115c0787054b01e1c11640787045b01e1c11740787046101e1c11940787046f01e1c124c0787041b01e1c15540787042701e1c10540787018d01e1c062c0787046901e1c113c0787035101e1c0df407850289824980a2608360289832e80a2608520289821080a2608460289834580a26059a0289821e80a2607f60289814780a260cfa0289834080a260872028982aa80a26084a0289816c80a2608a2028980a780a260ce20289821b80a2605fe0289834980a2603c20289822180a2608660289824680a2603b2028982b280a2607ba028980de80a260606028981f980a26093a0289822380a2608be028982fc80a2608a60289822a80a2608ae028982a580a2608b20289822d80a2608ba0289823080a260896028982c780a260ace0289824280a260aba0289823980a26084e0289822480a260bfe0289807b80a260bee028982b980a260d1e0289810180a2603ce0289827180a2609ca0289822280a260cce028980cb80a26032a0289820a80a2603160289820980a26089e0289814480f1e06fa03c7828e80f1a0d2703dd0349c124c0d27041b0349c19740d2704290349c1a4c0841) (ReplayFast.packedGroup 4 0x5760926015d820d805760cba015d8214805760846015d82aa80576084e015d813c8057608a2015d8212805760872015d80a7805760842015d8041805760876015d804980576037a015d8225805760b1e015d82b380576090a015d82ae8057608e6015d823680576093a015d82238057608be015d82fc8057608a6015d822a8057608ae015d82a58057608b2015d822d8057608ba015d82308057608ce015d817e805760606015d818c80576087a015d8168805760862015d800b805760892015d819f8057602ba018180cb80606032a018182098060602fe018180be806060ae60181823180606089a018180c48060606860181822780606076203ba80aec112402bb049300aec106c02bb065d00aec10a402bb042100aec108c02bb00a500aec028c02bb03e500aec155402bb042500aec10e402bb014f00aec016c02bb008300aec10ec02bb009300aec06f402bb042700aec124402bb01a300aec06cc02bb028f00aec0fb402bb003d00aec103c02bb015d00c0c05040303013f00c0c110c0303044f00c0c0d540303065f00c0c0d840303042d00c0c0ec40303040500c0c060408990319822880c6609260319820d80c660aaa0319821280c660872031980a780c660cba0319821480c6608420319804180c6608760319804980c66037a0319824e80c66088e0319822f80c660bf20319822980c6608aa0319822b80c660a960319822c80c6608b60319822e80c6608c20319822580c660b1e))
def a0 : List (Nat × Nat) := [(65,0x5e02dc16a005), (154,0xc105b81fc0be005), (174,0xfe05f82f016a0ae0488178042005), (229,0x4a012208904380e0060005), (324,0x10007f03841780b0056828012208e04001b80bc03e01d80e0060005), (327,0x2fe0bc05c02d41600ae03700f8058005), (396,0xfe05e02e016a0b00570178076005), (481,0x8003841780ad03f81ec076005), (483,0x5380dc05e027813408c005)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45700e5c152c0397045900e5c116c0397045d00e5c11840397044b00e5c163c0397056700e5c12140397055d00e5c11cc0397000b00e5c00340397000500e5c001c0ae5015d8218805760842015d8228805760126015d8249805760836015d82aa80576084a015d80de805760cca015d824e80576088e015d822f805760bf2015d82298057608aa015d822b805760a96015d822c8057608b6015d822e8057608c2015d8225805760b1e015d82b380576090a015d82ae8057608e6015d805780576033e015d80ae8072e001601cb80068072e000a01cb8003815ca02bb03dd00aec108402bb049300aec106c02bb055500aec109402bb045100aec06f402bb042300aec109c02bb00a700aec028c02bb00a500aec005c02bb044900aec0cfc02bb028900aec081402bb00690101402be08a200af824e802be088e00af822f802be0bf200af8229802be08aa00af822b802be0a9600af822c802be08b600af822e802be08c200af8225802be0b1e00af82b3802be090a00af82ae802be08e600af80cb802be032a00af80c6802be02fe05728034c10dc00d304930034c106c00d305550034c109400d304330034c124400d3048d0034c068400d301a30034c072c00d3003d0034c159400d301410034c076c0885003b8041800ee0876003b8249800ee0836003b832e800ee0852003b8210800ee0cca003b82aa800ee084a003b8248800ee091e003b821c800ee00b6003b80ae800ee015e003b80ce800ee007600698001810ba00770083001dc10ec007700af001dc057400770493001dc106c00770555001dc109c0077065d001dc10a400770423001dc108400770451001dc024c00770425001dc10e40077014f001dc060400770275001dc0a5c00770319001dc00ec00d100af8249802be083600af832e802be085200af8211802be084200af8228802be012600af82aa802be084a00af821c802be029e00af80c0802be052e00af80de802be093a00af8223802be08be00af82fc802be08a600af822a802be08ae00af82a5802be08b200af822d802be08ba00af8230802be089600af82c7802be0ace00af8242802be0aba00af8239802be084e00af80cb802be032a00af8209802be02fe00af80be802be0ae600af8226802be031200af81ec802be06de00af8227802be076203bc8034c124c00d3041b0034c155400d304270034c197400d304290034c108c00d304210034c020c00d3043b0034c024c00d304250034c10e400d3014f0034c060400d302750034c0a5c00d3005b0034c06f400d306650034c067c00d301a50034c069c00d301af0034c0a3c00d300490034c012c00d303e70034c0fac00d300690057c0c54015f03d50057c0f64015f044f0057c1134015f00890057c01c4015d0069821e801a609260069820d801a60aaa00698213801a60cba00698214801a608460069813a801a6052e006981f4801a6084200698041801a6087600698049801a6084a006980de801a60cca0069824e801a6088e0069822f801a60bf200698229801a608aa0069822b801a60a960069822c801a608b60069822e801a608c200698225801a60b1e006982b3801a6090a006982ae801a608e600698315801a60c8a00698224801a6086200698005801a6001a00698002801a607c2006982b9801a6055e0069825f801a60a360069808a801a6047e0069807d801a603a20440801dc124c0077041b001dc197400770429001dc108c00770421001dc020c0077043b001dc114400770093001dc155400770425001dc10e40077014f001dc060400770297001dc06f40077049d001dc111c0077045f001dc17e400770453001dc115400770457001dc152c00770459001dc116c0077045d001dc11840077044b001dc163c00770567001dc12140077055d001dc11cc00770427001dc0c0c0077003b0034c065c00d301950034c104c00d3017f0034c05f400d305730034c113400d301890034c0dbc00d3044f0034c0ec40779003b8249800ee0836003b832e800ee0852003b8211800ee0aaa003b8213800ee0842003b8041800ee0876003b8228800ee0126003b8212800ee0872003b80a7800ee0302003b813a800ee052e003b818c800ee087a003b8168800ee0862003b8181800ee0602003b80ae800ee00b6003b80de800ee0cca003b8225800ee0b1e003b82b3800ee090a003b82ae800ee08e6003b8236800ee093a003b8223800ee08be003b82fc800ee08a6003b822a800ee08ae003b82a5800ee08b2003b822d800ee08ba003b8230800ee08ce003b8219800ee091a003b8244800ee033e003b80d2800ee034e003b80d5800ee051e003b8005800ee001a003b8024800ee0096003b8002800ee00d2003b81f0800ee07d6003b82b9800ee08c6003b8057800ee097e003b8264800ee0112003b801d80eee089e03bb806980eee076e03bb819c80eee089203bb833380eee088a03bb82bc80eee0aca03bb80f280eee03b603bb831c80752076f040b01dbc0cfc076f035501dbc0d94076f052501b04034e092a00d382488034e01a6044280aec124c02bb041b00aec155402bb042700aec197402bb042900aec108c02bb042100aec020c02bb043b00aec114402bb009300aec109402bb043900aec053c02bb018100aec09d402bb029700aec0c6402bb043d00aec016c02bb01bd00aec0f9402bb015d01dbc10bc076f068701dbc004c076f031501dbc0b440861015d8249805760836015d832e805760852015d8210805760846015d80528057607ca015d8041805760876015d8228805760126015d82aa80576084a015d821c80576029e015d80c080576052e015d802d80576037a015d827d80576084e015d81ee8057604f2015d80ae80ede062a03b781d480ede07b603b781ec80ede089203b7822680ede002e03b780be80ede086203b780ca80ede0d0a03b780d080ede040a03b7810180ede0396064c80c0c124c0303041b00c0c15540303042500c0c10e40303005b00c0c19940303043500c0c19840303001f00c0c014c0091) (ReplayFast.packedGroup 3 0x55d0080c11cc0203049b0080c12540203048b0080c0c04020302fd0080c0b6c020302cf0080c0c0c020304310080c10f40203015d0080c10440203014d0080c054c020301550080c05640203015b0080c1114020303350080c0814020302030080c186c020305f50080c102c020300170080c072c020300310080c046c020301310080c067c020305e50080c0454020301130080c04ac020301790080c15bc020304cf0080c04b40203042d0080c0404021705730085c06340217010b00ccc0664051f017d00ba40406080a010182228040608760101822880406012601018252804060b5e01018080816a20397043100e5c19940397049d00e5c111c0397045f00e5c17e40397045300e5c11540397))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4330080c12340203054d0080c0f74020304230080c124c0203041b0080c1554020304270080c09b4020304210080c10ec020304510080c024c020304250080c06f40203049d0080c111c0203045f0080c17e4020304530080c1154020304570080c152c020304590080c116c0203045d0080c11840203044b0080c163c020305670080c12140203) (ReplayFast.packedGroup 0 0x203))))
def a1 : List (Nat × Nat) := [(29,0x1fc0bc05a82b80bc005), (52,0x17f056024411a08901e00e0060005), (87,0x17e07f02000dc05e01f00ec06e005), (105,0x2980cc0360170094005), (128,0x1c107f02fc1780b605782440bc005), (192,0x2b815006e02080f806e005), (229,0x8f02780bc03e01d80dc040005), (475,0x8003f41e20e106b8334140091)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fb820d807ee0cba01fb8214807ee084601fb82aa807ee084e01fb813c807ee007601fb81e8807ee084201fb8041807ee087601fb821c807ee011e01fb80c0807ee052e01fb818a807ee0c8a01fb81f2807ee07d201fb8212807ee00b601fb8332807ee0ce201fb80e5807ee086e01fb8028807ee043a01fb8024807ee009601fb81f3807ee07d601fb811f807ee03fa025e80f3c020c03cf043b00f3c05e403cf049300f3c106c03cf065d00f3c10a403cf042300f3c155403cf042700f3c09e403cf003b00f3c0f4403cf042100f3c10e403cf008f00f3c060403cf029700f3c0c5403cf062b00f3c112403cf064500f3c0fa403cf043300f3c07ec03cf01e500f3c111403cf01e70117c10f4045f022f0123c136c048f04f30123c13c4048f02af0123c146c048f023f0123c15b4048f03e70123c0dac0461022f821e808be0926022f820d808be0cba022f8214808be0842022f82aa808be084a022f80e1808be0846022f8213808be0076022f81e8808be052e022f818a808be07ca022f81f4808be09fa022f824e808be088e022f822f808be0bf2022f8229808be08aa022f822b808be0a96022f822c808be08b6022f822e808be08c2022f8225808be0b1e022f82b3808be090a022f82ae808be08e6022f8219808be091a022f82b2808be09ca022f811f808be0472022f828d808be0442022f81b8808be06d6022f82f8808be0b1a022f82b9808be077e022f8253808be0ac602ac80f3c124c03cf041b00f3c197403cf042900f3c108c03cf042100f3c020c03cf043b00f3c10e403cf008f00f3c060403cf029700f3c155403cf042700f3c09e403cf03f700f3c19c403cf043700f3c087402b901e5821980796091a01e580f28079e03ce056480bcc124c02f3041b00bcc197402f3042900bcc108c02f3055500bcc109c02f3027900bcc0f7402f3008300bcc10ec02f3042100bcc10e402f3008f00bcc109402f3005b00bcc00ec02f303d100bcc111c02f3043300bcc123402f3030100bcc0bf402f302d300bcc0b7c02f3043d00bcc10c402f3019900bcc190402f3001700bcc05e4045f01cb0117c1044045f01510117c00c4045f04450117c1984045f05830117c15e4045f05650117c0794045f02050117c17d404050199821c8066609260199820d806660aaa0199821380666084a0199821980666091a0199822480666067e019980bc806660822019980a880666088a0199830d8066603ca019980f38159202f3043d00bcc124c02f3041b00bcc197402f3042900bcc108c02f3055500bcc109c02f3027900bcc0f7402f3008300bcc10ec02f3042100bcc10e402f3008f00bcc10cc02f3048d00bcc060402f3067100bcc10dc02f3021d00bcc057402f3020500bcc080c02f301d900bcc07240ac9015d821b805760866015d80858057604be015d812c8057609e6015d82a28193a021703e90085c10cc0217048d0085c07e4021704eb0085c08fc021704e502b2400ee0106003b821d800ee0926003b820d800ee0cba003b8214800ee0846003b8210800ee0cca003b82aa800ee084e003b8212800ee0922003b8247800ee08a2003b80de800ee0126003b801d8042e04da010b808580576085e015d83378057600c6015d83438057602b6015d818a805760532015d809580576089a015d8017805760342015d80be805760002015d80ac8065202b7049300adc106c02b7055500adc109402b7042100adc10bc02b7006300adc108c02b7066500adc124402b7048f00adc0b6c02b702cf00adc10c402b7043d00adc004c02b701cb00adc00440005010b82498042e0836010b832e8042e0852010b82118042e0aaa010b82138042e0076010b81368042e07de010b82108042e0106010b821d8042e08a2010b80498042e084a010b80de8042e0cca010b824e8042e088e010b822f8042e0bf2010b82298042e08aa010b822b8042e0a96010b822c8042e08b6010b822e8042e08c2010b82328042e08d6010b82388042e08ee010b82258042e0b1e010b82b38042e090a010b82ae8042e08e6010b82198042e091a010b82a68042e0202010b80858056e02b6015d80ae805e60c5601798322805e6089201798218805e60cb601798130805e60c5a01798131805e607ce0179821a805e60c5e01798030805e6087a017982d0805e6048a01798123805e60062017982b2805e6001601798006805e6045e01798002805e60aa6017982b9805e60996019680aec056c02bb049300aec106c02bb065d00aec10a402bb008300aec00ec02bb010100aec10cc02bb048d00aec153402bb03dd00aec108c02bb055500aec109c02bb026d00aec0fbc02bb042100aec109402bb045100aec06f402bb043b00aec04c402bb029700aec0a6402bb012b00aec10d402bb044d00aec011c02bb006100aec05f402bb065700aec164402bb026100aec098c02bb044500aec16d402bb033500aec159402bb04e101014056e0106015b801d8056e0866015b82468056e0a9a015b82498056e0836015b832e8056e0852015b80808056e0216015b82118056e0aaa015b82138056e04da015b81f78056e0842015b821d8056e08a2015b80498056e084a015b80de8056e0342015b80d18056e0256015b80988056e0c56015b82248056e0cb6015b83168056e0b76015b8030810d2026304330098c12340263054d0098c0f74026304930098c106c026305550098c109c0263026d0098c0fbc026304250098c0c54026303a90098c0e64026302050098c18a40405012b8249804ae0836012b832e804ae0852012b8211804ae0842012b82aa804ae084a012b8247804ae07ea012b814b804ae0532012b821a804ae089a012b8030804ae027200288085c124c0217041b0085c1974021704290085c108c021705550085c109c0217026d0085c0fbc021704210085c10ec021704510085c024c021704250085c06f4021703e50085c029c021700a30085c195c021702610085c18b4021702630085c0f9c0217062f0085c16840217043d0085c011c0b79) (ReplayFast.packedGroup 3 0xc9824a80326091e00c98246803260aca00c980e480326040e00c9812380326049a00c9828d80326047e00c982b68032607ce00c982068032606e200c981b780326009200c9822080326089a00c9806480a3e020600bc8126c10f4049b04310126c10e4049b06650126c10cc049b06530126c0fac049b004b0126c0934051f00510147c0efc051f000d0147c0f840559024782498091e0836024782aa8091e084a024780798091e0cba024782148091e0842024780e18091e08460247814b8091e084e0247813c8091e043a024780f08091e0ada024781b8817f2045f04930117c106c045f05550117c109c045f04470117c1114045f038d0117c160c045f03290117c191c065501fb80bc807ee0926))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc9804180326087600c980bc803260cba00c9821480326084600c982138032604f200c9801d8032607a200c9821080326087200c9804780326030200c9814b80326062a00c9831580326089200c9832280326086200c983208032603ce00c981178032601e600c980fd8032607ca00c981f48032607ba00c9802d8032609fa00c98332803260866) (ReplayFast.packedGroup 0 0xc9824980326083600c982aa80326084a))))
def a2 : List (Nat × Nat) := [(29,0xfe05e02d40bc005), (100,0x5e02d415c09104501b80bc005), (133,0x5c02c01520a4048823c11a005), (149,0x9402e416a005), (152,0x6082f81780b80578280122005), (173,0xe082fc15e09002f00f806e005), (174,0x2f01740b805802b81520a4048823c058005), (188,0x2fc1780b505702440bc005), (204,0x2000bc05d02e016a0ae05002440c0005), (242,0x67824411e005), (243,0x5e02d415c09104781b80bc005), (253,0x5e02d415c0910370178076005), (279,0x4001fe0d005f023809c005)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2290018c05e40063003100f8c047403e3000b00f8c003403e3011500f8c001403e304bf02b94079e086201e780488079e07d601e782498079e083601e782aa8079e084a01e782488079e048a01e781208079e087a01e7821b8079e039601e7802f8079e010a01e780228010202f3049300bcc106c02f3055500bcc109402f3043500bcc01840b41004780538011e0192004781f78011e09260047820d8011e0cba004782148011e0846004782aa8011e084e004781368011e0076004781c78011e05ba004782198011e091a004782a68011e04c6004781308011e07ba004781e88011e0842004782128011e062a0047814b8011e0532004780958011e086a004782268011e008e01798030805e60382017982da805e60aca01798270805e604060179819f805e60bfe04488053c0324014f03ef0053c124c014f041b0053c1974014f04290053c108c014f05550053c109c014f026d0053c00ec014f038f0053c0b74014f04330053c1234014f054d0053c098c014f02610053c0f74014f03d10053c1084014f03e50053c029c02f300a300bcc0c5402f3012b00bcc011c02f305b500bcc16f402f3056500bcc138402f304e900bcc080c02f3020900bcc0cfc02f3063300bcc005c089100c9824980326083600c982aa80326084e00c9832e80326085200c9821180326007600c981e880326010600c9821d80326084200c9833280326084a00c9822380326086600c9824880326091e00c9821c8032600b600c9804780326019201798217805e602f201e780f3807c6082201f180ac807c602a201f18000807c6088a01f18008807c6005e01f182c1807c60cc201f18095807c604ea01f1818a807c607ca01f182e2807c603d601f180e5807c6087a01f180fd807c60a7201f180fb807c609ca023080f5c10cc03d7048d00f5c07ac03e301f102b24079e092601e7820d8079e0cba01e782148079e010601e7821d8079e007601e782aa8079e084a01e782108079e087201e7802d8079e011e01e780648079e02f201e782178079e084e01e782118079e07a201e783328079e089601e782c78079e0ace01e782428079e0aba01e782398079e093a01e782238079e08be01e782fc8079e08a601e7822a8079e08ae01e782a58079e08b201e7822d8079e08ba01e782308079e08ca01e782378079e08da01e782338079e092201e782478079e030201e7814b8079e04ea01e7818a8079e07ca01e780018079e002201e780278079e01c201e7808c8079e009201e781f38079e03ce0247821e8091e03ee024780fd8091e088a0247807a8091e01be024781108091e0b32024782248091e03860247808a8091e0ab601128110c19940443049d0110c111c0443045f0110c17e4044304530110c1154044304570110c152c044304590110c116c0443045d0110c11840443044b0110c163c044305670110c12140443055d0110c11cc044304310110c002c0443000d0110c0014044304c902b9407ee082e01fb8249807ee083601fb82aa807ee084e01fb8223807ee086601fb81c6807ee0b0601fb81e5807ee079201fb81df807ee078201fb82c6807ee076a058a80fbc0fa403ef022100fbc0db4047901f580fb807d609b601f480f3c020c03cf043b00f3c124c03cf041b00f3c197403cf042900f3c108403cf043900f3c023c03cf066500f3c155403cf042500f3c016c03cf048f00f3c032403cf042f00f3c124403cf003b00f3c05e403cf042300f3c109c03cf018100f3c09d403cf03d100f3c0a5c03cf031500f3c0f9403cf000300f3c013c03cf004b00f3c0fac03cf011900f3c038403cf001100f3c19c403cf01cb00f3c10dc03cf067300f3c087404bd01798217805e6084601798210805e60cca01798248805e6091e01798169805e605be0179821e805e6086201798009805e60006017980088072a019304390064c124c0193041b0064c1554019304270064c1974019304290064c108c0193003b0064c0f44019304250064c05e4019300c900f3c054403cf044500f3c0cd403cf01e501174032602f200c9824980326083600c9832e80326085200c98211803260aaa00c982138032604f200c9804180326087600c9821080326087200c9804780326007600c981e880326089600c982c7803260ace00c98242803260aba00c982398032608da00c9824e80326088e00c9822f803260bf200c982298032608aa00c9822b803260a9600c9822c8032608b600c9822e8032608c200c9823380326084a00c9821980326030200c981f480326052e00c9818a8032607ca00c98315803260c8a00c9822480326086200c980e1803260c8200c980f38032603f600c9821e80326045e00c980798032601920247826d8091e048e024980e8809260be2024982fe8092608c602498126809260492028f81cb80a3e070e028f811e808c607ce02308124c0fa4049304930124c106c049305550124c1094049304390124c016c049306650124c109c049304910124c0924051f023d0147c0eb4051f03e70147c103c051f037f0147c0dec051f00490147c10dc051f044f0147c0154051f0089001e4092609260249820d809260aaa0249821380926084a0249821980926073e024981b58092606da024982c68092609a60249812480a3e077e028f819080dca049b04930126c106c049b05550126c109c049b065d0126c10a4049b04230126c0f44049b04330126c08dc049b02210126c08d4049b024d0147c0e04051f038702c640936082e024d8249809360836024d82aa80936084e024d821980936075a024d81ba809360b1a024d826880936076a024d81e4809360a5603688123c124c048f041b0123c1554048f04250123c020c048f043b0123c1974048f04290123c108c048f04270123c09e4048f003b0123c0f44048f02970123c0c54048f062b0123c1124048f06450123c10c4048f04210123c1904048f022f0123c03cc048f043d0123c070c048f03e50123c0f74048f02070123c076c048f06510123c17f4048f051b0123c0dc40ad9) (ReplayFast.packedGroup 4 0x54b0018c11640063045b0018c1174006304610018c11940063046b0018c11c4006304770018c112c0063058f0018c159c006304850018c1574006304730018c11b4006304670018c1554006304270018c1094006304910018c123c0063003b0018c105c006303d10018c03240063026d0018c0e3c006302dd0018c00c40123042f0048c018c012300470048c19b4012300030048c19a4012303e30048c0244014f00110053c00bc014f00e10053c1114014f01cb0053c002c014f02210053c04ac014f00f50053c10f4014f00050053c037c014f03150053c118c014f01450053c0524014f021b0053c0d7c014f03cb0053c0f24014f03bf0053c0ed4014f04810053c11ec014f0483023f4011e07de004782198011e091a004780098011e0862004782ea8011e03de004780f4815920063003b0018c124c0063041b0018c1974006304290018c108c006300c90018c0b74006305550018c109c0063038f0018c09b4006303ef0018c0f44006300830018c10ec006304210018c19940063049d0018c111c0063045f0018c17e4006304530018c1154006304570018c152c006304590018c116c0063045d0018c11840063044b0018c163c006305670018c12140063055d0018c11cc006304250018c10cc0063048d0018c1534006302610018c098c006303e70018c029c006300470018c18ac006306450018c1124006304310018c070c006305ff0018c02440063022f0018c03cc006301e70018c15940063))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4930018c106c0063065d0018c10a4006304230018c1084006304fd0018c13ec006306650018c1274006304470018c117c006305f90018c114c006304550018c115c0063) (ReplayFast.packedGroup 0 0x6300830018c10ec0063))))
def a3 : List (Nat × Nat) := [(24,0x5e02d40bc005), (35,0x7702f81600af0208084022005), (188,0x2500a802080dc04c005), (245,0x67827c11e005), (250,0x19c0ae04f024011e00e), (251,0x3c41ca0b805a82c01520a6), (253,0x4001fe0e406782f8176005), (272,0x8f02780bc04b01f00dc040005), (280,0x1cc0b6057029c144086)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f82138023e0866008f82468023e0c0a008f80878023e0892008f82228023e0666008f81178023e03da008f80f9815920107049d0041c111c0107045f0041c17e4010704530041c1154010704570041c152c010704590041c116c0107045d0041c11840107044b0041c163c010705670041c12140107055d0041c11cc010702db0041c0b74010704310041c15d408a1003b8018800ee0812003b8249800ee0836003b832e800ee0852003b8211800ee0842003b82aa800ee084e003b8212800ee0872003b802d800ee0076008382178020e011e008380488020e08a2008381e88020e0292008380178020e028a008381f28020e0106011182cc8044608920111833d80446088a011181c68044603d605c48041c124c0107041b0041c1974010704290041c1084010705550041c1094010704390041c016c0107003b0041c023c010704230041c00c4010700910041c1144010704270041c0f44010701490041c00bc010701450041c0f940107042f0041c1024010704310041c020c0223010f0088c11140223038d02e24043e093a010f82238043e08be010f82fc8043e08a6010f822a8043e08ae010f82a58043e08b2010f822d8043e08ba010f82308043e0896010f82c78043e0ace010f82428043e0aba010f82398043e0222010f8087815ca010704fb0041c124c0107041b0041c1974010704290041c1084010705550041c1094010704390041c016c0107003b0041c023c010704230041c00c4010700910041c1144010704270041c0f44010701490041c00bc010701450041c0f94010704fd0041c086c0107012b0041c020c0333043b00ccc19840333040900ccc19940333043300ccc07d40333038d00ccc0ccc033303cb00ccc0f240333019900f3c139403cf054101184066609260199820d806660aaa0199821380666071a01998200806660cba019982148066608460199813a8066607a201998223806660866019982468066603ee019980cc8079e0aca01e782be8079e0a7e01e782978079e0b1a01e782ca8162a0333040100ccc0fa40333049300ccc106c0333055500ccc109c0333043300ccc1374033304e700ccc08e40333032f00ccc0dac0333054702c640526085e014983328052609260149820d805260aaa014982128052609220149824780526000601498000805260026014982018052601ea0149821880526045e014980f581112028b049300a2c106c028b055500a2c109c028b065d00a2c10a4028b042300a2c00c4028b008f00a2c0244028b045100a2c0f44028b042500a2c1084028b043900a2c016c028b008300a2c10ec028b066100a2c04ac028b0275018a40246093a009182238024608be009182fc8024608a60091822a8024608ae009182a58024608b20091822d8024608ba00918230802460896009182c7802460ace00918242802460aba00918239802460c96009182ba802460c3a00918224802460862009182228024603d605da8047c00ec011f042f0047c124c011f041b0047c1554011f04250047c1974011f04290047c1084011f04390047c016c011f00310047c1024011f04230047c1994011f04270047c1244011f048f0047c0c04011f03030047c0244011f04510047c0b7c011f04310047c1814011f00130047c1124011f00030047c0314011f00d90047c023c028b015300a2c0554028b015900a2c0324028b015100a2c0ccc088900c9822480326088e00c9824a80326092200c981b28032606c600c9820380326080a00c98053803260b0200c980688110a014f04950053c123c014f00bd02204023e0926008f820d8023e0cba008f82148023e0842008f82aa8023e084a008f821c8023e00b6008f80418023e0876008f82478023e0076008f82178023e0cca008f82488023e0846008f80488023e08a2008f816f8023e0862008f80098023e0006008f80178023e0cc2008f81f48023e009e008f81698023e087a008f817f8023e05fa008f80478029e084e00a783388029e009200a780258029e086e00a781f38029e07d600a7810e8029e04ba00a781cf808f2012304930048c106c0123065d0048c10a4012304230048c1084012302ff0048c0c0c012302fd0048c0c04012300830048c10ec012304390048c023c012300310048c1274012304470048c117c012305f90048c114c012304550048c115c0123054b0048c11640123045b0048c1174012304610048c112c0123058f0048c159c012304850048c1574012304730048c1554012304270048c1094012304330048c192c012305750048c18740123014f0048c1124012304310048c1114012301810048c0b44012303330048c07ac012303e90048c10f40123061b0048c0e0c012303890048c15dc0123058d0048c08c4012304e1032a400ee0106003b821d800ee0926003b820d800ee0cba003b8214800ee0842003b821c800ee011e003b8018800ee0846003b82aa800ee084e003b8212800ee04f2003b833b800ee0076009180488029e08a200a781e88029e062a00a7814b8029e030200a780a88029e088a00a7819a8029e03ca022e8048c10240123049d0048c111c0123045f0048c17e4012304530048c1154012304570048c152c012304590048c116c0123045d0048c11840123044b0048c163c012305670048c12140123055d0048c11cc012304930048c106c012305550048c109c0123064b0048c15d4012304490048c10c4012303db0048c0cfc0123068502e3400ee0926003b820d800ee0cba003b8214800ee0846003b8018800ee0cee003b8210800ee05fa003b8181800ee0076009182288024605a60091816f80246033200918302810c200770493001dc106c0077065d001dc10a400770423001dc108400770303001dc0bf400770031001dc19dc0077049d001dc111c0077045f001dc17e400770453001dc115400770457001dc152c00770459001dc116c0077045d001dc11840077044b001dc163c00770567001dc12140077055d001dc11cc0077064b001dc15d400770199001dc0b440861) (ReplayFast.packedGroup 3 0x5f001dc0fe4007702c1001dc113c0077013f001dc12440077003d001dc015400770043001dc0acc0077043d001dc0be40077030b001dc199400770427001dc10e400770033001dc022c0077004b001dc053c00770151001dc114400770445001dc052400770335001dc0794045d00318249800c608360031832e800c6085200318211800c60842003182aa800c6084e00318018800ee007601118136804460106011180488044608a2011181c7804460222012b8217804ae008e06788088c020c022300910088c1144022304930088c106c022305550088c109c022303d10088c023c022304310088c0e3c022304470088c10cc0223048d0088c19dc0223054d031f4023e0926008f820d8023e0aaa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8b80df8022e05f2008b80488022e0316008b80cb8022e029a008b82228022e0822008b801d8022e07de008b81838022e0612008b82138022e0866008b82468022e07ba008b82a68022e066a008b81028022e0c520202801dc124c0077041b001dc155400770425001dc197400770429001dc108400770423001dc00c4007702bf001dc10dc0077) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8b82108022e0846008b80188022e057e008b821b8022e00be008b81fc8022e0582008b82278022e027e008b82488022e007a008b80d18022e0566008b821e8022e011a) (ReplayFast.packedGroup 0 0x22e0926008b820d8022e0aaa008b82128022e08a2008b832e8022e0852))))))
def a4 : List (Nat × Nat) := [(24,0x2f016a005), (29,0x2d415c005), (65,0xc105f82bc0be005), (69,0x7f02d4122005), (71,0x4001fe0be057817c03e005), (72,0xc105f01fc0be005), (83,0x2900c803401600a0005), (100,0x53029010006f034014006c03401800a0005), (135,0x2f813c03e005), (164,0x8804001fe0be0480104060005)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11181fd8044608660111824b80446091e0111821a8044603020111821d80446059a0111821e804460ce20111821b804460d1a011181e18044603ba011180fc8044609d6011180cb8044609fe011182b28044603420111827180446005201118106804460276011181a481102007700a5001dc028c0077040b001dc079400770445001dc1a1400770451001dc124c0077041b001dc155400770425001dc06f400770303001dc0bf400770427001dc09e40077048d001dc111c00770031001dc153c00770439001dc053c007703dd001dc0fec0077003b0088c0444025303f30094c0ba4025301330094c0804025300db0094c0d94025303630094c04a4028b051700a2c03c4028b04ff00a2c0d24088101338228804ce006201338225804ce0b1e013382b3804ce090a013382ae804ce08e60133824e804ce088e0133822f804ce0bf201338229804ce08aa0133822b804ce0a960133822c804ce08b60133822e804ce08c201338232804ce08de01338249804ce0836013382aa804ce084a01338219804ce093201338246804ce0392013380fc804ce039a013382b2804ce09fe01338278804ce0426013381ab804ce06b2013381a9804ce080e01338221804ce089e01338234804ce03120133809e804ce032e013380da8064a01b703e9006dc124c01b7041b006dc155401b70427006dc09e401b7048d006dc111c01b70031006dc153c01b703dd006dc10cc01b70201006dc13ac01b7010b006dc159401b704e5006dc08e401b7036b006dc0db401b7058d006dc088c01b70243006d404a60816012980f2804a609260129820d804a60aaa01298213804a604f201298246804a6088e01298018804a60a9e01298228804a607ba01298248804a606ca012981b1804a602560129827c804a6039a012981a2804a60402012982c5804a609d601298094804ce069e01e28095c1114025704510095c00c4025706650095c112c0257058f0095c159c025704850095c1574025704730095c1274025704470095c117c025705f90095c114c025704550095c115c0257054b0095c11640257045b0095c1174025704610095c11940257046f0095c1234025704ff0095c164c025703570095c0d64025704690095c110c0257044f0095c032c025701890095c037c025701ad00cb404a6080a01298018804a60896012982c7804a60ace01298242804a60aba01298239804a608da0129824e804a6088e0129822f804a60bf201298229804a608aa0129822b804a60a960129822c804a608b60129822e804a608c201298233804a609260129820d804a60aaa01298213804a6091a01298085804a603ba0129812b804a609fe012981d6804a6068a012981a5804a6081a0129802f804a608c601298226804a6030e012980bf8060a022301e50088c1114022304510088c124c0223041b0088c1554022304250088c06f4022304390088c016c022303030088c0bf4022304270088c09e40223048d0088c111c022300310088c153c0223014f0088c0f74022303fb0088c19940223043b0088c0b340223043d0088c19c4022304370088c0574022303c30088c065c022301a50088c06a4022301ab0088c06b4022301b10088c01240223004b0088c0fac022300350088c0444025300ef0094c03c4025304430094c1104025301e10094c07440401011181f380446086e011181f48044603ca011182228044609260111820d804460aaa011182138044604f20111824680446088e01118018804460a9e011181ee804460cca0111821280446089601118219804460916011182438044601ba0111826a80446004a0111809480446099a011180458044601b6011182b28044609d6011181008044604b6011180e880446081e01118220804460266016e806dc0fa401b70493006dc106c01b70555006dc109c01b70279006dc123401b70447006dc00c401b7054f006dc0f7401b704db006dc137401b704e3006dc080401b70239006dc078401b701dd006dc095c01b7036b03044022e0816008b82498022e0836008b82aa8022e084e008b824a8022e0922008b81b28022e06c6008b82038022e080a008b802f8022e075a008b82078022e06fe008b80688110a00bf0493002fc106c00bf0555002fc109c00bf040d002fc0dc4014d003b8222800ee08a2003b8249800ee0836003b82aa800ee084a003b80de800ee0872003b802d800ee0606003b80a7800ee07f6003b8332800ee084e003b8223800ee092a003b8247800ee091a003b821a800ee0302003b821d800ee059a003b821e800ee0ce2003b821b800ee0786003b80cb800ee0342003b80d6800ee0052003b8206800ee02ca003b809d800ee0272003b81d6800ee01ba003b8220800ee089a003b81bf800ee06f2003b81fe800ee068e003b829080c6a006304930018c106c006305550018c109c006304250018c1254006304910018c1974006304290018c1084006304230018c00c4007703f9001dc0c2c007702f9001dc0b04007702bf001dc113c00770437001dc04fc0077005f001dc00f400770043001dc036c0077008b001dc05240077003b0088c100c0223033f0088c0ce4022304490088c110c0223010d0068400ee0866003b8246800ee0076011182498044608360111832e80446085201118210804460aaa011182128044608460111801880446057e0111821b8044600be011181858044605f2011181fc8044605820111822780446027e0111824880446007a01118021804460116011180a4804460a9a011181ee80446084e011181c78044607de0111818380446061201118102804460c5202028045c124c0117041b0045c1554011704250045c1974011704290045c1084011704230045c00c4011702bf0045c10dc0117005f0045c0fe4011702c10045c113c0117013f0045c12440117003d0045c068c011700430045c06fc011702b30045c10f4011702f90045c1994011704270045c123c011704510045c02440117018b0045c0234011701970045c05640117008b0088c0004085d) (ReplayFast.packedGroup 3 0x111821b804460786011180cb80446033e011180d280446035a0111800580446001a0111802580446000e011181f5804460ae60111825a80446078e011182218044603c2011181bf8096a00770451001dc124c0077041b001dc155400770425001dc06f4007702fd001dc109c00770279001dc123400770447001dc00c40077054f001dc10e40077014f001dc0f74007703fb001dc10cc007700a3001dc02940077003b0088c0e5c022301110094c0fa4025301330094c0804025302390094c13ac025304e502b24044608a201118249804460836011182aa80446084a011180de8044608720111802d8044606060111817e80446084e0111813c80446091a01118223804460062011182a780446029e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1118342804460862011182288044609260111820d804460aaa0111821280446037a0111821c8044600b6011180a7804460cca0111824e80446088e0111822f804460bf2011182298044608aa0111822b804460a960111822c8044608b60111822e8044608c201118225804460b1e011182b380446090a011182ae8044608e601118213804460ce2) (ReplayFast.packedGroup 0 0x11180f280446088a))))
def a5 : List (Nat × Nat) := [(24,0x16a005), (29,0xfe07083401820bf05e02b812208f02f0104042005), (47,0x2900e905481600a0005), (69,0x14c0a404001dc0e106f03401600ad05482800a0005), (109,0x3b81be0d006082ec1700a9048823c110005), (136,0x2000fe07082f01600ae048823c0bc04101f00ec040005), (149,0x4001fc0e106f03741a00ce060826010006e02f014007c005)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55500c2c1094030b01e500c2c1114030b044900c2c03cc030b045100c2c06ec030b042700c2c09e4030b048d00c2c111c030b003100c2c153c030b03fb00c2c10cc030b049900c2c0b34030b028100c2c10f4030b023900c2c062c030b01f900c2c1374030b01cd00c2c0744030b019700c2c1594030b04ff00c2c1104030b01af00c2c13c4030b021300c2c040c030b0407008b4059608a201658249805960836016582aa80596084a01658224805960376016582228059601e60165806880596007601658210805960852016582e4805960bd20165820f80596084e0165813c80596091a01658223805960062016582a7805960872016580a78059607ba016581fd805960cca0165824c80596061a016583318059605360165814e805960876016581748059609fe016582268059602fa01658153805960552016580ca80596035a016580d78059601be016580b2806160402018581098061603a201858203806160882018580818045a02cb03ff00b2c112c02cb058f00b2c159c02cb048500b2c157402cb047300b2c127402cb044700b2c117c02cb05f900b2c114c02cb045500b2c115c02cb054b00b2c116402cb045b00b2c117402cb046100b2c119402cb046f00b2c077c02cb051700b2c110c02cb00cb00b2c0d3408d100d1801d80346092600d1820d803460aaa00d182138034604f200d1824680346088e00d18018803460a9e00d1821c80346084a00d1822880346029e00d181fd80346086a00d1802c80346018600d181d08034607aa00d181ec80346089e00d1822680346027200d1806880596087a0165816680596087601658039800b201a304390068c124c01a3041b0068c155401a304250068c114401a3014f0068c199401a3018b0068c065c01a301a50068c06c401a3004b0068c05bc01a303eb0068c00cc01a3013d0068c10dc01a3025b0068c0784088500c381868030e0cc600c381fa8030e005a043a8057c0794015f04450057c124c015f041b0057c00ec015f04210057c10a4015f05c90057c107c015f05550057c109c015f02790057c1234015f04470057c00c4015f054f0057c10e4015f04250057c1144015f014f0057c0f74015f03fb0057c1254015f04910057c102c015f03db0057c0c34015f06630057c0fd4015f043b0057c0ba4015f02a90057c00b4015f029b0057c0a74015f04ff0057c1134015f01b90057c05f4015f01290057c0654015f02010057c068c015f01ab0057c06cc015f01dd0057c077c015f05170057c10dc015f04430057c0d84015f00570057c0504015f00ef0057c1014015f003d0057c0344015f01850057c0644015f05710057c0f14089d002d821c800b60cca002d8249800b60836002d82aa800b6084a002d8247800b6086a002d800f800b600b2002d8024800b600a6002c801dc10e400770493001dc106c00770555001dc109400770451001dc053c007703fb001dc127400770447001dc117c007705f9001dc114c00770455001dc115c0077054b001dc11640077045b001dc117400770461001dc112c0077058f001dc159c00770485001dc157400770473001dc109c00770495001dc123c007701bd001dc00ec015f01650057c100c015f033f0057c0cd4015f033d0057c0ce4015f04490057c1114015f04410057c110c015f05ff0057c04cc015f02d70057c0b44015f043b0057c10f4015f00af0061c184c018701a90061c06bc018701170061c030c030f010900c3c02ec0ae501658249805960836016582aa80596084e0165813c80596091a01658223805960062016582a78059607ba0165821c8059607f60165821980596040a0165810180596028a0165821a8059603020165821d80596059a0165821e805960ce20165831d80596086e016582b28059603ba016580e3813fa028b003100a2c111c028b043300a2c1234028b01c900a2c0734028b056500a2c075c09fd003b821c800ee0926003b820d800ee0aaa003b8212800ee08a2003b80a7800ee07f6003b8213800ee0d0a003b80f2800ee088a003b8099800ee067e003a8099c10c4026704510099c124c0267041b0099c1554026704250099c06f4026706650099c1274026704470099c117c026705f90099c114c026704550099c115c0267054b0099c11640267045b0099c1174026704610099c112c0267058f0099c159c026704850099c1574026704730099c1124026700f30099c005c026706670099c0654026701970099c036c026705730099c132c026704bd0099c00340267011b008a4036e096e00db82568036e001600db808d8044a00770451001dc124c0077041b001dc155400770425001dc06f400770303001dc0bf400770427001dc09e40077048d001dc111c00770031001dc153c00770439001dc053c007703dd001dc0fec00770433001dc00ec01b70111006dc10f401b702cd006dc10ec01b70181006dc0fa401b70129006dc080401b700db0099c13ac026703970099c1594026704e5011c404a603ca01298222804a608a201298018804a60cca01298225804a60b1e012982b3804a6090a012982ae804a608e60129824e804a6088e0129822f804a60bf201298229804a608aa0129822b804a60a960129822c804a608b60129822e804a608c201298232804a608de01298249804a60836012982aa804a6084a01298219804a6093201298246804a60392012980e8804a603f2012980e6804a60aca01298220804a609fe01298278804a601e201298109804a606ae012981ac804a606a601298221804a6089e01298234804a6031201298065804a6032e012980d68037a01b703e9006dc102c01b70493006dc106c01b70555006dc109c01b70279006dc123401b70447006dc00c401b7054f006dc0f7401b70425006dc10cc01b70201006dc036c025304eb0094c042c025303650094c0d8c025305650094c145c025304e50094c13fc025302390094c0d140253039f0094c0dac0253036d0094c162c025302230094c1634025305350094c14cc025302510094c134c06e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x16580d98060a015f01e50057c1114015f04930057c106c015f003b0057c1084015f04290057c1724015f041f0057c1554015f04270057c09e4015f048d0057c111c015f00310057c153c015f04390057c1094015f04510057c053c015f03dd0057c0fec015f04990057c02bc02cb044900b2c06ec02cb00f300b2c034402cb016500c2c0e94030b03d500c2c0f64030b02fb00c2c113c030b044d00c2c06140323043b00c8c0ba40323017d00c8c0a9c0323019500c8c06bc0323018700c8c0804032301cd00c8c0744032304ff00c8c11040323021300c8c040c03230407008b4061e07d2018782198061e091a018780fc8061e09d60187811c8061e09ca056480c2c0fa4030b049300c2c106c030b) (ReplayFast.packedGroup 2 0x1658249805960836016582aa80596084e0165813c80596091a01658223805960062016582a7805960872016582128059608a2016580a78059607520165819f80596067a01658186805960cc601658061805960892016582208059607ea0165814e805960876016580dd80596089a016580be8059602060165809b80596032a))))
def a6 : List (Nat × Nat) := [(22,0x2b815006e01f00e006e005), (29,0xfe06082fc1780ae0488178082005), (87,0x1fc0d006082fc1780ae048823c0bc005), (97,0x4001820bc05802b81500a0037010007c005), (104,0x3f81820bf05e02b815009104001780a0005), (109,0x70027810007703081780ae05001f008003e00e), (148,0xfe07082f01520a0048823c112080037017807c005), (153,0xfe07002780dc05e027810407c005), (162,0xa90488234112005), (178,0x1fc0d106082f015c09102f010007c005), (195,0x7402e01600a9048823c11a005)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4450075c054401d7015d0075c10fc01d704170075c0f7401d703fb0075c123c01d7048d0075c10d401d701810075c10ec01d702e30075c0a3401d7043d0075c19c401d704370075c02fc01d702010075c1a3401d704dd0075c142401d703cd0075c074c01d705350075c0d040b1500bf8202802fe006200bf8225802fe0b1e00bf82b3802fe090a00bf82ae802fe08e600bf8236802fe093a00bf8223802fe08be00bf82fc802fe08a600bf822a802fe08ae00bf82a5802fe08b200bf822d802fe08ba00bf8230802fe08ce00bf8249802fe083600bf82aa802fe084a00bf8247802fe091a00bf828b802fe03c200bf827f802fe088600bf81a2802fe069200bf8077802fe08c600bf8220802fe017600bf809d802fe078e00bf8075802fa02bb003b00aec00c402bb049300aec106c02bb055500aec109c02bb044700aec123402bb054f00aec0bbc02bb02d900aec0b4c02bb02df00aec10ec02bb043d00aec10c402bb05ab00aec10a402bb042100aec061402bb015d00c8c10240323060500c8c043c0323044900c8c11140323038d00c8c07940bc501858249806160836018582aa80616084e0185819f806160c82044880aec124c02bb041b00aec155402bb042700aec09e402bb048d00aec111c02bb003100aec153c02bb003b00aec0f7402bb043900aec109402bb015d00c2c1044030b015100c2c1114030b058300c2c0794030b020500c2c17d40405015d8249805760836015d801d8057605b2015d821d8057605a6015d821e805760b56015d8214805760842015d82aa80576084e015d813c80576091a015d8223805760062015d82a78057607ba015d81fd805760302015d80ae80616040a018580a28080a02bb049300aec106c02bb003b00aec0b6402bb043b00aec0b4c02bb043d00aec16ac02bb042900aec108402bb03fb00aec19c402bb018100aec0bf402bb02df00aec155402bb042700aec09e402bb02ef00aec199402bb044b00aec163c02bb056700aec121402bb055d00aec11cc02bb049d00aec111c02bb045f00aec17e402bb045300aec115402bb045700aec152c02bb045900aec116c02bb045d00aec118402bb046500aec11bc02bb046d00aec119c02bb042500aec079402bb015d00c2c1114030b018500c8c1124032301c300c8c1864032300f300c8c072c032300e300c8c046c0323011500c8c156c02250185821b80616043e01858249806160836018582aa80616084e0185813c80616091a01858223806160062018582a78061607ba01858219806160816018582bf8061606c6018580b28061604020185834680616039a0185811a80616046e018581d6806160b26018581bb806160b16018582c6806160a52018582938061609a2036880b2c101402cb01e500b2c111402cb003100b2c199402cb044b00b2c163c02cb056700b2c121402cb055d00b2c11cc02cb046d00b2c127402cb044700b2c117c02cb05f900b2c114c02cb045500b2c115c02cb054b00b2c116402cb045b00b2c117402cb046100b2c119c02cb049300b2c106c02cb055500b2c109c02cb042500b2c125402cb048f00b2c123402cb018700b2c078402cb01dd00b2c103402cb037100b2c110c02cb04ff00b2c110402cb00ef00b2c0d1402cb00bd00b2c118c02cb00eb00b2c02ec01b9003b821c800ee093a003b8223800ee08be003b82fc800ee08a6003b822a800ee08ae003b82a5800ee08b2003b822d800ee08ba003b8230800ee0896003b82c7800ee0ace003b8242800ee0aba003b8239800ee0926003b820d800ee0aaa003b8213800ee084a003b8228800ee029e003b801d80596081201658325805960aea0165830e8059608920165821880596088a0165819f8059601f60165821f80596037a00d0807dc1a1401f70493007dc106c01f70555007dc109c01f70449007dc0cfc01f70599007dc0f7401f70031007dc111c01f7048d007dc09e401f703db007dc15ac01f70205007dc080c01f70365007dc142401f70517027f400ee0872003b8249800ee0836003b82aa800ee084a003b8228800ee029e003b81fd800ee0062003b8213800ee088e003b8219800ee091a003b801d803ee084600fb821f803ee085200fb802d803ee037a00fb820e803ee083e00fb8301803ee07c600fb82fd803ee0d0a00fb8057803ee089200fb8068803ee080600fb81d4803ee074e00fb81d1803ee075600fb819a803ee067a00fb819c803ee0bfe00fb8222803ee088200fb8306803ee05c200fb813e803ee050200fb8141803ee050a00fb821e803ee0be600fb830a803ee027600fb821a803ee047200fb80ff803ee039200fb80e6803ee0aca00fb8307813fa01a306850068c00c401a305fb0068c0f7401a304930068c106c01a305550068c109c01a300d1007dc09dc01f70205007dc0514040500d1834280346006200d182fd8034607ba00d1821c8034607f600d1824980346083600d182aa80346084e00d1822380346086600d1824680346086a00d180c080346087600d1817080346087a00d1833880346086e00d1813980346040a00d18101803460c7600d180ee803460aca00d180e3813fa015f06850057c00c4015f05fb0057c0f74015f04930057c106c015f05550057c109c015f033f0057c02bc01a302770068c081401a301450101402be088e00af82df802be092600af820d802be0aaa00af8213802be067e00af8342802be006200af82fd802be07c600af81ee802be087200af81fd802be086600af8246802be086a00af80c0802be087600af8170802be050600af821e802be043200af8338802be086e00af8139802be040a00af8101802be0c7600af8286802be0aca00af80e3813fa00770439001dc124c0077041b001dc155400770425001dc11440077014f001dc0f74007703fb001dc00c400770427001dc111c0077048d001dc153c00770279001dc00ec015f01650057c02bc01a302050068c080c01a306070068c051401a304410068c030c01a304190068c0f6c01a300d1007dc03ec0891) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4730075c127401d7045f0075c17e401d704530075c115401d704570075c152c01d704590075c116c01d7045d0075c118401d704650075c11bc01d704950075c124401d7048d0075c03ac01db01910076c080401db01cd0076c074401db04ff0076c110401db03530076c0d5c01db00f10076c11a401db04430076c032c01db00df0076c03b401ad019180188064609260191820d806460aaa0191821380646088e0191821980646091a0191828b8064609fe0191828580646030e019180858064602ca019181b68088a01d700310075c188401d7003b0075c124c01d7041b0075c155401d704270075c0f3c01d7040b0075c111c01d7057f0075c0d8c01d703650075c10e401d704250075c079401d7) (ReplayFast.packedGroup 2 0x1d704470075c00ec01d7057f0075c00c401d706210075c124c01d7041b0075c155401d704270075c0f3c01d7040b0075c0d9401d704070075c0d8c01d704390075c109401d701e50075c111401d701510075c0f7401d706650075c112c01d7058f0075c159c01d704850075c157401d7))))
def a7 : List (Nat × Nat) := [(29,0x1fc0bf05e02b8122005), (87,0x1c20bf05982b813e09104001b8082005), (95,0x3841ba0d9056824411a06e02f013c052005), (104,0xd005f82b813e09104001b8082005), (117,0x1c20d005f82f01600ae048823c0bc005), (125,0x37819e0c104f82440c0005), (174,0x1820bf05e02b8122005), (178,0x7083641700b005682a412208f04681b80bc005), (194,0xd1048810403e005), (200,0x3841ba0d905802a412208f04681b80bc005)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1500dac0004036b001100dac0464036b000b00dac0034036b011500dac044c036b04af00dac12fc0ae50199801d806660cca019981fd80666087201998249806660836019982aa80666084a019982178066600ba0199822880666029e0199808f80666087e01998210806660852019982e48066603ea0199801880666084e019982238066609220199824780666091a019982058066607b6019982ab806660b4a019981b28066603260199800080666009e019980ae80666061a019980618066602460199814e806660372044c80c9c124c0327041b00c9c15540327042500c9c111c032700f900c9c03f40327044300c9c16040881015d8249805760836015d82aa80576084e015d813880576086e015d813a80576086a015d821c8057607f6015d8332805760092015d802580576003e015d8019805760876015d8166810f2024704470091c1234024700310091c10fc024705570091c124c0247041b0091c1554024704270091c0f6c024704390091c1094024704510091c053c0247042f0091c0174024706650091c12440247048f0091c198c0247030d0091c030c0247043b0091c0a6c0247029d0091c13fc0247044d0091c0d5c0247017d0091c110c024701950091c03e40247019d00004047e08a2011f82178047e0cca011f824e8047e088e011f822f8047e0bf2011f82298047e08aa011f822b8047e0a96011f822c8047e08b6011f822e8047e08c2011f82258047e0b1e011f82b38047e090a011f82ae8047e08e6011f82498047e0836011f82aa8047e084a011f82488047e091e011f80de8047e01d2011f82228047e03d6011f82188047e0026011f80018047e0022011f80ce8047e0016011f80068047e032a011f80cb8047e096e011f8265815ca01d3042f0074c199401d304930074c106c01d305550074c109401d304910074c123c01d304010074c03d401d300010074c038401d3019d0335400ee0872003b8018800ee0926003b820d800ee0aaa003b8212800ee0866003b801d803a602ba00e98211803a6087e00e98214803a6083e00e98084803a601d2011f82048047e0236011f808f8048e0822012380a88048e0242012382248048e0c0a012382188048e05ce0123817281622024304450090c00c4024304930090c106c024305550090c109c024304470090c102c024303cf0090c18840bc5011f808d8047e0212011f82498047e0836011f82aa8047e084a011f80768047e01d6011f82248047e0386011f83028047e01a20430808dc1a14023701e5008dc10c40237010f02224042609260109820d804260aaa0109821380426084a0109819f804260892010980e1804260c3205fe8074c057401d3003b0074c10e401d300310074c124c01d3041b0074c155401d304270074c109401d304470074c03a4021300d70084c1044021301570084c054c021301590084c0544021304450084c160c0213032b0084c0ca4021300f70084c102c021303cf0084c18840bc500f781ff803de089600f782c7803de0ace00f78242803de0aba00f78239803de093a00f78223803de08be00f782fc803de08a600f7822a803de08ae00f782a5803de08b200f7822d803de08ba00f78230803de08ca00f78237803de086600f7824a803de092200f78246803de089200f7830c803de0c0200f782b2803de064600f7818f803de08d200f78221803de01aa00f78084803de02460114806bc10fc01af044b006bc163c01af0567006bc121401af055d006bc11cc01af049d006bc111c01af045f006bc17e401af0453006bc115401af0457006bc152c01af0459006bc116c01af045d006bc118401af0465006bc11bc01af0493006bc106c01af0555006bc109c01af0425006bc10cc01af0495006bc124401af048d006bc03b401af00eb006bc112401af01c3006bc186401af00d1006bc042c01af0445006bc0e3401af0583006bc0cac01af0329006bc0ffc01af0601006bc159401af0323006bc0c7c01af0469006bc110c01af0109006bc03dc01af00d7008dc048c0229010b82188042e0892010b830c8042e087e010b82498042e0836010b82aa8042e084a010b80e18042e0846010b82148042e083a010b821c8042e00b6010b81fd8042e0cca010b82008042e01e6010b803d8042e087a010b81718042e0876010b80598042e0152010b82cd8042e00ce010b80058042e00a200488075c0f7401d700310075c124c01d7041b0075c155401d704270075c111c01d7048d0075c102c01d703cf0075c15fc01d706210075c0d9401d703630075c081401d702030075c145c01d70509027f403a6092600e9820d803a602ba00e98211803a6085200e9820e803a60aaa00e98212803a6087200e9821f803a600b600e9801d803a607f600e98332803a60d0a00e980f2803a6086200e98222803a602a200e98076803a601d600e98224803a6038600e9830c803a601e600e9803d803a6087a00e98171803a6087600e98059803a6015200e982cd803a600ce00e98005803a600a200488059c1114016706650059c02cc01d300e90085c088401bd00e382198038e091a00e382758038e0aca00e382728038e03f200e381f48038e006200e382498038e083600e382aa8038e084e00e3811c8038e021600e381b68088a00f70493003dc106c00f70555003dc109400f70449003dc03cc00f7043f003dc070c00f70439003dc054400f70431003dc016c00f70665003dc112c00f7058f003dc159c00f70485003dc157400f70473003dc127400f70447003dc117c00f705f9003dc114c00f70455003dc115c00f7054b003dc116400f7045b003dc117400f70461003dc119400f7046f003dc11b400f70467003dc046c00f70115003dc044c00f7055b003dc038c00f700e7003dc03a400f7000d003dc012c00f7007b00554046e0236011f808f804860242019380068064e00960193803d802aa01db03fb0076c124c01db041b0076c155401db04270076c09dc01db02730076c060401db04370076c10ec01db06710076c0b8c0879) (ReplayFast.packedGroup 3 0x1b58247806d6060201b581ed806d605fa01b582f1806d6032601b581b2806d606c601b581ca806d6072e01b581c1806d6071201b58000806d60b1a01b580ce806d6032a01b580cb806d60b8601b582ec806d6087601b58166810f20333043900ccc124c0333041b00ccc15540333042500ccc11440333014f00ccc00ec0333042f00ccc0174033303fb00ccc19940333049d00ccc111c0333045f00ccc17e40333045300ccc11540333045700ccc152c0333045900ccc116c0333045d00ccc11840333044b00ccc163c0333056700ccc12140333055d00ccc11cc0333049100ccc123c0333011f00ccc10840333043f00ccc10a4033305c900ccc10c40333019900dac1124036b01bb00dac03fc036b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x42500e1c11440387014f00e1c0fec0387066500e1c013c0387019d00e1c01240387004b00e1c06540387019700e1c01b40387007f00e1c10ec038702e1021e406d6088e01b581fd806d608a201b58249806d6083601b582aa806d6084a01b580de806d601d201b58222806d60b4a01b58205806d6085e01b58332806d6084e01b58219806d60922) (ReplayFast.packedGroup 1 0xe1c124c0387041b00e1c108c0387042900e1c10740387041f00e1c180c0387043900e1c15540387))))
def a8 : List (Nat × Nat) := [(29,0xbf05e02b8122005), (61,0x1c00c005702780bc04f01f00ec040005), (89,0x2820ce04f01b80bc05001f00dc040005), (107,0x1fe0d006002fc15c09104701b80bc005), (113,0x5c02c01580a9048823c11a005), (116,0xfe04802000dc05e02780f8060005), (117,0x3fc1c20d0058024411c005), (118,0x7f82fc1620ae04881b8082005), (123,0x3fc1c00cf065831c17e08003601780a0005), (132,0x1fe0d105f8244082005), (133,0x1fe0e006002fc15c09e037017809e005), (141,0x48823c0be005), (143,0xfe048023c0dc05e02080f8060005), (144,0xff07703841bc0d0048823809c005), (145,0x7f03841ba0bc05802b812008002f010007c005), (174,0x97030417e0b105701b8060005), (201,0x4001c20de0500144022005), (204,0x7f034017e0bc057023c0bc005), (218,0xfe07083401820bf05e024011c06e02f0104060005), (225,0x11107f030017e0ae0400178060005)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cb821e8072e00ee00aa8010c124c0043041b0010c1554004304250010c11440043014f0010c1274004304470010c117c004305f90010c114c004304550010c115c0043054b0010c11640043045b0010c1174004304610010c11940043046b0010c11c4004304770010c112c0043058f0010c159c004304850010c00840397006d00e5c11ec0397019b00e5c11fc039704d700e5c120c090101b58218806d6088a01b580f5806d6050601b582ce80862026b0493009ac106c026b0555009ac109c026b064b009ac1124026b061d009ac1114026b0333009ac112c026b058f009ac159c026b0485009ac1574026b0473009ac1274026b0447009ac117c026b05f9009ac114c026b0455009ac115c026b054b009ac1164026b045b009ac1174026b0461009ac15d4026b0431009ac07ac026b0599009ac1194026b046b009ac11c4026b0477009ac0c0c026b013500dac0b44036b061b00dac10ec036b043d00dac0e0c036b038900dac0084036b003500dac1204036b047b00dac120c08fd00fd8249803f6083600fd82aa803f6084e00fd8222803f6066600fd8217803f60cca00fd8212803f6086600fd8248803f6091e00fd8246803f6000200fd8091803f601f200fd807e806d6073201b58221806d6088201b58195806d6065201b5818f806d6062e05648061c10e4018704930061c106c018705550061c10940187003b0061c10bc0187005d0061c1994018704270061c111c018704910061c123c018700c300dac0664036b00db00dac000c036b000100dac0f94036b001900dac1124036b03cf00dac15fc0325019980188066609260199820d8066608660199821080666087e019982148066605b201998169806660b12041e806dc02c401b7004f006dc004401b70439006dc124c01b7041b006dc155401b70425006dc017401b703fb006dc199401b70427006dc036c0333042300ccc10a40333041d00ccc107c033300e100ccc10c40333001300ccc00340333000b00ccc0664036b015700dac02ac036b059b00dac01e4036b043b00dac0b8c08790199821c8066607f601998332806660092019980258066600d60199803e80666087601998171810f20247042f0091c1994024704910091c123c024700030091c0004024703e500c940386006200e182198038605ce00e181728162201b703fb006dc0b6401b702d3006dc0b7c01b7043b006dc10f401b70431006dc004c039500c3821c8030e092600c3820d8030e0aaa00c382128030e007600c382178030e00ba00c381fd8030e0cca00c3824e8030e088e00c3822f8030e0bf200c382298030e08aa00c3822b8030e0a9600c3822c8030e08b600c3822e8030e08c200c382258030e0b1e00c382b38030e090a00c382ae8030e08e600c382488030e091e00c382288030e029e00c380618036e080600db80008036e01c200db808c8036e033a00db80918036e084200db821f8036e085200db82e48036e086200db80ae8036e089200db80dd8036e002a00db808a8036e032a00db80cb8036e097a00db806d815ca02bb040300aec199402bb049d00aec111c02bb045f00aec17e402bb045300aec115402bb045700aec152c02bb045900aec116c02bb045d00aec118402bb044b00aec163c02bb056700aec121402bb055d00aec11cc02bb049300aec106c02bb055500aec109c02bb033300aec0cec02bb033700aec111402bb00df00aec110402bb044300aec037402bb00cb00aec02ec0ae5012382498048e0836012382aa8048e084a012382138048e0746012381d48048e0806012382288048e037a012383358048e032e012381998048e06620123820a8048e0892012382218048e00320123830580452018704510061c10e4018704930061c106c018705550061c10940187003b0061c10bc0187005d0061c0fec018706650061c1274018704470061c117c018705f90061c114c018704550061c115c0187054b0061c11640187045b0061c1174018704610061c112c0187058f0061c159c018704850061c1574018704730061c12440187048f0061c06d4018704210061c10fc018704290061c1724018704310061c030c024704490091c06ec024700ff0091c0054024700010091c0044024701190091c00340247000b0091c0454024701130091c12fc024704af02b94030e036a00c3821f8030e033200c3821c8030e092600c3820d8030e0aaa00c382128030e08a200c380a78030e007600c382178030e00ba00c381fd8030e006200c383328030e084e00c382238030e092200c382478030e091a00c381ed8030e0aae00c380918030e037200c380b48030e089a00c380008030e009e00c380ae8030e061a00c3814e8030a0247043f0091c111c0247048d0091c00c4024705570091c124c0247041b0091c1554024704270091c0f6c0247040b0091c10e4024704250091c11440247014f0091c10bc0247005d0091c03a4024704450091c186c024705a50091c0e740247012301b2406d6087201b58249806d6083601b582aa806d6084a01b58228806d6029e01b5801d806d6085e01b5802e806d607f601b58332806d6093a01b58223806d608be01b582fc806d608a601b5822a806d608ae01b582a5806d608b201b5822d806d608ba01b58230806d6089601b582c7806d60ace01b58242806d60aba01b58239806d6092201b58247806d6037a01b580da8074e089201d3800c8074e01fe01d380018074e023201d380ce8074e022a01d380898074e032a01d380cb8074e097a01d38256815ca036b03fb00dac00ec036b043900dac124c036b041b00dac1554036b042500dac10bc036b005d00dac1144036b014f00dac06f4036b00e900dac1114036b019900dac1994036b042700dac111c036b043300dac1244036b048f00dac1234036b05a500dac06d403a7042300e9c10a403a7041d00e9c107c03a7060300e9c166403a701c300e9c000403a700f900e9c03f403a7019300e9c110c03a7044100e9c0e6403a7032b00e9c0ca403a7031f00e9c0c5c0ac9) (ReplayFast.packedGroup 3 0x21823980086093a002182238008608be002182fc8008608a60021822a8008608ae002182a58008608b20021822d8008608ba00218230800860aea0021821880086088a002180f58008601fa002180278008600960021802480086033a0021805880086084e00218199800860b32002182328008608de002180de80086026a002182118008608520021820e8008603960021821d8008605d600218036800860422002180cd800860432002182618008608d200218010803e60bba00f98195803e601f201d3818e8110a004304930010c106c004305550010c109c004303830010c0e24004101cb82498072e083601cb82118072e085201cb820f8072e083a01cb82188072e07f601cb81708072e036a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4730010c124c0043041b0010c1144004305750010c10c400430021007cc108401f3043f007cc17240851002181fd800860872002183328008609260021820d800860aaa002182128008608a2002180a7800860076002182178008600ba002180618008608120021830e800860c9600218224800860896002182c7800860ace00218242800860aba) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4470010c117c004305f90010c114c004304550010c115c0043054b0010c11640043045b0010c1174004304610010c112c0043058f0010c159c004304850010c15740043) (ReplayFast.packedGroup 0 0x4300c30010c12740043))))))
def a9 : List (Nat × Nat) := [(16,0xfe05f82f015c005), (97,0xbf05e02b80bc005), (109,0x8883fc17e0ae02f0104022005), (112,0xff05f82cc13e005), (126,0x8803841bc0900470138060005), (145,0x4402000e106f0240060005), (174,0x29c0e106881b80bc005), (204,0x7f82fc080005), (218,0x1bc0bf05b82cc14004e0108078022005), (229,0x2800de06002fc16e0a004001380820300158078022005)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d821380136084a004d82488013602c2004d80788013601de004d8220801360886004d802680196086e0065801980196007e0065802a8012a009b042f0026c00c4009b04470026c1234009b02c30026c0784009b04ff0026c073c0401003b8222800ee0872003b8249800ee0836003b82aa800ee084a003b8228800ee029e003b8332800ee093a003b8223800ee08be003b82fc800ee08a6003b822a800ee08ae003b82a5800ee08b2003b822d800ee08ba003b8230800ee0896003b82c7800ee0ace003b8242800ee0aba003b8239800ee0072003b8025800ee01ce003b80d2800ee01ba003b80ca800ee032e003b8259800ee031a0572801cc111400730431001cc114400730665001cc125c00730487001cc01f40073007f001cc065c0073019f001cc06b400730009001cc0374007304b5024f400de085e00378249800de0836003782aa800de084e0037819f800de0816003781fc800de006200378223800de091a003781b2800de06c60037828c800de09fe00378284800de068a00378101800de0402003782c5800de03ca003780c8800de06a200378222800de086a0037805f80b22004304390010c124c0043041b0010c1554004304250010c11440043014f0010c003c004303fb0010c00c4004306650010c111c004304330010c12440043048f0010c016c004301bd0010c0be4004304230010c070c004304290010c10740043041f0010c180c004302a30010c0f8c004305890010c0084006f042f001bc03a4006f0003001bc1114006f03e5001bc17bc0369002181fd80086087200218249800860836002182aa80086084a0021822880086029e002180078008605f2002182118008608520021820f8008605460021821e800860ce20021821b80086086600218018800860b12002181408008604fa0021820e800860c06002180de8008600b6002181fc80086084e0021822380086091a0021806880086015e00218139800860806002181d380086066a0021819e8008606720021822480086088a00218220800860886002182fe800860c220021830a80086058e0021809d8008609fe0021821a80086039a02388007c10e4001f03fb0007c00c4001f06650007c124c001f041b0007c1554001f04270007c1094001f044b0007c111c001f049d0007c126c001f04990007c1254001f048d0007c122c001f04890007c00ec001f042f0007c0174001f00c30007c1024001f00210007c0664001f00f90007c0044001f004f0007c02c4001f00c50007c0364001f012f0007c05a4001f04490007c0f3c001f008b0007c055c001f01530007c0554001f01590007c0544001f01470007c052c001f04450007c0ccc001f00c90007c0f94001f05570007c1664001f04230007c02a4001f00ab0007c10c4001f04290007c1074001f041f0007c01e4001f043b0007c0bb4001f00650007c019c001f059b0007c01c4001f02a70007c0a94001f004d0007c003c006f04c5001bc1284006f0039001bc049c006f0177001bc00dc010f04cd0043c0224010f04cf0043c04b4010f057100ba401e609260079820d801e608520079820f801e6083a00798218801e60aaa00798213801e6079e007980cc801e607f600798332801e6093a00798223801e608be007982fc801e608a60079822a801e608ae007982a5801e608b20079822d801e608ba00798230801e60896007982c7801e60ace00798242801e60aba00798239801e6084a0079824b801e6092a00798245801e6090e007981f9801e605c600798141801e6087a00798042801e600f2008780438034e086e00d380078034e089e00d381be8034e096200d382b98034e093e00d382608034e097200d380928034e01a6019b82668066e06aa019b82678066e025a019b82b88197a02d3019900b4c124c02d3041b00b4c155402d3042700b4c181402d3067b00b4c006402d3043100b4c111402d302df00b4c0e3402d301eb02e84022e07f6008b821c8022e0cca008b82498022e0836008b82aa8022e084a008b801d8022e085e008b802e8022e0186008b82048022e0042008b80cc8022e01f2008b80278022e0096008b80248022e01b2008b80628022e0162008b80088022e0896008b82c78022e0ace008b82428022e0aba008b82398022e093a008b82238022e08be008b82fc8022e08a6008b822a8022e08ae008b82a58022e08b2008b822d8022e08ba008b82308022e08ca008b82378022e084e008b82058022e079e008b8045805a6084601698214805a6083a0169820f805a601c201698218805a6021e01698009805a6088a01698199805a6026a0169821e805a605c60169821d805a600d601698033805a6001e01698054805a6098a016980e0805a6037e016980b48066e02c6019b82b98066e08d2019b82268066e089e019b82548066e06a2019b80538066e068e0366809ac124c026b041b009ac1554026b0427009ac10c4026b010f009ac1114026b0333009ac108c026b0429009ac1074026b040b009ac1024026b0665009ac112c026b058f009ac159c026b0485009ac1574026b0473009ac11b4026b049d009ac111c026b045f009ac17e4026b0453009ac1154026b0457009ac152c026b0459009ac116c026b045d009ac1184026b0467009ac1094026b007d009ac01dc026b000f009ac02ac026b04b1009ac0704026b015f009ac06fc026b0573009ac118c026b044d009ac113c026b04c1009ac12e4026b0343009ac034c026b035501b34022e0042008b82498022e0836008b82aa8022e084e008b81e78022e0076008b821c8022e084a008b82178022e00ba008b80618022e0812008b80cc8022e01f2008b806c8022e018a008b81fd8022e0602008b816c8022e05a6008b816f8022e05fe008b80c98022e0876008b821e8022e0862008b80c08022e0ce2008b80878022e086e008b82228022e071a008b81998022a01f3042f007cc199401f30493007cc106c01f30555007cc109c01f30491007cc123c01f30003007cc006401f30449007cc0f3c0245) (ReplayFast.packedGroup 3 0x1b820d8006e0aaa001b82128006e029e001b82138006e088e001b82058006e067e001b801b8006e0b4a001b82228006e009a001a800ec10e4003b0493000ec106c003b0555000ec1094003b014f000ec1994003b0427000ec1244003b015f000ec06dc003b044f000ec0b14003b0437000ec00cc003b003f000ec01540095001b82498006e0836001b82108006e0852001b82d58006e0862001b820e8006e0872001b82aa8006e084a001b82288006e029e001b83328006e0932001b824b8006e0076001b800e8006e003600718032801c6009600718028801c6034a00718006801c6010201968032c01f400cb007f0032c003400cb019f00cb401360872004d8332801360926004d820d801360aaa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x451001ac053c006b03f9001ac1994006b0427001ac111c006b0489001ac01fc006b00350038c00cc00e301970038c10dc00e301ad0038c0b0c00e302c50038c037c00e306110038c0ffc00e304430038c128c00e3037f0038c078400e304a70038c12ec00e3035d01934006e08a2001b821f8006e087a001b800e8006e085e001b821c8006e0926) (ReplayFast.packedGroup 0 0x1ac124c006b041b001ac1554006b0425001ac1124006b00f3001ac1004006b))))
def a10 : List (Nat × Nat) := [(7,0x5f82f015c005), (13,0x8003f81c20bd05d02c015c0a004f02580bc04001f00c0020005), (14,0xc105e82b810207f01f00ec060005), (16,0x1fc0bf0570178082005), (26,0xa503f81c00d006082f412208002f013c07c03b01980bc056005), (27,0x4001c20de05e82e81600a00370178020005), (28,0x4581fc0ce04f025810006e02f014007c03b01b00cc056005), (29,0x4581fc0ce057027812c08002f014007c03b01b00cc060005), (38,0x1a00c105e82c015c0a0037014409e03e01d80c0020005), (50,0xfe04f02000fe06e02f00f8076033015808003e00e), (124,0x4401fe0de0480104060005), (154,0x53028011e080038418009e02f810407c03b01800ac040005)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x458040801160b3e004582b980116008a005f825b80022004704930011c106c004705550011c1094004704410011c10d40047013b0011c1274004704970011c12540047048f0011c122c004704870011c0684004701a90011c00ac004700290011c02f4004700c10011c1354004700750011c1014004704ab0011c008c00bf01070082400e6083e00398219800e60062003982c4800e6050600398007800e604660039821e800e60b5600398249800e60836003982aa800e6084a00398220800e601e200398200800e60b960039820e800e6086a0039809d800e608a2003981f7800e607f60039824a800e6091e00398245800e6090e0039803f800e60072005f80cb8017e004e005f80d08017e0352005f80158017e0182005f826a8008a004304350010c1144004304930010c106c004305550010c1094004301bd0010c109c0043048f0010c0f5c004303d30010c11340043044f0010c01d4004300290010c05c4004301a10010c02d40043016f0010c065c0043018f0056400760816001d801880076088e001d82468007606ca001d81b1800760a2e001d8284813fa002b000f000ac00c4002b0493000ac106c002b0433000ac1614002b02d5000ac107c002b010102144003e07f6000f83328003e0926000f820d8003e0aaa000f82138003e084a000f821c8003e001e001581fc80056002a001d80cc8007600b6001d817c800760846001d821480076083e001d8070800760546001d821880076087a001d800e8008608120021830280086021e0021822480086079e002180108017e085e005f807c8017e0026005f80088017e009e005f80588017e01b2005f80558017e026a005f80ab8012a004304930010c106c004305550010c109c004304450010c0e34004303330010c10240043011b009040076002a001d8249800760836001d8007800760332001d817c800760846001d821480076083e001d8070800760862001d82aa80076084a001d821c8007600b6001d8332800760922001d824780076003a002181ee8008600260021806d8000a003b0015000ec0664003b0439000ec124c003b041b000ec1554003b0427000ec1094003b0447000ec10bc003b0109000ec0074004304110010c055c004301530010c0564004301510010c1114004305830010c07940043032b0010c0484004300f7019440076002a001d80cc80076085e001d808480076001e001d8249800760836001d817c800760846001d821480076083e001d81518007601c2001d8018800760aaa001d821380076088e001d80768007601ae001d80f280076088a001d808580076079e001d82bf800760c420036800ac003c002b0439000ac0fec002b0665000ac1274002b0447000ac117c002b05f9000ac114c002b0455000ac115c002b054b000ac1164002b045b000ac1174002b0461000ac112c002b058f000ac159c002b0485000ac1574002b0473000ac124c002b041b000ac1554002b0425000ac1144002b014f000ac0054003b0409000ec192c003b0575000ec1874003b0449000ec10c4003b0445000ec1664003b01eb000ec00740043042f0010c0174004300fd0010c013c004300b10010c01240043004b0010c008400bf0421002fc10fc00bf05c902144008607f2002181fd8008609260021820d800860aaa0021821280086037a0021817c80086015a00218211800860396002182148008608760021803381072003b0493000ec106c003b0555000ec109c003b0451000ec0054003b061d000ec1114003b064b000ec1124003b0333000ec112c003b058f000ec159c003b0485000ec1574003b0473000ec1274003b0447000ec117c003b05f9000ec114c003b0455000ec115c003b054b000ec1164003b045b000ec1174003b0461000ec15d4003b0431000ec1024003b0439000ec1094003b014f000ec03ec003b043f000ec06f401a10015821c8005609260015820d800560aaa001582128005608a2001580a780056001e001581fd8005600620015833280056088e00158219800560922001582478005600420015821080056087e001582148005605ea0015817b800560562001581798005605e20015820e80056083e001582e480056087a001582c4800560862001581408005605060015802f8005607ba0015802e80056003a0015807480056088a0015803c8005600060015800a8021e0892008782d28048a00f3004f003cc067400f3004b003cc01fc032d005f821e8017e087e005f821c8017e0926005f820d8017e0aaa005f82128017e08a2005f80a78017e0062005f82138017e088e005f824b8017e091a005f82178017e0036005f80b58017e02da005f802c8017e00ae005f821a8017e086e005f81618017e058a005f827f8017e089e005f80e68017e0316005f81068017e0472005f80cb8017e080a005f80d48017a0037042f000dc124c0037041b000dc108400370429000dc10f4003705ab000dc10740037043f000dc10e400370555000dc109400370451000dc053c00370031000dc109c00370447000dc10cc00370491000dc12340037001d000dc006c00f30449003cc00d400f30445003cc0cd400f301e5003cc080c00f30205003cc179c00f30145003cc181c00f30515003cc10d400f30441003cc13fc00f3013b003cc071c00f30565003cc076c00f301d9003cc110c00f30437003cc050400f30033003cc00fc00f3017300b7400d6089200358228800d6003a0035821c800d609260035820d800d60aaa00358212800d6029e003581fc800d60cca00358213800d6080200358079800d6007600358066800d600e200358025800d600660035801a801e6086e0079819c801e6058a007983088110a00e304010038c114400e306650038c127400e304470038c117c00e305f90038c114c00e304550038c115c00e3054b0038c116400e3045b0038c117400e304610038c112c00e3058f0038c159c00e304850038c157400e304730038c039c00e301a50038c037400e301950038c065c00e304b30038c06340ae5) (ReplayFast.packedGroup 3 0x4010011c03c4004700210011c008c0073027b001cc10ec0073006f001cc00a4007300c7001cc0394007301a1001cc02f4007300c1001cc037c00730197001cc12ac007304c702b94008e09260023820d8008e0aaa002382128008e0882002380788008e001e002382e58008e08620023820f8008e083a002382058008e08a2002380de8008e07de002381fd8008e0062002383328008e093a002382238008e08be002382fc8008e08a60023822a8008e08ae002382a58008e08b20023822d8008e08ba002382308008e0896002382c78008e0ace002382428008e0aba002382398008e08660023821e8008e0b12002382d58008e04660023801c8008e0046004580ca80116032e004581e180116031a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4230011c10a40047041f0011c1554004704250011c1104004704350011c04ec004704510011c06f4004703fb0011c19940047049d0011c111c0047045f0011c17e4004704530011c1154004704570011c152c004704590011c116c0047045d0011c11840047044b0011c163c004705670011c12140047055d0011c11cc004704950011c123c0047) (ReplayFast.packedGroup 0 0x4704930011c106c0047))))
def a11 : List (Nat × Nat) := [(7,0x2fc15c005), (10,0x3f81820bf05e02440bc005), (13,0x4001fc0bd05d02c015c0a004f02580bc04001f00c0020005), (14,0x8003841bc0d00500234112005), (16,0x10107f03841800a803701a00bc05002080f8060005), (17,0xfe07083201800bf05e02a00dc05e0278104060005), (26,0x7f03801820bd057027812c09102f013c07c03b01b00cc060005), (56,0x25e0fe04001b80bc05002780f8076005), (60,0x11107f02b810007f037017807c03b01980c005e00e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x451000ac003c002b0665000ac109c002b0447000ac10cc002b0491000ac123c002b048d000ac102c002b00150011c1044004701530011c0554004701590011c0534004700010011c1114004700c50011c0364004703330011c169400470023001cc108c00730429001cc172c00730431001cc004c007305b3001cc07b4007301f302b24008e000e002381808008e060600c8800ac102c002b0493000ac106c002b0555000ac1094002b0007000ac0014002b0063000ac0f74002b0451000ac06f4002b000f000ac0fec002b0427000ac047c002b00e9000ac1114002b0391000ac0ccc002b05b3000ac0f94002b0013000ac186c002b0431000ac1a1c002b05cb02144001e001e000780188001e09260007820d8001e0866000782108001e087e000782148001e0b0a041e8002c10cc000b048d0002c003c000b042f0002c1534000b04930002c106c000b05550002c109c000b026f0002c1144000b03ef0002c00c4000b04250002c111c000b01bd0002c0054000b04230002c10a4000b041f0002c172c000b04310002c0614000b00050003c1044000f014d0003c1114000f00070011c1124004700170011c0114004700390011c1624004700230043c08cc010f03f90043c144c010f02650043c13fc010f02cb0043c140c010f02530103400e609260039820d800e60aaa00398212800e6029a00398222800e6028600398208800e6084600398214800e6083e00398219800e6091a00398007800e60a9a00398213800e604de003981f7800e607f600398018800e6093a00398223800e608be003982fc800e608a60039822a800e608ae003982a5800e608b20039822d800e608ba00398230800e608ca00398235800e608e20039823b800e60896003982c7800e60ace00398242800e609120039813d800e6049e00398153800e605520039821d800e604ca003981f3800e60bda00398114800e60456003982b2800e60aa60039829d800e6064a003981b9800e603aa003981cf800e606ee00398288800e603fa00398111800e609fe00398282815b20047000f0011c008c00730493001cc106c00730555001cc10940073014d001cc111400730411001cc108c00730429001cc107c00730433001cc12340073054d001cc109c0073026f001cc0fbc007303fb001cc00c40073049d001cc111c0073045f001cc17e400730453001cc115400730457001cc152c00730459001cc116c0073045d001cc118400730465001cc11ac00730471001cc11dc0073044b001cc163c00730567001cc121400730487001cc10f400730589001cc08cc00730283001cc0994007303eb001cc17ac00730565001cc18040073032d001cc0714007303ff001cc14dc00730549001cc07f4007301c9001cc154c00730523001cc092c00730539001cc0dfc007303ed001cc089404b1002382498008e0836002382aa8008e084a002380a68008e088a002382088008e0866002382468008e0a9a002382138008e04de002381f78008e093a002382238008e08be002382fc8008e08a60023822a8008e08ae002382a58008e08b20023822d8008e08ba002382308008e08ca002382358008e08e20023823b8008e0896002382c78008e0ace002382428008e0652002381958008e0c02002382b28008e09ee002381928008e04ca002382a18154a000f04330003c1234000f042f0003c1534000f04930003c106c000f05550003c109c000f026f0003c00c4000f06210003c080c000f0039010240016085e000580078001609260005820d80016002a00058211800160852000582e5800160862000580c280016083e00058228800160aaa0005821280016037a0005821980016091a000582a680016084e000581378001607de000581fd800160cca00058225800160b1e000582b380016090a000582ae8001608e60005823680016093a000582238001608be000582fc8001608a60005822a8001608ae000582a58001608b20005822d8001608ba000582308001608ce000580118001608920005809980016002e000582228001607220005802f80016000e0005813d80016049e0005821d8001604ca000581f3800160bda00058114800160aca0005831c80016065a000582958001608c6000580bf80016000a008780ca8021e033e000a8003c0fec000f04330003c1234000f000f0003c1534000f04510003c124c000f041b0003c1554000f04250003c06f4000f00150003c108c000f04290003c172c000f04310003c0614000f00170003c109c000f04450003c0e44000f005f0003c107c000f026f0003c0fbc000f00310003c1994000f044b0003c163c000f05670003c1214000f055d0003c11cc000f049d0003c111c000f045f0003c17e4000f04530003c1154000f04570003c152c000f04590003c116c000f045d0003c1184000f04650003c11bc000f043d0003c1624000f02330003c0994000f05eb0003c1594000f06010003c0cb4000f05370003c11a4000f018d0003c001c010f01970043c067c0019005f82228017e0866005f82468017e0652005f81958017e0c02005f831c81592008b04930022c106c008b05550022c109c008b000f0022c0e44008b04330022c1234008b042f0022c1534008b026f0022c0fbc008b03fb0022c080c008b02050022c0514008b05f50022c011400bf0265002fc0f9c00bf0233002fc17b408750045801880116088e0045821980116091a00458277801160aca004580e3801160af60045827f8011607fe0045829b801160a92004580ef8148a004704930011c106c0047042f0011c0054004704230011c10a40047041f0011c10cc0047048d0011c003c0047054d0011c1554004704270011c09bc004700310011c111c0047033f0011c1884004702050011c080c004706070011c187c004701450011c00e4004704450011c008c008b03f90022c1454008b04ff0022c0a8c008b01c70022c0b2c008b01d902b24005605f20014801cc124c0073041b001cc155400730427001cc111c00730391001cc16940be9) (ReplayFast.packedGroup 3 0x5824780016000a001581ee8005600c60015800a800e608920039800c800e601fe00398001800e6002200398058800e60232003980ce800e6022a0039801c801160846004582d6801160852004582db801160b960430801cc003c007303fb001cc00c400730493001cc106c00730433001cc1614007302d5001cc107c0073043b001cc056c0851002382288008e093a002382238008e08be002382fc8008e08a60023822a8008e08ae002382a58008e08b20023822d8008e08ba002382308008e0896002382c78008e0ace002382428008e0aba002382398008e032a002380cb8008e095a0023825e815ca002b0493000ac106c002b0555000ac1094002b0007000ac0014002b0063000ac0f74002b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4570002c152c000b04590002c116c000b045d0002c1184000b044b0002c163c000b05670002c1214000b055d0002c11cc000b04930002c106c000b04510002c0014000f00830003c15d4000f04230003c10c4000f05cb02144001608a200058249800160836000582aa80016084a0005800380016037a000580078001607f600058332800160922) (ReplayFast.packedGroup 0 0x2c003c000b049d0002c111c000b045f0002c17e4000b04530002c1154000b))))
def a12 : List (Nat × Nat) := [(2,0x3f817e005), (17,0x17e07f02000dc05e02e816407c005), (47,0xfe07703781a008e04001b80c205e02700f8040005)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x782aa8001e084e0007813c8001e067e000781ed8001e000e00158222800560b4a001580f28005604060015800e80812000f042f0003c0054000f068500034005609260015820d800560aaa001582138005607b60015821780056067e0015824680056088e00158018800560a9e0015813c8005608720015822880056012a0015821280056029e0015810180056040a001580a280056003a001580c08005608760015800a800e607f20082800ac124c002b041b000ac1554002b0427000ac0f6c002b033f000ac1234002b0447000ac00c4002b054f000ac09e4002b0439000ac1144002b0095000ac1094002b01bd000ac016c002b014f000ac0014002b0315000ac0fd4002b0039000ac19c4002b0289021b4001e085e000782498001e0836000782aa8001e084e0007819f8001e091a000782238001e0062000782a78001e04f20007821c8001e08a20007804a8001e084a000780de8001e029e0007800380056002a004d81fc80136060a004d8041801360876004d80c080136009a0087821e8021e056a0087815b8021e01c60087827f8021e039a0200800ac0054010f04510043c124c010f041b0043c1554010f04250043c10e4010f014f0043c06f4010f00950043c001c010f04270043c0f6c010f042f0043c0cfc010f048d0043c111c010f00310043c153c010f02790043c0014010f04950043c1244010f01110043c0c54010f03f50043c00e4010f043b0043c0604010f01290043c0a6c010f029d0043c0804010f04ff0043c1134010f01dd0043c077c010f017d0043c10dc010f04430043c0654010f01410043c03bc010f019f0043c06ac010f0221006a4005608a200158249800560836001582aa80056084a0015821c80056029e001580de80056012a0015800380056085e0015821380056067e0015824680056088e00158018800560a9e0015813c8005601460015800a8021e060a008780418021e0876008780c08021e009a0087821e8021e056a0087815b8021e01c60087827f8021e039a02008026c0fa4009b03050026c1234009b042f0026c111c009b00310026c153c009b04930026c106c009b05550026c109c009b02790026c10e4009b04510026c0254009b04250026c06f4009b005b0026c053c009b06650026c19c4009b004d0043c10dc010f00710043c0b0c010f00490043c13fc010f03e70043c0734010f02010043c0954047d008381828020e09260083820d8020e0aaa008382138020e07b6008382178020e067e008382058020e091a008382238020e0062008382a78020e0872008382288020e012a008382128020e037a0083802d8020e029e008380028020e0cca008382258020e0b1e008382b38020e090a008382ae8020e08e60083824e8020e08be008382fc8020e08a60083822a8020e08ae008382a58020e08b20083822d8020e08ba008382308020e08ca008382378020e0922008381f98020e01060087815c8021e056a0087815b8021e089e0087821b8021e09fe0087809f8021e007a0087802a8021e0346008780248021e032a008780cb8021e07ce008782098021e0312008781438021e08d2008782808021e0a6203608041c0fcc010703050041c124c0107041b0041c1554010704270041c0f6c0107042f0041c0cfc0107040b0041c1234010704470041c00c40107054f0041c09e4010704390041c1144010700950041c1094010701bd0041c016c0107014f0041c0014010706650041c10f4010706710041c0134010704370041c01c4010702c30041c0124010704ff0041c0f9c010700450041c18d40107028b0041c162c010705010041c14c406c1004580188011609260045820d801160aaa0045821380116084a004582198011608560586800ac0294002b00a3000ac124c002b041b000ac1554002b0427000ac0f6c002b042f000ac0cfc002b048d000ac111c002b0031000ac153c002b0279000ac10e4002b0451000ac0254002b0425000ac06f4002b005b000ac053c002b0005000ac1244002b0315000ac0054008b00390022c10ec008b01810022c04a4008b029b0022c0a74008b02010022c13fc008b044d0022c0774008b01df0022c05f4008b04370022c110c008b01950022c0504008b01a3001e400e6087a00398249800e60836003982aa800e6084e003981ed800e608160039821c800e608a20039804a800e6084a003980de800e600b6003980a7800e6000a00398018800e60cca00398225800e60b1e003982b3800e6090a003982ae800e608e600398236800e6093a00398223800e608be003982fc800e608a60039822a800e608ae003982a5800e608b20039822d800e608ba00398230800e608ce00398246800e605260039814a800e6001e0039827f800e6089a00398029800e6034200398025800e6032a003980cb800e607d6003980bd800e6082a00398231800e6055600398292800e60a1e0360800ac10bc002b0493000ac106c002b0555000ac109c002b0279000ac1234002b0447000ac00c4002b054f000ac0f6c002b0005000ac0c54002b033f000ac10e4002b0451000ac0254002b0425000ac06f4002b005b000ac053c002b0671000ac10dc002b03c3000ac065c002b01a1000ac003c002b043b000ac0604002b0129000ac0a6c002b0201000ac077409fd000f82498003e0836000f82aa8003e084a000f82478003e0522000f814a8003e086a000f82268003e027200288003c124c000f041b0003c1554000f04270003c0f6c000f042f0003c0cfc000f040b0003c1234000f04470003c00c4000f054f0003c09e4000f00050003c1244000f03650003c0d8c000f00070007c13e4001f050b0007c1424001f03450007c0c54001f02010007c162c001f00370007c13ac001f034f0007c0ad403c5000782008001e09260007820d8001e0aaa000782138001e07b6000780188001e084a000782238001e091a0007827f8001e0256000781ab8001e01de04428002c124c000b041b0002c003c000b00050003c0b74000f05b10003c108c0851) (ReplayFast.packedGroup 3 0x8382128020e08720083802d8020e000a008382198020e0406008381028020e0c0e008380a28020e08820083821a8020e03020083809d8020e08760083801c8020e009a008382268020e07b20083818a8020e0a2a0083827f8020e0416008380e38020e0ad20083827681592009b04930026c106c009b05550026c1094009b04350026c1104009b013b0026c123c009b01030026c01d4009b00a70026c031c005100398220800e6092a00398247800e607ea0039814a800e6001e00398226800e6018e00398081802f2002b03e3000ac0014002b0031000ac111c002b048d000ac0854002b0217000ac082c002b050d027f4001e091a000782178001e088e000780188001e0a9e000782498001e0836))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x87804a8021e09260087820d8021e0aaa008782128021e00b6008780a78021e0c4e0087821e8021e0ce2008783088021e058a0436801cc110400730493001cc106c00730555001cc109400730295001cc00e4010f013702264020e085e008383428020e091a008382238020e0062008382a78020e09260083820d8020e0aaa008382138020e04f2) (ReplayFast.packedGroup 0 0x21e08860087821c8021e08a2))))
def a13 : List (Nat × Nat) := [(2,0x17e005), (3,0x7f03841820ae02f0104020005), (7,0x4a01820b905b80e0060005), (10,0x37816e0a004f823811a005), (28,0x6403041720b70308140060005), (34,0xc105d02cc082005), (38,0x6402a00f20610280104060005), (65,0x3401820ae04f81b80c205002080f8020005), (67,0x3f81980c105e82b80c205e0280104078005)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4408013c0fd4004f04510013c124c004f041b0013c1554004f04250013c10e4004f014f0013c0254004f043b0013c0604004f03e90013c1004004f00310013c1884004f04270013c0cfc004f01bd0013c016c004f04330013c1234004f0027001cc00e4007704f9001dc0a840077036f001dc08ec00770223001dc14e40077053b001dc14f40077039301d6400e6086e003981fa800e6081600398228800e609260039820d800e60aaa00398212800e6037a00398018800e6088e00398248800e6091a0039827f800e603c600398285800e6053e003981b0800e6089a003981aa800e602fa00398227800e6032a00398044800e6034e00ac8013c1004004f00310013c1884004f04930013c106c004f05550013c109c004f033f0013c102c004f04510013c1994004f044b0013c163c004f05670013c1214004f055d0013c11cc004f049d0013c111c004f045f0013c17e4004f04530013c1154004f04570013c152c004f04590013c116c004f045d0013c1184004f04650013c11bc004f04250013c1234004f01dd0013c0784004f04ff0013c110c004f050b0013c0a7c004f00ef0013c0d84004f03630013c1134004f05310013c05f4004f04690013c0654004f00cb0013c06b401bd0025821980096091a00258275800960aca002582718009600620025831080096088e0025824b8009601c6002580b28009603ba00258106813fa002f042f000bc1a14002f0431000bc1004002f0031000bc1884002f0493000bc106c002f0555000bc109c002f033f000bc001c002f0423000bc10a4002f041d000bc10e4002f0451000bc0254002f0425000bc06f4002f005b000bc053c002f0005000bc1994002f044b000bc163c002f0567000bc1214002f055d000bc11cc002f046d000bc1274002f0447000bc117c002f05f9000bc114c002f0455000bc115c002f054b000bc1164002f045b000bc1174002f0461000bc119c002f0433000bc1234002f048b000bc121c002f03f3000bc1564002f043d000bc19c4002f0437000bc00e4002f03f9000bc005c004b02010012c1374004b05650012c13d4004b00870012c01c4004b00490012c012c004b007d0012c01fc004b01970012c069c004b03e70012c067c004b01ad0012c02b4004b00090012c0374004b03f50012c0f7c004b04d50012c12d4004b02870012c00ec004b04630012c009c004b03b30012c009400eb007502264021e0062008782498021e0836008782aa8021e084e008782128021e088e008782468021e01e2008780778021e0882008782218021e039e008781bf8021e09fe0087828c80c9a010703f30041c10c4010704010041c1144010704930041c106c010705550041c1094010704390041c053c010700050041c19940107044b0041c163c010705670041c12140107055d0041c11cc0107046d0041c1274010704470041c117c010705f90041c114c010704550041c115c0107054b0041c11640107045b0041c1174010704610041c119c010700710041c01240107004b0041c0f9c0107007d0041c01fc010701970041c067c010701ad0041c0024010700dd0041c0f7c010704b50041c0a1c0107052d02314005e0872001782288005e012a001782498005e0836001782aa8005e084a001780a78005e0ce20017821b8005e0d0a001782188005e0846001782148005e083a001780de8005e00b6001783328005e03c2001782218005e01de001780388005e00960017803e8005e00fe001780cb8005e033e001780d38005e035a001780048005e015a001781fa8005a00730439001cc114400730095001cc124c0073041b001cc155400730425001cc053c00730671001cc10dc007301bd001cc127400730447001cc117c007305f9001cc114c00730455001cc115c0073054b001cc11640073045b001cc117400730461001cc112c0073058f001cc159c00730485001cc157400730473001cc00e4010701970041c0f0c0107018d0041c18dc0ae50039821c800e608a20039804a800e609260039820d800e60aaa00398212800e6029e00398338800e6086e00398217800e60d0a00398218800e6006200398310800e6084e0039819f800e6000e00398211800e608520039820e800e6037a0039802d800e60cca00398219800e6091a003980cf800e6034a003980d3800e6035a00398025800e607d60039803b800e600fa00398056800e60012003981fa800e6002e00398100800e604b60039812f800e60252003981bc80892002f03df000bc00c4002f0621000bc112c002f058f000bc159c002f0485000bc1574002f0473000bc11b4002f049d000bc111c002f045f000bc17e4002f0453000bc1154002f0457000bc152c002f0459000bc116c002f045d000bc1184002f0467000bc125c002f048d000bc07e4002f01dd000bc0784002f04ff000bc110c002f020d000bc0f1c002f0345000bc12d408c50007821c8001e08a20007804a8001e09260007820d8001e0aaa000782128001e037a0007802d8001e029e000782178001e000a000780188001e084e000782238001e0866000782468001e04f2000782a78001e000e001782248005e010e001782228005e066a001780f28005e0406001781028005e0bce001783038005e028a001780418005e0302001780268005e08620017821d8005e089a0017800b800e60072008b81ec8022e0d06008b818a8022e008a008b81fc8022e0a2a008b83138022e09fe008b80ed8022e038e05648043c001c010f04490043c1234010f042f0043c111c010f00310043c153c010f04930043c106c010f05550043c109c010f02790043c10e4010f04510043c0254010f04250043c06f4010f005b0043c053c010f00050043c04cc010f00f30043c0f8c010f06850043c020c010f03a90043c0e8c010f033d0043c0ce4010f05ff0043c1104010f04430043c028c010f00870045c0c54011700390045c10ec011701810045c188c0117029b0045c10f4011704ff0045c083c011706250045c15a40117063d0045c137c0411) (ReplayFast.packedGroup 3 0x44f0013c10dc004f013f0013c00f4004f00550013c02dc004f00490013c019c0159002582288009609260025820d800960aaa00258212800960872002580a780096012a0025800b800960876002580c08009607d2002582178009600620025831080096084e0025819f80096000e002580de8009600b6002582238009608660025824a80096091a002581008009609d6002582b28009609ca0025827380096004a002781fa8009e004e003981d2800e607ae003981e9800e6047600398226800e6054200398227800e602fa00398285800e6032a003980d3800e6036200398056800e601120039821b800e603c20039810f800e6088600398290800e601de0039809e800e60aa2003980b7800e6026e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x621000bc124c002f041b000bc001c002f0423000bc10a4002f041f000bc1074002f0439000bc1144002f0095000bc1554002f0425000bc06f4002f005b000bc053c002f0665000bc111c002f0433000bc1244002f048d000bc005c004b043b0012c1624004b01810012c0094004f01290013c0734004f03f90013c13fc004f02bd0013c0aec004f) (ReplayFast.packedGroup 0 0x2f042f000bc00c4002f))))
def a14 : List (Nat × Nat) := [(3,0x3f81820ae02f0104020005), (11,0x1fc0e105802b811e05e0278104020005), (65,0x3f81be0b805b82b813c08002f014009e03e01d80cc060005)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x982aa80026084e0009813c8002608a200098212800260872000980a780026000a00098332800260866000983428002600360009821d800260b12000982d580026006a0009820c8002607b6000981ea8002607b20009822480026089e000982268002601e6000980be80026032a000980cf80026034a000980d680026035e000980d98002601be0009806e800260012003b80b3800ee00b2003b802b800ee086a003b821b800ee056a003b8189800ee07ea003b814d800ee0306003b827f800ee0206003b80ee800ee0882003b80e880802001303ff0004c1124001304310004c10e4001306650004c1274001304470004c117c001305f90004c114c001304550004c115c0013054b0004c11640013045b0004c1174001304610004c112c0013058f0004c159c001304850004c1574001304730004c1264001304890004c01240013004b0004c01ac001304d90004c0024007703e1001dc132400770573001dc1284007704ab001dc033c00770117001dc0434094500358219800d6006200358249800d6083600358210800d608520035820f800d60b120035821d800d6087e00358002800d6088e00358246800d6061e00358188800d607ea0035815b800d6005a0035814d813fa0037042f000dc1a1400370493000dc106c00370007000dc108400370429000dc10740037048d000dc111c00370031000dc10fc0037054f000dc155400370427000dc09e400370451000dc109400370439000dc053c00370005000dc0fcc00370559000dc10f400370017000dc1064003703a1000dc0e94003703db000dc0f5400370449000dc113c003700f3000dc062c00370071000dc065c0037019f000dc006c006b0059001ac015c006b0435001ac10dc006b0291001ac061c006b0313001ac0804006b02c3001ac073409fd001b82248006e0862001b82498006e0836001b82aa8006e084e001b813c8006e08a2001b82128006e0872001b80a78006e0cca001b80258006e07d6001b803b8006e0066001b803e8006e0c22001b821b8006e0012001b82218006e07be001b80f08006e006a025a800bc124c002f041b000bc001c002f0421000bc10a4002f0559000bc107c002f048d000bc10bc002f0447000bc00c4002f043f000bc153c002f0555000bc109c002f0279000bc10e4002f0005000bc1094002f030f000bc0c44002f027f000bc0a44002f001b000bc01640869000782288001e09260007820d8001e0aaa000782128001e0872000780a78001e085e000780188001e0cca000782138001e00b6000780de8001e012a000780038005e0846001782148005e083a001780108005e002e003b8222800ee066a003b80f2800ee00760051821e801460ab20051821d801460302005180138014607ca005182fd8014600a2006780248019e00ce00758036801d60152007580d38065200a304310028c199400a304930028c106c00a30051003ac02e400eb059b0005400ee085e003b800b800ee088a003b80f2800ee0926003b820d800ee0aaa003b8213800ee066a003b8228800ee084a003b821c800ee029e003b804a800ee000e003b8211800ee0852003b8010800ee083a003b80de800ee00b6003b8018800ee0cca003b8338800ee086e003b8012800ee07ca003b82fd800ee0862003b8032800ee0096003b8028800ee034a003b8006800ee010201968012c10bc004b00310012c111c004b04330012c1234004b02030012c0814004b01dd0012c0764004b04ff0012c071c0ac90017800b800960892002582178009608a200258249800960836002582aa80096084a0025821c80096029e0025804a80096000e002582118009608520025801080096083a002580de8009600b600258018800960cca0025821380096026600258079800960bf60025834280096004a003b821e800ee0ab2003b821d800ee0302003b8013800ee067a003b819c800ee0882003b8221800ee0072003b8073800ee035a003b8024800ee00da0194801cc100400730665001cc127400730447001cc117c007305f9001cc114c00730455001cc115c0073054b001cc11640073045b001cc117400730461001cc112c0073058f001cc159c00730485001cc157400730473001cc037c007300dd001cc032c007300bb02b94009e085e002781018009e028a02048012c124c004b041b0012c1554004b04250012c005c004b04490012c03cc004b04390012c1144004b00950012c053c004b01330012c1004004b042f0012c001c004b04230012c10a4004b00210012c1074004b01bd0012c016c004b06650012c1274004b04470012c117c004b05f90012c114c004b04550012c115c004b054b0012c1164004b045b0012c1174004b04610012c112c004b058f0012c159c004b04850012c1574004b04730012c109c004b00710012c012c004b007f0012c065c004b01ad0012c199c004b00df0012c0374004b00250013c0cf4004f03390013c1104004f04430013c02ec004f00cb02b940096085e00258342800960062002582fd80096040600258102800960c2e002580a2810d2002f042f000bc1144002f0493000bc106c002f0555000bc1094002f0439000bc053c002f0095000bc001c002f0423000bc10a4002f0021000bc00c4002f0427000bc111c002f033f000bc1884002f00170012c1114004b05a50012c0794004b02030012c0814004b05f50012c0e64003900218249800860836002182aa80086084e0021813b8008604e6002180c080086086e0021821d800860ce2002182ac810f2002f042f000bc00c4002f0621000bc124c002f041b000bc1554002f0427000bc0cfc002f0007000bc108c002f0429000bc1074002f0439000bc1144002f0095000bc1094002f01bd000bc016c002f014f000bc111c002f048d000bc005c004302030010c0814004306070010c0514004304410010c10d4004301810010c03c40043013b0010c10ec004300210012c1564004b001d0012c10f4004b05bf0012c020c004b06710012c141c004b04370012c077409fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9801880026000e0009821f800260a9e00098249800260836000982aa80026084e0009813c800260842000982148002608a200098212800260872000980a7800260012003b8012800ee0406003b8102800ee004e003b8303800ee086a003b8220800ee01e2003b800d800ee087a003b82ac800ee0876003b801a800ee005a003b81ec800ee00e6044c800dc10e400370493000dc106c00370555000dc109400370437000dc015c00370451000dc053c00370665000dc109c00370491000dc00cc0037004b000dc015400370071000dc057c007d000982008002609260009820d80026000e000982108002608520009820f80026083a0009824680026085e000982238002600620009821f800260a9e) (ReplayFast.packedGroup 2 0x2f0493000bc106c002f0007000bc1084002f0429000bc107c002f048d000bc10bc002f0447000bc00c4002f043f000bc153c002f0555000bc109c002f0279000bc1144002f0425000bc10e4002f014f000bc0014002f03a9000bc1784002f030f000bc00d4002f027f000bc005c0077068502b440026091a0009821780026088e))))
def a15 : List (Nat × Nat) := [(3,0x1fc0ae02f0104020005), (4,0x7f034015c05e02780f8020005), (11,0x3f81a20ae02f00f8020005), (13,0xfe05702b00bc05002780f8076005), (16,0xd982c415c091037010407c005), (18,0x3401600ad0500238020005), (19,0x3401600a90500238020005), (26,0x10005b02c015c0a0037010007c005), (28,0xa701b80bc0500278134092005)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43b0016c1564005b022d0016c10f4005b05eb02b2400ae0866002b8246800ae085e002b82a6800ae0926002b820d800ae0aaa002b8213800ae04de002b81f7800ae000a002b8101800ae0c520204800bc10cc002f048d000bc10bc002f054d000bc124c002f041b000bc1554002f0427000bc09bc002f03ef000bc0014002f0031000bc1094002f0447000bc1084002f043f000bc10a4002f054f000bc107c002f00170015c0ea40057039b0015c098c0057064301304005e091a001782178005e088e001780188005e087e001782a78005e0866001782a68005e09260017820d8005e0aaa001782138005e04de001781f78005e000a001781018005e040a0017832c818a2001304330004c12340013042f0004c001c0013054d0004c124c0013041b0004c1554001304270004c09bc001303ef0004c1144001300050004c1094001301bd0004c0024002f043b000bc00ac002f00170016c100c005b039b0016c0cd4005b033d0016c0ce4005b02610016c18b4005b04450016c1104005b04430016c0f9c005b00390016c039402f1002b8228800ae0926002b820d800ae0aaa002b8212800ae037a002b8219800ae091a002b82a6800ae084e002b8137800ae07de002b8002800ae0062002b8223800ae07ca002b8315800ae0a9e002b82fd800ae0862002b8099800ae088a002b81c8800ae04c6002b832480982002f0009000bc10ec002f0451000bc124c002f041b000bc1554002f0425000bc06f4002f0433000bc1234002f042f000bc001c002f054d000bc109c002f026f000bc0fbc002f0005000bc00c4002f0665000bc1274002f0447000bc117c002f05f9000bc114c002f0455000bc115c002f054b000bc1164002f045b000bc1174002f0461000bc112c002f058f000bc159c002f0485000bc1574002f0473000bc1254002f048f000bc080c002f0205000bc009c002f0629000bc181c002f061f000bc10d4002f0391000bc1104002f013b000bc01bc002f0445000bc03c4002f0029000bc031c002f00e5000bc0684002f00c1000bc037c002f0197000bc02ec002f04c702b94002608660009824680026085e00098003800260a9a00098249800260836000982aa80026084e000981378002607de0009800280026084a00098247800260012001782018005e07360017819a8005e067a0017819c8005e04c2001782228005e0882001782218005e07ce001781138005e00720017821a8005e01ca001780308005e0276002a8004c1144001304930004c106c001305550004c1094001301bd0004c10cc0013048d0004c10bc001300070004c1534001304270004c09bc001303ef0004c0014001300310004c111c00130009000bc1114002f0391000bc19fc002f0263000bc0984002f03e5000bc153c002f022d000bc1594002f0245000bc17ac087900098217800260062000980048005e0c42001782fd804ca001304330004c12340013042f0004c001c0013054d0004c124c0013041b0004c1554001304270004c09bc001303ef0004c0014001300310004c00940013067f0004c080c001302050004c009c001303850004c181c0013061f0004c110400130009000bc108c002f0429000bc1564002f00170016c1594005b022d0016c099c005b03eb01254005e09260017820d8005e0aaa001782128005e01e20017821a8005e0276001782198005e091a001782a68005e084e001781378005e000a001782478005e09de001780ed8005e0ac2001782218005e07ce0017801c8005e01ca002a8004c124c0013041b0004c1554001304250004c10bc001300310004c109c001300070004c09bc001304330004c12340013054d0004c080c001302050004c181c001304410004c03c40013061f0004c00140013067f0004c0e64001300270004c0094001304470004c0024002f001d000bc04c4002f03f9000bc1454002f00170016c13fc005b04490016c04cc005b01c70016c189c005b055f02b2400760926001d820d800760aaa001d82128007601e2001d801880076088e001d82468007607ea001d814980076001e001d827f8007601ca001d80ef8007600720442800bc0074002f040b000bc00c4002f0447000bc10cc002f048d000bc1454002f02b9000bc13fc002f01c7000bc1424002f0565000bc0d84002f01db000bc101c002f053101ad40026086600098249800260836000982aa80026084e0009813780026000a0009833f800260716000981c2800260b1a0009830f8002600620009830380026084a000981cb80026072a000981cc80026086e0009822380026091a0009821e80026008a0009804280026002e00098098800260012002d828a800b60892002d827f800b60592002d8026800b60a12002d8226800b6075e03b8800bc10dc002f0085000bc187c002f0451000bc124c002f041b000bc1554002f0425000bc06f4002f0031000bc111c002f048d000bc0fd4002f0305000bc0a4c002f0069000bc13fc002f0197000bc145c0b8100098249800260836000982aa80026084a000982138002604de00098002800260cfe000981cc80026003a000982058002600620009822380026091a00098098800260c6a0009828a800260b160009827f800260a620009828480d82000f04510003c10e4000f00070004c026400130631021d4001e091a000782178001e088e000780188001e000e0009821f800260a9e00098249800260836000982aa80026084e0009813c800260842000982148002608a200098212800260872000980a780026002e00098004800b6088a002d80f2800b6004a002d8101800b6040a002d8013800b6086e002d8303800b6086a002d8220800b60276002d801d800b60066002d821e800b60ab2002d821d800b6006a002d8016800fe07b2003f80398113200770439001dc124c0077041b001dc155400770425001dc10dc00770057001dc10d40077043f001dc001400770665001dc12440077048f001dc012c00770053001dc015400770029001dc0104007703f5001dc0fe40625) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2d8230800b60896002d82c7800b60ace002d8242800b60aba002d8239800b6084a002d8247800b60056002d8101800b6040a002d8013800b60732002d81c8800b60c0e002d821a800b60bae002d8222800b60882002d809d800b60892002d8078800b60052002d82f8800b601ca002d808e800b60ae6002d806f800b6097601148004c1144001304930004c106c001305550004c1094001300070004c005c001301bd0004c10cc0013048d0004c10bc0013054d0004c109c0013026f0004c0fbc001300050004c00c4001304470004c0024005b04110016c0534005b02630016c0984005b04450016c0cd4005b002b0016c0f94005b054f0016c17ec005b04230016c10c4005b04290016c1924005b) (ReplayFast.packedGroup 2 0xb6085e002d8018800b60862002d82fd800b60866002d8246800b60a9a002d8249800b60836002d82aa800b6084e002d8137800b6000a002d8332800b6093a002d8223800b608be002d82fc800b608a6002d822a800b608ae002d82a5800b608b2002d822d800b608ba))))
def a16 : List (Nat × Nat) := [(3,0xfe0570178020005), (4,0xfe02f00f8020005), (11,0x578100020005), (14,0x3041720b704882340dc05e0278124060005), (21,0x1dc0d00578280020005), (22,0x68030415e08003701780700300100078020005), (29,0x2c015c0ac05402800dc06802000f8054005)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1824880006091e0001824680006007200018224800060aae000181ed80006007e000182228000601ea00018074800060002001b80dc8006e009e001b82268006e0092001b80208006e04ea001b81388006e086a001b800d8007e003e0045821e801160ab2043a8020c10fc008300050020c00d4008302950187400e6000e00398249800e60836003982aa800e6084a0039821c800e600ba003981ee800e608a200398332800e6092200398247800e603760039807f800e600720000801fc124c007f041b001fc10e4007f000d001fc1084007f0429001fc10fc007f0007001fc1554007f0425001fc0174007f03dd001fc109c007f0447001fc102c007f05a5001fc0f6c007f0123001fc064c007f00c5001fc0364007f0039001fc057c007f01630064400e6000e00398249800e60836003982aa800e6084a0039821c800e600ba00398332800e608a2003980a7800e6009e00398024800e6033a0039820e800e600f2003980ca800e6087a00398036800e60ab2043a8006c001c001b04930006c106c001b05550006c1094001b005d0006c1144001b014f0006c0f74001b00050006c109c001b04470006c06f4001b00950006c03a4001b011f0006c1114001b002d0006c102c001b05a50006c03f4001b00110006c0674001b01950006c065c001b000d001cc10c4007305d3001cc0e64007305990019c10c4006704450019c0014006704470019c0854006705df010b400360cca000d824e80036088e000d822f800360bf2000d82298003608aa000d822b800360a96000d822c8003608b6000d822e8003608c2000d8225800360b1e000d82b380036090a000d82ae8003608e6000d81f1800360026000d8006800ce001600338265800ce096e05728016c1144005b00950016c124c005b041b0016c1554005b04250016c06f4005b00070016c0174005b014f0016c0f74005b06650016c1244005b048f0016c1124005b00190016c03fc005b00030016c0464005b019d0016c044c005b0023008a4002609260009820d800260aaa00098213800260816000981ed8186a000f04510003c0014000f00310003c1274000f04470003c117c000f05f90003c114c000f04550003c115c000f054b0003c1164000f045b0003c1174000f04610003c112c000f058f0003c159c000f04850003c1574000f04730003c124c000f041b0003c1554000f04270003c1094000f042f0003c001c001304090004c192c001305750004c18740013011b0004c1124001304310004c11140013033f0004c1884001302150004c085c001305d30004c0e640bbd000782178001e08a2000780188001e09260007820d8001e0aaa000782128001e000e0009800b80026037a00098004800b60126002d804b800b6011a002d821d800b60862002d821e800b60bf6002d82ac800b60852002d8211800b6013a002d804d800b6013e002d8019800b60056002d8208800b2006704930019c106c006705550019c109c0067033f0019c17fc0891) (ReplayFast.packedGroup 3 0x4930001c106c000705550001c109c000700010001c1144000704250001c06f4000700070001c018c000703dd0001c03a4000704450001c0e440007011f0001c0fbc000700050001c1994000704470001c12440007048f0001c0034000704490001c0064000700030005c169c0017005f0005c1734001700110005c165c0015000d8222800360926000d820d800360aaa000d82128003600c6000d8223800360b4a000d82d980036002600328000c1144000304390000c0004001b00990006c18c40875000182498000608360001821c80006001a000182108000608520001821f80006000e000182aa80006084a0001802e8000608a2000180a78000607ba00018018800060cca0001821380006088e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1182e780046014200288005c10cc0017048d0005c07b4001701f302b24000e09260003820d8000e0aaa000382128000e000e000380318000e08a2000380de8000e0002000381ee8000e000a000382138000e088e0003808f8000e01d2000382228000e0722000380018002e07ca000b83348002e0b66000b82dc8002e04da000b82cb8168a0007) (ReplayFast.packedGroup 1 0x46005e0011802180046016200118005800460b76001181368004604d60011813480046086a0011821b80046007a))))
def a17 : List (Nat × Nat) := [(0,0xfe06802b80bc005), (1,0x3f81a006e02f010407c005), (3,0x3f8020005), (4,0x7703841a00c1050023809c005), (5,0x6782bc11e005), (6,0xee070834014008e0270104022005), (8,0x11107883b819e0be05782000d806802080f806002e0120030010005), (22,0x1fc0e002f010405e005), (25,0x7703781a00a0047013803c005), (28,0x6cc1fc0ae030817807c005), (32,0x10007c82c015c0a0037010007c005)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<842 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<842 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<842 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<842 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<842 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<842 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<842 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<842 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<842 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<842 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<842 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<842 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<842 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<842 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<842 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<842 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<842 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<842 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<842 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<842 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<842 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<842 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<842 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<842 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<842 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<842 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<842 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<842 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<842 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<842 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<842 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<842 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<842 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<842 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<842 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<842 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<842 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<842 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<842 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<842 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<842 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<842 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<842 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<842 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<842 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<842 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<842 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<842 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<842 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<842 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 63, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<842 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3263) : outRef i%2≠0 → outRef i/2<842 ∧ newAt (outRef i/2)=i := by
  by_cases he0_25 : i<1600
  · by_cases he0_12 : i<768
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
        · by_cases he9_10 : i<640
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
    · by_cases he12_18 : i<1152
      · by_cases he12_15 : i<960
        · by_cases he12_13 : i<832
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
      · by_cases he18_21 : i<1344
        · by_cases he18_19 : i<1216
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
  · by_cases he25_38 : i<2432
    · by_cases he25_31 : i<1984
      · by_cases he25_28 : i<1792
        · by_cases he25_26 : i<1664
          · have h := routePg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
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
          · by_cases he29_30 : i<1920
            · have h := routePg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := routePg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
      · by_cases he31_34 : i<2176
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
            · have h := routePg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
    · by_cases he38_44 : i<2816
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
      · by_cases he44_47 : i<3008
        · by_cases he44_45 : i<2880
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3263 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3263 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3263 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3263 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3263 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3263 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3263 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3263 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3263 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3263 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3263 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3263 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3263 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 10, newAt (832+i.val)<3263 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<842) : newAt i<3263 → wantedMask (newAt i)=get4 s18 i := by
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
