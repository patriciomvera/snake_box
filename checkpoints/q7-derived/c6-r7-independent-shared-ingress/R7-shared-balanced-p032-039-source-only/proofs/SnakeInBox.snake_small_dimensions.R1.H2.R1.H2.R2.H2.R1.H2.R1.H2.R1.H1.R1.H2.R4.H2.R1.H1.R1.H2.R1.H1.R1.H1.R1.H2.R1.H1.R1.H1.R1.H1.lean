import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  | (i, v) :: t => (get4 s i == mkLits 128 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 128 v)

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
namespace C6SharedPacket
open Replay ReplayFast
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x6b994b12e04b76b7e2ab13644a22591988aacb44e2ad1938189a1f20ff47d44312182cf1676b3ac430bec5f893b1800c5c60e369558259937c95c4df868834e247122890c48424111f88f82649634b1257c5b658d2d3889c44458f110162c43c5882c39474a320f6 else 0x681a17d0b48d6c4b3d98fc07db65b1fbdd54f1d7b11fd19647ee7531fc1938f1b6552fb8f72df36f89ef57d8beb6f5b7a8dfcac66f436ef1858acc4ea674ace5572af1690b2a5a02cfe2db15789cc4437a52944fb27893cca4e52629894c12e852529214bca5a523) else (if page < 3 then 0x2bd95c4aee5b585b16c8b63269c79e3b31b58b0c5162360da502284940ca0e4bc934497e4bd8ebc6ce2bf14388c23b11f894b8d8c57628081441b20910dc86b15d8ab632c6a637483c429a15028b85bc2bc5110a414301d60fd07c83ae32b1878b8c56e27b114857 else 0x9fb2c7a270b1b89acf256391369eae3ff1f78f5c7763a31b98c6c5e62cb14988f456c92115c8b3457a3951c28e399ecd7a5f87fc3fc48825eb2f490f1ffcff322b97d1fee5f121f9984bccf547c63e19f163732b18dc47025618fac7a63b71b78b1c51e23a136570)) else (if page < 6 then (if page < 5 then 0xc48cc41decee47763ba67f6f079fe39a260aeb875dcc01d8130475ecc09c9ce3c7223925c91903c7e63db1df8ddc5ee2cf14b89069a351da78d376b14fae824c35671c8ed994ce091d333285ccde91bb36a7aecdca03302d81ac168e3b0318311c99f72c9227ab07 else 0xacf9ec0d026823429a48d16782b559df4ef9683b401dfcefd696b3e59e8b005bb2dd5a4ca89590ac7d6383a208381840e276503d9dbd1e207f3b8a3ce433211905c8162ff16af507a7bda5ed4f707b5e305e1f906c8264071fb8f7c7863ab1bd8d1c6462fb1698a6) else (if page < 7 then 0xbaf5e5eebb7ac785dac6d5f6b0b5bde85d0ee857625a76d39734b4dda7ae6778cbb7b1998f8c73b305972cbf730b2ddd7d778bc65e0dd26e915f753229954cca71535acc165971bb8cacbae5972bb8b5c56e289a74d4d73d3cd72db955736e52955ad12612b435a0 else (if page < 8 then 0xbf45f9f01919f8d0468e2f1177bff5ff6ff95f9880c40a2151058a55fcafaf7e68a1df4afa37d085fd762fcb0c0bf1423211f5a8beb423ab4f7d3b73bfbdfeeff57f9bfc5f036d4bb5ddb6f3f7697c25b59efb76eb68be02f416d3bb53e0aed979e79c5b0de776c6 else 0xc31d00e7c9400a00dd12e857f5ba1dfda78d6ed9cfce867413bd9a7cd426cd36ab6d4db6db936ec0acdbedbd369b6ce05b0298419a4db266958089a5db3301782bc1560e6d796ba9724b8705929a949df724ed275c10607a40720f90559a6ccd665bf4d9a2ccf664)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0xc39551aa89543aa15506a7f54dbe45f26a15508a83dee6f7950fbdf5446f7f846bdee10f08b7b4c1fe1de9494b4a5ae0d6f4d836bcc60b705d489bbd51aa8df46ca3fd20a90785fa1ad0deee7777c0dd0daee5439bbc60730b781abb0e03683f765c07e15aec980e else 0x2d49684b3859b2cd1662ab3548a8661f30f5879a54d26b0e186dc2f4fa309d84899e4c4f061829c0ec85f00f15488a5f8213f7cf8005f05ebb7b77955ea5d1f794bc2dd9aeb17475405ca135b7134ac9a8ad24583b3c944721b913aad556ef9755cbe6613ef9d851) else (if page < 12 then 0x3bb1dd4ee27703b79db8ed876b3b51d8cec47603af9d54ea47503a69d30e9674a3a41d1ce8c74039f9cf0e7673a39c1cdce667323971cb4e5471c3899c3ce0c70037a9bb8dc46e13701b7cdb66da36c1b5cdaa6d43651b24d906c63629b10d785b72d996c0b5e5ae else (if page < 13 then 0x74524a124a924490935c9aa4d42694a3c9a3211267c6a49984c9640931898a4c41e48f1c78c3c51e20f0c7843bf1de31847743b91dbc9c24dd14089fc4ca253128892c2e206702c814c09a013007796b905c6ee327142c9d612b06581abfd5f4af857a2bc952ea83 else 0x8bcc19e0c705f82f41760b6fc37dbbecdf4cfa17ccbe59f12e74736b9b1cd4e67732b991cc4e61627b129886c4061e30e9862c2f616308d748b9e5ca2e4171eb8b5c42e11700b775b3291d482a37519a8c1452a2650c285941c9f34f6a4dd268930497a4b925a92a))) else (if page < 16 then (if page < 15 then 0x25f92f9acc8eb4688db46c242c1ac92749284ab24d885042243d21910a88500eb1b38d786b80d8104881c492224110884c4202060740a4830228211d8858417946c9d64d325b928a23cdea6e92cb963cb1650728093e49e23e11ed8f2c7823b11918c346062fb17c else 0xabfd702b3d58cabe55a5b0d2725ad501e80b0bc4ef4f667ad088a4a50324d932f935ccba0b90575a735f1690d7b78d2d2de30d57558aabd7cebe65443269932a995eea48123e8d83571aac0007b53519fb0fd66a43fb1640f813377912000f92f1e3ff1f1c9a04c7) else (if page < 17 then 0xc2ee15f001802c1260070717f4bf9dfc2fe3751bbe5d06e8175bbad5cf6ed1767b9f5d66d5b6acb52daa6cb3657b4d5a66cab611bd7db56d976c5b60d9d2bc577db785bbec99647b2059aacc565ab1dd986cb1656adfd612b05580b1a58cabf75a4ac95646b07581 else (if page < 18 then 0x508ae9d11445db0eca059beff0458d78296045744622c09e133e6eea9c0d0ca0f68dcee43a510b4ea31d5856ff87ff4100d28f9224039dae8c581a35d1b47ec6895338948d36024b5734b0649210419aef5644c867a22b5cebb792c13dd4eea9738bf7dfbafdb867 else 0x5062b52ae0d3069a99980183875215191280ecdb70c431a08b2045fba59de031577320d0da76244c4ba61ff2b1f9a122651343fc1ec9449fdd6e94741e6c54161a1714b318a54498facdf87d92e0babbac17a050651c9045a8d2848ca24269a44ff79e93a63b8a28))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0xca0e4ff27d939c9c64df26b933c9964bf25992745632e27442f572f3b828d26f241bd3e1062a7c2cf00a69ee94166b2095fba52e987a9d18f36ee1953bd68c56007e8c9195cb0222a795e1335214a30444c659617173bd2ddb044322142711533f1861c3b1781677 else 0xae0a9a63c871a70fa1548316231c24686a249e0a10241920239c1cd0e6472e39200280c47a63d70ed0aa05422a21548aac54e1e50f387803bc1df0ee87983d01e41d492f6784c8b6453230fa891c48d1fa4f667b278b2f5a58332c996cbb242d3ab9d6551f289942) else (if page < 22 then 0xacc1c1cd9d56c257817d80957111a8cdead4c30ac42d908b42e98673f7ec375899d32dfe586d294e39130e086b16052e1582271797b18b9cd27081fc3b8a72aa51ad59c30dbc50b954c39eb553e32b93feccc83c0203a4880275c76699c86d7cff29b8a3edfda283 else (if page < 23 then 0x10cbf81de24b677a1541a264562583eb272cfe246642ad556de03db9f10f6d09d53629b63443139c3bf4ec4f1ab7e734b86ae356a3a3c1594f472360b2a4f7826eaf342804a820d117802c9ba08400400cc072a874a191117c11df7f49f4c8d0918b01b449dc2cd4 else 0x3d658258d0db8a241f498dca15a91169a5488e947381554d4e269462ec6278c88449ac8e8ad0c240c26aa1fd475ac696085974b97178ed88a659d44ed7c50a539c5750b86be02bc6803426c28d5d882513578550294bbfa8d52fe5a2d55d4ac0f680ee3fb0d9a8ce))) else (if page < 26 then (if page < 25 then 0x1b8b5003d404a14f330e8e0de39674a559015e4b868831927622242b1945da2029ca2f8907470338507e86203110fc8b203e5467450b01458e23c94b585962ac989bea98a7e4bbaaf39ff40ac0146a0d17df68caca2c3591acad5c1455501c7157e5df227e6033de else 0x9e389004ac1c8871432a5d70e58721e1abf8a523e68b60f9c7d8127b3893e8a1a3c9880503e2cf385bff11d471b80e3ac6ef29d5b2789a5912eb202a07cd82082d3613fac79501e1c51e74f2387e87fd0adeec2156b0e51d66f6e6acdca51fcf0da41515a43d9099) else (if page < 27 then 0x89d2028c670141628d3edecbd98284d906827855cfd3c0558dba406a30059b1aa44c52f082c8446480bc45e9453413829a6b64f28d44a39c0d7048fe4b6e8214683c78eb8b152aaa205bd644d04fb80c6cdf1a05ea90be320ab0537c3be19f1105692ddc02abd09e else (if page < 28 then 0xacd293df288f27ce99a84081f694899957bed6302606f46574d068a0739a2c9994d3463cba0661125a935d862c918e182129a334a8ed6984aaa8e272c66863a1caac3562d192fdc26c46920550214948d485282976170d4008f6f96640fc151e3e982a30f464efda else 0xe7a4e4f2cf7801dbb8c09a3e048b02081014714212dc9760b825d7c04c89ca5380ea68a03434794455f46fc2d28c411414890118c6c66069518e6ac3481a3ee12711060dc2a1c76adae6975d53b9a68d26b2a3331a02b7045a1d011486c5f1edf77c854644dee78)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0x147491181ee205d6a7e1f34f983052a2c68833c685cdfd9e2f9f7d68d545e4def6de89cc8c8d436b5d3a5da0aca7ec2849c6226b13cbec04d12281382a4df84ac95488801520b68a2ed44c67afae7d8ce017c351483b55be71d39220b8d0c0fc82127ad6524b952d else 0x4019f71086e082b6a82009cd245303256473496812d4a8f454e827b0ce67fed555570fd1cfc03e70b22347ce9bd6f38fc902c15fa2e0b040890f83112df4c1ed055108db8c40251304cbb869d1a54543ea28c233f51ad1ccc42e731a8b0a1852e0323686ecf5b585) else (if page < 32 then 0x12709884e81b9b4815f84ea26d13d89e83753077fa21aaa3827112d95509fc1dbab3b55991c29c4a4a5215982fd5562f6d98ee1c4202dd555ade52734fb67833bf1ff91ba3e720d6fd33f474f0683e637f1bfa3bd26586851e8dbe1d324f0fbe7dd43aaf90f0e8f6 else (if page < 33 then 0x142335c4e42660e6c38d6285fe1650ca540ca5ea8f28761245d656f19a159c1b355b0a42b14b121019982898ab713ed13e32eaa5562099c9f0ed54fe2022607597acb13dc67c25a0d93890430ed4117172c36aabf13e2b14498aa90ffab004c032055c22f53dea24 else 0x187a0510227953c82da8bc883e5cdbe71f465df0342b040a2601318d940b8d0d0405a7fd3fc574ac388d84725d82a418c8490637a8c06d8368aba6fc4a24bae2571c6381d18826447988e84c75e532611c84b2258301981534622c2baaa2576423d3012f94455383))) else (if page < 36 then (if page < 35 then 0x465a3f1f3637f12697fdc345f2436376507eb6f80840490e4bef7cf17f1040edb4fac62df4551711bcf01038ddf8c18de987e27e90e294145489080dbe3a4823dc1e7afecb9d5274fbaff19249f00f707dc51e80c2ec8a457565de2f709fec0263a135478c51a5d5 else 0x1199be5b98ac85678d2dc08abc4f5376c9f4add37fadd04eefa4380bb59ecebc417d38e86981fb37d8bb90f76b317c0b6a6e01f81b0382dc146fc45226bc3fa74143e34893d22f61672066a749a5411b72974524343721c50e8dce9f82da5b927a41eea3e8ab254e) else (if page < 37 then 0x55da3999e527d5b83a4ceeedb711a1d70438c329fabf361a2d186f697edbb06565be16f84be5e5427b43066287d4289bf45ee6f1438015cd4b1d737d1a9d027199518beda8a4eda68b8971020276923c925ab2d0d67bd5d10a05c068ca295ba2ba15da08c458d07d else (if page < 38 then 0x71fb3d254ea026e2a0f59ecdd516c939db9a9f644a085c3e088b2f8a8e21cc5ec14021cdbb48c32be38d8a015930e5d141618a135c6adf9754ba8194209979304c8709b31d20fa06ef51785f223855ea8ac6d10bd5003ace3b419f3d728b17521a0192ae31bac8da else 0x652500e9fd))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x12a09746a0e50c21200ed0d007f5ae23008705c28430772a14f14d0ac27a51e1160910821be0b01740501a725d05d0583001c323310f02a0ae1e44b13e50073bf0800dd19c1d401d22d0274c726b04707245b0000a402e0575270691062cb006 else (if page < 2 then 0xd0680702e62db04503c0c314e4750fc19a0e90370220831af19606f52d08a0c617c22809503f03d17202d06116b0400cb3e207105104f0740db0440090e005226a39431102c7b549109b09a0a81fd03b0791180aa0333cb0bb0b511f08f01e else 0x491830930ab04d1bd2541552cd07a7e27e601700e0b71ce0760e30a320c48d4680b313607c0390102420ba18c02401422c09831b04102006205e19d03a08c0945a907b44c02319579813911b0e22d80c003604608105f05a00315f077217001)) else (if page < 4 then 0x6620af02820b00201b0537c200a59609e06004e1b306c05902900f0161520c418b01205607e5010bc2643010735041c507898317701306a4de02f76b04c09903153725602666c1505c610b0250de1cc2111d67690e401519408e1a41420551a5 else (if page < 5 then 0x2742661603a41c20182e10300890ff08606b00475b01c21d11904a2673f700b2650543191da0420cc0e67b60b90190bf4c84ab0e13f217606402105b01f21f0320650df1a013204304b0f94cf0482fe08803e0a51480b80630340a64d609d474 else 0x6f84e000c37a34202b18420d08d4ed0052510b20750b17e7008038035)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x33424ca792525d4d4139226810423455ab386c818c651a686ddefd073499aa1489c6329b8b90021317d54e433a59bb58ca06e3a6a6a5772c8ff5095bdcaf420b0029133423ed0008 else 0x1bb9ea6a749ad892df412be8a5a71028ba7d36d4ea6f19a36c067ea9d4e291a82a68c4f44326442338c215e02002ba183297c954b8242dbcd76d787cb97f0c05a20f458884993860) else (if page < 3 then 0x9054ea6e52228e450658d4c875354d1a88267f06aa62d5e11ea64ca9c0e100756d4ea753a9bd6035327135ac9e1f54cce955ed4c535320b129496a99ae6f0a1a4d6a753380a10e14 else 0x9b54ea675a9d4e1d53a9d4ea753a9d4ea753a9d4c7353a9d4ce753a9c9078c7572323a5689b3027532cd4ea753a9d4ea753a9d4ea638a9d4ea7252fd4ea753a99aaa6eb3c0eea68a)) else (if page < 6 then (if page < 5 then 0xa9d4ea753a9d4d1d53a9aa2a753a9c46a753a9d4ea753a98fea753a9d4ea753a9d4ea63a2154ea75346d4e5e48a98aaa753a9d4ea7530e54ea7536754ea753a980aa753a9d4ea753 else 0xa9d4ea669a9d4ea7536ec6ea625a9992a753a9d4ea75330d4ea753a9d4ea753a9d4ea73d41d4ea753a9d4ea753a9d4d7153a9bb2a6d0179dc5d53a9d4ea707a9d4ea753a9b0aa753) else (if page < 7 then 0xa989d7553a9d4ea753a9d4ea7537954ea75337d4ea753a9d4ea75311d4d80c3a9d4ea712a9d4d3012a99d2a753a99b920c5a9d4ea753a9d4ea6a27554ea753a9d4ea74c5f54ea753 else (if page < 8 then 0xa9d4c9753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea619a9d4ea753a9d4ea753a9c9ea753a9b26a611a9d4ea753a9ac2a6cba9d4ea753a9d4dc1530f4eea753 else 0xa9d4ea753a9d4ea753a9d4ea7530ed4ea635a9d4c1e9fa9d4ea668a9d4ea753a9d4ea7538b54e6153a9d4ea75340d4ea753a9d4d9553a9d4e96ac7e54ea753a9d4ea753a9d4ea753)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0xa9d4ea753a98b2a753a9d4ea73fa9d4ea753a9d4ea75306152a75396cfa54e4a9d4ea753a9d4c4553a9d4ea753a9b4ea6b9a9d4e8f53a9d4ea753a9d4ea753a9d4ea753a9a92a753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea632a9d4ea753) else (if page < 12 then 0xa9c2ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a99f2a753a9d4e7353a9d4ea7533dd4ea68ba9d4ea753a9d4ea753a9d4d6f5300d4ea753a9d4ea753a9d4ea753 else (if page < 13 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea7534ed4e5153a9d4ea753a9d4ca553a9d4ea753a9d4ea75318d4ea753a9d4dc61f else 0xa9d4ea753a9d3ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d3aa753))) else (if page < 16 then (if page < 15 then 0xad4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea73ca9d4ea753a9d4ea753a9d4ea753a9d4ea653a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea7539654ea753a9c72a753a9d4ea753a9d4ea753a9d4c2f53a997aa753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea75322d4ea753a9d4ea753a9d4ea753) else (if page < 17 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else (if page < 18 then 0xa9d4ea753a9d4ea753a9d4ced00a9d4ea753a9d4ea753a98f6a6aaa9d4ea753a9d4ea753a9d4ea75304d4ea753a9d4ea753a9d4ea753a9d4ea692a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4c3153a9d4ea7538f54ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4c9f53a9d4d5753a9d4ea753a9d4ea753a9d4ea753))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4e9353a9d4ea753a9d4ea753a9d4ea751a9b6aa753a9d4ea753a9c0aa753a9d4ea75386d4ea753a9d4ea71f06d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea7536a54ea753a9d4ea753a9d4cd953a9d4ea7530254ea753a9d4ea753a98aea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea6e1a9d4dcd53) else (if page < 22 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else (if page < 23 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a98daa753a9d4d2953a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9bdaa753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9b3ea753a9d4ea753))) else (if page < 26 then (if page < 25 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea6d1a9d4ea753a9d4ea753a9bfea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753) else (if page < 27 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else (if page < 28 then 0xa9d4ea753a9d4ea752a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a98c2a753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea7536c54d9153a9d4ea753a9d4ea753a9d4ea7539954ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9c8ca153a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea68fa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753) else (if page < 32 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a1ad2a753a9ad6a753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9be2a753 else (if page < 33 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753))) else (if page < 36 then (if page < 35 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753) else (if page < 37 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else (if page < 38 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0x6f54ea753))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0xea03d01a80cfd01a80cc02be80d40660259902c80e403a01b00cc044012ec06e035019cbc25b2f094cb815c03e01800bc0540260074b815c06e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e0260075781bc07e02fde03f017809f780fc05e02bfc05e02b013cb42532c05600f006002d01500900192c05601b007803001680a80192c05601b00780300168090019b407a02d006ed01680ac01b5602f01680af580bc05a02bec05e02d015ca42332803400e006002901300900112805400e006002901300900112805401a007003001480980492805401a007002901300900112805401a007003001480980112805401a00700300148090011520690148026a40d2031014d481a4052025a903480a404f520290138096a414e029013c9814c06601700a004e02200349814c06601b00b804e0220035380dc04e007a7017809c00fb80bc04e007a7014809c00f9c052027003ee029013801ef014809c00f4a03501280169406a029012e501a80a404ba80b40520258c016007002000c80580280089904b806402f2e05701b805e5c0ae017003d701b805c00f2e03700f805eb807c02e007ae03700c805eb806402e007ae01f00c805f700f806402f5406a01d00ad501a806402ba806402a005,0xebc0e8e0e610e340dd00da30d8d0d770d130caf0c4b0be70bb80b8a0b5c0b2f0b190ab50a5109ed09bf099109620934090708f1088d082907c5076106fd0699066a063b060c05dd05ae057f051b04b704880459042c03fd03cf03a203750346031702e902bc0258022901fa01cb019d016e0140011200e400b60089005b002d0000) else (0x140060020008203e01e00e006140060020008203e01c00c004140060020008203c01c00c00410204101f80867e127c105f810407f3e05f01f808003f01d00d803d3e05f01f807e03a01b00b803d7e07f01f80bff80fc05e01fbf03f80fc06f7e07f01f80eefc0fe04101fff02080fc03ffc08203f017c101f80bc03ffc08203f01bc101f80dc03f0407e037017ff02080fc0770407e03b017de80f406a02df406a02d00ede810407a035fa04101e80d6080f406a01d8203d01a80b7d01d80d405b0407a03b01adc81e4072035f203901a8067c80e406a029f204101c80d7c80e406e0359b84d66e12d9b84a66c0b603b00f8070037019009a6c0b603b00f8070037019005a6c0b603b00e006e032013005a6c0b603b00f8070037013005bb80fc06e017fc06e02700bf701b80cc02ff80dc0660179a84be6a12d9a84a66a119f207501c80d6680b403a00f00700350190092680b403a00f00700350190052680b403a00e006a0320120052680b403a00f00700350120052d406a02500af501a809402b6a03d01a8057a80f406a015ea03d01a8097d01a809402bc80d404a015f407203500af501a80cc02ba80cc04a015,0xd810d1d0cb90c550c260c100be10b7d0b190aea0abc0a8d0a5e0a2f0a0109d309a509770949091b08ed08bf089008630834080607d807aa077d074f072006f206c4069606680652063c062605c2055e04fa04960468043b040d03e003ca03b4039e0388035a02f60292022e01ca019b016d013e011000e200b50088005b002d0000)) else (if page < 3 then (0x15606b01d80bc05802b814802d5606b01d80b0057029011802d5606b01d80bc05802b811802ddc0be05700bf702f815c08fdc0ae05300bdf02b814c02fdc0be057029d5429f550a6d5428355096d542535508cd501a807402e01600aa0520225501a805c02c01540a404400a5501a807402e01600aa05200a5501a807402c01540a404400a5501a807402e01600aa04400a5481a407202d01580a604200969816c0ae053e605702a814ed815c0aa053a785369e141a784b69e129a784669c0ce02f014009e04a023003a9c0ce03701780a004f023003b7817c09e00fa685069a12da684a6980cc02e014009a04a0220032980cc03601700a004d0250032980cc03601700a004d02200336817409a00dba04d02580372c0b604f025db02781340974909bd200d0058028012408c0440046481a4092009c9034812408b92069024811f2418e049023e3815c08e007c7033815c08f8e057027811eb813c08e007c702b812408f5c092047003d10188064026012008a04200262815409a045ca0550268116a8134092045a084de82135a084be8212da084a682119a0020008203e01e00e0060020,0xd290cc50c610bfd0bcf0ba10b730b450b170b010aeb0ad50abf0aa90a930a2f09cb09670903089f083b080c07de07b0079a0784076e0758074206de067a064c06360620060a05a6054204de04b0048204530425040f03ab037c034d031e02ef02c0029102620234020501d701730144011600e800d200bc00a60090007a00640000) else (0x7481e40e2069f207103480a7c81c40d2049f206903280a7c81a40ca049f20710348197c81a40ce029f20690338127c81c40d2067b0855ec2155b0853ec214db08526c2141b084d6c212fb084b6c2129b08466c008003081780b80580280082c00e004001840bc05c02c0142c00e003081780b80580280082c00e004001840bc0580280082c00e004001840b8058028008384102061010c081840ba02181030817c043c206102f8177841be06102fef81fc0be057fe05f02b807ef815c09e01ffe05f02b813f7c0be05b02bff02f816c0af7c0b6057027ff030817c03f840be04f00fff030817c09fbe06102f815f0817c0ae01ffe06102f815f0817c0ae04ffe06102f816f0817c0b6057ae03700f805d02d015009801cdd02e815403b840ba04d00ee102e815403b840ba055026ee81740b6055ba05b02a8137081740b604dc205d02d8156ae155ab853eae14dab8506ae12dab84a6ae119ab03580ec05e02c015c0a4046ab03580bc05802b814808c016,0xb8b0b5c0b2e0b000ad20aa40a760a480a1a09ec09d609c009aa0994097e09680952093c0926091008fa0896083207ce076a070606d706a80679064a061b05ec05be059005620533050504d704a9047b044d041e03f003c203940366033802d402a502770249021b01ec01be01900162014c01360120010a00f400de00c800640000))) else (if page < 6 then (if page < 5 then (0x17908cde01f008003c81d80e806802c5e01f008003c81d80e805801c5e01f007903b01d00d005801c5e01f008003c81d80d005801c5e01f008003c81d00d005801c4081e40ea069f207703480e6040f2077034dd81ec07e03b81c80cc05601b7b81e40ee057f207702b80dfc81dc0ce037f2077033815ff81e40ee037fe07903b815fc81dc0e6037f2077039815fd40f207501af903a815406be40ea06501afd03c81d406be40ea07301adc42c3710aadc429f710a6dc428371097dc425b71094dc42337007801c40dc06c03401400617007802000e206e03601400617007802000e206e03401400617007802000e206c0340140061e207103480c7c40e206f034f881c40de06db703b80fc06f035019809c02eef03f81bc05fde07f037813f7819c09e02fef03881bc05fde071037813f881bc09e02fef03f81c40dffc0e206f017ff03881bc09fc40de067017ff03881bc0cfc40de06b017ff03881bc0d7b40ca04d016f1036813405bc40da065016f1036819409bb40d604d016f103681ac05bc40da06b026c081e40e2069e903c81a4053d20790348127c81a4092029,0xcf10cdb0c770c130baf0b4b0ae70ab80a8a0a5b09f709c8099a096c093e091008e208b408860857082907fb07cd079f07890773075d07470731071b070506ef06d90675061105ad0549051a04eb04bc0458042903fa03cc039d036e0340031102e302b502870259022b01fd01cf01a101730145011700e900bb008c005d002e0000) else (0x5682a414a085dc05e028013a0940460072e014009904b0250110018d8050026412c09404400636017009904b0250110018d805c02801320960440063601700a004c8250110018d905c8264033b20b905082676413209500cdc826412a019d905c826412bb20a104c82576413209700cdc826412e019d9050826412fb209904b82568413209704aeb02d813c097049021802d6e09904b805e7c13209700bdb827c1320979904a821402baa09904a8216d4132095042ce826412a085c6053025811c088043801b10148094046022010a0048103c8184083020790388106040f2071030c081f40f20418103e81e40c30207d03c81c6040fe079020c081fc0f20618103f81e40e37f0bcdfc2e37f0b0dfc2af7f097dfc25b7e07f02000fe07a03b017807d7e07f02000fe07a037017807dfc0de05f01fff03b817c07ffc0f606f01fc081fc0be03fbd84cef40fa03e01ec0e406a02d00eaf2171bc8586f2157bc8556f214fbc8536f2149bc8506f2137bc84d6f212fbc84b6f2129,0xbc70b980b420aec0a960a4009ea099409650936090708d808a9087a084b081c07ed07be078f0739070a06db06ac067d064e061f05f0059a0544051504e604b704880459042a03fb03cc039d03870371035b0345032f031902b50251022301f501c701980182011e010800f200dc00c600b0009a0084006e00580042002c00160000)) else (if page < 7 then (0x7e830417a0adfd06082f416bfa0bd05d82b7f41820bd05ddc82a4132039c105c82a4133720b50548266e416e0a904ce082e416e099ff07b82fc16fec0be05c02dc16409601b7b02f81700b7053025806d6e0a704b80dfdc16e0a704bdf82dc14e097f705b82cc14f6e0b3053825efc16e0b304bdf82dc1660a7f305d82dc167fe0ef05f82bef81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02eef05f82bc11f7e0af053823fbc15e0ab047f782bc1560a7af055829c11ffa0ed05e82b7b01600ad055029011802cec05e02c015a0aa04600b3b01780b0056829011802ceb05782b4157760af05682afa01700b00548298148088b805802a414c0a404400a3a01600a90530290110028e805c02a414c0a404400a3a01700b00548298110028e805c02c01520a404400a3a41620a9014f482a414a029e905c82a414bd20b10548297a41520a7014f482c41520a7b905882a414fd20a90538296e41520a7052d882a414e0a5e605702a014e0a2043009b9816c0ae053828810c026e7054829c10f6e0a9053809f9c16e0a9053f382bc1520a7af054829c10f6e0af054829f901680ac0540294144024b5056829410b520a50428097941520a5042da82a414a085,0xe570e280df90dca0d9b0d6c0d3d0d0e0cdf0cb00c810c2b0bd50ba60b770b480b190aea0abb0a8c0a5d0a2e09d80982092c08fd08ce089f08700841081207bc0766071006e106b2065c060605b0055a050404ae047f0450042103f203c3039403650336030702d80282022c01fd01ce019f01700141011200bc008d005e002f0000) else (if page < 8 then (0x77833c1960c7df067832c18ffa0ed06e8337701a00cd065031011804cec06803341940c40460133b01b80d0066831011804ceb067832c097b60cf065812fac1b60cf065f5833c19a0cbdb0678334197d00d8068032418c0c40446c03401920c60620220091d00d006483181880880247403601a00c90630220091d00d80680324188088024748364192049e906c8344193d20d90648317a41b20c9063e4831c18a049e9064831c18bb20c90638317441920c7062e4831c10e047d7064831c10fce0d7064831f3c1920c7023f3833c1920c7c9062821408baa0c90628117541920c5042f283541920c5cd064831408b9a0c906282175419a0c9062c001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700a00204001820be05e02c014004080030417c0b805802800810006082f01700b00500103fc17e0b701fff82fc16e09fff05f82dc15ffe0bf05d82bffc17e0bb05bdf82ec16e0afff06082fc07ffe0c105f827f0417e0af01fff830417e0afc105f82bc13f820bf05b80fffc1820bf05be082fc16e09fc105f82dc15f820bf05d80ff0417e0bb057e082fc1760b7fd05e82b407bfa0bd0568277f41820bd01efe830417a09d,0xde70db80d890d5a0d040cae0c580c290bfa0bcb0b9c0b6d0b170ac10a6b0a1509bf099009610932090308d408a508760847081807e907ba078b075c072d06fe06cf06a006710642061305bc0566050f04b80461040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xfd07883b41d7f40ee07603ac1940aa0357c03c01d20e607202a00d1d20c905481a7c41d20c9034f883a41920a9e90728324153e20e90728327a41ce0c9054f883a41ce0c9f407603a01ca0c40520192000e106f03701b00d00507083781b80d806802800c10007083781b00d00500182000e106e03601a00a003070837c1ba061e006f83681ac0ce04f017bf81be0da06b033813c05eff06f827c0bffe0df067817ffc1be0cf04fff837c1ae05fff06f835c13ffe0df06d817ffc1be0db067ff83841be05fff070837c13fc20df067817f841be0cf04fff83841be0cfe106f836c19f0107e83841bbfa0dd0668177f41ba0cd04efe83741aa05dfd06e835419bfa0e106e8177f41c20dd04efe83841ba0cdfd07083741abfa0dd06d8357f41c20dd06df08364192099d906a8324133ec0de06c035c1a409602b7b03781b00d706302580adfa0f506e8357d01b80d806a8348128054f406c03541a40c404a0153d41aa0d3062f983541a6053db06a834c0a7e60db06a834f6c1ae0d5069ef034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809dde0df067823fbc19e0c7047ef833c18e08fef06f833c18fde0cf065823f7c19e0cb047e7832c18e08f,0xe340e050daf0d590d2a0cfb0ccc0c9d0c6e0c3f0c100bba0b630b0d0ab60a5f0a3009da09840955092608f708c80899086a083b080c07dd07ae077f0750072106f106c2069306640635060605d705a80579054a051b04ec04bd0467041103e2038c0336030702d802a9027a024b01f5019f0149011a00eb00bc008d005e002f0000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x4041fe0fd078c001fe0fa07b03b81bc07e8003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07eff07d03d81dc0de05f01fbfc1de0df03fff83ec1ee0bf8083fc1ee0bf8003f41f40f407603700f90007e83e81e80ec05e01f2000fd07d03d01b80bc03e7e83b41ba0bdfd07a83b417b0107e82f40fb0107e83b417b0107e83d40fb0107e83d417b0107e83d41bbfa0fb07682f7f41f60ed06efe83ec1ea0ddff07e83ec177fe0fd07d836ffc1fa0fb079fc03dc1e40e606b02d80edfe0f705b81dffc1ee0d703bff83dc1ce0d7ff07b83cc16ffe0f7079835ff41ea0d505afe83d41ca0d5fd07a83cc1abf40f607a03cc1a40b20394001e20ee07603a01a00b0f107703b01d00d005801c2000f107703b01a00b00384001e20ec0740340160070f107482c40e3e20ed07481c7c41de0e9038f883bc1da0e9ff07782bc0dffe0ef06781bffc1de0cf057ff83bc1d60afff07783ac19fe20ef06781bfc41de0cf057ff83c41de06fff07883bc15ffe0f1077833ffc1e20ef073f883bc1d60cffd076833415bfa0ed0728337f41e20ed036fe83c41da0adfd07883b419bfa0f10768397f41da0eb056fe83b41d60cd,0xe1b0deb0d940d3d0ce60c8f0c380be20bb30b840b540afd0aa60a4f0a2009f109c1099109610931090108d208a308740845081607e7079107620733070406d506a606770648061905c3056c051604bf04680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x70830412e061020805f8416a09703080d402fe20a904b81c4052017e1054825c0c202900be082a412e041014805f8414e097030809c02f008203fe07efe81f3f60fafc83e3ee0f6fb81dbea074f883c3de0eef483a3d2068f08383be0deee8173b2058eb835baa0d4e9834b9e04ee683339604ae481238e0c6e3811b8a0c4e081037e0bedf80fb7a0bcde80f3720b8db80db6a0b4d982cb5e0aed682b3560aad480a34e0a6d3809b4a0a4d2809332018cb825b2e016ca82532a0148003fc1fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1b80db06d03641ae0d606a83501a60d2066032c1948083f41820818083f41c20818083f41c20c18083f41e20818083f41e20c18083f41e20e18083fc1fa0c18083fc1fa0e1,0xb470afe0ab50a6c0a2309da0991097a0964094e09380922090c08f608e008ca08b4089e08880872085c08460830081a080407ee07d807c207ac07960780076a0754073e0728071206fc06e606d006ba06a4068e06780662064c06360620060a05f405de05c805b2059c05860570037801800150012000f000c00090006000300000)) else (if page < 12 then (0xff07882640fe07100cfe83c413207d0388067fc1c209903f8184033fa0e104c81f40c2019fb07082640f606100cfb83841320770308067c41c20990388184033de0e104c81bc0c2019e907082640d206100cf8835413207102a8067841aa0990308154033e20d304c81c40a6019e106982640c205300cff832413207f0248067c41920990388124033c20c904c8184092019d706482640ae04900cea832413205502480674c19209902981240339e0c904c813c092019f706382640ee04700cf8831c13207102380678418e099030811c033fe0c104c81fc082019fd06082640fa04100cfb83041320770208067c41820990388104033de0c104c81bc082019e106082640c204100cef830413205f02080675418209902a8104033a60c104c814c082019c9060826409204100ce3830413204702080678417e09903080fc033c20b704c818406e019c105b826408203700cf082d413206101a80672416a09902480d4033820b504c810406a019e105982640c203300ceb82bc1320570178067c415209903880a4033de0a904c81bc052019e105482640c202900cef82a413205f01480672415209902480a40338e0a904c811c052019c1054826408202900cdf82a413203f0148066dc15209901b80a40336a0a904c80d4052019ff05382640fe02700cf8829c13207101380678414e099030809c033aa0a704c815404e019c9053826409202700ce0829c1320410138067fc14a09903f8094033e20e104b81c40c2017e1069825c0c205300bf8832412e071024805f84192097030812402fc20c704b818408e017,0x124011f711ae1165111c10d3108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (if page < 13 then (0x16c0a301b5b00d80475c02e011d600b004750028011ff01f8027e0070009f00180027ac056009ea024c0a9a8054009e7024c09d9c04e009e6024c09980040009db00d80275c0930175700b80275802c009d400a0027fc07e005f801c0017c0060005eb0158017a8054005e701380179804c005e001000176c036005d7022c05d5c02e005d600b001750028005fe83841a607d030814fc41c20d303881840a7fe0f106481fc0e2049fd07883240fa071024f883841920710308127c41aa0c90388154093c20d506481840aa049f106983240e2053024f8838418e071030811ff41c20c103e8184083d20e106081a40c2041e106a83040c2055020f0834c1820610298107c41920c10388124083c20c90608184092041e106482f40c204901ef8838416a07103080d7841a60b5030814c06bc20c905a8184092035e106082d40c204101aff83c415207f03880a7c41920a90388124053c20c90548184092029d306482a40a6049014f0831c15206102380a7c41820a90388104053c20c10548184082029c906082a4092041014f882fc15207101f80a7c415a0a903880b4053e20ab05481c4056029,0xd390d170cf50cd30cb10c8f0c6d0c4b0c290c070be50bc30ba10b7f0b5d0b3b0b190af70ad50ab30a910a6f0a4d0a2b0a0909e709c509a30981095f093d091b08f908d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x33819804e0267f01f8087e0070021f00180087ac056021ea01500879c04e021ff03000fc040f006001c0081c00c00300103581800560206a03000a8040ce0600138081980c0026010300086040fe05b01f806de00b603800db8016c06001b6b02d80ac036d405b015006d9c0b602700db3016c04c01b5b010c06d800b602000dbf815c07e0177802b80e002ee0057018005dac0ae02b00bb5015c0540176702b809c02ecc057013005d5c0430176002b808002eb605700d805dfc0ac03f00b3c01580700167002b00c002cd60560158059a80ac02a00b33815804e0166602b009802cac02180b3001580400165b02b006c02cae05600b8059fc0a803f00a3c01500700147002a00c0028d60540158051a80a802a00a33815004e0146602a0098028a802180a3001500400145b02a006c028ae05400b8051580a801600a3f80fc023f0038008f800c0023d602b008f500a8023ce027008f00080023,0xad60aa70a850a630a410a1f09fd09db09ac097d094e091f08f008c1089208700841081207e307b4078507560727070506d606a706780649061a05eb05bc058d056b053c050d04de04af04800451042203f303c403a203730344031502e602b702880259022a01fb01cc01aa017b014c011d00ee00cc00aa00880066004400220000)))) else (if page < 16 then (if page < 15 then (0x2e013a804ec406342021c4043880261004c200dd004e200f8401f1e00f9e02f007cf007801ef007801e3401b3405a00d9a01d006da01d006cd0068016480a401324032009a4032009c802400b4802400f9004801e3809c00f1c02e0079c02e0078e00f003ce00f003dc0120079401a00587003c280161801e3003cc00f6007e046efc9c63bc48611bf45e7b4c593fe07801f80e1fc0e003f0183c01c00700307f03580fc056f006b01c00adc00d6030015bf81a807e02a7803500e0054e006a01800a9ac0d402b0153f819c07e0277803380e004ee0067018009dac0ce02b013b5019c0540277f03300fc04cf006601c0099c00cc0300133581980560266a03300a804c,0x81a080807f607e107cc07b907a607930780076f075c07490734071306f206d206bd069c067b065b063a061905f805d805b90599057a05590538051804f704d704b804980483046e045a044704350424040c03f403dc03c403ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x4a823410b26087a3042c982162c10b0e085f6073019f7039814f781ac057ec0de06bf606d035f7033811f7819c04fdc0de067ee069033ed0328117cc0e7d606bbe05b029fb02e816ee816c0a77c0ba05ba60438a043f603b015fb01d80cfb01980aff01d80cfd80f4077e80ec057f80f4077c4082031e2031014c101880a7880c405b0406202dc405a029e2031017c101880bf101780a7101780b67011ca023c2041010e10108066080840338404201d8202100ec201d00ce1010807e0808403f0807c0337c07e01ffc03e017ba03d00eed816eec0773e01f9d00edb01ddb00fdb00ed3009e6013,0x73b0719070406ef06da06c506b0068f066e064d062c060b05ea05c905a8058705660551053c051b04fa04d904b804a40490046f044e042e040e03ed03cd03ad038c036b034a0329030802e802c702a60286026602530240021f01fe01dd01bc019b017b015a0139011900f800d800b700a2008d00780063004f003b002700130000)) else (if page < 17 then (0x3cc1cfe60e5db069832f7c1b60cbdf06d834f741b60cbdf06e836fc41a20c9e106883274419a0c9d10678326fc1760abf106082c7c41620a9c105882a7c41620adc105882b6c415a0a9f105882bf041620afb105782a6c415e0ade1050826704142099a104e82668413e099df04f823efc13e08fdf04f825efc13e0979f04b823f6817409e04e0248115b60bbbb04fed8276ec13b3e09dd3049e802c014008e046022344163a20a1b1050e88236c411b4208dd1047d8823e8411f1e08dcf057823f3c13e08faf04f823f3c11e087cd0468216b411a0859d04682172c1175608bc904c82271414a085c504a82169412a085c504682169411a085,0x7ca07b507a0077e075c073a071806f606d406b20690066e064c062a060805e605c405a20580055e053c051a04f804d604b404920470044e042c040a03e803c6037d03680353033e0329031402ff02b602a1028c02770262024d02380223020e01f901e401c201a0017e015c013a011800f600e100cc00aa00880066004400220000) else (if page < 18 then (0x1820bf05401fc07e028ac0430210059f00e004001fc0f206803081600ae05001c00825c0ae03f81c407c030017809801dfe0da06082fc1380920457803801a808103c8153f81bc0d006302380e206f017ff83041780b805802800817907002000c205c02c0140041a00b0050022c111fc0f706b01e40ef4105701b807c030017809801df00e004001e40ec06803081780b005001c0082e20e004001840b80580280083e016808003c81d80c205501c00d406402400a7e83841b00d006081800bb7807c02000f207602c0154070035e506482b41520a604400a38419209904b0250110018bf03f815008003c81b80c205701f00a3f81e008003f81d80e206e03401780a003e0187e83c41d80e806802c0102079030eb832414c096047022010e006e806c035419a0c90440122a414e08401b809ffc1dc0c105802bc14c08e0175882a408002efd07883041780b80500103f41c20c105e02e0160040f007002040f2041e106482e01320960440063b01b80d0062030011804c0205c419c06e02f014009e0460075b028810c08401b7d02f81780bb05902ab7c1ac0b604b824810c016ff07883b01d00d005801c3f41e20ee07403401600709602b00d803c01a80c005a0290066c02dc14009904a0220031e20c905482981480880144a015006801c00c005e029003ec02dc1520a004c8258031c80d406603201080440120050018009d00c105802a414c0a404cdc01e008003f81c40d004f0184a00d003801b80d406002f01680a4011fe0ee06e836c1a00cf047013bc018007f03881b00a004101c00c005e020fd05802b41540a404600b2000f1076034016007903480a7fc1e20be05802bc1540a60175f81fc08003f81e40dc06102b80faf00f804001f40f206802c00d40536007002000f206102f0140033ee0f3059fb83cc1a7d60cb055f683ac157ce0c7053fb839c18fde0e7063f4839c18fe60eb,0x15b5156c153d14a6143513df1396133312dd1279123d1201119d110610a2100b0fb50f440eee0e980e1a0d830d130cb00c5a0c1e0bbb0b8c0b360ae00aa40a4e09eb0987094b090208ac08560800078f073906e3067f062905ad055704f3047504120388033202ce026b01fa01890125010300e100bf009d007b0059003700150000) else (0xe806002e016009502000d80517807c02000f206802c015406a029cd0648290128088042dc01e008003881ac0d00500185c01e007f03881b00d00500186c03541700a004c822010a018b404201d008803c01c009002800c004e406a03301900b404201d008803c01c009002b041620700147883b81d00e106082c00e12c05601b007802d0150092800c0040010407c03c01c7e83841820be05c02b4141d00d806b833c1920880247c03c01c008003f81e40ec07103401840b004101e00e0061fe0f107603a01a00b003c81a40536007f837c19e08003081600a00209b83e010007903401840ae03801bde01fe0f706b82000f206802c00e3e015008003c81d00d005801c00c00520260044a41f008003c81d00d005801c78038010007103601840b005702780c005e0208c01840b005702a80dc06a02900cfe83681820bd04f02481152805401a006e03501800b4052026bc03e010007903401840ae03801bff83c41820be05c02800810007e83c41a00ad03c81a4053fa0dd0308176c00e004001f40c20580268082c007f03c81840b8058028013c0412c05601b006a03001680a80192c05601d40d803501800b402a00cbc04d81f00b603c81d80d005801c00dc06a02600b0056000c105d82e01600a00204001c20dc06d83601a00cf0505be2c98278138061010dbe2c9827813801e00e4a40a00300100038018008da06082fc16e09c049022ad015007403400f007003501800a40480140046b0218108056ae043021005de008604201c33810c084027700218108060b083c015808003881ac0a00300168090019fe0d806b834818c09602b7803b41d40e406602b2f00f804001e40d005802b810406ffa0cd05e02c015a0a40167c035010007903b01d00d005c02c0154088014e906482a00f20690144b419806c02e014009a0440065341e008003881b80d80500186a0218108054cc04302100995303901a80cc064021008bf41f00f407803801b80c005682ac14a08003e5501a80c003c81700b004402000d40297e07f038010007603881800ae04f01f70035010007403081700b00550280110040014c9063821c0ac04ed106482a009c028,0x18ac184917d8178f172b16c7166415e81552152314cd1476141f13c9137312b5124511d4116310f2105b0ff70f600eef0e990e280db70d610cfd0cce0c6a0bf90b950b240a720a1b09b7096b091f08c8087207db07ac077d074e071f06f00665060f05c6055504ff0468041f03bb0357032802f902a2020b018d010f0078003c0000)))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then (0x1b10d3ba78cefa70ceb930c4b928c47920c438e8c27888bf7880bf3840bd37e0ba3690afb6007001fc0f206102b81400417007801fc0e2068028010405ffe0fd070836c1a00a00306002000a004f026810407003501780b4040008ff07b02e016e0a604b00fc06d7807c02000fe07903a01600ae0388003fc1e20ec06782c00e1f00c004001f40f206802c01040700350180066800c004001fc0820380178083fc1fa0f407882ec15a07ca002000fe04101e00e006002f0107883241700a905300a29c0ce03b81b80ae05002780bc02f3f021008802400a0030012000ff07e83d01d80bb05681f2580ac036013408203501800b40497e07f02000fe07a03b017805f40060020008203801a80b4041fe0f106082dc132040bc03e0100079034016007a03801a8056e20f804001e40ec0740340163a01700b705802bc1520880147702f816e0b005782a411c02e8003fc1e20e106e036c1b00a09402a00d003801a80b4052008b083e010007903b01d00b00388003fc1e20e806802bc0e1b40ba057827012408f0457f83f41b40c105c02c014009c04902280816007002000fe06102e01600ae050e605b02a014e0a204300dc0537007802000e206c0340140083c00d604001d80c205e02c015c0a0046010005af20d603b01780b0057023005a5c0ae038813c07c02f01377037819e0ca063013a000f1076033c1600af0387403601920c60620122500a803400e006e02f0148023681820bf057827012408a9402a00d003d01c00d406002900a8022820fe04001fc0ec06e02f00faf00f804001fc0f206802b81240714e06701dc0dc057028013c02e00ea703380ee06e02b814009e04600b803aac0d603f81cc0bc05802b815408d6007001fc0e206102c015c0a0020d0064831818808803c81c40d3de0ec074034019e0cd06483101180880260123a01c20d506803241100850247602ec1600ad0520230059b80cd05e028013a094,0x161115f915e115c915b1159915811569155115391521150914f1148d142913d3133c12d912681211117a111610c0104f10060f950f3e0eda0e690e050da10d580cda0c760c130bb00b4c0ae80a840a2d09d7094d08dc08790815077e071a06c3067a062305da0576052004a2043e03cd035c02de026d01fc01990102009f00490000) else (0x64831815e0a904b021f0416e0b005782a41480880147003441920600275e01f008003f81e40d005801b8066f00f804001e40d005802a810406b40060020008203c01b80c00414c07e83841ba06c028013408800cfd070837417409e049022b501980c805702a814c08403a01100780380120057e834019a0ca0620230099fc08604201faa414e084013fe83b40db4503901a80cc064021008a4e07203501980c80420115bc0b403a00f007002400aaf816807401e00e00480155d02d00e803c01c009002a7e05a01d007803801200549c0b403a00f007002400a8e027010805c02200f004801e00a0030012ee04201100480140060024a413805c01e008003a0140065e413805c01e008003a01400643014008c030013008002c00e006002000f5702800c004000e00600225a050018008001c00c0044bc0a00300100038018008b0814006002000700300117902800c004000e0060022aa050018008001c00c00455c10c046013005801c008003dc410c046013005801c008003cd410c046013005801c008003cb410c046013005801c008003cbc10c046013005801c008003ca410c046013005801c008003d8410c046013005801c008003de410c046013005801c008003d5410c046013005801c008003d7c049022802400ab24569049004b8183a81cc0e403501980c9888bf20ae0176122f482b805d840bf60ae0175d02d2828813c02200f5e82df8288045798b7a0a20115bc2d3827803d6f0b2609c00e5a62be8270039930c460ba01d6102f382b0059b141b40d602d015b771b141b405ad8e0da02d6ee36283580ada7c19c04ee046ed07001837783800c1dac1fc07eddc6c7d8c69f,0x133312ea1287124b11da116911051094103e0f9b0f450f160ee70ec50e6e0e170dc00d690d120cbb0c640bda0b830b1f0abb0a3109da0983092c08d5087e082707c3075f06fb0697063305cf056b050704a30464043203d903a70375034302f702c502930261022f01fd01cb0199015a0128010300d100ac007a0055003000180000)) else (if page < 22 then (0x1aa0c905882901320859483e00f2076034015406a0199402a00d003501680a4033aa0c90520264118088042dbe2b4827813809200f00700258006602000d805c02700b8012980cc03881700a004d02200b7541920ad0548250110085ab03580ec05e02c015c09e019003ca015a0a504281a007003001480231015a0a904a0230110085fd076038419208f027013005da00c905802b414008e042d6023c09c02e0165e415c06e01f00c005e0260075b02a00fe07603400e006e02f01480580110007e83e81f00f006c03401920c405e02a011007c0340122000df06082f01600a004f8103841be0cf05d027012408ad006683241600a00470217f41c20d806803341820608003b01820bc05802bc15a0a0047823008002ce106f81fc0be056b803c00fe07903881a009e030f0054829c0e002f013cb815c07f01800bc0540260075501a807903a01700aa04401a8066680b403c81d00aa03c01a80900337007802000e2068028013405bac0ce06382b008e02cb803c010007d03881a00a002dbc03e0100079034015c06e019e106e03601a00a003f81800be057d606082e40ac03600c6b030417209902b00daf00f803c81d80d005501a8066580ac03881b007803501680a40197807c02000f2074034015c071fa0e106a83401920c10500183641920c505c02c015208804280a33817e0a7047822810d7807c02000f206802a80d40337807c02000fe079034015c052019aa03500e805c02d81600ae05500a5e01f008003f81e40e806802b8157941b00d006482a41100850246d03381820bf04e024811e08a0437c03c01d20e406382a00d15606b01fc0b0057029011802dfa0e106082dc1600ad0206c030416a0a004c822010a018a703380dc050023002e980cc02e01400880430064a015006801c00c0052023a6033010806c02e013808802400a00300135c1920af054826410f7007802000fe071034014005f7807c02000fe079034015c070019b7859304f0273f41820be05c02c0140040e004682140e206d03064c2de82e814403a0114001820bc05b82c0140040a703380dc05e028013c08c007,0x182517dc1778172116cb16651602159e154814d71466141013ad1357131b12b7122d116e110a10b4105e10080f700f340ed00e870e230db20d410cdd0c940c300bcc0b5c0b130aca0a6609f50991092e08be0875081107a0072f06be065b05eb0595053104db0478042e03d7038002f602ad024901d801a60150010700bb00640000) else (if page < 23 then (0xab03580ec05e02c015c04e016003c001fe0c105e02c014009f0204641f008003c81d80e805801c5901c80d4066032010807403601980880255707c02000f207603a0160071ac0ce03b01b80bc05802b813c08c02100b7c03c010007903b01c40dc06802c01400700309b82b80dc03e01800bc04c00eb7856904e02480380128003841b00d006082e01600a004902280c0040ff070836019e0c10500182000ff06082dc1520a00205702a00fe06e01c00dc05e0290120087301920c702b813008f7007801fc0f207102780c00537807c02000f207302c015c070035c94593051008803bc00d402e813403bfe0e6070837c18e0850110077981be0c704b823c10a046e806082e01520a404400a3c41920b80548290110028ec06d834019a0c40460132500a803400d40600290130023fc1fa0e106f83401820bd04902280c10007e83841be0cf06082e01600920450103fc1fa0e106f83741740920457e838419a0c40568132000da06082f015e0a004e0248114040b803c010007f03881b009e030ad008a01480280135a01140190050026000f107703b01d0070b805802a414c08803881a4073cc0b6057029c14408f01b80bffc1e20e806783040e13605b01d80ae03e01c00dc04c019f807802000fe07903b01c40d005802800e005f40040010407c03801a80c003b3605b01d80ae03e01c00dc05e007cf06482c015e0a00460223a01a00c906202200ae04f024011e5c0ae03700f806002f014801e5c0ae03700f806002f014803800f29043015c08c02f014806400f5c0aa05302100e804401e00e00480140060025501a807703a01700b005702a805c029880ad05202501100850027b02d010805602200f007002400a0030012c9024811401200500180095a011400a0030012f01680b005682a81500a204a823006a02c014cb015807102680f006002d0125702a00fe06e03400dc06002f014806401d740ae05602ac14408a01780b77c1ac0c7047815809d0006082e016e0af050010326164c1740a204f027004401e9702b80fe06e01d80c005e02d00764a2c982e814409c0117e83681820bd05b826412e0920457c03c010007903a01c40d806802b8140070030b883e010007903a01a00ae038bc83c010007f03881a00a002f,0x19c0194f18eb188717fd1799170f1678161415c8153014da1483140613bd135912e812a9126d120a11b4115e110810b2104e0fd10f460ee30e9a0e1c0db80d790d3a0cf00c8d0c2a0be10b700ad90a750a0409ae093e08da08690805076f06f1069b061205b9057a04e3047f03f50392034902f2028c021b01cf015f00c800640000) else (0x6e02f014009d04c823010a01cda05d02841320920457f82c015e0aa053023805d40060020008203b01c00dc06bfa0f1074034019a0b004081c325169414409d01d008803dfe0f105b82c015e0a604700bb0016e0af05202640800288003fc1ec0ee05f02ac13c09c04902280fdc20c904c825011005701b805ec983500a96f0afa0db0308086de15f413c09c03080865c0ae03901b80cc06402100f806002f01680980440120050013a016e0b00548290110028bc03e01ea08003c81a00b004101ae6832418a08602a7602f016a0b00568214059fa0f107703401600790348127c419e0be057829805d6007002000fe07703081600a003f0107e83c41dc0d005801e40d2029fd07883b81920a90387783b01d00d006783341920880428130091f00e003f81e40e206102b80e0052020ef05f82d814e0a2043009bc41b00c906202a4110048e060f0038688310148094042eb02d812e092047805ac205002680b405202000700230417c0b8058028010207f03cd501a805c02c01540a404401acb015803c01800900172e05701ac07c030017809801dac0b6057025c05c017b0038010006102c015c09e020e106482e013209604a0222800c003f81c408203801b80c0041fe0f1070836019e0a00305e01f007f03c81d80e205801c00a63007902b80e006e02000c8050011b00c105c026412c0940445040e204f01800bc04000c0047c03000f2068030815c08203e01b80c2800c003c818408203e01c00c3fc1fa0fb04f027012408acc02600c7a01ae0d006483101100488003c41d80b005782ac11e070fd07883041600ad05202300590007e83e81d80d505e01f3cc1b80d806a8310128054ff07883041700af0500103e01c008003f81e40d006102b814007002000cfe83c41820b80568280081fa0f107403841600ad0386a832415a0a904c822010b3605b01fc0f204101c00dc04c016cc06082fc09803fb604301d808c03e01c00dc04c016007002000f0007f83041780af0500102680b403c81d00aa03c01a80b40520199702b80fe07101d80bc05a021,0x179f173c16f3169d163915d6157d151a14c4143913d613b113721326125a1204119311571101109e10550fd70f740f2b0ea10e240dce0d780d530d170cce0c6a0c070ba30b590af50aac0a4809f20981092b08ba084907f3078f071206ae0658063605e0057c051904c2046c0416037f032902d3027d020c01d0013900e200640000)))) else (if page < 26 then (if page < 25 then (0x1800490200026e00fd07683341000710340140061ac08603c81d80bc057024809802c00e004001f000800060026701b80bc050027811806002000700300114e06701fc0c2050027811805ffa0f107603a01c20b00385e01f008003f81e40e605801c00d7d81bc0d706a832412c08702b7a03701ae0d506202500a9fe0eb05f02c015e0ad04700bb3c1920af0548280118088df051cb815c03e01800bc054029007001ff81e008003f81d80e206802f0140082030017fe836817a0ad04f02481154e06701b80bc057027812401dfe0b0051823805d3408c02d00ee074030815407803801b80d40400190044a015003801b80d405a029004001ff41e20e106c02740c12907801c40dc068028013406002da0030014608001c00dc06a0300105241a807903a01700aa04401a8066f00f803f81e40d005501a80665208602b813c08c02600c802000f2803400e006a02d01480980112805400e006a02d01480980116c0a803b00f806e0300148090032008003d4014009a03801a80c005a029013008001c008ce04301b80bc050027811804c016004001e000fd07883a019a0b00385801c008003f81840b004f0105c419807102e014009a044016ca40c205001800b403a00e0044a00d003801780a4048007f406d83601aa0c404a0152000e106e03601a00cf05d02801380920455e01f008003c81d80e8058014dc01e007f03881b00c205001800bff81fa0f807083781b00d00600280100060e8058028c110028b005181e40e2069fd058028c11802ccf064830415e0a00460222000e106c034014005f02b807f901a80cc06402100dc0520270110048014004a6037810806c02e013808802400a0030012e00ff077833c10007103401400610007883a019e0b005781c3e01e00c00408184081d40ae055828811403b017ff83f41e20cf05802b40e15c0ac05400c7f41e00c005400c7c01920c002080c7a01b00c9062015c08e007ff07e83d81dc0de05f01fb701b00d506202500f207502a00d7f41b80ad050027413208c042fe82ec1600af056829011802cb003c01c008003801600ae04f0107802d80f2077038015fe01e00e9073035415a0a904c822010a068,0x18d918aa183917a2177316e91685162f15be155b150514a2144c143713c6132f12d9127512391187111610cd105c0feb0f7a0f160ea50e410ddd0d530cbc0c320bdb0b770b130aaf0a580a020977091308a2081807dc07a00764070e06aa0614058a051904c20479042303cd039e0362032602d0027a020a01a7014400d3008a0000) else (0xfd07a03a01ca0c405682a40c9e20e006783040c0029013801e500a803400e005e029003e60248114086026001ba01b00d006482541100850247883a01c00d504c82140c0048c9a0d602b7883a01aa0c904c822010a048e806a8340192099044021409164c1580a204e00b004401e00e6803041600a204c824811c08c0457402e016a0b005482881140850145a705402880b403a014008803d1802c00e00400190098022d3836c1500a201d00a004401ec985a7054028807402800f7403401880a8044015c08e028003c001e20e806802c00fe06f017d3819c0a803f81840a004601780a3a015009902a0130090028a803901a80cc06402d00e805001e00e4a015003801a80bc05a029004001e800c002080f807003501680823205002680c005a0200070022320f804001e40d005501a8067f41c20c105c02b40817004001c40dc06c0340086f00f804001fc0f207402c00dc0336004001840bc05c02c01400837e07f02000fe06e02f015c0820378003fc1e20ec074033c1616e07701f80de06a033013807e027de05f02dc14009f04c823a500a8034010406e029003ff83b816e0b005782a815202ebc03e00fe07903a01600820379702b80dc05a02100f807403001780a404401e00e0048014004b0821809e0460130058010007b803c00fe07103601a00a002df004001c40d006102f01600aa05002680b40413605b01e40ae03e01c00dc04c0198003fc1820b805782800810c084005d801c007903081700b0050020eee2be836814409e04e024811405a01100780380120055bc2be836c03c01cc9457d05d028807402200f0073da0fdf106c032418c0a90440123f811e08703f01c40dffc0c105f82d80fc03f8003f81e20e805801f80e000f003d801c008003081700b0031ed4703ef05d02b81560a204500abfc1fa0c105e02e016e0b00507e835415a0a004e8217f41b00d50690310128054ff07e83041780b00578280081e00e806c031818807002450010007f02080f007003701680826c0b603f81d807603801b80d402d79043015c09202600c8038010007f0070033810007103701a00c205e02c014009e046,0x1868180517a2174b1702169f163c161715b4155114eb147b140b13a5134e12e8128f121f11bb114a10f4107710060fa20f3e0eda0e910e3a0dc90d650cf40c9d0c2c0bd60b7f0b1c0ab809ec09880924088d081c07c507a3073f068b064c05e605d0057a053104e804770420040803b2034f030602b0024d01f70186011500a40000)) else (if page < 27 then (0x3c01500790348127e01a80c005602a0100079034016008203801a80a0041f00d806002d01500a004c825011003800c5801c007903081600aa0500268106b015006c034010407003501680a4018008d405602a00d806802a013408203801a8023fc1fa0fb07883a41920a29602b00d604d01a80c005e02dc4a0da05d010a000ff07d03d81b40c105d027012408a03f017fe016c0ae05602a010007903401600aa03801a80a40115f41500a204e01680740280110078039ac0b605601e40ee02c8003fc1fa0fa07883bc1d80db06a82880f92906602040d8061028013408803000700300117807c02000f207302c00e006e035c005602000d804d02080e006a02d0148082c00ff06f835c10006102c014004180080028013408203801a80c005a0200070023f41d80d0066831013a04cb003f41ba0d504001840b00500268083e01ee0f2073035816c079a603f41e20ed07303601aa0cc0620288128061028013408800ca0030016c0ae056020008203801a80c0041f00c003c81a00c205702080dc06002fc005402000d004101c00d405a0290100022c20f806002a0100079034016008203801a80a4040008ff07e83c81e20e806802c0144070b0830010004101c00d405a020a082100ea04401a80cc02800c0040017f81be07e030817e680b402080ec07003701a80900295a419809202656906a02480a9f00e004001e40d006102c01540a004d02080d7f41e40f10768398145fe0ee06b834019e0870277f83cc1ae0d5063026412c0568003fc1fa0f107401c00de06dff07e83c41d00cf05801c37715f414405a02100e804401e00e56809403a01700b0054829014409204502200d00380180090015740b6051027812408a043015c06c01900bed03581a80d3049015c0ab0007e83c41d80e406e03401780b005101f00e1fe0f7075039016e0a2ea06d033819608a02d813f77188c13a042ff07e83ec1cc0e40516d03381980cb045013c09bfc0f807803040d00600280120081cc0d6067031c10c07203501900ae0420090013f81cc0d6067031c10c07efe07c03c01600680300140090040cec64d021674325810b3b192c1800420206743248300084040c9a0c0021010327810bc81b40d606982480a5e40ea0730390145440920450218109cc0d6067031c10c046,0x1a2219e6193518ab183a17b0172616d0166c163a15a214f114711428139d13051294120a1199110210ac102e0fd80f0c0e810e040d7a0cc80c580bf40b760b3a0ac90a970a6509ce0985092f08cc08680812079f06d1064705f10559051004ba0488043f03e9037902e2028c021c01f701d2019301540122010a00c1008500490000) else (if page < 28 then (0x7f836817e0b704e0216e015a0a9053022010a028fd076036c19e0c00460130081dc07e03901bc0d4066032013808402e0115c01fa0ed06683001000710340140081aa0c905b828013208500c7c030015008003c81d00d005802000d406002f004001ef208602300dc05e016004001ff41e60d706a831013209402a6a83241700a004c822010a018b803f81fa0f006d823010007e034014005e02dae05601c40639c07203501980c804e0210018009740b604f027010a0360034a016c0ac05401a007003501780a4011fc0fd07a03b01820bf05c82d815c09e03f01f3fc1fa0f8067830417a0b704c823810a08003f01e40e206802c0140070030f004281c000d0007f83e81f00de06782f816e08003f01e40e206802c0140070030f005702000e2068028013c07c02f0137783a01820bf05b02c01520a4051026410c026fe07e83c41b60cf04601f80997e0b805b82c01520a004c823410a02800c5f82e016e0a705282801320880428062e016c0b005702a414808804280bc050007f10648304152099047022010a028d605d02d814e09e04e025c10a037a8028013407003501680a404c0200070022500fd078830415a0a804281a007003501480980110006082c015007e03c810007203500c4d01fc0b404c825410a07e03c80f00700350124a01fa0f106082b415008503400e006a0300148022000ff07e83d81dc0de060827010a07eff07e837c19e0c105e82165c0ff07883bc15c03e01800bc0520079602b00d804d01e00d405a029d404e01d00b805802a813408803c0100074029fa0ec06a834019a0850264a01fa0f106082b415008c03400e006a02901300235010a05400378833418209904702173817e0ae0478216be836c1500a204e01840740280110087f41e20c105a82640810c084009f603701aa0cd06482300997807f03e01ac0b604001f80f206802c0106c00fd06e83540f206102c01400836c0ae02080fc0474803401600a00490218022820500180080016008bc81400600200058022c415a0430174a01ac0ac05401a00ac03801a8022b00e406a03301900580060027e83d41d40e607203541457007802000e2068028013c05fe00ac04001c40d806802800f005a0240064b015807102680f006a02d014cb015806b01e00c005a0240066c4325810b501820b102a00bbc015008003881a00a004d01c00d405a0290044001fe0c105b82c0132040,0x1b671b1e1ac81a6519db195d1907185617f2178f172c1694166515f5159f1521148a1398136912901213117c1119108f10120f880f180ea80e1e0d790cfb0c630bbe0b400aea0a6c0a080971091b0876084707fe07c2074206f906d7068105f60585054904f204a8045e042f03be035b030502a1021701b3014f012a00ee00570000) else (0x1fc0a2049022810c07e003510218108023a2045021810805a01d0078039fe0d7050027c10e03fce02d013808403a00f00700240060025e01fe0f806f03601ae0c604b02000f206802f8160071ac07203501980c805602100180094107e83c41d00cc05802000e006102e01600a004d0220080019930b260ba0510278138022fe04201f8009e00840380013f41e20ee0760384160070a003f81fa0f106002a410a08003f01040700350180083f41e20ad054821408203d01a80b3f41e20bc05682a410a02cb003f41d80c905602140f206102c01400980410167602f015a0a904280b2c00fd076033419208503c81840b005002601065c0ae02080ec06002f016809801dd00b505802a41320850145801fe0fd06e032413207903081700b0050020f782d81560a7042809ac00fd07a035419209904281e40c205802a01400832807883b01a80bc04281a00a803801800b0011e80dc06a832413208502a6d03401740b004c8238118085e406a03301900b404201780b405602200f007002400ac0040014009a04101c00d405a0200070023581980b603c81dc099800ae03c81b80c204101f00e006002f013003b5816c0a803c81dc0517907f03f419208503f01e40da06102c0140098041fe076037019208503f0133b01b80cd06482140992807f03f41e20c105402140fc06801c00d4060008fe07e83c41b80c904281f8099fc0fd078830410a07e02080c6f20fd066832410a08003c81c40d006102c01400980410185c02c00fd066832410a08003c81c40d006102c01400980410187f83f41f00f006a830417e0a004281f00f207103401840b005002080d6f010007f83e81f00dc06d83541880be05b825010007e03c81a00b004101afe83e01e00c105b02c415008504001e40d005802800d40100068003f41f40f8078035417807c03c81c40d006102c0140082035fd07883541a0085026001bc0158041018fe830415a0a404281b4059fa0ec06082b41480850164001fe0f6078837819e0be03f4001fe0f607703801ac0ce05f02dc13209703f017a500d605402940d005601c00d4060008fd06a830413a099042ca01fa0f106b0304150085034015807003501800a40112806a02b015006802a00e006a0290047e83b41aa0cd05a02a012808804280d4053ac0b805b028013c09904a0214030007d605d02d814e09e04e025c10a006c105b02c015c0a904f026410a02800c001ea010a0280037f83f41ec0ee06f033c1800b704e023010a07e0368130081b80d8062030013208503c81d4080035fd06e03401880c004601b40980408003fc1f40f6077033c16e09c04281fa500c005401a0080038017801ffc1ec0f306d02e016e0a604f027010a036,0x1ec91e731e441de11d981d1b1c691bf91b2d1ad41aa51a761a20196e18fe18a8180317ba172216b1165b15c3157a14d5143d13e7138412d4124a1201116a1121107c10260fdd0f380ed50e720db30ce70c020b0f0a440978092208f3089d084707e3073e06c0067705c5054704bd044003d003460317025901dc016c00ee008a0000))))) else (if page < 34 then (if page < 31 then (if page < 30 then (0x29010007e83c01c20d606a026412408a04301c00d006002c01540a0049003dc01fa0f007603581980c1054821410007103401580a170078035819808003881a00ac050016de01f00f006b02d80f206802c0154082035fd07603041600ad0520214059800b7054826410a07102000c4051fe0c005b82c015208e03881bc09e040fd06002f015208503881b409a040ba05c02d81600ae054828013c09c04c82140f203901a8062680b404c825410a07401e00e006a02d014ca01820b605882a00d003801a80a40112808003fc1fa0d606082d81500a0034015808003801a80a40112808003fc1e00c1054026410a0700340100070030ff07e83841a00ba05782b41320850305e02e00ff07e83e01e00e106082a013208503f01f00f207103401800b005002481000700350187f83f41c20d4060826412408a03f01e40ee06002b8150081fe0fd07083601a00c1058028012408a0300102900fd07603841a00cd04281a00b00550280130092008b8830015008003a81a008203801a80c0052020004760380152085030010407a035fd07c03c01c00d6054828013208503e01e40d006002c012408203701aca02000e005402801320680300100070030003f4034019c0b805b82c01520a004f023011408804300a001d7007f83c01de08003881a00a0030bc83c80f407603a01cc0ae0550197f83f41f40ec06d035418209e04902280f9fe0f0070035c1a00c906002b81520960440210100068030014009c04101f00e3e01e007903881b00d005802a8140082035014c001fe0c105e02dc1400990207e83841a00a804c81800a80400147f03f41f00f1054026410a07e03c81800b004901ad202000fe06802640fc07903001600aa04d02480a400f5606b01e40bc05802b811806e007ff07e83801600af05682640c0040f805402000f206802c015c082037014801ffc1c00df030017c09f3607002d80f206002b810407002f003cb01c00cc05601b00c004101a80b4053fe0fd07883b81c20de06e83681820a004902280fc0409603fc1fa0f106a033c1600ac02a0134082035014cb01e20a9038813408203501680a65006801c00d405e02d014802000f2c05601b009a04101a80b4053e20b101700b3fc1fa0f1077034015a0708003fc1f40f107783a41c20df067028011808804281fa5010007e834019c0c105b02c015c0a8050026410a06802000e006a0290047f83f41e20e106c03041400920450180081fe0f107002dc1320600204001fe0fd07d83b41c20d004c82140c12c05602a414a085036013408203501800b6000ff07d03d81c20ce057023c10a07ed606a03300ac049022f403601a00c906302c014008e0440216000fd07083541a00990307e83c41c20d504c8182980fd07083740d605002681100192805b02b81580a803400e006a029004700288108060002780300100071034014009a04101c00d405a020bc82d00e803c01c00d4048014dc06682f014009d04c8217fc1fa0fb06b034c1240528003fc1fa0fa07883b41d20e606982f814407e,0x227a218720d520571fcc1f691ef91e7c1e0c1d4e1cc31c451b791ad41a571923186517ce171c16771614152f149713d9136812f7126d116e10d7107310030f5f0ead0e3c0dcc0d420cf90c7b0bfd0b4c0aa70a3609c50961093208dc082a073706ad065705d9054e04d00487040a03b3036a02f9027b023f01a8014400ee00980000) else (0xa083c01ae0ce06482000e407103301900ba056028013c09a04802100c005e02201053825c0d7056029813208604201e40e407103681a40c205d02d014009e04801f00d406002f00f5001fa0f2073030016c0b0057029014408c04001040700350180082c20ff07e83c01a80cc06303141800b605802b81520a404c823010e08404001e40e2061028013c0820359b03a01ae0c905b02a413208704201d809c04802080e002d6107f83c01d00d60648300152099044021c10007903881980c806102b014009e04101a80a35816c07903b81c80d4066032015c00c004b803c0100071035814009e04d0187903a81cc0c905682a414c0a204400a2e00f004001c40d605002680c005f7c0b0057829811c071037813e000ff07e83e01ea0ee07483781a80c905a02a414407e03a5c01fa0f007682000e20680280106000ff07e83d81c80de05f029c14407eddc57d05101840be05a02b810807402200e7f83f41e80ec06a830417a09e04902280f93407e830417a07401c00d4048014f006602d81580a804001c40d005001c00d806a029004748324150079034ff83f41e00c10540280080031ff07e83c01820a002000c40532c05601b007603501800b405200cff07b030416e0a9053025806d5805a01d00b004401e00e0018009fe0fd07d03e01e20ec06a832418007e03e01e40d006102c0140082035bc05801fe0f806b832413208704001e40d006102f81600a00380104b015803b01a80c005e02d01200335816c0ae02b00a404ff00c005e82e416c0a801c00d79019807403601a00ca05c02a814009a0240067c038010007903401840b0055028013406a0290107003581a807903081600ac050026810406a005ff07e83c41d00d005681c3801a80ae05602a00f206c03081600a004d02080d405a0290120030011f00e006b03381800ae05601e40dc06603201840b005002080d406002c0030013a01ae0d0064826410e048fd07c01f80f205802480d4031fc0fd070830417007e02000b3f41f00f107002140fc079034016009204001a8062800c0050820008203c01c00c29010007e83841ac0d4054026410a06803001600a004901450018008002080f0070009ff07e83e01e207e03c81a40b005002480d4031d00e605802b81520a40440214050007ff07e830415209904281e408003901a8062e20f807b82000f207403401600af2807f83f41e00c1054026410a07003401000700350047e83b01aa0cd06482300996007f83d81ae0d5063025810006102c01580a0020ce06001840be0570204001fe0f107603401600af0384a01fa0f1066030415008503401300700350148023fc1fa0e807002b411008503801800510007f83f41e20eb07401c2900fd07c01f80f807902c012406a018fe06082e413207e01b4a01fc0c105881f80f206801a8022000fe06082dc14009903f010005d0007f03041700b705001f808002eff07e83e01e00e106a030013208503f01f00f207103401800b0054024810406bfe0f0077833810007103401780a004f02300c001d7907f83f41e00e106b03501800a904c82140fc07903881a00c005802a81240820350037e838417809d04c8214039fe0fd07d837816e0a004e026411c085,0x247423672233215a200c1f4d1e261d9c1d2b1cae1c3d1bda1b1b1aaa1a2c199f191518a417f317b7175416f11680161d15ad14c813ef137e133512d2123b1197110010aa0fc50ec60e700e0d0daa0d060ca20be30b8c0af50a7809ee097d08cb087507d007870723067e060105aa052c04e3047204010390029101ed00d3007d0000)) else (if page < 32 then (0x4d81fe0c105f82d815007602b80e0050007ff07e83e01e00d406082d815009904281e40d006102c015c0a004001c00d4052007ff07e83e01e00d606a03241820b6054027c13208503c81a40c205802b814009004001c00d400ffe0fd07c03c01ac0d4064830416c0a804f826410a07e03c81840b0057028012008003801a801bfc19e0be050027c12d5606b01d80c205b02c015c0aa016ff07e83e01e00d606a03241820b605802a013c09904281f80f206102c015c0a004802000e006a0079482d80ec05701f00e006e02f003d581ac07903081600ae04f01b801eac0d603c81780b005702780dc00f7907f83f41e00c105b02c01500a004f027010a07e03c81b40c205802b81540a004001c00d400dac0b604f025c10a057ff07e83041760b00500102f210007f83e81e00e005f02000fc07103401840b005702800c0041fe0fd074839c1bc0c104e02140fde00e006702000e206803081600ae05002780bc00ff00a804001e40d006102b80e006e030014801fc01d00d5054026410a07002400e006a030013005be01a808003c81cc0b005702a811007003500a54021808c03801800a404c02400b0038010007e406a033018a084ff07e83c41d00e00680180082031f806002000f207402c015c08203c01c00dc06002fc0040014008203e01c00c004000e0060022580e005601c40c004d01e00c0049e00e005602000dc06002801340780300125e01f007d03c81a00b004101a80a6f20a801c00c00520260120023fc1fa0e005802640c004001880a78185c01e008003901c40cc06402800c005e02da083c0100071034014009e02f8003fc1fa0f807a83c01d20de06a03241680a905102000fc07903881a00b005002080d6000fd07d03e01e00dc06002000f807903881a00b005002080e006a0300104001fa0fa078835017807c03c81d406a02cff07e83c41a00c005401f80e004001880a6820f807a82000f207602c00e006b800b404001d008203801a80b405202000a7803a419207903801a78181c80d406603270307201c80d40660327802b010007103601ac0a003501800bc05a00cb805381e00ce04001c40d605e028013c06000eff077035c19208e043021009dfe0ee06b833c19208e0275841fe0fd07c03c01800a904c821810808003f01e40d006102c01580a004802080d6800ff06b830013208604202000f206102f81680820350185841f00f006002a010007903881a00b0050021010406a02901000480150c084021d802bc0ff04001f80c205f02d01600ac050027008003d600a003fc1fa0f807803801800b6054826410e07903881a00c205802b814009004101ad841fe0fd07c03c01800a904c821c10007e03c81c40d006102c014009004101ae482d8152099043815808203f005e482d8152099043815808203f009fc035815008003c81d00d005a02c015807403801a80c003c01c0036ee2be84a41c00c005102000f206102c014008404101a80c0045fe0f807803801920c004c821c10807903801a00c2058028010406e035b803c010007203881980c806102e81680a004d02100e806002f011007802400a9704b015c0ac02080f007603001780b404c024a204302100b404101e80d403d4007f83781a00c00430210100079030816809c04101b80d406001eb083f41e00c005802a811808604202000dc05002080e006a020b803c0100071035814009e030016dc029c14c07803a01aa0ce062826410c08404001c80cc064030814009e04802301080740300110078039700a603c01d00d506002b013208604202000e406603201840be05d028013c09004202080e006a022,0x290f288427782645251224c92458231822a7223621c5209120481ff21f191ea91e051d6e1cca1c331b9c1b601af01a4c19c2195118c7185617f2178216e81684156a147713ec136212f11267121e11df119310fc106410010fab0e9e0ddf0cf90cd70c250b0b0a0b099b092b0853078506a005a0050804a503cc0300028f01410000) else (if page < 33 then (0x3a01a00c906202200ae048023801ffc1c00d706482380e206f03000be000f807003581a80b6054028013207903401800b004001c00d4060007fd07c03c01ac0d406082d815008504001e40e205802800e006a029003f002140c0006e806a832416209904402140910007f83c01920c105b026410a07903801800b0029ff07e83e018209903f01e40c205802800e006a018e003c81840b8058028013408202d014808001c008f805402000f2074034016007003501680a4011fe0f806b03501820bf054021410007902c00e006a028e806082a414809904400a3fc1fa0ee067830417c0bd04f02140fdfe0fd07883a01ac0c906082781320850380120051d00e606b034019c0c9062022010c0480237f83f41f00c906082640fc07903081600a003801a80a4031d20b405602a014a0a201a80a7581820ba05c82d813c09c04b8214031fe0fd07883581a80c906082fc1740b604c82140f207003481840b005002400d40536009603801ac0ce06602b014409c049022810c06c03081600aa05001e00d4052006ff07e83c41ac0d4064830417c0b604c82140f207003481840b00500240100070035014d3819c06e030815c0a004f003e702b813c08f042eb035019c0b604281e40c205802a00a75810c07903081600ae04f01b80a4010007d605d02e016c0a004f026411a0880428063fc1fa0f106482fc1600ae056828010a070ff07e83e01e20d4064830417e0b6056026410a08003f01e40e006102c014009004001c00d40537906b035016c0ae03c815007c038003ff83f41f60f106482c0144070fd078836c19a0c90428132c012c07e83c41da0e005602000c205e02c01540a003c01a80c00532806a02d81580a80428150070035014de01fe0fd07c03c41ac0d405b02c010c08003c81c00c205802a00e006a029003ff83f41f00f007003581a80ce064830417c0b405602a013e09904281f80f207103081600a004101c00d40500148003fc1f40f8077036c17c0b703f01e40d006102c0140082038ff07e83e01e00d6064830416e0a804f026410a07e03c81c40c205802a814008203801a80a3fc1fa0f807803241820bd05b82a013c09904282000fc07903a01c40c205802b81540a003801800a00410007f83e81dc0be03f01e40ee057ff07e83841b60c906082e813c099042ff83f41c20db06803241820ba04f026410b6107e830417a07401c00d4048014fd07803501920ac05402140f207103081600a805002080e006a0290044a015c0ac05401a007003501800a400ffe0fd07c03c01a80d0064830417a0b704c823810a08003f01e40e206102c014006a030014801af00f807803581a80b604001e40d005802080d7801ac0d406702000ec06102c01500a002000b001ffc1fa0fa07c03b81cc0d606082f81700b6058028013809204501f80f206803081600a004101c6b03401820b805b02c014a099042806000ffe0fd064830416c0a904c822010a0400140063f41f00f0070035019208503c81c40c2058028010406a0290037c03c01c00d606a02d810a07903801840b005002080e006a0299b03581a80b605701e40a803e01c001ef00f806b035016c08003c81a00b003801a80a7fc1fa0f807803581a80c906082d815007e03c81840b005002080e006a028003fc03581a80b6054021410007903401840a803801800a7e010c08003c81d00b005702780e006e026004001fe01e00d6064830416c0a8050022010a07903a01c00c205802080e006a0299402d815c0a803400e0060029003ca01fa0ec06082c015a08503400e006002c0148023fc1fa0f807803581a80c105b02a013208503c81a00c205802b014008003801a80a6c00fd060827413208504001840b00500107e836c1920a804281c40da02d0147e83b01b60c90540214098028,0x2ae62a762a062920283b280c27a92704266025bc25252474241e23a122fd227321b5215220d51fc91ebc1da31d3f1d031c861bfc1b721ae819b5193718d4187e17a51727162714c013f412ce11811110109310090f980eb30e350d020c6a0bc60a930a09097208a707dc075e06c605c7051604720380030f026a015e00d300630000) else (0x1fa0f006a02a410a08003a81a00a805002080f407003501600a404c008fd07c03c01c00d4068032418008503c81a00c2058028010006a0290107e83e01e00e006b03401920c005802a413c09c04c823010a07903481840b005002400e006a0290107802140e005a01d0078039c08afa0a202d010807402200f0072e00fd07803501780a904282000d005402800c00596007e83d01a80d0064830010a07903881a00c205802a014009804101c00d4060018b083f41e00d406002a410a08003401500a004101c00d4060020fd05e02b415208503680b2e00f0060023410a08003881a00a0040fd07603401920c004281840ba0550206a83401920a9050026410a0480148063fc1f00f0070035819c0c005802a411c08603c81a00c20580280100052004ff07e83e01e00e006b03241800a9050026410a07e03c81a40c20580280120070035014d7d07f83e01e00e006883241800a203f01e40e006603201840b005702800e006a030004001c009fe0fd07c03c01920a804c81f80f205802800e006a018f807083581920c005b02a013c09904402140ae03800c7f838417c0b7050027c13208ebc03e01ac0c9054028013208504001e40d005802080d4050018f807803601aa0d006482a013208c04281a00914006002b015008002080e006a0280107f83f41f00f007003581920c0054028413208503f01e40d206102c014009003801a80a2f00ff07e83e01e00e006b03401920c005b82a014009904281f80f206903081600a004801c00d40515606b01840b605802b815408c016d006482bc15a0a00470216be85e029c0ff07e83e01ec0e006b033817c0a805102000fc07903881a80d206102c014009a03a01c00d405001c003f0035816c0a804001e40c2058028013c050020003ff83f41f00f006482a013207e03c81600a003801a80a4031f00e106b03241800b6054027813208804280e0030016f807083241800b6054026412c08804280e00315606b01d80bc05802b811804e0078003fc1f40da06c03581a00ce064830014009c04c82140fc07903b8120080018ff07e83d81dc0e106782dc13808503f5e01fa0f8070832413208504001e40d005802080d4052006bc05801fa0f8064826410a07903401840b005002080d4052006ff07e83e01e00e1064830015009904281e40c20580280100070035014fe83841920c004c82140f207502000d7f41e80e106a832413208502a7f83f41f00f0070032415009903f01e40b005001c00d4052018bc83fc1800b705401f80f2068030817c0b404101c00d806a030014801ef80fc05a01f80e806c02e00f007002400af8070035019c0cc03c81a00c20580280138082035b003801ac0d406702000c205802a0083fc1fa0f807803a01c00d0064830016e0a8050826410a07e03c81c00cc06403081600ae0500240104070035014801f7715f42f20e006002880f206102c014008404101c00d40600229403c01800a804682141000700280104070035014808000f7807f83f41f00f007403801a00c906002dc1500a004c823010a07e03c81c00cc06403081600ae0500240104070035014801f3c1920af0568280118088e806c03401920b7050026410a04800c58029c0fd07603801b60d0067030011808003081780b0055028011808000ef807803801a00c906002d815009904281e40d206102c014009004101c00d4060029003fc03c01800a803c81c40d006102f81680b005002080e006e03501800a400ffe0fd07c030413207e03c81600a003801a8063fc1fa0f807883241820a804c82140fc079030016007003500c7f83c41de0b6053821404da00c105c02d81600a504c822010a018003ca41ac07602f01600ae04600b7c02d015008003c81a00b005502080e006e03501680a7981ac0ce06382b010c02cff07e83c41c00d006082a014007903801a40c003801a80a404c007ff07e83e01e00c906082640fc07902c014007003500c5c01fa0f007003241820ba057827011008504001a00c005001800b7e01c00c906082d81520a504c822010a08003c81c40c005802080e006a018003c001fe0fd070837c1b40d006082e01600a004e0248114060,0x2f112e2c2d472c072bb12b3e2a99298c28c0286a27ec276f26f2260024e723b12300224f21ec21202089200b1ef21db11d401cea1b731acf1a11196018c91858175816db161c1550146b13ee138b12c011da115010ac102e0eba0dec0d2d0b9e0b480acb09d808bf07cd0736066b0615058b0527047604200348029701be00bf0000)))) else (if page < 36 then (if page < 35 then (0x1b18afa0c005102781380610210100044021d3c5bd06002880840400115c01fa0d0064830010a08003881a00c205d02a8140081c80d4066032016808403d01a80b404401e00e0048015f00e807003381800a904c822010007903a01c40c205c02c015c0a004001c00a000ffe0fd07c03c01ac0c904c81f80f206102c014007003500c5041fa0f806a832413208504001e40d006102c0140082035fd07c03c01c00d606883241800b7054826410a08003c81a00c205802b814008203801a8062f016007e83e01c00d8062030013208504001e40d006102c014008003801a8083f41f00f007003241800a904c822010a07903801a00c205802800e006b700a003f41e00d606002a410a08003881a00ac05002080e006a0300107e8358152085036815808203d01a80b2c00fd06b032410a07903681840b005602801300836007e833419208503c81b40c20580280130083e00e606b03381980c9063830015808604001c40d005702801040700350105e41fa0f007303901c00cf064830015209904282000d006102d01600aa05002000d405b7007e83c01aa0d0064830015209904402141000680280103fc1fa0f8078035819209903f01e40d206102c014007003500c66030010007102e014009a04402080e006a02d0105e01f008003c81d00be05802b814c071f00e806b03501920c005b02a414008804281e40e206102c015c0a804e02080e006a0300147f83f41ec0dc068033c19a0c706202dc13808c04281f8099fe0fd072034019e0c906383101800b7051027011808503f01840ba0550207f83f41ec0cf066832c18e0b704e02140fd5f42c20f007003581580a204001c80e206603201840b005702a814009a04201a80c005e02d011008000fbbc0e406a0330193e01c00d606702d815808003c81d00c205802b80e0058020f807803581a80c005b02140f207003081600ae03801aff83f41ec0dc06783341920b7050026411808804281f80f207103481325c0ae03901c40da06903301900b404202080c005e02d0110078038012007002b5819e0c9056828011008502b00ba6c0d606a02d815c07902a0104070007ab03581a80b604281e40c205802b815009fd00b705682a41100850146c83581a00ce06482e016e0b0054822010a07903881a40ae04f0145041f00e006702d810007903a01840b005701c0082c00e0067033010007903081600ae0550280107fc1fa0d0067832418e0c005b828013208c04281f80c205d02a81300816007002000c205b02c015c0aa050e004001840b805802a814006a02d0100074019c008003081700b005001a80b404001d00a0033fc1fa0d006783241800b7054828013208e04602140fc07903881b40d204802000b7fc1fa0d9068033c1920b705802a414009904402140fc07903881a4050018ff07d037819e0c705b829c12e08f03f7e83c01c00d906803241800b805b82a414008804281e40e206903081600ae055028013c08003501800a3f41a00cf064830011808804281e40e206d034813c08002dfd07803801a00ce064830010a08003881840b005702a8140080030017f403001700b7054822008002e0145e41dc0e806f034019e0b0054828011c088042815c09c0370140038010007bc83a01b00d6068032416c0a9050026410a057024010006e018004001f8019c08003701840bc05802b81540a004f026801e800f007403001700a9044021410007001c00d4050020ff07e83e01e00c904c81f80f205802800e006a02900c6b02d813c097042801ff41d80da05682a413c08501670832415209904b021409002900c7f83f41f40f807083681ac0ce064830015209c04c82140fc07903401780b004001c00d40315606b030016c07902f01600ae046020001ff41b40cf05e82b412408f0456c03581a00ce06482dc1520a004c821409004600c4d81f00e006482d81520a0046022010c08003c81d00c005802b8104070029003f003241600af05002301100600277303601ac0d00670324188088043015c09e048003fc03c01b00d606803241800a9050026410a07903481840b004801c00d4052018,0x2e812df42d9b2ce92c392b2d2a6f29b0288a278a26a525bf2542249d2405231321f9213a206f1fcb1f4d1e271d691c771bed1a9d1a5e19a018ef180a170a169a161c1591153b146313be1326124111d0113910a20f960ea40e270cda0c1c0b370ac709d408ee084a079806e7069e063b05cb04a5041a03b70313021301a300ff0000) else (0x3500f205c02c015408804101c00dc06a019003ff03f41e20c1054026410a07e03a01a00c205802a810007003500cff03f41f00f1064830415009904281f80f206803081600a004101c00d7f81fa0f1073034019c0cc060828011e07e03c81a40b8050022010006a029fd07c032415209903f01e40b004901a80a6f20fe07e83c41820a804281f80d003801a80c0011fa0f8064830413207e03c816009204101ad801fc0fd07c032415a09904281f80f206803081600a805002080e006a029fd07883241600af05682a411008503800b0051fc0fd07c03c41d00d5064830015209904281f80f206102c01400700359a03f41c00c105e82b00e806001c00d4052014e906a83241680b105602a014409904280d4053fe0fd07883a01c00c9054822010a070030014008203500cfe83c415a0a4046010407a0350164a01fe0fd07883401800a803c81c00d004001c00d400ffa0f1064830010a06102e81540815406a01e40e806102a813408803500cd001fe0c005f82000e206102080e3fc17e04101ffe83c41780ad0520230059a80c005602a00f206803081500700350100023f41f00f1074035419209904281f80f205802a80d7fc1fa0f1064830015008503c81a40c205802480d4060008f8078038015007903401600aa04101c00d406002900c802000ffc0fd07c03c01b00d5064830415009904281f80f206102c014008203801a8066c00fd07c03541920a804c821410007903401840b005402800e006a0300148098040008b883f41f00d5064826410a08003c81a00c205802a01400700350107f83f41820b70568267f81fa0f807803601920c0054026410a07e03c81840b005001c00d4040008f804001e40d005802a80e006a02000c8058028008dda0e003901a80cc0640305841f00a804001e40d005801c00d40600290100064010007a804280640137107e83e01aa0c904c821410007903401840b0054028010406b780b003f41f00d5064826410a08003c81a00c205802a0140082035fe07e83e01e00c005482140fc07903401540a003801a8066c010007e83e81e80ec07002000f206102c01540a0020d405382140a8028013fc03c01c00d406883240f207103401840b0054028010406a02d010002000ffe0fd073030415a0a904c822010a04100cfe83c01c00d5064830015209904282000d006002800e006a020b803f41aa0cd06482141000710340140098030e806002a411008502000d8058028fd07c03c01c00d806a83241800a904c82140f206803081600a004001c00d4040008f004001c40d005002680c005a0200070022f214007e83c01a80c0054821410006802a014008203801a80c0058020ff07e83b81ae0d306382f80fdcc0b6055829c14408f043009ac00fd07c03c01920c0054826410a07903881a00c205802a014008203801a80b4041fc0fd07c03c01b40a804f02140fc07902c01540a004101c00d7f81fa0ec06d02a413c08503f00b2e00fe07e832410a08003f01c40d006102e81540a1fc0fd07c03c01b00d0064830015009904282000fc07902c014009004101c00d4041fc0fd07c03c01800a904282000fc07903401600aa05002080e006a020bc83f81fa0f006002a410a08003f01a00a004101c00d4041fc0fd07c03c01c00c906002a013208503f01e40c20580280104070035c906082e01520a404401e40e2069b803f41e00cc05e02a410a08003401400980300167e83e01e00e0064830015208503c81c40d006102c01540a004101c00d77615f414404201d00880394104e01700aa03c01a808003a00cdd85a5051027408403a0116002d810004101d80e006e035013005ac20c005b02000ec07502080e006e0350180098040016,0x29fa2963288b27a626b4262a258524fb24082371228c21f4215d209f202f1f7d1f0d1e8f1e1e1def1d991d021c5e1ba01ad519d618bc17e3179a16a8160415ab14ec14bd13f11318125a11a8115f106d0fe30f180e800e100d040c7a0b940b310ace09c108f6088607e106d505f00531044c03dc0337025201f90188012f00b20000)) else (if page < 37 then (0x9403541920c0054026410a0710340100070035014ec02dc13209404401840432806a83241800a804c82140d004001c00d4061e20c9054026410a07903881a40a9fa0f107002a410a06002080f406a02cf806001fc0f207103401840b004101c00dfc41b00c905b82a41320850388067f41f00c906002d815209904282000f206803081600a805001c00d806b1803081600aa03801b80d4032007b003f41e00e0064830416009904281fc0f207002c01540a00199b02e016c0b0054829011007601f00e006e016003f003241820a004402140e206d030013805db00c906303100f2071034c001fa0da06082bc15a0a004e0248114040f807803601aa0d006482b415009904281a00912807e83b01920b605402140d006102e8154070030ce056013808203d01afe83e01e00c9060026410a08003c81c00d006102c01500a003801a8063f41f00f0070032418009904282000f207003401840b005001c00d7c01d00d8068032416e0a8050026410a0790348063241800af050022010a04e02000b2800f8076036019c0c0057828013208804281fc0f2071034016009c04101c00d406002000c7c038016c0a804001fc0f20680300160070030014801ff41f00e106a83241800a804c821410007903401840b005402801040700350180063e018007f03c81c40d005802080e006e0300106a03381800b604281fc0e206102a014008c04101c00c3f41f00f0070832415a09904282000f207003401600a804101c00d40600290047e83e01e00c906002a413208504001e40e006803001600a803801a8083e018007f03c81d00b004101c00dc060020fd07c03c01920c0054826410a07f03c81c00d006102c014007003500cfe83e01e00e0064830013208504001e40e006803081600a003801a8080011f00f007002a010a07903401800b005502080e006a03000cfc03c01c00c906002a013208504001e40c005802a014008203801a80829c0ce03901b80cc06402f014009e04d02301080440120050013a01b00d406803301920c0054822010a07903881840b0055028013409004001c00d405002000cea032415e0ad05002301100540277e83e01e00c906002d815209904281fc0f207103401840b005002080e006a019f806001fc0f2071034016008203801b80c0040019fd07c03c41c00c905b02a010a08003c81a00c205802a81400700350148083f41e20dc066832410a04cfd078832415008503081740aa028ff07e83c41920c105482640fe0700204001fe0fd07903c41cc0e406802c0144070f807002000f207603a01840bc05c02c0140071f00d405b02a010a08003f81e40d005802a00e0061f00a804001fc0f206802c00e006e030014801fc01c007f03c81c40c205802780c0052020ff07e83e01e20d006002a010007903a01c00d005802000e006a007a6838010006102f01700b0050b8838010006102f01700b0050ff07e83c41a00a802080c7fc1f00e006001fc0f207403081600a004101c00c3fc1fa0fa07c03c41d80e406a83001600a203e01e40d006102c014008203801a80c3541920ad0520264110085f806001fc0f2074038816008203801b80c0041b009904b025011002100c7803801a20c906202b015209404282000fe06002800f006160070033819808003f81840b00550280083f81fa0f106d02a013c09904a82140fc0740340104070035fe07e83c41b409e04a82140fc02cfd078836815a0a404f024811808a0167883a41a80ce06481e40bc05c02c01540a004f0268104070035014806400f1906a03380f205e02e01540a004f026811806a030010006401c008f106c0324152088042815409a045,0x295c28b7286127c9275926dc265225e224fd248c23c0231b2291223b21b021192074202b1f461e6e1dca1d5a1c331b821a7619df192e182f174a16c015db14e9142b1346127a114710d70fd80f340e420dec0d7c0cff0c740bdd0b390aa20a18094008dc08780822077e0672061c0585052f047103e6032802b8023b014900700000) else (if page < 38 then (0x7e83e01e20e806a832416e0a904c822010a07e03c81c40b0035fd07883801ac0c906002a410a08003081600ac05502801040700350187e83c41ac0c904281840ba05602afe83e01e00e0064830015209904281e40c205802800e006a028fd07c03c01c00d0064830015209904282000f206803081600a805002000e006bfa0f807803501920c005602a413208504001e40e206803081600a805002080e006a0300107e83e01e00e006a83401920c005702b01520a004c82140f207103401840b005002080e006a030fd07c03241800a904c82140f206803081600ac05402800e006b8008002c0104070035016808003201600a0023801a80c9056029012808c044021410007403081600aa0500160080029fa0f807803801a80c906002d815209904281e40d006102c014008203801afc03a01ac0d406783241800b6054828011008503c81c40c205802a010407003501800a2f20fd07003401920c004282000e206803081600aa05002000823005802b80e004001900a001e3005802b80e004001900a002000ff00e004001fc0f207403081600ae05001c0083f41f00f0064830016c09904281f80f206102c01540a004101c00d4031b00d006482dc1600a904402140f207103480a3a01b00d006482941100850247e83e01e00c906002640fc07903081600a004001c00d4031fe0f007003381800b705802a411c08003881a00c205802b8140080007fd07c03c01c00ce06483001600a904c823810a07903881a00c205802801040700350107e83e01e00e006703241800a904c82140fe07903881a00c205802800e006bc00d606a033816c08504001e40c205802a0082c20d603b01780b0057029005bf41f00d7064826410a07902c014006be00e006a03381920c105f82d81600a704c823010a08003f81d00d005802800d80290006d03041780b70580270132085fd078832412408a04302140c205d02a801a000fd07903c41cc0e4068033c1600a20386c03241820a904c8250092029fd07883bc19c0c906082a413208502000a3d01b80c9056026410a0540167e83c41b40ce06483001760a004f021408002cfd078836819c0c905d82b414009e04280b3f41d80da06803381920bb05802b414009e049022810a02cf805401e40ec074034016007003501680a401155060020008203801a80b404164c1b40bb056028813c09c0166112df164c1b40bb04e010bc41b00c905482541100850246002a413208003a015408203801a80b4052019f806001fc0f207402c010407803801bfe83c41800990300150081f00e106c03541800a804c822010a06102a80e006bfa0f1074038415a070b084001fa0f807883501a00c005402000f205802a00e006a0200047c03501800b604001fc0f205802a014009a03801a80b404a020003fe83e01e20e0064830010a08003c81a00c205802a814008203801a80a6c00fd07883801920c005402140f206102c01540a0028f1074032413208502a00a4013d00d806b8340192088034811ff81fa0f8078838019c0c906002d815208804281fc0f207003081600aa05001c00d40517e07f02000fe0790370178082037fd078833819208503081740aa04efd070830415809904280b004401e00e001bf41c20c104e826410a01ca603f41e20c9062830415008503881700a0028ec06803381920bc05d82c015a0a004f02140595809c04280b004401e00e001aa010007103701a00a004d01c00d406002d0148022000fd07a03c41a80bb04f027010a07c02a00b3f41f00e0064830015009904281fc0f207103001600a805001c00d7541920b704c8214082021,0x28eb2820273b26cb2600250123db22a821dd214620611f6f1e561d8a1d261cb51c1e1b391aa21a3f1981189c1783169115fa15961519140d139c131212871224119a113710a010160f580ec10e5d0df70d9e0d3b0ca40c270bd10b2d0ae40a0b0933084e079c073906d605bd054c04dc045203fc036402cd026a01c6012e00560000) else (0x3f41f00f107403801ac0cf064830016c0a904c822010a08003c81d00e206e03481980c806102e01600ae055028010007003501800a004201e003fe83e01e20e8070033c1800a904c822010a08003c81d00dc06603201840b805802b814008003801a80c0050020fd07c03801920c0054826410a07903881840b005002080e006a028,0x40e023f00d80000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2435 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (6474+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 6474 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 6474 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 6474 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 6474 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 6474 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 6474 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 6474 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 6474 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 6474 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 6474 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 6474 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 6474 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 6474 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 6474 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 6474 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 6474 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 6474 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 6474 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 6474 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 6474 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 6474 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 6474 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 6474 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 6474 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 6474 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 6474 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 6474 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 6474 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 6474 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 6474 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 6474 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 6474 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 6474 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 6474 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 6474 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 6474 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 6474 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 6474 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 3, refAt (2432+i.val) < 6474 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2435) : refAt (i) < 6474 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_19 : i < 1216
  · by_cases hp0_9 : i < 576
    · by_cases hp0_4 : i < 256
      · by_cases hp0_2 : i < 128
        · by_cases hp0_1 : i < 64
          · have h := seedPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases hp2_3 : i < 192
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases hp4_6 : i < 384
        · by_cases hp4_5 : i < 320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases hp6_7 : i < 448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases hp7_8 : i < 512
            · have h := seedPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases hp9_14 : i < 896
      · by_cases hp9_11 : i < 704
        · by_cases hp9_10 : i < 640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases hp11_12 : i < 768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · by_cases hp12_13 : i < 832
            · have h := seedPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := seedPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
      · by_cases hp14_16 : i < 1024
        · by_cases hp14_15 : i < 960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
        · by_cases hp16_17 : i < 1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases hp17_18 : i < 1152
            · have h := seedPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := seedPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
  · by_cases hp19_29 : i < 1856
    · by_cases hp19_24 : i < 1536
      · by_cases hp19_21 : i < 1344
        · by_cases hp19_20 : i < 1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
        · by_cases hp21_22 : i < 1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · by_cases hp22_23 : i < 1472
            · have h := seedPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := seedPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
      · by_cases hp24_26 : i < 1664
        · by_cases hp24_25 : i < 1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases hp26_27 : i < 1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · by_cases hp27_28 : i < 1792
            · have h := seedPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := seedPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
    · by_cases hp29_34 : i < 2176
      · by_cases hp29_31 : i < 1984
        · by_cases hp29_30 : i < 1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases hp31_32 : i < 2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases hp32_33 : i < 2112
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
      · by_cases hp34_36 : i < 2304
        · by_cases hp34_35 : i < 2240
          · have h := seedPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
        · by_cases hp36_37 : i < 2368
          · have h := seedPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases hp37_38 : i < 2432
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<6474, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2435) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6474, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2435
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1bf80db8060a02c303c9037681f04058a04a3042e8215c0d9606b700d081dc4124607a103cd80ca40e2e0259096681c7401960fd3036e820a41062082d00fd807bc03ea07f9033881fdc0ca60a2f037c81a240ff60b61013d83ecc04d601610504806fc231200d7007f4248e04160fae80dfc0dc420ee06cb03b181adc03de01f5016281f040ff2067103fb8194c145e06f9034481fec10160107008480924037e033301898396c23120fc50504405860dda00cb083b81b2c0ec607c103fc819c40fee065305178281c0df2068903fd81c3c0236022500b0803fc01ae0d2f08c4806dc1412014507d9809341f09016180848053c02d6024900b040686079206ed019481c5c04b212cd038e8128c10ae06cb016281f0410ba06b7006583f4c0dba0371083b81d8c105208310416807ec03de01f5039281fe40ce207f70329828bc0ff6080b04e28041c0212014f00b58092405160b61013d809ac02c201bf019980c4c1cb60923038280eec228e01a104c44248e0492071704f481be40d12075f07b683ecc1412118908c280fee16ba118680dfc1c94101608090182826241f9e070508a380686087a03fb08a880fda02c31077036581d8c0e2e07c1037c81a240ce20653039d81c3c0236022507c2808f4028a0a6505338084c036e01bf00b881c14228a03bb071e800140342011500b04128e07920725019481c5c04b206ed016281f04259a071d040582aa40ef2077303b581e6c0f4207a5076b81adc019601bb036e80dc417c60805045880bec05aa04a30435844aa09470331018581b2c17c60305040081fd40fee070f07698089410da0fcd03824026e019607c100ef8078412460e5b05bc8026a037706ed038e80b1404b20ed7035b8032c0f8207f9033881fdc0ca60a2f050381be40d12107703fd809a400260fd3013d81b2c0516029505fc834bc02a6017d00bf8046c0376070f0435820740946111e876bc41dc0fea0813017f844f4066a06dd0018809a4201e027b038780a2421420eb7036542aa61cb201ef00fa81c5c04b206ed016281f040ff2067103fb8194c145e06f9034481fec00fa00cb04e28041c0212010b014582d8404f60269036e80dc417c6113d019880c140606030b0189802540d96000507c68462414120fb1048dc082c11a3005304b5401f60e2e0259037680b140f8207f9033881fdc0ca60a2f050381be40d12107703fd81adc05fe113d019a81b740062026900098460c04f6028b014980a2401f600fd005880344019a00dd003e8246c1a5e070500cbc065c15510329837680b14259a071d0405810a411a2047908d781de40f4a128104ba81b740652091d057c80a64150e09a88468c1bb4101602d1057881adc019603c1021480b140f8212cd038e82344241e03e100fd846bc13260779094080a640dba0ac3076b42346259a080b03928234403f61075059642346101602d1057881adc085206ed016284b340e3a11af03d284a041e6e06dd0468824740e0a0299056342cb60dda080b016882bc40d6e00cb01e0810a4058a07c1038e841dc0fea01fb0933833bc11a201210412821ac178e0705068081c3c060a02130444827241f9a01070112803fc0d9609ad88ed83daa079312cd039d8202c25f20475043280f2417a60b2d0375831e418be025908f084a5c260206f1015c826b2260311e1039d831e40dd60bd30432811d410e207f5079f822dc1a620493024b847b40d56048b024381b9c1e52015103728046c1012075f0680804dc021e03e4894bc0a5c03d211ed037882776057209dc88f6c34c409320e55882a81b9a18bf073b063c81bac17a60865023a821c40fea07fb040581ba405a2042901e0833c4191a03e9008c822141a020d3102488126c081606f10794806ac04c208010181820cc1a0a0779020d8279c03da01828596c0f2425f20865023a84b34101607a9016382cb423da0e55097842cb6058e07a90432811d404b21297097082cb419520bb704a38066c25260d31071c42cb6058e07a9023a821c403c6029700f48271404f60269059683cfc227a06e08596c2f4c10ca0475043881aa40d760be3069881264092e0809035881a9c0352076700a28317c16591297816382f4c08ea12fd03d981ee40d9206b5024b8126c227a12970390447b6058e07a9097c80f2417a60865023a84b3422ee0e55872a832a413ce094708f6842ac1a62071a88f6c219408ea087103fd80b44085203c108f682e5c1a910e55816381ea410ca0475043884b340fea080b00f1827141caa037105f1844f406620809035980c4406160429067881a9c07d2011903d98275c1a020d31073343956058e07a900f18271417a60865023a8202c26020813017f82274066a0af908da83952260302c703d48078c138a02b105e98219408ea0871096681fd4101606b30354810a407820cf101f480464110a0d0106988127423da0cc580d58331222ef02c703d4811d410e207f503fd8202c0e2a02d1021480f0419e20af101f4804940d6a088504e28340403c6049106d08394c172e0df1825e83412079312f90432811d410e212cd03fa81cec0ff6080b016184c040dd60c79098184c1404b211e1013a845dc051e029700e7807540ef2077303b581e9c035601a900d781bc41e6604ff024a8330c09120485024381aac0dca0af301e280f94079203c7068f834e409fa04c303688004c223e0df10983c20740d7d1305837580b0c10e2080b037480b44085203c106788323407d205e3008c818bc1e6601ab01308264c052a01828981c1cec26020c79033181924259a06eb016184be410ca0475043881fd41016023500fa807bc046e01fb067881ba404b211e108bb84c0c0ef2077303b581e9c0f46079d098280dc417c6113d096e80cc422420ab1040281aac0616031304c480bec079202d901b380d8c14720a41051a828cc00de006b08688075404f600510151803ce14b600f28982c202c25f20475016184c04259a06eb011a807d403de023700fd833c40dd2025908f081cec18f21177098181e742609) (ReplayFast.packedGroup 2 0x107703fd8202c03ea01ef0251820b410620857042e81b2c0d6e00cb07e981b7406e201a103b881e6c0f4207a504918058405160293014180a54053200ff006b834bc23120153050483ecc04ba0b7907b58299c04260705021fc38f412f6043f07b6c0b4c02bd0f6b802e83b4e00ca023c85bcc202c100a0809017d8262405b2012100be42d760236))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x37105f181c1406620809043682b6407ee031101f2810040343012106804058607920329038b809640dda02c503e081fe40ce207f70329828bc259a071d050381be40d12) (ReplayFast.packedGroup 0 0x128e150e0259037680b140e3a107703fa8202c1dae01bb035b81b740426))))
def a0 : List (Nat × Nat) := [(62,0x7e83e01d00e006a03001600a904402140f207103001600ae03801a80b0050020), (77,0x2c20f005a02c815c0ac04001d00e407103301900a004202080e006c03501780b404c024011004801c00c), (121,0x2f80fc05a02000fc07403600f007002400a), (176,0x3f41f00f007403801920c0054826410a07e03c81c40d205802800e006a028), (203,0x15406a01d00b605802b815409a014), (208,0x3981ac0ce06382180ae007), (221,0xff07c03a01c00d606483001600a9050022010a07903881800b005501c00dc06a02800f007001c008), (223,0x15606b01d80b605802b814809e046), (404,0xfd07c03c01c00d5064830015209904281e40e206002c0140070035), (484,0x3f41f00e0064830015209904281e40c205802800e006a028), (509,0x5041c00d404e015409a03c01a808003a00c), (543,0x5501fa0ec06a03341920a404c822010a07402c01540a404c), (593,0x3fc1f00ec07403801ac0c906002c01520a004c82140f207103681800b005502400e006a02800f007001c008), (1128,0x9602b00d806b01e00bc05a024), (1165,0x9602b00e206b01e00bc05a024), (1169,0x3c015808003881ac0a003501800bc05a00c), (1238,0x1fe0b0057829811c071037813c08203f), (1262,0x17807c01fc0f207403081600ae038), (1364,0xfd07c03a01c00d406002c015209904402140f207103481800b005701c00d4050020), (1430,0x3fc1e00e807003581aa0c906002c015209904281e40e20690300140070035), (1454,0x15606b01d80b605802b814809e007), (1468,0x5581ac0d006482e016e0a5050026410a07903b01c40d205802b8148030007), (1583,0xfd07883801ac0c906002a413208503c81c00c205802a0140080028), (1634,0x17e07f02000fe06e030815c082037), (1784,0x3f41ea0f207503981aa0a2), (1834,0x14e06703000dc06102b8140080007), (1897,0x2e00f004001c40d805001f80c005e02b), (1899,0x7c03a01c00c905802b41520a0044021410007903a01800b005702080e0050008), (1973,0x2e012c07802b0100071036014007e03c01800bc05a00c), (1974,0x2a80d404c825410a07402e01600aa052), (2235,0x3f41e20ef06b03241800a904c82140f206903081600ac0540280104070035), (2294,0x29c0ff07e83c41de0e806002c00e006102b8140080007), (2379,0x2c20fd07c03c41de0e806002c00f207403801840b00570280100070007), (2432,0x3fc1fa0f106b03241800a904402140e006102a8140080028), (2434,0x3f41f00f107403801ac0c9060026410a07903881a00c205802a0100070035), (2435,0xcf060023c08002e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd105c6833c419b30e63035942e361016071905c681ae2008312cd0032807f4007e007d016381ea4040201f300fc811e40e76080b0020821c410ca0bd30678804a412020e6700f1832a41813094705edc066c1c710901816381ea409fe0f3f06988125c09320c41089b8078c03d209c5079d841540d610129838d813fc1e7e08b7062081acc09160d5f038040106259a006500fe800fc00fa07a900208080403e601f903fc81fdc0e7607fb032a819cc1bba072705178438c21ca082704168213c109a10fa803ec0b1c0e3e12fd08bb82f4a00cb12cd003281a540d42069f03d480b1c0252007d047d81a920c6f02610473401f602520065003e81a8c10e206a1034a80b1c0f5212cd034f81fec09fe121b031b829dc04ea0be1034e8095422e609c5007d81a3c01a20f3f0244813a61ae604e88094c019400fa06a3043881a840d2a02c703d484b340d3e0e0d03fa8202c1eb60129035284b8413ce025900f181a74138a09d7021480f0419de0691075480fa419be0bdb021fc221409360d008094c3d6c0d460871035081a54058e07a9040583cfc2436068f04e28078c253a069d0677804a423a5007d803281a840d2a02c703d484b340d3e0e0d03fc81fdc0f820637003e829dc04ea0be1013b81a7404aa0e53013080b44085203c108b9807640d4a0c3704e2803ec0d1e008d00dd8438421b609d505fe406ee237e12e2803ec0194259a069f034a81f040c6e06a1016381ea4087e01bb003e8218424f2068f06a384a720c6f07f9032c81fdc0c7e0a2f035081a54058e07a9033b81fec0516029704e2803ec195201d1034780334018e094700d2806b410260ce7050c8128e109e0c08821fc07ec03fe069503e081a84058e07a9034f83834101601ab01308262c25c201e3012c82ecc0d3a0693021480f0419de12670417804841bea03c980058269a037701ff003281a840d2a02c703d484b340d3e0e0d0352801f424f20235027f84a7403c601e904e281a3c09120cc300b0c41540d35007d803281a9403f606a1034a80b1c0f5212cd034f8383421aa115d08df8002c00fa02590001809ec00360e4300ec8434c176e0900803ec01940d4a06a1096684574237e01fb00ff81a540f8207f9032c81fdc0c7e0a2f016381ea40d3e0e0d03fa81fec1016069d066c810a407820cef0933821ac0242069b0680806a40eca0bb704438078c03d202510523803ec23ba0fad03ae8031c21990065896681fd4101603c90376841dc0e3a00650391821c408ea086505e9810fc00fa02bb03928479c1a620497024983cdc0375007d839182f4c10ca0475043881c740dda080b003e8096414ee028b01418128c02c207248251c1c8c10ca1077078b83f54116e0497024981adc09160487079483a6c0e09043f81e4801940e460865023a84b340e3a06ed0405810fc0c6e02bb003e8128c04b2028b00b0c2d4c0ef2077303bb8058216a70723043281bb4138a09d7035b847bc0d950637839182f4c10ca0475043881c7420ee07f503928479c1a620497024983cac0377070f00dd83ca2094708df003e410fe0e460bd30432811d410e2071d083b81fd404c20269039281b7423ce0d31024982f8c1e56070f00ddc202402361062803ec1c8c17a60865023a821c40e3a1077037681fd40ff6080b038b80b44085203c106788323415e203e9008c81adc110a00cb03dc834041a62049b024e812440e4a06cb079481d8c01c6030304b4834140212018b020d801ac0e8e0a9e8032c4b340792071d03768202c0f8202c50032811d410ca04a3055480a2c051a029502c28096403760633021f801f20c67080b0319833c2037706ed038e8128c1552028b014680a540b0a0865023a821c420ee07f5040581c9423aa007d03bc81dcc0ed6079b03d081e9403760f37036e8427c06e20be3055880cc4100a03e5018980bec024202d90519401f60dda02c504e2801f20b0b0475043881bb4058a071d040581c5c05a2042901e0833c4191a0af101f4818dc0bc60119031781adc1e260a9f04e28161424210aa9823a80b1410160a77048e809dc0e2e06dd013084bfa09470865023a821c40e3a06ed0405807ec19e20717025182aa40e4a077903b981dac0f3607a103d2806ec0dba0371096e844ac2276070e8032c0f240dda02c503e081fe40ce207f70329828bc259a071d037c81a240ff60329038b8096400ca04790239811bc14ee0b05014580a2405220295014c8299c150e023b04bc83b6401f600ff03d082d4c10620857042e81b2c0d6e021d06c78035c04220ac70387846240e0a0a0901dd80fdc1d6f03ed051542d4e0dda02c503e083b6401f607a103cd81dac0ef200ff011d81c7420ee07fb040583ebc158e070501dd821b415b203f706ac82d4c026206cb06c783adc0e1e040301f6808840f82072507688347c23b60fcf8692813ca026307f9033881fdc0ca60a2f050381a2420ee07fb0597820640e1e0ca7008d804c4036f01b700a343ebe0dda02c503e083b6401f607a103cd81de401fe07f9033881fdc0ca60a2f050381be40d1207fb040581adc05fe033f07d781b2c1b1e00d70387834bc10d607910885820ca1f5f07f9033881fdc0ca60a2f038e8281c0df20689083b81bb40ff6080b059781c3c1f5e06dd07e6c0dc41f8b030b06fe43ebe02360bf9075f83cc6036e0d2e8032c0f2406520717012c81bb4058a07c1096681c74101600650130809ec0516029907c28128c160a0b3504528299c150e06cb038783b641e620b2e87c2c1bb410ae085d036581adc1daf00e304dec032c12d104a3838b809640dda02c50130809ec051607c1040582aa4087f077903b9805861dae06b70065803fc255600e3036e81b2c06e209bc8032c0f2406520717012c81bb4058a07c103fc819c40fee0653051784b340e3a0a07037c81a240ff6080b03928058414ee0b05014580a4c050602990533808ec1db200fb0796803fc0ef2077103b581e6c0f4207a5079b8128c10ae085d036581adc01ae00650109834bc00be070500a980c14087d) (ReplayFast.packedGroup 3 0x46ac27040035015183d4800fc104a086b096a4010600ca0753001f8462c25e202c703de81ea40ff207f703fd8202c0206010500f180a2c22e60d9b08cf842ec04ea12eb069e81acc00160371017f8006c01220d2c801fc0194259a073b03fd8202c03fa047900fc807cc0402003d001f801040dd606e303248198c0d020c790377821c410ca0bd3067881ba404b211e1094b801f403aa01d3028480ae411aa0bf703b881e8c0f3a094903788122c0dca06ab08f6835241a62049700a8805340fbe06e7035f804e400b60d710097845e200fb06ef00d5806a40de20d3103734010600ca003f0100811e403fa12cd040581ea4058e007d002084b8413ce025900f18271401f6))
def a1 : List (Nat × Nat) := [(31,0x3f41f00e0064830015209904281e40d206102c0140070035), (32,0x14107e83e01e00e807003241800b0054826410a07903881840b005002080e006a019), (50,0xfd07c03801920c004c82140f205802800e006a028), (62,0xfd0740300160070030817c0ae040), (148,0x7e83c41d00d4068030016008003f01c00a804101c00d4052020), (152,0x5381c00da06583241600af050027011e08c04402140c0057028007803800e), (168,0x3f41f00f007003441920c005802a413208503c81c40c20580280104070035), (176,0x14e06702a00dc06102b8140050007), (219,0x14e067016c0ae050027812808c00e), (221,0x2300a804281600ae0380100064028007), (484,0xe006b02000ec06102f01600ae0500230080032007), (543,0x3c41de0d606382bc10c046), (593,0x3f41b80ad04e8264118085), (628,0x4001fe0fd07a03c41d80e906482f014407c), (706,0xab05202800fd07c03c41c00d6064830015209904281e40e206002c0150070035), (793,0x7883a01aa0c904c82140e2055), (795,0xf807002000fe07903401840bc05802b8140070020), (1130,0x2f011807c02000f206802c00f4070035010006402c008), (1152,0xff07e83e01e20ef07403801ac0d006002c00f207003301900c205802b81540a004101c00d4060004), (1246,0xa0030010004101f00e006a02d), (1364,0x2f00fd07c03c41c00c9054826410a07903881a00c005802b8104070035), (1449,0xa003f41c00c906002a411008504001fc0e006001c00d4050020), (1478,0x78032415209904281c00a802c), (1517,0x1fc0fd078837019208503f01840ba055), (1540,0xfe07e83c419208503f01840ba055), (1644,0x7e83c41a80bc05482140a802c), (1883,0x703073039019e0cd06581a80cc064), (1899,0x14006002000fe04101c00d405e02d), (1944,0x1bb8afa0a202f815c09e04201d008803c01c), (1986,0x2800e006002c415208003f8180070035), (2018,0x5c02dc15e0ad054822010a028), (2022,0x5b82bc15a0a904c822010a028), (2023,0x1fe0fa07703a81c80de05f02dc14407e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x585816381ef40e6a0fdf0456842ba065302c7096682f8404ee026b019440ce603fa07bd03fd81d3c25360db10238812bc1ae604ad090b40ca609fe02c703d4807441ca601af0710842aa05470131016380194253e07bd03d48005c259a010500f180a2c22e601d1013b842ec202210ab038d806bc04d608ad024a813fc09ea03a7036340546058e07a9096681fe40ff6080b0390800fc0e2a00fb04e280b44085203c1006781ad4191a048907a783a0c1ae6062f0678404c6002e0065096681cec18260131015c805440dd60c790377806ac04c2074f00fe809dc166a0fdf014080a5405320045011d81f9c0e960af500bd40546026202b9000b8304c00ca12cd040581ea402a2125b038f837741eb6020104f384b8403c601d9012c82e9401f60719006f8023405a20429067781b7c0376082f0458405460f520131015c8005c182600650966807f4179e066f032881bdc007e0fa305d280744054602a505b9404c6002e0c13003284b340e7601310375831e40dde0c1b096c81d3c03fa07a708e08073c176e09470373821ac21fa042901e0849ec1c1209568098c005c18260065096681fe40fee073b03fd81ea4058e11910859846fc0262124305e481c7c0caa0673034581bec1bba0f5b00fc807cc04020731051783e4c214e10e308528426c215210a28098c005c00ca11910859846fc058e07a90609807f41a960ca900e881f5402620bb700d680244174a00fb00668031c02a2027f014080a641b320ce50022808ec12f20ed1053081f9c1981015183d480b1c03fa0d4b060982d8404ea0277085d8095c1db60265039a81ccc0e72073704bc825c2012311bf016381ea40206010501458010c04ea10bb0048806ea026307a900328005c058e11910859846fc03fa0d4b0654807440faa0c13096681cec0cde0687032881bdc007e0ba5007d81e5c019a00c704b98474421320715036d842c42375003f816384b3405161173001bc29dc0e290017803284b340ff207f703fd8005c0dda10770329819c40d1206f9050381c740f7a074f0517800fc06520037039280aec04c20277014580a04052a004103cd81e8402620bd300a88032c189600ff03a581d1c01b2017b00dc834ba026300170376801940f7a0329096681c74007e0037039280aec04c202770145801040f42079b03b581dc40ef20295014880a340512028301408219410e2107704058161404b20339035b8032c003a0eaf0459830e40e0a048b054381b2c07761043056c80fdc1ab20130819cc1bb40f7a02bb002081de410ca0475083b81fd410160813017f81224220e0ed901b8803fc067200e30301c0c2c0d9500378432811d410e206ed03de841dc09fe003705e983cfc116e0c41024b81adc09160705036580074139206018030830e2006f04ff0432841dc0e9e06ed03de80b141552028b014080a0c0082077903b88166c189600cb000e8180c006e0025007f8017c0d9606050300822620b370865023a821c40fee07fb035b8204c05fe0489044e82b9c130604b7030080d2c19250329801f80194002e06ed03de8202c0e4608c5019481c5c12fa0ec9014580a6414ce0a87076c803ec0ef207a50196827941f0a08a5088281b2a065b11170392400fe0ff20017032981fdc0ce20a2f0032841dc0e9e06ed03de84b340e3a0a07037c81a240ff601fd023c807e403e60201001e800ec0e460cf504388219417a60717012c800fc0e4a02bb0130809ec05160295002081e6c0f4201510065803fc01c600d90365834bc0657049b00a982d740e1d0151802081de410ca0871037681adc102602ff02448227415ce0ed901a5803fc029b00e30365401060dda09c5093b803ea007f072303fc8194c0fee067105178281c0df20689083b81cec0ff604ff079f81254116e0d49024b81264188206b703878122c0fbe06cb038281d940236075f04e48053400ea0a4b091e8396c0053079b03d083cc2002f0065096681cec1016003f002081bac18f2002908b6821c408ea086505e9801f402a206f1015c8098411ce027703bc81e9c052a029700ea847840dd202d1021480f04191a0cef06fa80be407d2060f008c849c4002e0a9e80a8c1d3c1e7e11ed024b81aac02960ead035f400a600ca073b0020831e40e9e0663032484b340dd6003f016181efc02a20475043284c1412fa11e1014080a0c052e029900e7844cc03aa077103d181e74035601a9037881b9c09fe049506618122c09120ccb03558312c156e0941001480094019207ef0118c298404610151816184b34008206eb001f8019402a201ab013084b4c175e086b014b80a6425ee032588bd8075202a30041001f80194259a07f5039d81bc425b207a700a8843f4104a083104358439a02a30065039d8010418f2074f001f810a423510041801f801940f5202c700208496c253e12f1047d8219408ea08710405804a423ee0cee8020c0b1c0f52003f003280104179e12f1094f8462a008302c7003281ef40f52003f09668202c00820871023a82194253e05ab0309833bc0e36015104e2803ec1cca06b280a8c13fc058e129f043881ef40f52010700f180a2c21560be10661843cc09120eb08020c0b1c00ca07bd03d4800fc231612f1002080cac065a0151080d84bac21e2066b034281bd40e36064f03a78467c03a20bb7088b81acc034a01ad02cd8204c064a0ba5007d8477401a200cd006380cfc14b60a67007882c14004a10fe8192c002c0e9e01030082809240516001b011d825e41da20275013b82d84012202570132830e41bf10151803280104065a0151019580c9408de003f08c580b1c0f7a07a90405845cc237a0c01057c82714174a023b04138207c0d7611db097983b4400d3006901a840106007e118b097880b1c0f52006509668202c00821117079b8464c1b46071b08b8833ba0083003f08c580b1c00ca07bd03d48202c0b46004104188217419de12f48020c01940b460753001f8462c25e202c703de81ea41016004104e2803ec01a2015106778406c21ea000b012080a6411a9) (ReplayFast.packedGroup 2 0xca505fe83934191e09b080a8c04c4058e006500fe84a7c0f7a07a9000b81fd40ff207f703fd80544054609c5019c8183e1cfe06bb03a78352c23e103398163801940f7a07a900fe804c4253e01510151803ec018e00cd006782714174a0017039d8202c23ba033906a5832a403a207d500d680ca405020d99054a8010c0042058506d8848541ea1))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7fb00fe84a7c02a20bcf019cc19bc0d0e0cf30328800fc0e2a0a2f05d2803ec138a09d700728036401a200cd035a81b241d520813024480d0406760a1704f881cac143e) (ReplayFast.packedGroup 0 0x2a3006503de81ea402620871096681fe40fee))))
def a2 : List (Nat × Nat) := [(11,0xfd07c03801920c0054826410a07902c0140070035), (20,0x1bb8afa0a202f815c09e04202080e8044021), (27,0x5e01f00d606a02000f206802c0158082035), (31,0x2820fd07c032413208503c81a00c205802b0140082035), (32,0x14007e83c41c00c0054821410006001c00d4060020), (52,0x7702f81600af05302380de03f), (72,0xb005041fa0f806482a013208503c81a00c205802b814008203801a80c0052019), (152,0x1fa0f807803801920c004c82140f206102c0140070035), (166,0x1c00ae03f818008203f), (168,0x7e83e01c00c9060026410a08003c81c40c20580280104070035), (280,0xee03f01bc0d406602d013807402e00f007002400a), (337,0x2820fd07c03801920c004c82140fc07903401840b00570280104070035), (402,0x1700b003f41c00d0064830010a08003881a00c205e02c01540a0040), (404,0x2f016007f83f41f00f1070032417c09904281f80f206803081600ae0540280104070035), (405,0x15607883bc1c00d605781d80c005b02c015c0aa007), (406,0x3f41f00f0070032413207e03c81800b005001c00d4052018), (412,0x1fa0f807883581a00c90600288132092045021410007f03c81a00c205802b01500a004101c00d4060020), (706,0x4a01f00be05401f80f206803081680ae04101f80e807002900f0070014007), (717,0x8003f41e20e006482a41400850388180058029), (768,0x4b40d003801780a4048007), (769,0x1c00b7054829c0c002e), (775,0x1fc0fd07c03241800a8051026412408a043021410007e03c81a00c205802a014008203801a80b0052020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71d050381be40d12107703fd83d6c06920717012c807240e4a0261013d80a2c052a02a303cd81e8401b20d2f00a9806e401ff017f03a48060a01b300c7006c803fa0547071d013081bb40f7a0a07037c81a2401f600fd04e28275c019a00c7007283aa40d960d2f019582f52039301f300fc807f40e9e06ed03de81be40d120f3f019481adc0d9600cb000e800941892010501408018400e609c505b083e340ee2015183d0846241b1211c28098c0194011e107703a781bb40f7a12cd038e8005c0e4608c500fe804c4065a02610941809dc166a0259076480a2c05020295014c81b2c20da0959053382a1c0086023b035b81d2c0e8e0021042a805ec067e02a5009ec034412d10131837682314248207a5091f4023e002e0065096681fe40fee073b03fd8202c0262087100a881bac0dc60649033181a0418f20d0b051781d3c05460509015c80b0c0de20fbb009e8478c02ce014b00ed8018400e6060f075381aac0392025908f084adc04ba02650135809a40da208ef02678074c0ef2077103b581e9c0f46079d0184835cc09f603a901d580e9c074606bf001282eec00e20051050b8328c13e20d0f0395827f4143e0a0105f482f9c14060a0f0166820440e620153045883ecc02be016301ed81f84059208b300478417a061311e103558007400c20167028481cec18f2074f03408198c0c9206e3043881fec101608b5059f820a410b6048b02428121c0d7e08b304a081b940192005307a28358c12e203c500a98057c05a6008f018480b22099f07f903fb81fec035e0171027e813d402be04d10267835cc208a02d30002837fc17fa0b3f04148135409ae02fc8477c1fec101602d10214847541ae604fd00d7849f403a501c9843881bc41d4e12cd037581fec101606e90168810a407820c8d00e4811b41ae60339021d8132c035e01d303bc81e9c11d708b1017c81fbe108e0fe88265c13f409ee026b044780db4099503398238811b4078204290168821c40ff60e4f05cb812fc23d2122a80e4c1bc410e207fb040583cfc19e208b5059f81aac1e6605b3057f81214003a0308809ec0ae40de20871016183eec0a12073b063c81d3c0d020663032481b8c0dd6080b07ad807e403e60201019480d2404de0949035f81ba40d5607630012847841892013d00a580184030e0c3b019c81dc40f3a01c9030782cfc091604870459825040dca013700648014c078a03e5009081e5e14de01828307c1264092a0e54819cc1cec18f2074f06248076c10e20c4504998074c0dca076100d480eec090e06e704c382cfa054712cd00a881bac02620017003280a8c0de201ab013080ce40dd203490473809dc0eee034b8140849ea0693080b07ad8080419e10339812c84784245102a3803281cec02a20c7903a784b340dd60131000b80a8c0672077903bb81e9c1fbe06d106fa81ba404b2097d08f0825641be60297001581afc03aa03a705ec83c72067302a300a8804c400ca03390374825f423c208ee819cc0a8c0e760151063c804c410e200170032810a407820339093f8478a0673028100ed845ba05470131027f801940e760151063c81d3c259a06eb04388005c0fea080b07ad807f404020949067881aac0dd2025908f080a8c0ed60329035f800941892028100ed809ec03aa017700bc828da0653085b024b82f520547074f00e78076c18920743001282f0c0d7e06e5042d8310202a30131003281ea40f7a02c7015180544253e08fb0177c0b1c0f520871096681fe40fee07fb019c40546054602c7003281ef40f520131000b84b3410160f5b0100833c402a201ab01308279c25c201e300ed807b404b200fb094d836c40116004b0174c1d2c2185015181748005c1eb6080b00988019404020cf1015180544058e07bd03d4821c4259a0715012c84bec248e0ca9036d8078c052e0ba5007d8271413ae027b0073803440d6a06c90754823ac10260489045a847640682034b01a48202415ce03e1017080bbc06d102e9800b83d6c1016013100328080419e202a3016381ef40f52087109668486409fe0259094d81c54254609e68151c0544058e006503de81ea40262001703fa81fe40fee07fb017484a7c096a02a304e28183c058e006503de81ea405d2013100a884a7c096a02a3007d80344019e09c505d281fe40fee07fb027f8476c06520d73031783ef41a7a064f0359809d4168604890140839420c5f07fb06b9811b409fe02d1021480f04191a0e8107a740ca600ca07bd0174804c402a202c7094f812d405460ba508ed81ea401f600c700668271410e20017039d84a6c1e7e0d4b033c81904195201d1019481f54035a028102c283d42096b02c703d4821c4259a07fb0390800fc0e2a00fb04e28033c0d6a0f3f0244835cc1e9d02e980a880b1c00ca07bd03d4804c410e20017096681fd40ff207f703fd8202c1eb601f900f98080419e2062f03cb803ec138a00d10174839fc0cae06fd033a81a34140a06bb03a7828bc192a08130244821840e6211d9025a83e4c1012002101f28012c024208850680800940993049b036740ba6058e006503de81ea401f600c7006682714174a080b0098833c402a20871000b84b340e760f3f0359809640fde082d04148216c1d5200e1045b824041aa200db065480a5c05d204c9013d42406128e019b091881aba116f0641032d81ab40cf207f903fb81cec0ff60f51094482c6c0f220839041b828b41ade0729044cc1cb4143a0319850a8287a05d301db00ec81acc0fea07fb040581d3c004a004b001080224037612ed084f80b7c100e02e904ef80f941112031883f7c2404116907978966804c402a2001707ad8202c00ca02010678818bc058e07a900828078c05160ca900e882edc128e01af03cb82f6c0e350797816381ea410e207fb027f83cfc0cd602590949809ec1a62049501358208c167e04fd020781bd6090a068581e38347a0cd70871094d836c4025206b3042d83124004a06c68317c0b1c0f520871039081c541e7e12fb035a80cee1a8e0ca880a8c0b1c02a1) (ReplayFast.packedGroup 3 0xe0c1a240ff601c901518098404ee028b014080a5401b208ad0021826dc008a0ea9001081adc0e96074704098122402f6033f00dc8070401a20d2f0195c1e8401f502a3883b81bb41d7606dd043881d3c0f7a07f903fb81fec0e4a04ff01518096412fa106d04ac80a040d6e002b001282bb410260489043081b2c113a033f01d382fcc092e0819019e80e14096e0bef0184c11c41a4902a3827f841dc0dda0ebb036e81d3c0f7a07f903fb8202c0e2e02d1021480f0425020d4d035b8204c09120af9057680414009e0281007d83f2c04ea0be10046830dc139601bb05fe837d20393087103fc8194c0fee0671051781bb40f7a))
def a3 : List (Nat × Nat) := [(71,0xfd07c03801920c004c82140f206102c0140070035), (108,0x14006002000fe04101d80e006a030), (127,0xab03580ec05e02c015c0a4007), (152,0xfd07c03c01c00c9060026410a07902c0140070035), (158,0xa0030017a08002080f8070035), (168,0x15f42580e005602880e4066032018008404101e00e806002d012008804200c), (224,0x6ee2be83f41f00f107003581920c0054026410a08003c81800b0057021010407003501800a4010007), (372,0xab03580ec05e02c015c04e007), (375,0x3f41f00f1064830013208503f81e40d006102c01580a805002080e006a030), (388,0x7f83dc1e20ea074832416e0a2), (396,0xc205bd0560288058022), (404,0x7f83f41e20d005781e40d2029), (405,0xa0030010004101e00e006001d), (412,0x8003fc1fa0f107483701aa0c905602a0132085038015006a029), (413,0xe006002000f206102e01600a004101c00d405a020), (420,0xf106a832415009904281e40d2029), (421,0xbc83541920c0054026410a06802000e006a030), (602,0x7e83e01e20c9060026410a07e03c81c00d006102c01580a805002080e006a030), (612,0x1fc0f1077833c0fc02e), (613,0x8003fc1f40f807703981bc0d606981f80f2057), (775,0x29c0ff07883bc18006102b8140080007), (791,0xff07e83e01e20e906a83241800be04c82140fc07c03c81a00c205802a0140082035), (821,0x9403f41e20e806a03241800ac054026410a08003f01c00a804101c00d4052020), (834,0x7f83f41f60e4067832418e0a2), (890,0xff07e83ec1e20ed067832418e0a2), (971,0x2ac0d603b01a80cc06402f01600ae055023010807402200f007002400a), (1015,0x1be0d605b025c10a057), (1100,0x312169c1580a204f00b004401e), (1115,0x2b010a03a0160078038006), (1141,0x1be0d806b028013209404402140ae018), (1152,0xfd078832415808503081740aa02c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad903b081c0404830ac7010980904048a0b05049f8006a020308ef007a836c4013607a904058005c0e3610970237846c40d66071903fb8193c0ff20d3d05a0846cc259a0715000581f0408e607fb068f8140c23e603750431821440e76081f008080bb405ca02c9018f816dc103a09b101c98376c13b70dbd0648426c6204a028908a0416de1b620715000581ea425a2102302db806060b9a0f528080c36c40e2a071b01ba8218c0fea080b01f3804841a02081d020581024020206c7027b82eac0726080506e7404060fea0d0103fc82f1416b2039306ed403d608de0473000b80dd410c6009b03d482144259a07fb040580b44085203c108b9846f418020c8d017982eac1c4e05c1000c8267c13620ddd039382e340a060d1f00658040401ea03b700c081c441b7a04cb027c8127c1383088f0682406060352011b0602807b4030109b181ba80b4410160851021480bcc0b9e046f06008389c175604730966826a404760a6702e4826c40d7602130384810e41c7d09b1870d80dd410c6085103fc81fdc0ff60503068f838c420420e2b081c82c1a133f071f035a826a4158e0a67038182646102a0f208477c005c06ea086309668202c16ae0e59019882024100202ff018280c0c05820e27009881c6a013707a909668202c013607bd00fe808140402071f06ee81d3c11de09750970806ac04c209e7012c8076c0e3202d1021480f0419de099d05e380484004209a704c7c1d1c0095097586ee84b340e3e07a9000b81c9c06be05b104ba81c6420320259000184724037606b9004f8032c1705097586ee81c7c001607bd03fa8202c085203c1067783f74133a008f0412820c410d6074b0012834040d9a08850466423be259a009b00fe81c7c0f52001704288202c06ea059f01af84b8404b20ded038c40d7e20c20726804dc1ea4259a080b004d838340d3e0f5b06bf81a8c06be12e100d58279c04b201e9034e810a407820cef04ce821ac0242069b0284c087c1501035f835183834002e0851096681a94212e05b101af8170c000610130835840dc2392103b016a83fda06bf06a5028181a7c1c1a07a903fa81fe41016069d0168810a407820cef04ce8323410d6012102e081a6c1a020e83086582214110e016381c9813ea013707a9000b84b340ff207f703fd8202c10c60375023c83964065e0331040282024100202ff018280c0c1c4e009b00b18096425c2071f035a8032c06be0ceb03b4814240db60c870474c0a2c19710509818580c4c0d9204d581108038c11d2010081b3c1ea40216028700f08040417ae027a80b1c0dd408f202c1071381ea402c609e700f181acc0196010106438038c0db2030b036340b0610a2080b0214825d40b7e02c080b1c21441016071f038a807ec02c5035f835a821ac10da0703026a8483201370e27000b82144259a07f503fc81fdc0ff6080b08f9804c40e420727073f8195c0dfa06750346828140d7601f500f7828bc192a00cb039880b040e3602590284833ac07ca07690090822241a020b2f020081b3c005e0317047781dbc0e9a02fb01af80d9c01360ca904a38066c12af03f903844026e052e0b61004d423be019607a903fa81fec115a02fb016c828d414760a4f051c844cc03a20f8d03ad83d8a115b02590005828f415910509835d821ac10da0709089b8135603ba0b168160c21441016016382148023c12e90131800b847cc0f520851096681fd40ff61097028181634011e016300e0807241b620259000180b04019601308160c452c0d620c91081682eda039307a903a68002c0332025900018006c013e01d9056482edc24bd01c18281821440fea07f903fb81fec1016086b0597833ac07ca040904448102c1a3e031701c9813da0333070b08558046c1969016382818425c0f5206b5006581c5404b2013185648042c050e01e10080809ec03a200f502e6817141ec9008f83fa8202c08520cef04ce821ac0b7a0065844483402002f12cd03fa81fe40fee07fb00328005c011e06ed083b8194c0ce20689037c8281c0e3a07bd03a7828bc0262087100e081424057602c503928072405820259024281adc0196001d04db84adc02ce006100398097404ca026b013481b7409aa077103cd81e8401f2128106bb83624091604f5023881d240d96002507c6846241a5e0a0900a983ec40fc2021500b181c140332123083a4c216c1e3504f584d982cfc1b7606ca826ac052c020a06b70392841dc0e9e06ed03fa81fec19a611db026a835cc09f604f9025481264092a049701d481c3c132206cb008d83ae409af002506214135600e60061035b800740196087103fc8194c0fee06710517841dc0e9e07bd050381be40d1207fb078a826cc0d960763001283e3401c2093306e481d840eb60705069780eec090e104301fb82cfc092a04cf869181c3a090b074f0244821841d4e03a904ed81264092e070f03658046c19f6002501408052c146e098f013c40b06259a0065000b8023c026201c100e481bb405760725016280b040a12107703a781ef40e3a07fb040581c5c085202a306b980c1c0d6e0339000e826dc087200610382827240ebe048b05cc80ea41266077903d284a041e8e097481d4c1d8c0eca06cb038780e1610b6099e8183c10a405a20871083b81d3c0dda07bd03fa81fe40fee07fb04058204c09120861075382be4173209db024b83594060e0aed01bd81c3c0d960bfd06bd8046c004a0c4c8151c0f04085207250438841dc0fea080b067883cfc07d20119079b81adc15f60b2704d981b2a039306ed015d81c94058a05090438841dc0e9e07bd040583d6c0402034901378252406520717035b81b2c0196001d00128312400c2007307c6807240ee200f90459834cc165501c9883b81d3c004a0c4900c3804140ec6087103fc8194c0fee0671051781bb40f7a071d050381be40d1207fb0669824cc1b9200e103b081d6c0e0a0d2f01dd8121c07ee015301f282cfc16ba03ff0387407060ff2065303fb819c4145e107703a781bb40f7a071d050381be40381) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x259069d829dc25c20297014c81c7c1c66070282d8c389c0d660719038a8032c04c20962807ac026c0f520017096681fec01ea0a77013f80a5c05320ca900e880404212e050302d88170c000605c502db823bc0e3e09b1897283772127f074d000d423be08e6046f068f829dc0532029703d4826a41f820a6708db416de002e009b007a829dc05320297065480404212e05b101ba8218c10160b57019882024100202ff018280c0c1c4e01308080c46640e4d00f5800b8218c013607a9096681fe40fee080b0477811bc01ea071b038c81c541a7a0db103278425c236207c105a081acc236602e503b480404234e02ed81dd81c0205cb06b303fb8193c0ff20d3d05a0836c400160719042881fec19d6) (ReplayFast.packedGroup 0 0x16c606ea0863004d81ea4259a080b05ab80cc4101202ff01608389c0b62))))
def a4 : List (Nat × Nat) := [(11,0x7e83e01c00c9060026410a07902c0140070035), (50,0x1ac0ce063829c10c046), (71,0x7403581aa0c9062030414e0990428120082019), (77,0x7e83e01e00e0064826410a08003c81a40c20580280104070035), (122,0x1fa0f807803801920a904c821410007e03c81840b005002080e006a028), (128,0x17007f03f41e00c904282000fc06803081740aa050), (152,0x3fc1fa0f807403901c00c906202e01680b0056029c13208c04282000fc07903081600a004101c00d4060024), (177,0x8003fc1f40f6077030416e07e), (192,0x3fc1820b7054829813209603b810406c019), (204,0x3801ac0d4067021810006102c015c0a80260100058010007), (224,0x7f83f41d00e406783241880c1058029c13208c04281f8090026), (228,0x3801ac0d406702d015808604001e40c205802b81040700350130090032007), (288,0x7c03c015808003c81c40d005802b814009a03801a80c005a02000c8058018008), (337,0x8003f41f00f107403801aa0c9054026410a07e03c81c00d006002c015c06a029), (352,0x3a01ac0d506483101820b8053826410a041), (370,0x3e01e00d406803241820b0056026411c08504001e40d005802b81500a003801a80c0040019), (374,0x1a80c906282140a804c), (387,0x10007f83f41f40f807883801aa0c906002b415009904281f00e0068030015c070029), (431,0x7e83e01e00c906082640fc07903801840b005001c00d4052018), (435,0x26a0f807002000fe07903a01840b005002080f0070030), (450,0x2000f1076033c15e070), (468,0x8003c41d80e0038018001e007), (578,0x10007f83f41f00f1070034015a0a804301e40e807003401800b005702800e0052007), (615,0x7503801b40ce06582280c005b), (618,0x5702000fe07102080f0070030017809804000e), (619,0x6702180dc05e028013c08c02f0148058010007), (634,0x25c10007f83c41d80e807003400e006001f00c0052007), (644,0x14e06701fc0e205e028013c08c007), (728,0x7e83e01e00e807003241820a904c821410007f03c81840b005002080e006a028), (932,0x4001fe0f1076034015e070), (1110,0x16808603c815c0aa04601e00d404c02400c8038010007), (1140,0xa083e00fe07903a0160082037), (1183,0x8c016007002000c8058028007), (1195,0x7f03701a00ca06202300fc04c), (1210,0x7e83e01e00e8070032415009904281f80f207003081600a004802080e006a029), (1223,0x12805400e0060029012005c010007), (1224,0x3f41d80d5066832410a04c), (1231,0x17007e83c01ac0d506482b010a08003401580a0041), (1240,0x2300f004281c00b005701c0080032014), (1248,0x1ee0ea07303901a60a2), (1261,0x1fe0fd06f833c1820b805b82c0140085)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa61818280bfc1e9606ba852dc0dd410c6085105ab837440661059183fa81fec0fee07f9073f81c8406ea086303708407c193602690009849aa08a3001704288023c10c603750544800ac04b209df013a80a64052e028703fa81fe40fee07fb04058425c0a06039301cc80e7411e207a700018224c06fa038101bf825441ebe0ba3022880c1420d20337023780c5c0b220a5b056781b3214b70de9011c83b4414ce0f6908db4277e0056025900478005c10a212cd04058277c1c1a069f035181a94212e07a70001806ec03b2027f00e782edc04f6094700cd81a6c1c86026b034c82054228d09df800b82144259a07f503fc81fdc0ff6080b043180dd408f20a89019780cc419d20805040482004060a02ff009a81c841cfe0657037e819d40d1a0a05035d828bc192a073102d980bec06c607e584228384a0b67025903d38000c0e9a000b000d8027c03b20ac900e8844cc019200d307b1404d6002e0851054480964259a07f503fc81fdc212e08f101c980e740f4e000304a883d7c050e01e1013d8073c128e019b0723821b407f20ad901f582aba01eb02d104288202c10c60375023c82a24013603308015c023c002e0851096681fe40fee00f504ae800ac0e360715038c834f41b62064f084b8140c1eae0b4303d3804641ffa11c106c083b1c2156082306ef404660a060851043180dd416d20a890656840540b3a10468015c4b34002e008f007a8257410a207f503fc81fdc0ff609df001581c9c1cfe07bf03a7828e40f4e11cb08e0808e4039e11cd05338251c0e860e4f071f8096c026a0a45013a400ae002e008f0966803d412ba09df04288425c0a060f5703d3846fc0056071f06ee83f7c238206df08e680dbc161e00250366400ae259a00170047803d412ba109703d38472c13be11bf042883d5c05a203c10214832341c3607fb0405825e404720ed1053381f9414b6002b008c820c41052085f057f843640b66105e852dc140c10a207f903fb80dbc07260ec705d580b5417460951043b813da02330017004781e9c237e07e5042883d5c23960239053383b4412f203c1021481fd41016002b0418821641dd60e2d067780fa41fbe0119059381af2005711bf03d380b44002e0e1b096681fd40ff207f7039d81fec1016002b0527809fc0502029706cc83394152a0043057d80744039e0b1b0010806b4145a097b077b833b4033e0cf88527c2d8404ea0277012b809941ee5002b88df81e9c002e0fdf08e082edc239a06d70015800940d7a0a03840e823320fcb085107ab8472c04720a67011d825e40a0612cd03f2847241b0206b504188360c1b6a070283f2c4b340dee06510343819bc0a060851039d81b6c1dd2028100ed809d404ee0d6108e68095c0fca0c2284efc10a405a20e1b042884b340fea07f903fb8202c10c60375057882a24175605b7000c821140f4e02db08e580e4c1262038f039381aec085e0de9011c82b1c14ce0e3e84aec1fd4101601fd0102808040e3e0ddd039381c6419de074f0281820c410d60d81022cc1c44209e06de807ac023c002e08510966803d40b920e0d034f81a8c0d4a069d084b8140c1eb20e1b0168810a4078207a706468472c1da2023905338277c219606930721825740d36094d047380a2408b20fff027b836fc1fc604cd82668355213bf042901688386c0d4607f903fb8202c06de11c905d581a3c05aa0ac7056182e8c20020ecc84aec38340d3e000b03d380f04101610cb03498390c0d36094d043580a5419de0cdf02ed805f20b93085109668218c06ea0a8902e481c6c0e2a0db10281832b4073e0393036c82574202d05c981ba8218c10a212cd03fa81fe40fee080b070d80b44085205b705788026c175607a7019b80064108a11cb040080b6c0726093101c781aec1bd606ce807ac023c002e12cd0405803d41c1a0f5b06bf81a940d3a0cef084b8140c1062086b03d3836042196069a807ac023c002e085109668202c10c60375023c82a24065e033104028202410020303004d81c6c0e3211b5084b80e4c03f601c103d384b420137085103fa81fe41016042902db82eac0032084501b180b6a011f0017042884b340f52009b007a81ef4011e08fb038f8488c0e1a0a03023dc4b340e3e080b038a846f4133e09e508a14023e13be00f503de8026c002e008f04be80a5c05320ca900808425c237e05c308e88406c1bb9008f84ef803d40f7a009b000b84b340ff207f7004781c6c0e320d3d032784044168611c908154023e13be00f503de8026c0f520017042884b341c3602d1021480f04237a0c8d0047828e4237e11cf02e481c7c1bba11c100e88394c035e04bd07f1811ea0b93001704288026c01ea07bd04ef828e40b92023a851cc4b340fea07f903fb81fec2192097586fa8293c0e4105c982148277c013607a9000b82144259a07f902e78473c0b8205c907188140c1d0604fb027b817360b9a05c504734023e07820429000b847cc13be00f503de8026c10a207f503fc81fdc0ff6080b04ba833bc133a023b04358023c147210c906fa8293e1cfe0a3d87ef81b8214730429042884b340fea07f902e78473c0b8205bd02e4838c40a060e8306808221c09f5008f8405847cc19de086b041882094078212cd039081c34212e0ed106c78023c141308cd03644277e01ea009b03d48005c10a212cd01ba8167c0b6e09df047d81c7c0e2a0a0384be834ec1d92029708b34277e002e085101ba803d40b3e05b7004d80d7c20c2071b04be834ec1c820ec882dbc202c1bd900f5804d81ea4002e12cd007a838340d3e08fb03528425c0b6e0a7704b1c000c11df027f00dd416de002e07a9004d84b3401ea069f047d81a94212e05cf028181a8c0f82085103fc81a7405a2042901e0846f41c620c8d0768817041d060fe5027d816c60b9a0276807ac026c0f5212cd007a816c411f6071f03e0816dc1a760a77071a81c0a0b6f07a9004d823ec259a071502378005c06ea009b03d482144259a080b0168810a4237a0c01017982e4c133d05b1807a816c4002d) (ReplayFast.packedGroup 3 0x540c1b3c18720a61000e829be1dee06ba84efc214410c60375054480964212e08f101cf80e4c0006059901bf8277c04ea0287014483d7c003a0039035a832bc0d5109df83fc81fdc0ff601fd001e82f240e3e0655033981a2c0df60ddd035c81cc40b660a2e8228c00ac04b2001709668277c04ea027f0228838340d3e06a5084b81e9c0f97000300dd411460056025904ef809d405320297014480a1c050a028300478005c10a212cd03fc81fdc0ff6080b043180dd41512045103908195c0dfa067503468281402021133051783254039e01d5064b81cc40ee2076b03d381e8c0f3a01a9069781c4c10d6059101ca80e3c0d9e0a61019b80d8c062602fb003880b4c059e07c583e581f140131))
def a5 : List (Nat × Nat) := [(21,0x7e83e01e00e0064826410a08003f01e40c205802a0140070035), (71,0x3f41f00f0070032413208504001e40c20580280104070035), (77,0x1ac0d5064830417e0b80538264128085), (122,0x3f41ac0d5064830415209904281a4080028), (140,0x3fc1fa0f806b03501820a904c82000f206802c015008003801a80a4032007), (154,0x3fc1fa0f807003241880b8058029c13208c04282000fc07903081600aa05002000e006a024), (552,0x7e83e01e00e0064826410a08003f01e40c205802800e006a028), (556,0xf006b033816c08603c81c00c205802b80a4010007), (573,0x3f41f00f0067832414009904282000fe07903401840b005602a0140082035), (614,0xff07e83ec1f00f7073035816c079), (712,0x4d81fc0d6068030417e0b6054826411008503f01e4070018), (728,0xbc03e01ee0c104c82000f206802c0104070019), (729,0x37715f41c00b405102000f206102c015c0aa05002100e006a02d0120088032007), (731,0x3541920b8050026410a018), (740,0x7e83e01e00c906082a413208504001f80f206803081600a805002000e006a028), (742,0x7c03dc1c00df060826410007903401840b005002080e0040019), (994,0x9a02d00e803b01c00d4056014), (997,0x46015008502c015c0aa03801a8080032007), (1010,0x35817e0b805b028013209704a0214030007), (1143,0x2f20a804281600ae0380100064028007), (1198,0x3f41e00d6064830413208503f01e40d206102c0150080029), (1201,0x5e415008502c015c0aa03801a8080032007), (1210,0x1fc0f806b03541920a80510280132092045021810a08003f01e40d006101c00c0052018), (1263,0xff07e83e01e00e006b030415209904282000fc07903081600aa05002000e006a029), (1281,0x7f83b819e0c105802bc14c02e), (1284,0xff07703581820b005302380ac02e), (1308,0xfd07c03c01aa0c9054028013208504001f80f206803081600a003801a80c0052018), (1310,0x1fc0f805b02a010007e03c81a00c205701c00c0052007), (1319,0x2f00f806b02d810007903501a00b005701c00d400c004), (1325,0x1d00c105f82dc1520990440214050018), (1328,0x4b01fc0a905282140fc03b01a80c005e00c), (1335,0xfe07e83b01820b005202140fc02c), (1344,0x4b02500fe07e83b01820b005702a410a07e03400ec07003501800a4018007)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f001e83c8c009e0281005b806ec08a2036f0587836040d9a0831041482c9c022e10d88228c1b7c04e702690069c009c1279003d84288218c0079008f838f8214412de06a3001ec360406ea0a8905d580e741fd1002b800c80b0c1bba12cd038f80ae4002e0727084b8002c0e9a07a701638143c1016027307da800ac0006001b00278027c011e003d00698216410be06cd066a81ae201a70201042881c9c1eae0fb506ee84b340e3e10970005836040dbe002707ee83fec1fe5003d84288218c06ea003d07af80eb2011f085104b781a8c06ea1069072c80eb4060a03830564400ae058602c7015c823d412ba00f5035140066002e085109668202c005600d3022c8006404b2097d014080a5c0532008f0228806ac11f601d503b981ddc128e019b08368010c004205e582f281c1c0d72048f071e4179612ee09370533821641c7a0ef703574114612fa0299014b80a040e3e07bf05b182a3c0e1a06c9061382164102605e503b983652011f00d3022c8006412fa0299014b80a5405120285015a809640056008f000b82144259a080b043180dd4151205e5039481dac0eee07a303ce8114403560261089980754128e019b03c480e3c07260395049b81b3405520ddd087c81f3c18c90019822c8034c0056080b052482adc04c208fb013b81dcc0eee028104db8010c00420019038c848540d710019822c800ac156e0261013b80a64050208fb03ce81e8c0f4e077703b98292401a60017042882cd412ee0a67056180dbc1bea0d85000c42b0e0086002104db82a54259a080b080883bac1c3602d1077b825ec2512122507ae42ade149204590069800ac002e0851096681cec1016071f038a81efc05a203c1055b81dcc0f4e05b7055e8098c175e028106ca8387416410ab7806984b340e3e07bf038a811640056001704288202c244611cb038682a3c0d92085905978204c102a0efb035a4292608b20017043180dd4003104598069800ac002e12cd03fc81fdc0ff601fd0102808041792071f032a819cc0d1606fb0398806ac04c20a2f022c81c6404b212e1013d81dc40eee07a303ce80a0c052e113300ea834bc128e019b0383838f414ce048f07aa81ae208b30ddd03a781c7c10a207f50405833bc1492086b01b78116214930ddd038f810a4078205b7064481e9c0016010180908269a01a7002b000b82144259a07f903fb81fec101600d3032c819dc1c1a063f034f828bc03560261052481a741c3602d1021480f04191a0101047d809dc0f4e07a303ce80a24052a0df5017c828640d2600150554c321402fe01570673404060d460d7f00804292604c201ab03518096425c2027b03bb80a5c053201d504a38066c0d320815071e8299c168a0c31034d8277e184e06908080c3d6c0d3e026107068202c085203c106778499c10d60121034d8087c0eca014500c783afc15de0df503494034e0056008f000b82144259a080b043180dd41512010100698006404b20275015a80a0c05120295014b80a640e5205e503b881ddc0f46079d0228806ac04c2113300ea8251c0336078901ca80e3c055209370383843e41c7a07cf05338123c128206b8849bc2a3c160a06c303f2c299c1c790789813081fd40ff207f703c4838f418fa0ddd036f843e400260c8483c4c33e40daa0b89000983afc0eff074b00574114610a2080b038f82a3c114a06c9038680e3c072e038b02284179611f60c3f00e7817940e3d072984288202c0f4e126d047d830fc039e05e5854781c34033606c90597820540e050019800b82144011e0a89001584b341016001902db81c540e3208fb013081ddc04ee0b35014c81b1c114a038f01cb80e2c0e160451882682cba0033002b000b84b340fea07f9040581e9c11f6071f038a80b44085211cb05d582a3c00320845036480e3c05b500d3800b82144011e086301ba82a24005612cd03fa81fe40fee073b03fd8202c08f200f505ab8396406620805018280bfc08a2025900698296c05f60845016d83fa4222a077f0343833cc0ca206f7036d82c6c13f202630008828b40e5a027b0394827b4052e0a1d05108287c0e5609f104fb8344413f609ff02f2824dc1072083b050b81e24142505e580e784014033a09348069c09640ff207f7039d81fec0f4e12e1033781a1c0e3e0cf3032881bdc0d6a01f500f781eec01a606db01ca80e44071e0389018981b24044205e5058d828b41cde1005014b8077c18e20be482f2c08840f7607a7012c81d340ec6006b00528091c14920ac9002cc0164186100d380018096404c60cc90471809fc050e0297003b849bc1592089300698069c0b2f01b504b94114606ea080b023c82d5c10120805043180cc410a207f503fc81fdc0e2a0719069e836c4236a01ab01308114414b6058b83f280bea08a3064f038a81e9c1682000b00cc8269c10d6012104c440406002e085100478218c06ea0a89001584b3410160503065680e4c203a07a70080823ec0e3e06c9036d80c5e04c60b348080c202c10a2086301ba82a240726101d02f281e9c11e2038301be8140c195a07f503fd811e401ea0b570198820240b160597018b8222407ca086b043684b44241a025900f082b2200570017096681fd40ff207f703fd800ac04b2045100808277c0e420727073f807f40f7e074f013a841b4160a0281035d8299c1e1e100884efc040408a2002b012c8023c002e0851096681fd40ff207f7084b8140c1eae07a708df8000c13be027507a18256404fe0281014b80a6400360ee700e7808e40e8e09470540c299c1c7a0cf884efc1e9c0a06080b00fe808140402071f06ee806ec03b2027f044984014039e0c050619806bc128e019b0388809ac0e0e086b06df80eec102a03f901ff80f9202030451001580964011e0017042884b340fea07f903fb81fec1016086301ba82a2413be07210393839fc0cae06fd033a81a34140a01fd03df828bc192a0275058281cc405020283014480a5c05320a67089980404039e01d503b881e9c0f46079d00d4834bc0e26086b02c880e3c1501) (ReplayFast.packedGroup 3 0x15c006408ee0017096681fd41016002b0047808042536003b067881c6c0e2a0db1084b82ce40f4e000b00cc4023e0032001704338141c10e204770015812c4091208b501ba84b340fea080b08348396413a20305004781c6c0e2a01c986d8846d4212e0b3900e484b02011f080b08348202406ea02c1007a400ae002e0375000c811dc10ce085103fa81fdc101601fd011b807ec231e0dcd072c8274419e20809040080c14060602ff08da81c6c026201c105578252a00330017042884b340032050f015c80b1c0586071f06ee81c9c212e07a703a68002c0056008f038c8000c0036004f013f83c8c15720b6906014023e1bba071f000581d3410a207f5040580b440852))
def a6 : List (Nat × Nat) := [(12,0xfd07c03c01c00c904c82140f206102c0140070035), (21,0xfd07c03801920a904c821410007e03c81a40c205802a0140070035), (30,0x10007f83f41b00d606082a413209404402140ae040), (44,0x5c01e007f03881840a003d01800bc05a00d), (105,0x5e026c0f805b01e40ec06802c00e006e035014805802a007), (128,0xe006b031c10007603081780b0057028008002c007), (228,0x3fc1fa0f807883bc1d00e006b03501920c105a02b01520a704c821810a08003f01e40e006102c015c0a805001c00d4050024), (313,0x5e026c0f805b01e40d005802b80e006e035014805802a007), (395,0x7c03c010007f03c81c40d005802800e006e02f), (709,0x35817e0b805b02801320940440214030007), (715,0x3f81840be05a02100e804401c009002800c004), (754,0xb803f41f00f006e03241820a404282000fe07903a01a00ae05002600e006002c), (959,0x13605b01d808e03e01c00dc02c007), (1010,0x3f41b80cd06482140da04c), (1179,0x5c01fa0f807803701920ae04282000fe07903a01c40d00570280130070030), (1263,0xcf06483041500a0046022005c028), (1344,0x1fa0dc064824811408604281b4098006), (1364,0x2d3855826c0d606982d81500a203f81d80bc05802b80e006e035014008803c016)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76904028202401360715069e836c40c9e11b500d580984001609e705a0828d418f6107e8023c202c0d3a069f0678811dc11f5002b800b8006410ce0507043882144259a07f503fc81fdc0ff6002b012c8011c023201350830839fc0cae067503a7828bc033204a9013a841b4050206bb067d8204c06fe0489057381b3c095b0b9d01a0412a6140a0c95039881d3c0d1a06fd0390821c408ee0949044d83104193206bb024581c24033604a903d181e74095a113300ea834bc035200c90389836e4183a050f8030833540d9d04ad83a78076c03ba01ed0624836e40e8e074b0064843441a5d04a985e18073a033307f503fd81fdc0ff20e7f03a7807f40f7e11f5013a404d6008e002b000c84b340fea07f903fb81fec0f4e0003009a81c841cfe01bb00ec83024039d013583d380464008e002b000b8006410ce08510966804d4033209c307f3848cc04020349011bc416c20ad0199809a804640ea607a70023800ac04b20019000b84b340fea07f903fb8170c033204a9013a848cc20da0297011b412a60006075303d38096410ce05070438811dc12c2032904a4831041672048b067c805dc0336113700ec807ac052e001b00af8114602ea0c3280ccc04640f7a002b000b8170c026a075303d38011c04b200190966806642466106d08e0808de239209010654406660006075303d38219c0a0e0871023b8258406520949062082ce40916017700dd80764226d0177835a81c0c003a075f079e404d60f4e01190023800ac0032001700fe8172c13861232808cc011c00560019000b84b341c1a069f0352848bc212e07a700018073c03b201ba8023c00ac04b20017000c8219c0a0e0871042884b340fea07f903fb81fec10160375023a8011c023210610390839fc0e9e01350620812c419320709024581224033606bb00cc8232407060db901418077404ea0c3300ea800ec02ee0179051d406660f52106e809ac1fd40ff607f703fc839fc0e9e037504338141c10a201fd0305809d417220a89014080a240d760c4b02c8800941e1501198023800640056047508ea8005c06ea0867042884b340fea07f903fb81fec0b56059f02cc8168c17220a89009a81c841cfe0657037e819d40d1a0a05035d828bc192a001d008c404d6138610488023c006408ea001701ba800ac10ce0507043882144259a07f503fc81fdc0ff6080b06e6841a413a2081f040282024060a02ff002383cdc20e202fb01f281c841cfe06bb000a82f141086036301858414c151203b7020581ea41c6e00cb04a882f4c1baa019b058b804c603ba01ce8023c202c002e0019023a841a405fe0305043383964005612cd03fa81fe40fee07fb002381c841cfe0657037e819d40d1a0a05035d828bc192a01198398816ca008f080b000b8006408ea1069017f80c0c060a080906e68207c06ea09d1043383964005605070438804d4026205cb03d981ee4136606a68015c005c003208670283821c4259a07f503fc81fdc0ff6002b008c80664008e071b069e836c40c9e109705a181e9c046e10450228811b408e2122b0440812a41386103d096880a04182e103e8254c1e9c0e2a071b075d81ef40db211c101c9834942156045984af813e208a307f7032781fe41a7a0b4304338141c188204b1059c83cfc0e02048b0828835d41385023783df8172c138610108023c06640232002b000c821c4002e0851096681fd40ff207f703fd8202c05a2042901e08011c1e6e106106fa80be407ce0721073f81b84002a012103a783f7c129a002703b6828ca008f0199008c800ac002e0019028382144259a07f503fc81fdc0ff607a703a9808dc0e420e7f08fd8011c06de0b0f05c881b3c182a002508e084732008f07f503fd81fdc0ff20e7f000581d4c0f4e06e1013482534004e027f014080a24008e01bb0040c02040161023780cc81d4c0f4e00190228811c408da0237016880f0408520c8d000b8386c0232002b04338141c10e207f903fb81fec10160d730915812ec172e088f020b810ec11ee01cf027d813e4052e01db02548125c112a0b9907b080dfc108e0e8d01b782eaa08a3023701e0810a405a20199008c800ac002e001904338141c10e212cd03fa81fe40fee07fb0405833c407d20c410258822d4253611f307998048c110a048903d3834041a720d31060e82e5c1cfe0709060a847041aad0237816880f0408520c8d00cc804640056001904388005c10a212cd03fa81fe40fee07fb040581efc046e0cf101f38114420c209748228c12ac095a046d03df8141c10a207f503fc81fdc0ff6075302e5817f40baa0d01022881c841cfe0e3b07ef82c9c1e1a06e08228c11b41c36050703fd835cc13860b9906de836fc0583088f06aa408de0c4605e307994066602320017000c8219c0a0e0871096681fe40fee07fb034e838340d3e06a5070d80b44085203c1084b832340f4e019908228023c08da0471091582e5c111e0417021d823dc039e04fb00f4805860932049500b04023e10ce08710047822d2033307a7035281a7c1c1a050703fc8202c0b9605fd02f1817a413860cf107418432c08da04ad025582e6409960dbd034d4046600560019000b84b34033201c9038d836c4212e059f008c4072608ea080b0168810a425860cf080ccc006408ea001701ba8219c10e212cd03fa8202c20d20e5904e88201410120305017f80664116a0237004d807240e35009b842880b0401360a88811bc11d410ce0871045a8202c20d2080901ba827440e420715059c80b042581019984058005c00320475083480c0c10120dcd040f80dd413a20867042884b340fea07f903fb808dc08a2071b069e836c40c9e11b5084b82d04001607a702f180704033104518405833c40bc605b6811bc4b3410160721038a8425c0bc60cf08015c005c003208670283821c4259a04770015849e4188204b1045a8122c0912008f094d80d240e360701035982ce41366075f000e83cf4138610508047c21c40fea080b034e838340d3e06a5021480f041672049301f48337c1a01) (ReplayFast.packedGroup 3 0x254c46fc0f4e0871023b8252406920c41035981c541b62070103db81d7c0356026100058279c134e074505234085e259a001900158005c0232004708df81e9c10ce05070438821440e7601fd03df8172c179e0715009a838a4042e06b501bf8370415060281053c81b6a042f06f703df807f420da128701298095c042e021b0739404d6259a071508df81e9c10a211c10912847340db6002501b782c3c0d91004783d3838340d3e004700d580984001608fb00928269a023307a704338141c10e2085101ba811d4023201c902d58167c0e2a0c41025882e44119209e703808122c0d66038300ee836e20233047501ba81e9c10ce087103fa81fe40fee080b06e6841a413a2))
def a7 : List (Nat × Nat) := [(21,0x1fa0f8070032413208504001f80f206102c0140070035), (35,0x1f00f107003581920a804c821410007f03c81840b005402800e0050019), (64,0x26c0b603b00e006e035013009402c015), (71,0xfd07883a01ac0c906082a013208503f01c00a8028), (77,0xfd07403581aa0c906203041700b00538264128085), (140,0x7e83c41c00d6064830415209904281fc0f206102a014006a019), (152,0x96838010006102e01600a0020), (154,0x8003f41f00c906082a013208504001fc0f206803081600ac054028010007003501800a4032007), (176,0x29c0ff07883bc15006102b8140050007), (187,0xe006b03501980ae05602a00f206c03081600ac05002080d4052008), (204,0x7f03f41f00f106082a010a08003f01e40e807102c00e006a029), (228,0x7883541920c1054826410a029), (267,0x7e83e01c00c904c821410007903881840b005402800e006a019), (283,0x1fe0fd07883581a80c906082e816c09904281e40e006903081600a004802000e006a029), (352,0x3e01ee0e606b034c16c079), (552,0x2f00f804001e40e805802b814c052017), (556,0x16008003fc1f40f606782f810007e03081600a0020), (596,0x10007e83c41c00d606482c015009904282000fe07903801a40c205802a0140052019), (598,0x4001e20ec05e02c015e0ad04782300e002c), (647,0x4b41fc0ae05401f807003501680a4010007)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x104507f3848ac0672088f0047408ce237e086703fa81fec15f606bb04e183a341bc606a9024b826ac11990047896680ae4058e02c3001d8219c0a0e087103fa81fe40fee07fb0405812c417ee129b02448085c069200470678839fc0d760709064c81edc0ebe0933057d83cca042f071b04e182ce420a101d3802284b34002e0019001580ae4058e02c3001d8219c0a0e0871042881fec0e420715084b8270c208a0fe7070d80b44085203c101a481e9c237e0c8d07748076c008e046d0238848ac111e0b970047c1fe40fee043b0217835b403a5004781e0810a410ce087103fa8202c116a0b39067880fa409260123068040116259a0017000c800ac057202c70161800ec10ce05070438821440ff207f703fd81a741c1a069f03528023c1c3602d1021480f04212e09c3082283f9c08da0471064681e9c00160e4309158106c082e088f05cb823dc108204f9021d8116c259e01d2801dc219c0a0e0871042880dd408ea0bd30464812c409ca04e3072781c6c167209c3082884b0200570017000c8219c0a0e0871042884b340fea07f903fb800ac008a0259001d8011c042e01ab013084b8404f6077303bb81ea405020283014b80754128e019b091883c6419f20949044d8240420820c49006a8009c150606d4810bc4b340032002b00228096400760047000b8219c0a0e0871042881cec101612fb010b80754039e0ca9064b8069c036201b503b981e9c0f46070d01198204c06fe0949085082a0c1e9209588119c1dac0ee606f7032881a1c0cde08670283821c40d6a001d0836811dc03fa0bd5044d83104183a049d024581c0c0d920b67055e82a24095200ef003a82c2c196d0217812c821c410a2029704be830cc08ee0263055d8049a008f069f0917806ac04c21228801dc011404b2002b000b8006410ce0507043882144259a080b01ba811d4008e003b00d58098425c2027b03b881ddc0f5202b5014180a5c11920a8905c8807540706094700cd82404208208b3071e82e2409620233030a8225a0077047504338141c10e212fb009380754039e0ca9064b806c40ee2076b046482a241722070d01c181ad4042e0bd30620812c4183a049d03818122c0d920db9007780a0c00ea097d001d801aa042f06b5000e811d410e201fd0309825f40506005b058b8122c0e060bd1025b4049e10ce0507014b8077412fa094900fe8226c0d6a0c410245812a40e050047800c811d4002e037500228096400560867042884b3410160dcd083483964100a0305017f8011c05f60843009384b841fd207a900c6c296c15110127800c8202c002e0dcd042880dd408ea1069040284b3400560045043383964060a02ff002380bec108609d1012c8141c25f6012703d4823241512093b01c08296c1b9606da8093c41a405fe06b501ba82144039e01e3014b809ec04c606db052d80c2c151206c903dc80466019609d28023c09640f4e0003097084bec0d6a01cf00f082b241ebe00cb04644011600560017000c8141c10a212cd002380464024e018d010b8098405ae077303bb81ea40f46079d0022836c40b660277091380a0406de0b0f06e0840a20b670db103d481ddc0ed608670283821c410a2047704a482f5411360c4103598122c0e02001d02d980dbc161e0a89025481b1c072a0075066e82ca20b6706d9082883074093a0b6703634011610a20e1b01a4837d404ee0281054a83704008a09b70944812ee004e06a8816bc085c031a0127008c800ac002e001904338141c10e20851047d8279c08ee0949044d80d2403b601dd06208122c207e06b3038080aae06de04a8810bc0634024e01190023800ac002e001904338141c10a212cd038a80d240b6e0abd0131809dc05020297010b81dcc0eee0e18810bc1c54078204290168821c40ff6080b061f8073c0e1a0947072782e5c097a12c5023680f1c07d1018d809380464008e002b000c8005c10a201fd03df8063404c20bcf05d781dcc0f46079d0140826dc1b820a9503598386c1bea1289091281aa2031b012703df807f40232004700158006410e20017042884b340ff207f7039d81fec1016066f0343833cc0ca206f7038a827e41c3602d10214816dc1bea072d017c82af413da0263091282884175e0e29058d80a04051202970516806340ee60e1880c6c0744039e01a700da8067c12e60935016b83212024f01190023800ac002e001904338141c10e20851096681fe40fee07fb040581a740cb20e0d031f81a7c1c3602d1021480f041bea0a2f00d58323405f20693000a82f141fd20daf067581e340d320761010b811dc24f20cf101f48337c096208b50093822141d7e018d06a94085e0d26069f0130806ac0cee08fb013b81e8c051202950554828620233004700158005c003208670283821c410a212cd01ba811d40b6e071506d8809840232021705e983104096207010245812240d6604a9015580a0c03ba027704f3800ec0f52122d0544812ec071e0395036383374112d04bb81ba81fd40ff6101f06eb412a60ebe07b70755822cc01aa08c8810bc098410ce07bf030a8182c179e0baf05c88232415120771015a80a0c0d66038303028225c026b023304594046610a2037502db836c408ea08670283821c410160dcd0834827440ed202ff0848846d40d660a5b018582a240d8e07a903dc8038c19ba006b00ef8279a008f002b000b8006410ce0507043882144259a07a7008c846fc008e02170254823ec0e2a01350714812ec0b66037f024482b9c150603b1025981da4109206db01a78414c0d920729824e8188e0f620b1482d9c4b340e2a06b506ca841b403b6025b06ab8393a0977071501e0810a4237e08670283821c40fea07fb0405816fc0f7a0cf101f3811b408e205bd068084b1409760e5300ed83862026b12cd038a8219c0a0e08710428816cc026a07b103db81b240d6a05fd81bf8122415ce03b102e1c0d3c096505b381e0810a4237e07a704338141c10e212cd03fa81fec101605bf03de833c407ce11c10236811c40b7a0d010729812ec2589) (ReplayFast.packedGroup 2 0x7fb09668005c0032002b015c80b1c0586003b00228011c1b52105f08df811b408ee01d30283821440fea07f903fb8202c15f20761040f808cc009e0281005b8076c011e0e7f035d8002c037607b70139824cc06de045b858780ce60ec606ce8139c09cc0dc102d78134824f2011f02d101e0810a4191a0e1b0238811b410ce05070438821440ff6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xde1021181c6a011f12cd000b80064005602b9016380b0c007611bf00228011c08ee01d3004781c6c1b6206b304e18002c15f606d9002780a04016e0269006982eb2011f) (ReplayFast.packedGroup 0 0xd381bf82e4409120ae7054180ec41a4e04b301a7821242096))))
def a8 : List (Nat × Nat) := [(21,0xfd07c038019209904282000f206102c0140070035), (29,0x3f41e20d6064830415209904281f80f207003081600a8040), (34,0x1fa0f8070032413208503c81840b005402800e006a028), (35,0x1fa0f807883a01c00c9060826410a08103c81840b005402800d4052020), (71,0x7e83e01c00c9056026410a07903081600a805001c00d4040019), (105,0x10007e83c41c80d006483041600ad051028010a07e03e01c00a8040), (140,0x28008003f810407003501800bc05a020), (147,0x16107e83e01e20e806b03401820b805002000f205802b015406a029), (154,0x4b01e20ac03881bc07803501800b405200c), (198,0x1fa0e806082e016e0b005482801320880428100050018), (233,0x1fa0f8070032413208503c81840b005602a0140070035), (267,0x3c41d00d606a030413208503f01e40e006102c0150080029), (341,0x12c07e83c41820b7056028013206c02680d405a029), (363,0x2f013607c02d80f206802c015c07003701a809802c015), (412,0xfe05701f801e007), (557,0x2000fe06082e016e0a003f010001e007), (596,0x9603f41e20c105c02b014006c02680d405a029), (605,0x16c0ac01600a404e007), (737,0x10007883b01a00bf05802bc11e070), (766,0x10007e83c41a00c906082c015e0ad05002140e0040), (785,0x15c0a803f81b80d003701780a403200e), (916,0x7883bc19e0ae05401fc0d003701780a403200e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25b0057802c4127a017d03b58393c00fe07c900ab810ec14a60d2e8151c1c5c007a01c901a48219c0a0e08710405841dc0e3a042901e0802e405a20c8d070d821440ff207f703fd8002c05460261020b80d3c08320279012d830dc0846046d0238810bc030e0a9f00bd8106c037a12c50387410be20ee07f903fb82bec19f606b7093281b2a0847071d083b8002c0e9e08710405810a4078200b90258833c4091205db035b82a7c030e09b6820cc1c7400160281014a82bec19f60a9f035b81b2c0832126481a7c09840bd2034f05d74105e057605c101a782a320547071d083b8002c007a01c901a48219c0a0e08710405810a4078200b9042881fec0e4a041704e183f1c1daa03b5036e8061c054602690236811c402fa041b09154105e0e4a003d00e480d2410ce050704388202c20ee071d021480f0401720e1b03fa81fe40fee07fb02e5816fc0546104501f3811b408e20d01091581254082e088f0038c23dc09f5003d8350811d40055003b800c81c5c259a071d083b8005c10a20723001d807f40f7e003d003880cb41bea02b70929401c600e212cd000b800640e3a0717001d81c8c03fa003d0405841dc085203c1005c80b44191a000b01da81c941a3602b705558176c069d03b583df8202c20ee042901e0802e410a207f5028183b5400c20b27004d81b2a00e312cd000b800640e3a0717001d81c8c03fa003d083b81d3c1016042901e0802e405a20c8d04288231400e20ebb039281b7404c20df505d78002c0b82034f814a82a7a007b0429016882144101603750961816dc007a02bf82cf8346a0077001903918202c20ee12cd038e81c5c085203c1005c80b44191a0017070d821440d42086301ba82bc4005605b7035b811e40016003b03dd80984056e0b35013b81b2c052a0299084282a7c06f2038b02e080ed20173011700908046c14f603e6804dc140c05a20851040582164170a0ebd01be80e0c0d6e0d8b03828205408720e1506d2401c60032072303df807f4259a071d083b8005c118a0ebb036e847240d6e0d8304db81c14048611ac801ec140c0b3e003c801dc4b340e3a1077000581c940a060723038b80b44078204290646821440fea07f903fb8202c0d42086301ba82bc4007a0bab04628389c0b820e830015811e408de007101c98324405aa09510217821dc00760e2e8038c1c940e46071d036e80b6c15820847001dc0a641da204ca8015c0dd410c603c101688202c01360330800cc005c10a212cd03fa81fe40fee07fb000c821c40a0e0867001580ae4058e02c306d4800ec04b20047005c8025c01521071073f8195c0dfa06750346828140e9e0a2f064a81cc403a60477011981aec03c207b7095b826dc0ed607a303ce809a400e606e101b782c3c15060a89036780e04126203950012801c404e70791011bc01441a5d023383fa81fec0fee07f9073f8219c0a0e087101bf8122415ce0a8301d8812cc0ed2034f06d681b84193606cf024e809a4004e07b105b882cc203c307f503fd81fdc0ff20e7f03a7821441016105f035d80074256e09b70134802840dc2036f058782a0c0d9e038303b1800941b860dc904bd81c2203a7074f016180b1c0572086702838214409620bf7064c8122c09120709035d8074c0f46079d00f080dbc161e050f0254407860d760a05064a81cc40e9e068d037e81b8404d20013001383124016e006100c3802bc1b720ff503e1834ba03a706bb03db81d7c0e9e0851052583724095200270788402a6012e02b9016380b0c008e025906d48219c0a0e0871042884b340f4e00030054811dc23fa09c300e98072c06fe0ae7060b80ec419160dac80e9c3f9c237e07f503fc81fdc0ff607b7000e84adc136e092f01348013c0706001b01d880e741a5501cb86b381aa41572027f04a9402a6237e000303d38025c057202c701618011c10ce0507043881fd40ff207f703fd8475409620bf70244802a41cfe06bb0384832640376018583db83342015308670438822d4237e000303d38141c10a212cd04e182ce413660499005483a8c009e028100a58254c00360ab9036b8273c0d7900a984288219c1fce09c30100808da012f02b9016380b0c008e025906d48219c0a0e0871042884b340e42109704e181e9c000611bf036d8061408ee0ee9002780a040142001b055c8316c01520383004b80ec41916001d082581ad2030b0867028382fdc1e7e0b3904d981c0c0d6a070d036483d240ece0dc8805cc005c0032002b015c80b1c0586003b0023836a410ce0507043882144259a07f503fc81fdc0ff6080b01ba811d417a608c9054482e4409620bf701c080e0c09160185001c8074c0ee2077303b581ddc0f4e01cb079b841c41cfe06bb0384822cc027e00b90051804dc0b220dc301e282c3c05f603e503678005402420025051d4074e030a086702838214403a61071073f81aec0e12074f064c81edc0ebe01db8525812a203a7025900e982b220073086703fa81fec060a001d001c8229c0d7609c305e64074e0ea60003004f807840146001b0005839fc1672105880c2c096410a20721035a81c0c212e001d02548028c15910047843384b34008a0e0d034f81a94212e09c303d38000c1c86069300dd8061404fe0fef055c81a6c08ee0d308022c36a410ce0871042881fd40ff207f703fd8202c06ea047505e98373420d208c904e884b0409360769040480c1407060d31020581b3c0e420e7f01f2800bc1e6e0755008b822b20077002b016180b1c0572001904388005c10a212cd03fa81fe40fee07fb0405800ec008a01d3002381dcc0ed6077703d383cdc20e20e7f038d80b44085203c101a4837d405f203e7071d81b84002a01210047c009c146d004780e980114259a0017000c800ac057202c70161800ec057e08670283821c410a207f503fc81fdc0ff6080b0023811dc08da047100698023c1e6e1071073f81c6c0d76074f0168810a407820c8d06fa826dc05f203e703708061c002a0121068b809a402fa041b09624034e10ce0507043881fec01a5) (ReplayFast.packedGroup 3 0x4fc241c0e1e009f019b8463c1a36058f06414027e100202ff061381adc170206ca803fc054c0372017e801ec1a8410c60259083b8140c007a0b690544832b411e206dd01cf81b2c06fa038301348373c16620305005d82b22007b1077000581d3400060723043180964118a07a5000d8027c04fe0aad013d8463c04d20305036e83d7c1921003b83fc800640ce207f70329828bc259a071d050381be40d121077000b821440fea07fb040581c5c1c3602d1021480f04191a00b9001d821c410ce003d03a780724069202a306fa80be40dba001505e280b6c04d200270573833ac0f1a06b703b0826dc256e0281005b8061c146e))
def a9 : List (Nat × Nat) := [(12,0x7e83e01c00c904c82140f206102c0140070035), (21,0x1fa0e806b03541920c1054826410a028), (28,0x1e20ef074030417e0ac054826410a07e02000d4052025), (29,0x7e83e01c00c904c82140f205802a0140070035), (30,0x7f83f41f00f007003241820b8050022010a07903001600ae05501c00d4050019), (34,0xfd07c03c41ac0c906082a413208503f01e40e005802a810006a028), (35,0x1fa0f8078832418209904281f80f207003081600aa05002000e006a028), (56,0x4001fe0fa07b03b81b40c104e024811407e), (63,0x15606b01fc0ec05b02c015c0aa016), (71,0x129043011806e02900b0038010007), (75,0xfd07c03c41920c1054026410a08103c81840b005602a8140070035), (77,0x9603fc1fa0e006a83241820af054026410a071030010006a029), (79,0x2fc17909703f81f00f007003241820b805802a4140099044021810a08003f81e40ec071030015c0a004001f00ec05002100c8038010007), (84,0xfd07c03c41920c1054026410a08103c81840b005502800e006a019), (92,0xe006c0324188088030015c08e007), (105,0xfd07883901920c1056828010a07e03e01c00a8040), (194,0x8c814009a02d014808001c008), (229,0x1f00d605b02b00f206803081600ae05501a80b0052019), (233,0xafa0fe07e83c41d00d606803041500a204c82040f206102c015c0aa05001c00d4052007), (237,0xfd07883041700ac05001b00a004d01a80c005a0290100038018008), (240,0x10007f03f41f00e906483041680b005602a013208503f01e40e806802c015c0a004001c00d4052020), (281,0x3f81fa0f1064830415a0a004281f80f207002b8100070029), (283,0x1bb8afa0a202d010805e02d015808803c01c), (313,0x1bb8afa0db051010805e02d015808803c01c), (351,0x7f03e01e00c105482640d00600280120052019), (474,0x1fe0fd07003541920c1054026410a07103401800ae04001c00d4052019), (535,0x12808003f41c00da06082a014009c04281a00c004001c00d4052019)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb860880b1c00960003000b817ac005e05e103d3810ac10de0853096681fd40ff207f70405817bc07c603e102e980eec078a0fdb00a381f8c026600eb04e2807d40d72113d08a44051e04b2027b014980a54159601c700cd805ec00160cf88075c0b1c0f4e026900998271401d605010370844f40d7501338001809640f4e07f903fb8040c02d60acb00ae8066c02ea064b069f82d04003500eb81638000c04b207a7039d803ac0336015b00b58059402da01eb007d8331c019a00c700e28309402f20469000d81dbc0e9a0e8f045b844f41ee500eb8723844f40d5d004b800b817840856086f042984b340fea080b002581bc40dd2050101e0810c4130a03e70234811bc0ba600b78222834020097002f03d38005c259a02c706088012c04b610b5038c801d421e2119f005b809dc051611a4805bc005c10de004b012d842d40f4e07190966800bc182200750163843c4233e06b3042e8214c15ce071b0280810ac101605e10552817e40ff605f50134849c406e2113d06fe811bc06160d1f07df83a64085a04350230837fc1bb5007583fb8193c0ff20d3d05a0836c4058e05e103d3810ac10de08530405817bc07c603e102e980eec0e02003d09748455c0352113f03b28063c03da0a4d00a3804cc03ad004b860880b1c005e001702fc81e9c085612cd03fc8012c04ea028b014c8464c138a00fb028082e3401a210f5016880f04191a0e2b0026c179c1d05004b860880b1c0bc207a70215821bc10a607f903fb8202c0bde0cef01f081c641a7a064f01dd82d040e02003d08ab81b64227e026905bb400f61b62113d096e81acc10ae0d5b001dc1d8c0d8d002f800b817840bf207a70215821bc259a07fb040581a7c0dd6071f039082a94058e0c1102808006404b2002f023c811bc04ea003f068f80a6423ba0fbf0768800e608c204f68017c4b340d3e001900018005c0bd602590390814040dd602c70215821bc101605e1055281e9c0ff603e101dd80f141012070300cd8456c02b606b500b5807ac0526085d08ee8331c04f6033500e2817d41ec90019800b8178410de12cd040584bc40e2a05ef04c24005e259a080b000b8214400321077038e800ec04b2002f03a7800e4008a0261001e821c40a0e08670026801d405f2004b013c84adc050206b7067d8204c06fe04890573812b40d95004b84338141c10e2071d013081d3c10a2047704a482f5411360c41035b8122c0e0a07b7000e81d7c037a004b005b8018400b604a901c180dbc076206dd0009803ac015d01bd83a781c7419fa074303a381d2c0e1e01bd011682dd418ed007584338141c10e207bd015d830cc05020283003a811dc129201fd044d81adc1882048b075a401d620ee074f095b837040d6d004d84338141c10e2071d0130841dc10a2080b01ba811d4053e0a8901d682e44070606b703db80074009a04b106208122c0e0a00e306dc80b4c00ea02fb04228384c071e0395036580df619ba0b2a8026c09840e9e01fd015b82ebc0c2a0605015a80a04120e004d01a7c33f40e1d029f84338141c0c1602bb0258831041866048b024481c1405060157875581ada00730019083b800bc0e9e003b012c84b340e3a001704288202c0006000b001c800f40a0e0157015180a7c189e027f01408006c0eee0ed4814fc21440e3a026102838055c05f20867043881d3c08ee020104a48226c188206b7024581c140f6e001d007180dbc053e06dd06198009c1f9100e3800e8219c0a0e00e301d640a7e0e3a000b03a78202c06de02f1036e8311c07c60027014f80484211e004a817cc07f40f7e0baf014083b520547026103d280aec03760285813f830ca02af08670283821c410a2037502d58167c08ea03ad05c8812c4188206b7024581c14003a00e382548028e01460f5e801ec09840e4601fd03df80adc175e0b35058280a640d960a8705b18055a0073003b0001800bc04b212cd000c81c7420ee0017042881c940a06003d04388219c0072028507e383a7c0dba026901518038c15fa0ed48151c07f40bda107a8142c140c20ee085103fa8172c0f4a01bb00278038c090a00ef857d81ada01c70329084480286004a06ca801cc219c10e207250281841dc0e9e085103fa80dd40b56059f02cc811d4151203ad065682f4c1e7e0b3901c181b2c0072070f03b180094023608ac801ec140c0006107703a7809640e3a08510391807f40f7e003d08e883b54076a00a1083d8472423d60ec6801ec1efc03fa050303a78214410c6037502cf82a24075a0d8106568167406fe06dd036581adc04d20ff10451400be007602590966800640e3a1077000b82144101606a1043180dd4007a08710283811d41b9a09d105aa81da405fe06b700178407c14b6030b018982a240d9607b9002280984178200e3066e8029615c6027a8022c425c0e49002f800c81a841016001701ba800f416aa02ff035b80c141b9a07690431811d41cb209d10283821c400760259096681c7420ee085100018011404c200e9054482324069a0f5f03658029401de07af00178070619ba006a8074c0aec0196009f8743809ea008b06a1040580dd416aa0303040483734103e09d1023a8218c10a212cd03928027c008a0a8905ca816540bc601c106d64027e08ea080b02e58479a007b0017000c81a8406ea0863001d80964259a071d083b8214410160723001e8027c04c202b7013d80ad401d20a8900dc82cd40d96038f01c580e5c0736039908268241c02ad01b981ba82144101601ff08c78296c100a058a8074c09840e4602b7013d80a64050a0851040581f0401d20b05059a8229424d10157861381c3a01d307c1015b81a8406ea0863083b8202c03fe118f01988420c061603130365802ee01c600b183b1823e2013f10870392400f600320723000b81a8406ea0863001d809640ff2067103fb8194c145e12cd038e8281c0df20689083b821440fea07fb04058000c0e9a000b001e81c9404c202b7013d80ad404fe0285014a8006c0ed607a503cc81e7c1512007f0697803a4013d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x86f042981fd41016086505e58327c17a6080302e9822141066040b0680400be002e05e103d3810ac10de080b00178012c0d2a0e0d0163803ac04b212a70001806ec02ca027f0556817bc07c203bb01e28477c0d3100eb82f0810ac10de080b034e80f04216a098501f3812f40bde0aa08025c00bc002e05e103d3810ac10de073b04058012c0bd600030075831e40dde0c1b03a68002c0036027f0556817bc07c203bb091d81b9201d7004b00018005c0bd60259001781e9c0856085301638304401d6027508dc80a2c04fe0293014b80a640a0209c5007d80344019a00c700ba8299c047209b080bac0b1c0f4e086f039d8397c1cc2065b033c819040d5a019b00af8331c02a601730612824fc12e5) (ReplayFast.packedGroup 0 0xbac179c1a0d004b82f9817840856))))
def a10 : List (Nat × Nat) := [(11,0x3f41f00e0064826410a07902c0140070035), (12,0x7e83e01920c0054826410a07903081600ac05402800e006a019), (23,0x7e83e01e00c9060026410a07e03c81840b005001c00d4050019), (28,0x10007f83e81dc0e106e82f80fc061), (29,0xd4057015001e007), (30,0x7403601a80d0064830016e0a9044021410007903881a40a8050026810407003501800a0040008), (34,0xfd07c038018209903f01e40c005802800e006a018), (37,0x1fa0f107083581920a904c82140c2019), (38,0x1fe0fd07d83841ac0d304c82480c2019), (58,0x3e01c20d606a03241800a904c82140f207103481840b005702a014008203801a80c0050019), (79,0x7c02d010007903b01d00b003c01c00d4048014), (80,0x1c00ae03000a404e007), (81,0x12d07e830417a07401c00d4048014), (82,0x1f00ae04001e40ec074037016007c03801800bc04c00e), (88,0x12e05701fc0e203e01800bc04c007), (91,0x7f83981c20df06b031c10c046), (93,0x12e05701fc0e204101800bc04c007), (113,0x3f41e20c105c02b0140074036013408003801a80b4052014), (116,0xf805a01fc0f207603a016008203801a80b4048014), (117,0x7e83e01e00e106482a01320850308150050019), (119,0x12807002b015006803000d4052019), (153,0x2820d406602140f207703081600ae05502200e006a019), (163,0x7c03841ac0d4066024811408604001e40ec06102c015c0aa04602200e006a019), (171,0x12c07002b00d8060026810406a029), (186,0xf207083681ac0d304c82480c2019), (220,0xd6064830417e0a904c82140f207103480a0030007), (224,0x12e08003c41d00d005802b80fe03e01800bc04c00e), (322,0x8c83e010007903b01d00b0029), (337,0x1f00a804281fc0f207402c015c0820380148064028007), (423,0x78838018206002700a404e007), (446,0x12e08003c41d00d005802b80fe03e01800bc052007)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7984218218c066e050b03fc81fdc14fa0363082980edc06f2004b8538830d20057001901ba8218c002e086f042984b340fea07f903fb81fec101607a702e3817e40b6a05e100258231c15120ccd01c1816ec038e039d023c800ac04b20003007a80ae4189e02b5014380a24052e02990564802640f56030503c0816bc066e05930172806ac04c2089701548075c0fda05f703ec81f340fe6029b014e801e40b720b368172c1c7c0d6a0a8f056381b240e06034d056c403d6000607a70390839fc0e4e074d000580b0c2389002b800b800640bc2039d023c84b34005605c700e38214c06ea08630544816ec199a004b03d3821bc101600f5015c81c640e2a06b300d5809840f7608d7059a80b94043e06c7040f82cbc0e15039d8215821bc101612db0834400ae0bc205c701ba8218c0a16042b04378214c0fea07f903fb8202c07820431001580f9c08d2046f02e982d341a0100f5800b800640b8e01c709668012c0e360727007a80b0c0b9101c7843180dd4118e038102858214c12760a89043781fe40fee039d0817826ba00330017096680064038e0695034f80b1c05f20259020d848bc084601ab0130826d4198d0423800b80064038e02f9020d848bc0a0a07f9032c81fdc0c7e0a2f034a80b1c0f5212cd034f819dc0856086f042981fec1e6e06a5090d8108c122e0a77014580a5c01f60cc7072b80334018e0c2500d2810d41ad10423817c809640d2a02c703d4810ac10de0853040580f84213e08070721835ec04f6061d014584a9421ad041b800b80064038e02f9012c81fe40cb207f7031f828bc0d2a02c703d484b340d3e067702158214c0ff6080b06098106c035602610923809ec0d26028b014b822c4174a00fb006c8331c059a00e500668064c1ad1041b88ba81a9205f3042b04298202c0d3a02d1085a812fc1af501c7800c8005c0856086f042984b340e76080b017c80964038e0475020d80ae4084606eb063c8478403560261013d80a3c052e01d703b881dcc08720635084f844740da10439823a821940a0a0c41063981b9409161201009b4108e259a0017000c8071c083602b9023a80be404b2080b03d48108c03560261013d80a2c052e09c506638251c03360901091882e84227a1247036a4108e0f5202b9023a80964002e042b04378214c259a080b0211818d40f821213084f81b6a084712fb03d4811d410ca0505062084a940e0606b503af848041ce209c4820dc11d410ca042b04378214c0ff2080b079b82f2c213e080704018202411b60833045782f141086058902ba83fa417a6109303904071e05f20259000c8005c10de085309668202c075a02b900e381bac0dde01ab0130809ec052a0297014c8106c22f60b3500eb81afc11960777056881b9c21da0b2e820dc1cec18f206eb0215821bc10a6080b023c807ec07c6109f009084432038f0019017c80eb405720259000b810ac10de085309668202c0f520c1109238071c14ee028b04eb82714045a06db036483f340d69022d815c830440f520a770145803ec019a0297012c806ac198e019300cd808b2083306db089e81ad2038f0c11012c81ea4248e02b90405811e4038e01ab0130809ec0516029705d2803ec01b20cc70072803340326019b087c807ec213e03e1020bc0eec0da901c7823c81c7c0db601fb00e340ed610de080b0318833ba075b00170215821bc10a612cd079b845d40e4e12d9016181ea425be109f023c8465205f30019000b810ac10de085309668202c005e02b9017c811d4071606e903d480e7c0c6a07c101f18427c25d2062d092640e7e1b6206e9043281414188212a5063981c040d66048b04e281ee4020e09c9018282f8c2541038b8282810ac10de085303fa81fe4101602d10218837d419e208db02348160c117102f9800c800bc0572001704378202c05f2026101c5809dc0532039b08af81ba20737002f015c80be404c20277014c80a2c24ba0017042981ea41822127504e2803ec24e200d106fa843d20717001704378202c08f2038b01ccc1bbc0dd2039780fd833ba071702f9000c800bc002e08530966830440716071905c6842d41bea00cb012d84aac0dbd038b823c810ac10de08530405807ec130a03e3084f836c425d20121092640be6002e042b043784b341016071f038a84bc4078201ff80ff807ec07c1002f800b810ac10de0853096681fe410160f3700178219408ea0bcb06788427c100e0803038a836c40db208db041980a7e00260bc48017c3cdc002e086f042984b3410161175039384b640e3602c303d4826141bea047908c98368a00330017096681e9c005e02b9000c838340d3e0261007580964000608ef013d403ae0bc2042b04378214c0fea07f9040581a7401d602d101e0810c4130a0c8d028282e5c07ce046d02f3811a41a0e05d3001fc110c1a010019801780ae40f4e0017043784b3400960019012c800fc03560261013d80a5c053201d700c98066c033a0147023c808b422f612448116c0ae404c2027b014c80a5c05160c1105d28271401f600d900728034421f20b0508b284632028f05eb02f0810ac10de07f503fc81fdc101603e301f08174c077603c500a3400fe0032025909668005c0096002f015c817840f4e042b04378202c0dd6071f06088491c0db601c7023c8313c007e029904e2803ec22d2097680e3c1bac07c2113d01dd80f140d6a0703003ac066c22b50019801780ae4002e042b096681cec003201ab0130801d4216e0c790374809ec001602d101e083234052a017f82f3805fa00eb002f000c80984035612cd000b8012c0bf602b903d38304400ea0a8d09228318c05160299091b82e94138a00fb0568825dc047605bb00688299c0be20e5f0353806f615ca0179842b826ea00eb0c1102f0821bc101605ef0677801d40e31002f83d38005c085612cd0405800bc00960695070681a7c0d4a02c700bc80964254e00030917806ec02ca01d9013f8057c22b20cc680bcc012c0a0a042b042981fe40d3a0175816880f0408620c8d04dc82e5c02e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x109f01f181a4c05370121075f4071e0d46086f04a38066c0d3203bb05a4838f407c2068f0533835fc196500eb843781884198e122f00cd81a8c0d3207c101dd8397407c20629063e4026620e206a4803cc10ac10de0853040580b4408620df5046d81fbc08d100478966800ac0d3e0e0d000b81e9c01d602590001806ec04fe09dd09668005c005600eb000c8171c00f205f30023401e6005606a503d383834259a069f000b803ac000601bb013f817ac04b2001902e38142c10a606a307ac80b0c04f6106b0721836041d8e0823086e840d200570017000c8142c0856086f042984b340ff207f703fd8202c10c60375001580bcc118607ff040280b3419d603370421801e4178a111502bf824ec1c21) (ReplayFast.packedGroup 0 0x14ec1a7c1c1a042b04378214c1016))))
def a11 : List (Nat × Nat) := [(12,0xfd07c032418009904281e40c205802800e006a028), (21,0xfd07c032415209904281e40c205802800e006a028), (23,0x7e83e01920c0054826410a07e03c81840b005402800e006a018), (31,0x7303841be0db06b031c10c046), (35,0xfd07c032413208503c81840b005001c00d4050019), (37,0x8003f41c20d8068033c1740a004f027012408a), (58,0x1980c004001c40c2055028013408804101c00d405a020), (60,0x2000fd07083581aa0c904c82140ae018), (76,0x1fa0f806082a013207e03c81840b005001c00d4050018), (117,0x5c02c00fd07083601920c1054022010a08003c81840bc05802a8140082028), (122,0xfe07c03c01ac0a2049022810c07e03c81a00c205802a80e006a019), (163,0xf807403841ac0c904c821410007903b01840b005702a80e006a019), (186,0x8003fc1fa0f107083601ac0d5064828013209204281840a8019), (188,0x3b817c0b705782a411c02e), (191,0xab03841ac0d304c81d80c205e02c015c032016), (222,0xee05f02dc15e0ac054813805c02c), (227,0x17007e83c01d00e106c032415008804281fc0f206102e81540a0028), (255,0x6c03401920c404401e40e2069), (278,0x1fa0f807803241800a904281fc0f206803081600ae0550280104070035), (333,0x15606b031c0f205e02c015c06e007), (334,0x2ac0e807083581920a804c82140f205e02c0120050018), (335,0x6b02d812e092047815c06e007), (380,0x7e83e01c20c906002a013208502a00e0050018), (453,0x3f41e20e807083581aa0c904c82140c2018), (459,0x1d00d5068032413208804281e40e2069), (460,0x7803a01a00c9060026411008503c81a40a8040), (461,0x1fa0f807803241800a904c82140f206803081600a805002080e006a018), (462,0xe807083241820a904c8214090028), (463,0xfd07c03c41d00e106a030015208804282000fe07903801600a805001c00d4050020), (470,0xfd07c03c01920c0054826410a07e03c81840b005502800e006a018), (474,0x7403841aa0c904c82140c2055), (523,0x1920c505b0214098036), (524,0xe806b02a411008502b00d8058028), (540,0xa603f41e20e106c03241800a904402140e005c02a814008000c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b900ba825f40532022d063c81bbc0e9e0df305b1841b424ae06be8116c0ae412fa0299014b80a2c04b2086f03d48271413ae0ba5007d8036401ca00cd00bf806ac198e094700c98066c21f20937076482d8c14ce0ae908678398202ff071f035a81b2416c60813042a82cbc0e1901758100807f41eb6071f084f84522028f0033001780064002e042b042984b34101601470282805fc0f5202c703de805d40c320757010083cdc1af60d4d017784944132607ff040281acc051611d9030f803ea02ff06eb003c81ba202eb00170429821bc085600190017800cc028e050500ba84b340fea07f903fb8202c0f5202c703de849440e2a0d3d06d88193c20220b4304588427c23ae0d4d03ff82014100e046d04308476407ce03870090803ec1a0201050597833ec0d8d0175823b825240692109f035981ba4207e06d903db8032c0f5202c70082829d2028f002f000c8005c10de0c13002380ae401560147085b81ba40696027480a3c00cc008e02b9000b821bc0032002f0055849741826042b042984b340ff207f7040581ea424a21011038a834f40c9e08b1013082d0c0ffe0277059a8475c053206c705b1848e20157080b0100807f41eb6029c8023c00cc005e00170215821bc1e6e12d9087081ea4058e11968019c00bc00320017096681cec0f4e05b500238000c006600ab00a3805d4189e06eb0477831e2028f02b902828000c04b205b503d3821bc0bde094900a381bac1f6e06b480a3c0ae404c201468055c17cc000605b503d3821bc0e7600ab00ba81bac18f206f100dd8013c23c50175800180964237e07a7016381ef41f6e0a7704ac80a2c04fe028105d2803ec0036004303ca80344019a00c703a380084116e0133840984762015700030405810ac254e025902f081e9c10de073b02f780f84078a00ab0375831e423c201bb00b282b2a0157080b02f0821bc085605ef01f080f140776050504a48000c254e025902da81e9c058e07bd07db81ad40d76090100a380ca415960133035380594174a00fb00708035c037600cd045b400ce008e00030405800bc002e042b095380964237e07a7000c84b340e760c130044802ac05720c4f04ac80a2c04fe0297014c836640f5a059306728006c0e8e0c7906ee8491c13ae0ba5007d80364047600e5006680a94043601d700198064c14b100ab89668005c0032002f00238202c085612a700448304c0006025908df81e9c0e7611c7085c80b1c12fa09590145809fc05320d9903d68164c174a0ce5000d81d1c01560ddd0116808ec0dee00670610402260006025902f081e9c0856086f0405817bc03fa03e1038f83774077603c500dd81c1c02ca11de8023c00bc00320017021584b340e760047015c805d4075a02ef00d580984151a02950044831e40dd2000b016880f0402fe0c8c8044c0ae4151a0281057d80a2c237e07a7040581ef4174a00fb006c8010c01ca00cd004580224004202a306d884854116d02ef800c84b340dd607bd017740eb60a0a02b902f081e9c0856086f0405817bc1292034901f181ba40e2a0db103598174c03560261000580e6e138a02e580c5805ea02eb0047015c8005c0bc2002f000c810ac10de0c1300ba80b94151a028101cd849ec0dd1039b88df80ae4151a0281002180a2c035607a706a58353403ae0ba5007d803640f2600e500458022405460db10931822da05cb05e104378202c0bde01fd014ec33bc0e310175802380ae4002e05e103d3800bc0032042b043784b340dd6071f038a807f421b211cb0048c204c133d0047800b810ac10a612cd03fc8011c0a0a0091016381ba402ea06f08048c005c008e05f300178006410de073b017280244216e0c79091081bc201230017000c800bc008e02e502f980a74237e05e102fc81e9c10de07f503fc81fdc0ff6080b03de8352c01220ba5007d816ec0132027f01408010c011201bb06d8839fc0c5e09848172c17cc0a0a07a70437817bc12920349037481acc0cd6010504e240a76005e0019096681bac0e2a07bd01a4812d2008f002f08df8005c0bc207a7000c810ac10de080b08e38011c045a071901e0842d4130a03e7025e808141541022d801780064002e11bf03d3810ac238e10b901638304c03fa0d4b004882e9401f611dd00638026404fe0281014c82a5416a20043011d8164c00ce07e70044806ec00360bad0019804ae001200f7807b803c2013311bf085e809d40116008d002180136009e01ba8023c00bc00320017085c80b1c0a020c1302fc81e9c085612cd03fc81c7c0e2a01fd016880f0408620c8d002683efa005f0019000b810ac10de0853096681fd40ff207f703fd8202c0b4e06110888815e4005e050b043180dd40c120a89049d80bcc108a0a7103ff80b6c08d20ceb058782d341b59002f89668005c003205a70308844440af2002b0215821bc10a6073b040584404005e02b90023825f405160295014c80264035602610116805ec18f206ef03068046c166a03e7037381afc119600eb840182cba013306eb038f81ea40f7a116a8023c0064002e06110429821bc0b4e042b0966844440af2002b0880843a4073606e88017c4b34002e001902d38184422220579001580eb4005d002b8215821bc10a607f904058219408ea0bcb084f8200c178a0832800cc005c0856086f042984b340ff207f703fd8202c0032050b0015819641c1a063f034f828bc008e0079034e80964013202b900d58098404f60289014a80a5c053200eb00958219c245e01d703d181e74251e0a19014e80dbc11620a89049d8230c161e07ff0422824c414e20ceb049c8414a053b069f033b81a4c00260c85003f8339a025702b9034f8098404f60299014b806ac10a6080b0351804ac122e029d034c80eec16920433071e81a3c0f760c7c814ec1a8c05720a8f03488066c158e01d7034781ddc102610a100e3c2b440d35012b835180ae40d3e0261013d80a64052e02950146806ac1c1a042b04378202c038e01d703b981ddc053a0d7f008b804ac160a010f053383b740d31) (ReplayFast.packedGroup 3 0x2b3085309668202c0f5202c703de8024c12fa028b014080a5c174a00fb04e280344019a00c7008381aec0d6a064104808476c03ae0c2500d281614116d010784098122410c211d905ee820141af50093800c81ef4058e07a9000b8011c0a0a080b0017810ac028e12a7012c800cc10de0853096681fd40ff2047700fc807cc129203e1084f8201c0776080301e2843141af6057d05e280b6c10660847042d811a41aa209470083805ac03c6028b00eb8056c177e027b03be8024c0fa6061b03f881f6c02e20d6707238272402b2068700bac0834121900478405800bc002e042b00a384a9c04b20033000c821bc10a612cd039d8304c008e))
def a12 : List (Nat × Nat) := [(12,0x7e83e019209904281e40c205802800e006a028), (21,0x3c41c20d606482a41320970428120030016), (23,0x7e83e01920a904c82140f206102c0140070035), (25,0xfd07c032418009904281e40c205802800e006a019), (35,0xfd07c03c01920c004c82140f206102c0140070035), (38,0x2520a804281600ae0380100064028007), (68,0xf007083581a80c9054026410a07903481840b005501c00d4052019), (72,0x17007e83c01ac0d5064823410a08003401580a0041), (73,0x3f41f00c9060026410a07903481840b00500240104070035), (76,0x17807e83e01c20c9054026410a08003c81a00b005702080f407003501800a4040019), (85,0x1e00d006482a013208503c81a40a8029), (117,0x67832418a0b00578280110085), (123,0x9382f80fc03f01d00d805c01e), (131,0x3f41f00f106c03001780ad054028013208804280e0058018), (149,0x24e0be03f015c07e03a01b00b8032017), (153,0x3f41e20bc056829010a02c), (163,0xfd07c032418009904281e40c205802a0140070035), (172,0x8003f41f00f107083601a00c906002a013208503f01e40c205802a814009004101c00d4052018), (186,0x15303901b40cc064026810805a022), (191,0x2e00f006b032414008804281fc0f205601800b8058029), (227,0x2e00f006702a00fe07903881a0060028), (370,0xa083580ec05e02c015c08c016), (461,0x1ac0c004001d80bc05802b811808203801a80b4040016)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9815c8219c009a085303fc81fdc101600a9006981c541a7a0db1032780984168602770140826dc19f606b3036380eb410260c2708284034e10ce050b0215821bc10a607f903fb81fec101602d101e0810c4216a0c8d00ac80e2c172e08db0234812f410ee046d0683834e4108e0951031d818f41a4d00a9815c8219c009a050b02158214c0ff207f704058171c0c5607bd004b81c541a7a0db103278489c0356026105a180dbc1162027701168230c059a0281012d80b54136e0dc1095f84a1414e100978285810ac10de085303fc80b4407820431064682e5c08d2062500a340226259a0017000c8011c0066086700268142c005e086f042981fd40ff207f703fd80b1c1b5200d30161807340112025900548025c20e20e7f032b819d404660a2f00f08074a011302c700238005c0066050b000c810ac10de12cd00448066402b2007880ccc142c10a607f903fb81c6c13861051024a8111408d2042d07594034e058e12cd000b80064008e00330433801340a16002f042981fd40ff207f703fd8034c04b2097d013f80a04042e01cb0838839fc0332023303a7841b40d7501cb812c8219c0fea07f903fb81fec0f4e11bf00018254c23fa0afb000d8270c1fce01cb069580dfc16f9021783908425c138611bf07744034e058e0047000b800cc0a16002f000c84b34011200d30838801e40e3500d38433801340a16085302fc805640be6071b010b8270c08e21011006980dee0f6e06b28163c4b34002e00190023800cc10ce004d00178171c20e211fa8044c005c0066050b096681c540e420159084b401360856086f042981fd40ff2080b023b8080417aa03e101f182214100e080304198102c1a0205d3084f8236c0b020bc48023c00cc005e0019000b8214c259a080b002380224058e0259002680ae404ea0281014a80a640696037b06ee81d3c19f6106d036680eb40d7206df040983fbc184e071081bdc0134101612cd000b8214c00320089015c80b1c04b20275014c80d2c04c201ab014b80a04008e0033001781fd40ff207f703df82c14151e0a67011680dec158e017f067c40dee075a126101bd81dcc03ad03ad82858214c06de0ccd058781a9a06f70043001082a541dd61261077b8075c0f46079d0948408b604ea029503a7808b20697071f007a81efc04720ac7053381c0c02ff0433071e40136009a02c7012c80224008e001700198142c005e0019096681fd40ff207f703fd841c406be0721073f80b0c00f2074f083c841b406de0f348026c0b1c04b20089001780064002e0853096681fd40ff207f7040581e9c237e0003002680ae4189e106d013f80a5c053200f500d5806ec03ae0ddd04a38066c0f7e0a810582403d60e3e07bf0547805fa009b02c7000181e9c01120047000b800cc0a16002f042984b340fea07f903fb81fec01ea0f5901a580b0c0e3e0ddd002683b9a0697002f000b8214c0066004703fd81fdc0ff207f5096680224058e00f507ac817ac000611bf03d3809640a160019043782ab412b2027f01408006c1dce074701a583b1c1b020823081340d2e259a00190017800cc008e008901638005c0bd607fb03fb81fe40fea00f508df8096420da034b042983d6412b207a7000182ab404fe001b03a38142c05020ee7014c808e4052e100502f083bac1ff20fea81a5c401c239206b48163c0224008e001700198142c005e00190215821bc10a612cd03fa81fe4101602c7016880f0408620c8d00ac82e5c11b608b10234821dc1a0e084702c380b6a058f071506d881c64058602c7083c8098406de0b350177c2c3c0d8d02c7838c81efc05860db1038d83ff406de11c9076383604195a0823081481b1c1bbe02430152c363c0e1501598215821bc10a607f9016880f0408620c8d05cb811a40bce0147843b8341a01130033001780064002e042b04378214c259a080b0100807f41eb600ab038f83774076a03e3012c802240242035f084f80ae403560261036f830cc01270295075f4011e002e00330285800bc0032042b04378214c259a080b02e38185c0f5202c703de8011c01260259053b80a5c0532014700ac806ac04c201d704a38066c08d2029d040280b4c0bca02a3800e803a2053b042b04298202c11b601f9845881fba02b302c7053b80a64052e07bd038f83b24151e0a6700bf82b1c1cba070280a3c0b1c259a0017000c800bc006600470049829dc05020627012c8171c0856085303fa81fe40fee07fb0405841c406be0e7f0764841e40e9e0a670458841b41e1e080505374024e259a0017000c800bc0066004703de80b1c0b8e050b02158214c0ff207f704058024c028e0261003c809dc1a7a064f038c840440502029905a1822c4136e02390815820141c49014783de80b1c259a071f038a811ec237a0b6303864024e259a0017000c800bc0066004703de80b1c0b8e08530838828e40e35004783108171c0856086f04298202c0c5201fd00558427c04b2100c8019c00bc003200170215821bc10a612cd039d800cc028e025900238141402b202b9004981bac18f211e100d5809840e9e0c33014080a54052e01d703bb807e4045b02e904ac407e60e760c7903a7811dc04020949084f81aac18b206d08049c05640572004700a3800cc005e0019000b810ac10a612cd040581ea40f7a0093053b80a2c052e00fb04e280344020e06b50480807ce03560cc68049c00640402009280acc011c028e02590019800bc003200170215821bc10a612cd03fa81cec10160f3700ac81bac18f206f100f9807e4058611e301408052c04f2060f0135809a40da208b1084f8201c059a046d01f3842fc034101f9839d831e40e9e0505012c810ac10de085303fc81fdc1016106d04be81aac0502086100838380c15ce037b035f8206418c20a7104dc407ce0e760c7903a781bc40a0a042b04378214c0fea080b023b8252403fa032901f08427c07c606ab07dd81afc100e10c5009080074004a076306bd815f41fb10159801983cdc002e004702828051c005e00190215821bc02b1) (ReplayFast.packedGroup 3 0x666005e003300238219c009a0089015c802a412fa028b014080a5c25f600d3037b819440d0e066f012c8142c0856086f042981fe40fee073b03fd8056416360a2d00cc81dcc0eea01d7080280714036a01a70234810b4142609ff04fd8344416120b5f03c783e520333086706ca841b41336081301bf8122415ce0ad50364405660e9e002706e383652028f086703d3846fc12860d9503868204c1b660a9d061383d2201a706f7032881a1c0cde050b0215821bc10a607f903fb81fec101605c703d48331c200a01c500d3811a4085a0a1304ff827ec1a2209f704f881cac143e00d3055e81b6c11860b0709644034e0f7a07f903fb81cec197a00df058d82ccc16dd))
def a13 : List (Nat × Nat) := [(25,0x7e83e01920c004c82140f206102c0140070035), (35,0x7e83e01e00c904c82140f206102c0140070035), (38,0x7e83c41c20d606482c013208503c81a40c2029), (68,0x7e83e019209904281f80f206102c0140070035), (73,0x17906b01e40bc05802b811806e007), (75,0x3f41c20d606a832418209904281840a8041), (84,0x1fa0f807883841ac0c906082a013208503f81e40c205802a00e006a029), (105,0xb005002500fd07083581920c105802a013208504001fc0d006102e01600ac05002080e006a029), (122,0x5c01e00d6064828011008504001fc0f206802b0140058029), (163,0x16009403f41e20e106b03241820a8050022010a07f03c81a00c205c02c01580a004001c00d4052019), (172,0x2500fd07883581820a804281a00ac03801b80d4052007), (191,0x3f41d80e1066832410a04c), (204,0x7e83e01c20d6064826410a07903081600ac05001c00dc06a029), (249,0x16004001fc0c205c02c015c0a0041), (252,0x37c1b00d6050026412e09404402140ae018), (278,0x3e01ac0a804001e40ec07403401780b005701c00c0052007), (334,0xe106f835819209904a02140ae018), (337,0xf805a01fc0f207603a016008203801a80b4052014), (338,0x2e00f006a033810007103401500a002f), (375,0x10006a03041700b7050015008002e), (421,0xb803f41e00e106b032414008804282000fe07903401580a0029), (445,0xd40560150062029), (470,0x7e83841820b704c810005c02c)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4b038083a240d660813042e80bfc15ce0c07082940b66003200170437842d41d260be102808464a03c30031001980064002e12cd016381e9403c212488163c10ac10de0853040583cdc130a03e1038d8201c0a02029d02324078618220031001980064002e042b04378214c259a07f50405827640f4a01c506d881c6c0a020f0902328118c07c203e30222810cc10120121068081c0411120e89019a821740d6501c58215821bc10a607f9040580b440782043106468071419dd0031801980064002e042b04378214c259a080b0018838340d2a06a307ad835fc058a098501f081a74100e03c5012c8078404c2027b013f80a4c043e01d7014e808ce0a020c2e80f0c1a741c1a0019000b84b340d4a050108708034e03ae0165010f400c600660019000b810ac10de085309668202c08f200d300f0800c40a1a020702328118c0dde0ddd021b810cc182202bb038381c9c089a04450388805741e6e01d3867b80a7202bb011b03b281e940e9a1203010f400c601a60259023c800cc003200170215821bc10a612cd039d8202c00620c790377807ec07c203e3040380eec078a012100ae81bc4185e026100e180a7404f6000b04d2405760dca073b063c807840856086f04298202c0a02046502318075c089a043700b6806441d7e0af308d5400c604b2047902158214c10160c1100e98098402ba027b06ee80a2c04fe0289014a80364043e0031035c8032c138a12ab03cd81e840dbe10f9045580b6400fd003186ee8217405fe113d019a81b7c0062001305c54087e000607a50972407860856086f04298202c05a2043106778119c0bba029c80aec096404c2027b014580364052a0293023c810ac10de08530405807ec130a03e1040380f1403ae050106178070c053a000303d282b2c02ba1213007d8275c01fa07d703c181f4c019a00e504e2811e403f603e1040181cec03c2113d096e8085e10ae06a680f0c191c0cfa06a9035e825cc10ba0b2f057781b5a03af02590215821bc10a60465023180a74086e0aca80e9c304404b2047904058062c03f60f3703aa83774000607a500058072c003606df008180dc42231018b8215821bc10a607f503fc81fdc0ff6080b04c280f84100e03c500c58074c0a020c2f073f80a740016074d000181e9425dd01cb81348072a03a702590215821bc10a60465023180a74086e07a500e6c4ad41595018b8405821bc085603e1040480f141006080701f182614154a07f503fd8062c06e2113d05da80ccc0d76031101b180d940a020d1f027d83d94080e108a80c5c09640856086f042981fd40ff207f703fd8062c0a020c2f073f81b84053a074d01348000c0f4a01cb85bd82eb2031702590215821bc10a607f903fb8119408c6029d021b81e941596016b0149803ec04f600d10135809a41ace0e5f03708217415ce0e9d022282d2c180e0e988069c11e40032001704378062c01a6050d0103806661d26071880c5c202c073100d3800b8051c08f20033000c810ac10de0853096681fe410160c1100698062c03320719016880f0408620c8d0677837d4038b046705cb821dc0bb60d0680ccc11e40856086f042981fe40fee080b00fd8261407c2109f069e8193c077607a505a0800f40e01018b806580064002e042b042984b341016018b038c81b7c216a025b09554062e10de01fb04c280f8407c60db1036c80eec078a0121006f81c0412d2021303af8050403160a73055f83afa028f04790215821bc10a607f503fd8202c171a01fb04c280f8407c606b304018202410ba113d057382274066a088908da8468201a704790215821bc10a6080b00698051c0a02046507498118c0e3204370219807ec0e0203e1040380f14053a07a508ad4051e1016071b01cb81c9a01a704790215821bc10a6080b05c6807ec130a03e101f181c6c0d66080304048140410ba0ae7019a81194113a084b020480d1c20a50033800c8005c0856086f042984b341016069f037581c7c182202c500178096400660275014c808e414ce008903908279415a206c903868215c165e0813040a802a60d6a02130381402260e3e050104f18119408c6044b021981c0c158e004d888981ad2006712cd034f800bc04b206eb038f80b1418220019000b810ac10de08530405811e403f603e301f08201c077607030019830bc0e420ad30026810640db60213045884b740f4a0857044f81b22009b0721037580b1425560cb9006580ad40d6a1295042e82b9c043e0b108019c4b341016069f023c8005c10de042b038f807ec07c203bb038180f14100e098500fa807bc005e06eb0162830440032085302808119408c6044b0222810dc086a070d0019822c4227a07a508ad81ad200670259002381a1c0ff60cf304fc81cb413da0a21037b819440e3e066f03fa81fe40fee073b040581b6c006608db088a80b6c00230b1b000882bda008f07a10002803341b6d0033812c80b14159611ff012780a4c1ee20d610454400be259a06eb038f80b14003200170215821bc10a607f9040581c5405a203c10218842d41d260c8d057882e5c08ce025b0280821dc0d6a0d0703908032c255606db06fa84a040bb609c504c28092408f2099e800cc005c259a00190017800cc008e0867002680224057200a9012c825f4052e00d300d580984028e01cb083680664153a01c480e5c1fd40ff207f703b981d3c258e01d680ccc0064005e0033002384b34002e0867002680224057200a904be80a04052e00d300d58066404b2026100a38142c10de08530405841b4038a081301bf8333409120b9b06e082b9c07620341040281ddc10920869046d8401420b901c58433801341202067900eb81ddc0f46079d011684a42033307a708df82bec03ae090104a38066c1b82123105d04051e0fea07f903fb81ef4198e022d09634034e011202b909668005c0032004700198219c009a002f0054825f4052e0287014080a2c04b2042b04298202c25f600d306d48051c03320abd06668232405e606b501c183bb2033312cd000b806640031) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x223843783a4c066a050108dc40786003200170437807840a1a0e93037480b140e3101e18018800cc002e086f040580784216e06e905818457a03c30031001980064002e085309668202c182201e10130809dc05160299007380cd40e3209e5056881b1c0e16085705978204c102a06b3056381c0201cf0c11000c81e94249209c5007d8275c01fa0ad1011c808ec246a00d100738299c04460e5f035382b9402f206a880f0c00c400660019000b810ac10de0853096681fd4101601e1023780b640f4a0f37019a836c40e360501023280a74088a0807088181c2a066b042b04378214c05a20431014e8119a05b30019000b810ac10de085303fc81fdc249202d9038d8140408ca04630225811140866) (ReplayFast.packedGroup 0 0xe2e1596116301a0c0f1407cd))))
def a14 : List (Nat × Nat) := [(8,0x5be04f027012e09204500dc038017009002800c004), (12,0x3f41f00c904c82140f206102c0140070035), (23,0x3f41f00f0064830015209904281e40b005602a0140070035), (24,0x1fa0f8078032418009904281e40d205802800e006a028), (25,0x1fa0f8078032418009904281e40b005602800e006a028), (35,0x35013807402e01600aa04d022010406a01d), (38,0xfd07603681ac0a904f02140ac02c), (68,0x17007f83f41e00ec07083601ac0d0054828010a08003401800ac050), (84,0x1ac0cc05601c40da056), (105,0x8003f41c20d606a032413209404281e40c005802b815408804101c00d4032007), (115,0x1700a003f41f00f0064830015209904282000fe07903401600a805002080e006a019), (163,0x7e83c01c20c9054826410a0790348150058028), (174,0xd406701e40bc05c02c015c0aa050027813408203801a80c0032007), (197,0x3f41f00e807083581920c0054826410a08003f01e40c005802b815409004101c00d4060028), (204,0x10007e83c01c20d004c81c00c0054), (226,0x3f41d00e106b035419209904281800a8019), (229,0x7c02000f207402c015c0700370100064028008), (230,0x1a80c004001e40e805c02a811008203801a80b4040019), (233,0xe8070837c1b00d60680324132088042815c090018), (235,0xaa04001fa0e106b035019209904a02140f206002b8154088035), (240,0x3f41f00f0064830015209904281e40b005402800e006a028), (267,0xb105602a405c02c), (271,0x11802c015c0aa04101c00d4032007), (273,0x7e83e01e00e106b03541920c0054826410a07e03c81a00c005702a8140070035), (281,0x4041fa0f807083781b00d00600280100060), (355,0x7e83e01d00e106b032413208503f01e40c005802b815006a018), (364,0x3f41f00f0064830015209904282000fc07903401600a805002080e006a020), (410,0x1fa0e106b035419209904281800ae018), (416,0x6c03401920c60440214090045), (453,0x2a80f007303601ac0d406803381980c906002b011008604282000f207403881a00b805702a814009004101c00d4040019)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe7f038d81ffc100e074f012c80f9c07c2106d04ac8220c0d760025068b842840d9d0067800b8214c10de042b000c80b14046603a50018800cc005e0c1303fa81fe40fee073b03fd846fc0f4a0d4d004c809641d92000304be8256414ce01cb0145809fc05320d99021881eb401f600fd06728006c04760e7f006880334018e000900338278c088a044b08ed83c0c251200f1042084a2c1b2e09cc804cc1e94005e11bf016280e9400620033060980064002e086f0249810c404ea0099076d83d9a086307a508df80a2c04fe0281007d8265c0375009984378124c237e07a506a68276417c200990218803ec020b0105067d4124e0fea07f903fb81fec1b620e7f021dc14041d2504318437842d40e3606b303638140413960ee481d2c00c40066002f060980064002e042b04378214c259a07f903fb81c7c0e4202c502808432404660e930231846fc0f4a0445038a82d2c1a9a070d0764825f40d6a0a67014080a6410260aed04c18363c01cf08550364400be00620019000b810ac10de0853096681cec1016002f0375842dc18f206ef00fe81efc01ce02b70130808cc156a0b3500e180a54053206bf046582d8c074a06e7014e81ffc165d00e78018800bc0dde07bf00fe81cec18f20017085b84b340dd600190215821bc10a607f903fb81bc40a0209e3088b8119408c605a502228112c086a0433037382e8c0dca0765008d811ec0522026b013481b441bfe04fb02d480226117e023e8017c00c4003200170215821bc10a612cd0405802240576023300178098403860397013b80a5401ce029d0403810c4259a00170429821bc08560019004480aec0466002f007380a74059e02d3016681ffc066a003103de80984072e0277014580364053201c3039d8202c166a0b6304d48299c08760463028080e2c04b202a3021181e4408860667036281bcc0926125503cd81e841ced049383fc81cd40fee0733051781cdc0e7202bb006c81fec0d8a0a0b042b8495413fa083303cd81e841a26084b050c81174143a0485841f82a12071706c7063481c2a01cf0089015d800bc04c212cd000b800c410a6086f02158006404660397013b80a6404fe028b03de80e2c01cd03978215821bc1016020100fe808141bba0cef01f081c64100e0259014e830cc05b3027f010f400be011202bb00188005c10a612cd040581c7c005e01fd0111c25f40127029901a540226006207bd000c8005c0856086f04298022401260ddd039381404222e046507498118c0b4a00d3822281c64086e04330388805740e0d00938044800c4006607bd000c8005c0856086f042984b34101602c501198024c1e6e1117087480a740e360807012c825f407ce03e1014980a64110603968049c005c10a6086f021580064058a02330044800c4006607bd03a981e9405b2025904be83b2423720003095680a2c04fe0a6704f18112c01f600fd010f8006c222600cd006381e54116d00898018800cc003200170215821bc10a612cd038f800bc0e4202c504be83b2405320a670044400ce003200170215821bc259a080b0100807f4040a071f06ee81c9c19de03e102808445c0e32080701e28034a00630019000b810ac10de085309668202c0066003100498383418260695035180b14046601e101308070c04ee0b350145809fc052a02990348826a415a20a67034d8088c053a07ff085081a3c158e017f034c4088e0d2a0e0d03d28002c043e09c500bd81a740d1e01170931407860856086f042981a940a0210e10222811341d260463034d81a74086e043300ae81a6201270031001980064002e042b04378214c259a07f903fb81cec03c2025901118143408ca04630216810d408660093063c81bbc0dca02b7037881114089a044b05d181b9c221e0765008d80a4408f6026b013481b441bfe04fb011380514049a0ef5011f411ee04f20467814a82bba05230a6701098444c0d550093800b810ac0032086f04298088c0a1a04630219810dc1d26046500f0800c4006612cd060880b1405760ddd039381c1c088a044d03888046c02ba0f37088483be4012606de8111c078404b20031001980064002e042b04378214c259a073b040582ad4052a029901198088c18f206ef01488098403860a8f035f8232c074a029d03ff82014165e0bf1037383fb40da103a5800582bbc02f606e7008b811141a290291811181bbc0e760c79000b8214c10de042b000c808cc03c202590018800cc156a0299014a80a44259a07f903fb81bc40a0209e3022281134089604630373829c4086a0765008d8363c09a20145035f8443c044e03a501c3c40cc15dd0223800b8214c10de042b000c808cc03c202590018800cc156a0299014a809fc051612cd0405830440446026101c580a74038607ff04028201c070e043186ee810c408c301170220c048407cd043180bd83afc002a08ab036f40e1e18220ab5014c821bc10a6080b011c8279415a20a67021d80e1c158e093701fa810c2070f086f04298202c07320423042e8397c06860443041980e1c0d8a12ab01a381b5c06e20dfc821dc21bc085a0433021182b1c0d860431863481bfa08470399042e8444c0837084b0419408ce0466046481ccc1a9c18d206b081c5c03640f4a021f04e2803ec01fa0ddd00688033401ca02390877822da04470c1100f08096400620033055a80a6405260019000b810ac10de0853096681fd41016022301c583cdc0316046f01cb837740e4e0501023280a74088a0807088181c42072f042b04378214c0fea080b011c825e414ce0397028081104185e0e3f014e82b1c0ffe0807035d80f9c10ba0d170204820ca072f0a670215821bc10a607f5039d8202c08ca0463014e810b4086e0433040380b4c02be015b01f381e0c0fa6015503f083464088a0447038482b1c2335038b89668005c0032003300188078404460c11012c82ad405320293013f80a2c0856086f042981fd4101607a508dc8087c138a050104f1837741e0a04650231808e4031604450225810dc08660a6702378444c0715) (ReplayFast.packedGroup 3 0x22e24aa09fd042a828b40f360d13060382b9c10960b0c803dc1c2c1b6206c703a7842841c2d001f814082a5404fe028b03fc81fdc0e76080b08df81e9408620afb00218366419ca00fb007e82c6c0042001f004580344019a007b007280a84145a0f0309448204c067e0af9042a82fac0d8208a903ef83b3a013302bb042984b341016071f00fe80d2c0532097d05f0842d40e29006780178304c00620019000b810ac10de085301d28019c1bba072702808432408ca0e9302318113401a5006781d2800c40066002f060980064002e042b04378214c259a07f503fc81fdc0ff6080b0162808cc00ce0f37087080cd4053a))
def a15 : List (Nat × Nat) := [(15,0x2f20fd07603841920c0054026410a08003f81d80de06a03401980b0057028010407003501800b8052019), (23,0xfd07c03c01920c0054826410a07902c0140070035), (24,0xfd07c03c01920c004c82140f205802800e006a028), (25,0x3f41f00f0064826410a07e03c81a40b005002080e006a029), (51,0x1fa0f8078032418009904281f80f20580280104070035), (61,0x4a01a80c9054028011808804281a00a804e01c00d405c029), (68,0x7803380e206e03601a00bc050027811806000e), (69,0xd3c5690a003f41f00ec06f83601a00ce064830015e0ad052028814009c04c824811808804281fc0f2071034016009c04202080e006a0300160088030012), (73,0xbc83f41e00e106b032414008804282000fe07903401580a0029), (76,0x3f41f00f0070832413208503f81e40b0056028010406a029), (115,0xd605882b40ac02e), (130,0x50415006801c00bc052007), (240,0x7e83e01e00e106f832415009903f01e40c005802b814008203801a80c0050007), (273,0x3f41f00f007083581920a0044021410007f03c81a00b005602a814006a029), (281,0x1fa0f807083781b00d00600280100060), (328,0x1fa0da06002a413c08503881b409a040), (364,0x17902c015c0aa04101c00d4032007), (451,0x5582000ff07d03b81ac0be03f01e40bc05802b813c032007), (453,0xd406482a414008c044015009c02e), (459,0x1f00f0070837c1ac0c904c821410007903b01a40b005702080e006a029), (460,0xc905602a414008c044013805c02c), (525,0x37c1a00b0050027c118088), (529,0x1fa0ec06f83681a00c90548280118088042813805c02c), (536,0x5e41800a804282000d005802b810407003501800a4032007), (541,0x3fc1fa0e106a8340132060), (544,0xd8068032418808802b812008e007), (560,0x6c03401920c4044015c08e007), (563,0x17906b01d80bc05802b813c032007), (573,0xf806b01e40ec07403401780b005702780e0032007), (578,0xc985bd06d8288074022), (585,0xfd070834013208503f01800a8006)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80701f080f9c040a046d000e8482c088e0d16800ec202c1e6e086f02158214c0a0a0465014e8201c07c2046d010280f9c059e02d303ff8118c085a0c5703fa81fec1762044b06b98340421be00610752837fc158a04fb000e8032c04d60095009dc0a1c04f1005f84378141408c604370216811940ff207f708df81e9400be012f003181aec091208610573839a41096040d095c829c200c7086f02828118c0866043702168119418ae07f903fb82ec41696044d02258018c257600e48097c000c04b212b704db8013c02ce0b23000d4031e018e097c8031c1e94237e07bd010f8013c15f60b51095d81d2c0e8606af090181ac200bf000303d2846fc04b207bd04378141408c60433021b810b408ca0c5703fa81fe40fee073b03fd811dc0402094901f080f141596016b00b28059c02d2016d010f8006c19ca0e7f067c8002417620b4b022580ca4008e078f00728414c003a00cb03af8334c18920bbd002f82a5c1486013b03d68018c12e6012f052b4048e00aa0017000f800641d22042b04378214c0a0a04650231810dc0866008b00c5810b4259a07f503fc81fdc10160493038d81c0417620b4b02268112c0e1602a103b28046c042a0f37014e80b1c100e0122810ac1d7c0e9e07bd03d28002c149a09330724805ec04de0afa802ac0474002e001f000c83a440856086f04298141408ca0463021b810cc0116018b02168315c259a07f903fb81cec0ff6080b033781a1c19e60651037b81c840e2a070304fc82ec41696044b012c81cb40e1a04d104f68347414420209079b80044040a046d02388096c00c200550106c2c6c145a00f98545801ce143e072b04f8827dc1a2209fb04ff8284c0f0a0787049a401560ff2066f03fb81944145e07bd03fd81d3c00aa023e8030c141410260ea507534015600e6006103b281d3c0dee068703de81ad41d56001d006581d7c042a048b01068017c12660749007c81e6c0f4206c905958286400aa049901158287408fa0a2b0136c287c0e62072b05068099613e209ff04fb827ec1a21025b83de825f405160281011f81dcc1e5a09c500688041c0d690011834381fec19e609f90396827b4144207150328819bc0856086f042981fe40fee073b040580f84213e03c5086281b6c218e0047088a80042041312cd034381fec19e609f90396827b41442001702158006410a6072105d881c341d220715012c821bc0a0a04650225811340ff207f7023182d2c08660703037b819440cde043700c581ef4085a0c5703fa81cec101611bf03d28000c04b6020900278059c0502001b05658057c157203c5074b81fc407c203e70236848141a020b5b058d829540fd205d70516809b4000e0934812dc1c5404b20477010082524065203e1035a81b24078a025583af81d9c14860aca808fc2524065206b504f081b22023b0017000f800641d22042b04378214c0a0a04650231810dc0866008b00c58315c259a07f503fc81fdc0e7607fb0405807f4058a0265012a8096412fa0293006383cdc053a07ff040380b4c07c203e700ad8057c08da04710255812bc0fa2015504198102410961053068b8340414e20ba3086f80e84023e012105b28047409f6011106f381f741a4900c783de80a04152a0293013f80a2c04b2073b08df81e940006043105658366419ca00fb000d8057c0fa200cd006380024164902558162807f40856086f04298141408c604330216811941d2207f903fb8124c0e36070103a782ec41696044b0150841b404260255012d827541ae902a1895d81aca04cb02c500fe81ef410de05050231810b408ca07f903fb81c840e2a0bb105a58112c12fa028b0140808fc0ee609c5095d81ad2047f07f903fb836541c3a09b704098481a041311bf057d84aec1b29018b8282810ac10de12cd03fa8202c10ca0475001582f4c254a04b102458052402de0f37095780a7202df080b02d18327c080e088502d083402029307150381848040d6a075f009bc24541d55002b82d58184c2222057b00154022e002e042b000c821bc10a6001f02828118c08660437023283a44259a07f504058022c1c1a069f034e81a640d4a0bb1090d811340896069b008d805741e6e029d086f8201c213e012381f3811b41a01008b800b810ac0032086f04298007c0a0a04630219810dc1d2212cd04058219408ea007b039081c240e361201012c8022c254a04b1035d8122c0ebe013700b68056c05a601d68045c3a4400f6071b0390811d4058a07c100c58178c1e6d007b823a821940856086f04298141408c6046503fa81fe40fee07fb040582ec41696044b001782f2c07d20f3700918178c1a020031843f83522005f04d1023a821940ff608030404820cc115e105301a380d34061e0497025b813ec09ca0d390448822ea003f0019000b810ac10de0853096681cec0062002f06098007c0dd610b7063c81bbc03fa007b015b80984046601c30116401ee0062001f0377807f40e760c7903a781a040cc6064903718005c216e12cd0375800bc182600190215821bc10a607f903fb81bc40a0209e30864811941d260463000581134088a044b0374810dc086a043305a581b9c00060ba3037281e3c0eca011b023d8097404d60265013481b441bfe04fb0113805140292016f01268006c02b6015f011f81e640f3e011100a98019e04120970800fc00bc18260031000c8005c0856086f042984b3400ce02bb01198026404c201c301cb809dc0502001f06ee81d3c045a09b7012c8492c0d71001f89668005c00620067015d8214c10de042b000c808cc0132026101cb800bc18260277014082a540532028b00e181fe40fee073b03fd8202c166a0b6304bc808ec1352021b05338007c066a029d03ff82014059a02d30167801ec04b2022d01518022c088e0443056d8039421420643032e81b0416360d09051681cbc151609f3050f8289c0e560a210078c4ac4144900e583fc81fdc0e7607fb0069c19040cb612b3058e4022e0ff207f7039d81fec10160667032681b140de60a0b03588022c1635) (ReplayFast.packedGroup 2 0x95827881174080e040d074a4022e10de080b041e8211c109608db03ff8393200c30475043282f4c096e12dd024481b6c0d6a005f806584aaa00ab0715012c80aec0f4a0acb00b580a4c138a0cc9020c40076002e042b000c821bc10a6001f02828118c086604370216811941d2212cd03fa8202c0116018b008e8015402460259002f83cdc053a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1d015d8005c0856001904378214c0a0a04630219810dc085a0465074884b3410160ad3038a81c0c04b21201002a8022c012a0bd3025b8018409120a77035a80a3c15e5) (ReplayFast.packedGroup 0 0x61893981b64249e00df05d9808d413290055800f811d410ca))))
def a16 : List (Nat × Nat) := [(8,0x1f00e807083581a80c906002a013c09c04c82140e805c02c015809a04802080e006a018), (14,0xfd07c032418009904281f80f20580280104070035), (15,0x7e83e01e00c9060026410a07902c0140070035), (21,0xf107083581920a904c82140e2029), (23,0x10007f83f41e20dd06803381920c505d82a414009e04402140fc028), (24,0xff07e83c41d00e706802c0144070), (42,0x3f41f00c906002a413208503c81600ac05002080e006a028), (47,0x3e018007f03c81d00b004101c00dc06a02d), (48,0x3f81f00f106c03501920c0054826410a08003f81e40ec07102f01600a804101c00c0040019), (49,0x3fc1fa0f107083601a80c9054028010a07903401800b005702a814008203801a80b0052019), (51,0xe407103681980c805a026810807402200f007002400a), (57,0x16f8b7a59306d035814409e04e0158084022), (61,0x7f83f41f00f107083581920a904c82140fc079030016006a028), (69,0xe106f83681920b004f826410a018), (74,0x3bc1d00df06d03601ac0d006482c014009e04402140fe05e), (99,0x1f00d406002a010a08003c81a00b805802b81540a004101c00d4052019), (105,0x3681760ac051027813809204500b000c004), (114,0x6d02ec15809e04e0214058006), (120,0x5fb2df164c1b40bb057027008402e), (124,0xb7c59306d035814409e04e0158084022), (143,0x8003fc1fa0f106b034018008003c81a40ac050027813408203801a80a4040008), (151,0x7c035015007903401700b005702a80e006a02d0148080032008), (155,0x6602b00d805c028013408804101a80b405200c), (157,0x9a83e00f207603a01a00b0038), (164,0xf106c03581a80cc06482b015208804281b00b8056028010406a029), (183,0x3c41de0df06c03581920a904c8218052019), (260,0x7e83e01e20c904c82140fc07902c01580a004101c00d4052019), (262,0x16f81b40d605102781380920450158084022009002800c004), (287,0x4a01fa0f106d035815009e04281a00ac03801a80c0052008), (298,0x6a01e40e805c02a814009e04d02200d406002f0168080032008), (301,0x7e83e01e20da06c03581800a8050027813208804282000f206802c01580aa04101c00d4052018), (306,0x1b10bf6042), (310,0x1c08b7a0d60510158084022), (336,0x7e83c41b40d406703241760a004f02140a802c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x967035c405be0e320493038d81c04058a107906c1847240d65016b83a981ef40e3e07150381807f4058a0ec905568360c14ce0281035a838741c4501698215821bc10a6050b0231810d4085a046503fa81fe40fee086300888167c0c0e11110045815dc05b6016584a884b22003f0019000b810ac10de085300088142c08ca0ad7047082acc259a07f504058007c02220e0d034f81a8c0d3a0699012c800b404c201c3015b809ec0526029500a280a74100e02d300ad8043c07ce03e1044180484122e0d0100a5c2dac1a350145812c8002c1596017b01e28043c0881002d8285804440d3e0e0d0429811940fea07f903fb81a94212e0b6b076f81134169e11bf000581a6c10b20ec703b28046c0d220e430349805ec005a0a408088c214c0ff207f7043180dd416d9001f800b810ac0032086f0429800440a160463021a810b408ca0ad7047082acc259a07f504058007c004a02bb006f838340d3e06a3034e81a6404c2029d012c809ec0ffe0807016980a4c02b6010f01f380f8411060121048b83404166a09de806fc142c0856086f042981fd40ff207f703fd8202c10c60375004580bcc1186095103ff82014259203b70675841a4066e0fe9016d8266408de06db059d82ee2004b001702158006410de085300088142c08c60435021681194259a07f503fc81fdc0ff6080b08f980074212e029d035281ffc100e086301ce833ac07ce046f02048345a003f001704298006410de0011055984b34003e02bb0012838340d3e069d01308015604b20b7b010f400960022001f02e880aec003200170215821bc10a6050b0232817140b7e0463021682b5c11c20ab3096681fd40ff207f7039d8202c073a0479001280984151a027f014980a6400aa0259010f8000c1596015f06ee833e40222015503e08318c047609a904bc82b1c15a2021b05338364c10260422802ac0aec0e32070103e08318c158e0ad103598204c07150025838f81c54155a029904d48299c1df9001f800b810ac0032086f0429800440a160463021a810b408ca12cd03fc81fdc003a001f070681a8c0f8201e0800fc16fc0856086f04298142c08c60435021681194156607f503fc81fdc0ff6086301ba80e7408f2001f073f81c9c0e3602c506678087a003f050b03fc81fdc2101001d82858214c0d3e0721043180dd421010011800c8005c0856086f042984b340ff207f7039d8202c003e050507488119408c6042d021b810cc002206eb085b831e4255206e5000e81d3c00aa0025014e8201c023a00df013084adc0d56086100838022c18c100df8405821bc085608530282811940dd6029d0403804740e760c7903a7842dc08c6042d062b81fe40fee06f1079b82ec41696044b05d184304256e12bc8012c4b34002e001f000c83a440856086f04298141408ca0463021b800442552043303728007400aa073b063c81d3c0dd6000b00018009404c201c300638313c04fe0281014a8006c0eee01228063c3a440a0a042b04378202c08ee0201008e80f8c100e03c500908075c00f7019100bd40096259a0011037581cec18f2000b000b8007c00320e910215821bc10a6050502328118c086e12a9021981b94003a005503a7842dc085a0c5703fc81fdc0de20bb105a58113408960ba3037384af40eca011b001284adc15f6026b01348052c0da2014506ff80186093204fa8012c1cec18f206eb02158214c176206e7008d81d940e9e12a907488141410de07f50405804740652080701e281afc03ae00250518401560dd6042b03fa8202c10ca047500158480417a60b8f00b781aac053a075f0169810e402da0908800ec005c0856001904378214c003e05050231810cc002206e5095481cec18f210b7096681bac086e042d023283a440fea080b034a8219408ea1201000e8037c04c2073b063c81d340016000305658059402da0293000d8313c04f607710103810e2003b0695003d81bc20023001702158006410de0853000f8141408c60433021b810b408ca0c57074884b340fea07f903fb8202c003a02bb002a81ef400c2001101308070c018e029d040380b4c059e011d013b80a04052a012306d8833e404b2091901518043c07c203e7023680524088e008b0680821841589014982168214c0ff207f705388039418c201068091c1d3c05d20b50808ec11dc040203e08063c09840576011d012c8031c18660477010080a4c07c203c50565404760f4a026103de80aec1b62000b008e810c41519011d823b80804129203e303598048407350011815d814140856086f04298202c0e2a0703008e8004404b6097d004580a2c0502085b043081b241b2a077304eb400460e2a02590215821bc10a6080b023b808040022109f042384312023b0715012c81ef4237e07a5008e825f420da028b014081ad401f60e1d040984792023b07a5038a8096408ee020104a480f840d6a03c500e6401860856086f042981fd410160865023a800ac17a60b8f0639805bc0916008b00a48070c01290055800e80aec002e042b000c821bc10a6001f02828118c0866043702168119418ae0e91096681fd40ff207f703fd8202c00aa0659070681a5c0c7e069f034e81a64145e026100e18096404f6027f014980a54043e029d03ff8201c05a6015b00af8043c02a603e101f38283c122e046d0090828041a02017b04fe82b6c0812000f068981e3c10660ce10430828640f420d7c802ac00740576001702158006410de0853000f8141408c60433021b810b408ca0e9109668202c10ca0475002a8098403860061012c809ec04fe0293008e80a74011607ff04038025410660bcb01f482f4c08120639022e4047604b207f503fc81fdc043e0acb0900833e200c30055000f811d410ca001702158006410de085302828118c085a0465074884b340fea080b06d88018401bf029d004581ffc100a08070419822bc07d20c0f02048414c0197030f068040186003a0019000b810ac10de0853000f8141408ca005500e18098408ea02bb07488202c0f4a039f02ff81f0400c1) (ReplayFast.packedGroup 2 0xb510091816341bba0db10631808ec04b20003048c8086c039607d10549400ce259a0011000b8214c0032086f0559810ac15ae001f00b4805ac0f4a05cf02df81d4c0a160463021a810b408ca08e103fa81fe40fee07fb0405800cc02de025900978062c04fe0293010f82b2c1cfe03c5022582e8c169e0ade80c5c214c12fa0ef9016280dbc1262))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7bd09668005c0032001100b4810ac10de085302858119415ae08e1055981cec0ea607a502e2805ac006602bb013081744072e0277013f80a04052a029906cc83394152a) (ReplayFast.packedGroup 0 0x4cc4b34013211170390400ce003e))))
def a17 : List (Nat × Nat) := [(8,0x3f41f00c9060026410a07902c0140070035), (14,0x3f41c20df06d03581a00c104e026412408a03f01800ac028), (15,0x7e83e01e00c904c82140f205802800e006a028), (18,0x1fa0f8064826410a07e03c81600a004101c00d4050018), (22,0x1fa0f807083601ac0d0060826410a07e03c81800b005002000e006a028), (25,0xfd07c03c019209904281e40b005002080e006a019), (42,0x7c02000f207602c015c0aa04101c00d4032007), (48,0x8003fc1f40f607882f80fc06f), (61,0xaa83580ec05e02c015c08c016), (76,0x7e83e01e00e1064826410a07902c01580a004101c00d4052018), (99,0x3f41e20e106b032413208503c81d80d206002f01600ae05501a80a402c007), (101,0x6b033818e0af054829c10c046), (111,0xfd070837c1b40d6064830415209c04c8214050018), (136,0x2000e106c03401820a904c82140c0040), (142,0xf106c03401920c404401e40d2029), (145,0x156094035815007603401780b005701a80c0052007), (162,0xab05501b00d606a034019208804281e40ec05e02e01600ae05502680d4032007), (164,0xfd07c03c41c20dd06c030015009e04e026411008501c00b0030006), (165,0x7c03c01c20d806783041400680300140090040), (178,0x8003f41b40c105b82c013c09c04c8248114085), (180,0x1fa0e106b03241820a904c82140c0029)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63840982e6a0067086700168142c0fee07f90045825442592042b04058214c1536086f03de80aec244e1015012c80a040066029d01308070c045a07ff040280b4c054611d90072400ce0f7a07f703fc8254410ce06db011f80564211a075700728204c09120b9b057384a2c1012040901f3400b60116042b04378214c10160477008e82f54100e0095014e82b4a0017050b0433810ac10de08530231810d4085a07f703fc81194011609510964805a4156607f503fd8202c212a06e10390839fc0e360269014e81d3c04b20807090480474256d000989668005c003200110012805a4003e08670215821bc10a6050b0231810d4085a0465056b82384156607f903fb8202c0ea6002d000482db406de02eb00198002c04b200030627809fc05260281014a8056c02be0afb078c81f44078a010f03c180f9c00c6026100e18054c028a0a0f0500827f41a2609f903968031c025a037f024482b9c168e0e6904258103420a5012d83fc81fdc0e7607fb0320819e40d520a15058d82eb4143e0a2d03cf8286a018f0afb03a98202c0f7e05d506e0805ec17da06a88031c1fe40fee06b5040980dfc1b660b4707a44002e0ea6050b03fa81fe40fee071506d881b6404c2000b001382b840d8e0b4701bc80dfc15b6103f03858013e02360c4c8019c219c0fea07f903fb81fec1016047701008047417aa089b01f18200c080e04e5067582a8c0761000983a981fd40f7a07a502e280aec0296020500198096400060c4f08368256404fe028103d68006c1e320dc103a381ad400121289006681d7414a10033838a836c404c20aab014080a540245002d801281d4c259a0017000c8004402d2001f04338214c10de0ab30285810ac0fea07f903fb81fec005a0ea105b683b0c0e420e7f038d80dbc001602590370809a4004e0033095b82ae40d76028106e3400ce0fee042b03fc8214c1d42072104378219c0a160b6d01b781b8404d20ab3038d81fd40ff60e7f023282b5c11c2080b023b8047417aa00c701f18200c078a04490442847e419d5002d801281d4c259a0017000c8004402d2001f0215821bc10a6050b023282384156607f503fc81fdc0ff607bd03d28052c041202050016804bc00c60e3b073f8013c043d002d83a9810ac10de085302858118c085a0465056b82acc0ff207f7024981c6c0e020b6b05a58112c0e1602a103b281d7c12660afa8012c0044003e0867000b810ac0032086f04298142c08c60435021681194156612cd03fc81fdc0ff6080b00198037c01160e0d034f81a7412a2029d012c84b240ffe0807072181a4c19d6002500e1800b41d420b4701d8811740d2208ff020482cc407ce03e900968080c1e5d002d8009832e40512029505bf82e2a004b0033000880064002e042b043784b34004a002c8019c007c002e042b000c821bc10a6001102858118c08ca0ad7047082acc259a080b00198059c02220ec5070681a7c0d32025901308070c03160917062780a4c052a014480c5c1a7c038602610433810b40a16042b04378214c1016018b0639825b409ca0add004a4062e101602b702f1809ec07c2016f814784a3202cf07f5015d8052c08ea0917070681a7c0d3a02d905464052e0b9605bf0433810ac10de080b01f1825b40b7a08850021c101c1a010033800f8005c0856001904378214c0022050b0231810d4085a0465056b82384156612cd03fc81fdc003a002d02df8172c0b8a0033023a838340d3a0699035282dac2436015d034d400ce073a06a5022584192003f0019000b810ac10de085300088142c08ca0ad7047082acc259a07f503fc81fdc0e76080b000f805a40066004300b38062c0322029d01308070c05a6016f012c809e405260281014680a540532015b00af8055402960ddd077f81d3c1e460d1a80a5c1f4404c207bf015b825dc15a20123011d825e40fc20cf9010d8379c021e014a80b7c1c641b620701015b81d3c02dd0191838f81c54056e022280c5c10ac10de080b0100807f4040a01d3038f4061e100e029c80b3c010c0066001f000880064002e1117079b8061c012701fd068d4010e006612cd000b800640022001f00b4810ac10de085302858119415ae08e105598202c0ea601670049809840386018b012c8000c03220c4f095b80a4c05020295014c8056c02be0155002183774028a07068021c09840e7607bf015b825dc00860123059a808ec12f20a6703f080084075a021b06c983bac1ded0191812c8080403fa020506ee80f8407c6000b01e28048400f60aca80c5c059c101612cd000b8214c0032086f000882acc003e0093013081d4c00660169021582b5c0156071906d881c04056e016f883c8360c166a03ac8049c1c7c0e2a01fd015b8024c189d0167800f81d4c006612cd000b80064002201690437810ac15ae08e1042982acc0a1607f503fc81fdc0ff6016b00b780964030e01fd00b38346c1cfe07090087831441d810167800f8005c0032001100198061c0f7e01fd096681fdc0ff208530437810ac02d2075300b5805bc0a160463021a810b408ca0ab3040583b7c08960ba305a7823dc10b2085f076380ecc1ad60e8d017580af402ce028101218075c1dc603c5056f4061e0856086f04298142c08ca07f903fb81c9c169e0ec70839405be0ea601690215821bc10a6050b023282acc0ff207f700558124c0e360b6b076f83b84089a0b4f03858216410be0ec705778061c1d19016b856b81c7c0e06072100fe81efc16d60edf03868216410be06c9035a8365401330225062a400ce259a0017000c80044003e01690215821bc10a6050b023282b5c11c20ab303fa81fe40fee073b03de800cc0132029d040280b4c02d602bb01308070c072e0277014980a04052a02990091837741b620cf9076482b1c04760979012c8299c041e021b00af805541c460d9280b5c4b34002e00190215821bc10a6001102858119400660099014e8201c003e01690231810b4156607f50405847cc222e03e701f081c6c11060d1702238467201330033000f80264002d) (ReplayFast.packedGroup 3 0x21886884582003f0dff03fd813cc1c020019824f83412002f0833089480cda002304f9027b8127c1a49000b839d831e40dda082f0412820c410d6086d02db81b9c0dca06e900d483bcc22350009896681fe40fee07fb04058005c10a6086f0215800640022050b05598119408c6042d021a8007c10ce002500b4800241536008b04a8829c42592000b0016800cc1d420b4701d8821a4071a0021014e80984038607ff04038117419d60769020480f9c0eae0013012c809e4256e0281058c83a320027075703fa836c40db2001300138045c170d0021843381c540db606c907a48096404c607b1013c80a042016094f0024803940042))
def a18 : List (Nat × Nat) := [(4,0x1fa0f8064826410a07902c0140070035), (5,0xff07003441920c005c02dc15209904282000e205802b8140080018), (8,0x2000ff07d03901bc0cf05f02dc14407e), (9,0x35016c08503b015c0a804901f00e005200e), (11,0xff07d03781a00cf06382e016e0b0054829014009704602200fc028), (12,0x3fc1e40ef073039019e0a2), (15,0x7f83e81ec0e607203781b40cf05c02dc14c09e04e02140fc036), (16,0x2f215607e83c01cc0e4070035819e0c906002a413208504001a00c205802b81540a004602000d405a016), (33,0x3bc1cc0df06b031c10c046), (39,0x9482180ae04f0130064010007), (49,0x7e83c41820b0056829010a02c), (73,0x3f81f00f006081e40e20600280120080029), (76,0x2520f003881a00a004f02680c005e02d), (181,0xfd07803841b00d606803041500a004902280fc07903001580a004001c00d4052008), (183,0xbc83f41e20c9062830415008503881700a0028), (195,0xe106f83581920c504c82140ae018)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f837781bb4224a09548064c15840ab2054d020880fb4111a03f302a5814a40315005b837881fec22a5000f840581a5408f2113d035581bb40dde06eb03788002c1dea0429037484484224601f500f7844ac1046082908968016c035e044f022b8003c077603c503728066c243e0af28007c1bb40dde06eb03748448c0ff2066303fb81924145e073b063c81a040dc607fb040580f940242002500ea807ac03da025100bd8060c047a001500078055402a60219017d829941f6602cd016981cc412120ca7008a81e8c0eba112e802dc1bb40dde06eb034a81bc400160ef5021481ba41016047908908448c227a06ab0895820a41046112d08938016c077603c501e981b94081e019b0579808a41225005b837681bbc0dd6069503788002c1dea042903748202c08f211210891844f40d56112b04148208c225a073b063c80f940242002500af80b3405920305002d808641246023d03b88239200b7073b063c81bac101602cd017d800541076083703c581aac03ea01ef03fc8198c0fee06490517827a40d0206e3037681fec02d2113300e78283c0ee2079d05008288c13fa09eb0687827bc17ea09f500648343400b609fb00c4827fc16f20a1100e6c05542299016980fa807bc03ba01ed05bc805ec21a2015500d6825c4019201678028825aa02bf06ed037581a540dde06f1000583bd4085206e90405811e4224211230895820a407ca002502ab81cec18f2012102a180f1c0a8208570296844f40d56082308968449c01aa052b03b18157c0ace01f500f7815440a8e057102b98158c0d020663032481b8c0ab6051d02b2814fc0a4e053502a981fd40fee07fb02aa832841e02056d00b3820fc02d20173058980db41a4a0529029e80c0c0a420333016480d9406260361016980b3c0a3605230297814540a62015f00e1c15640a9a056102088064607d6087b01f88152c0a9e018b82a48144a01ab0539006a814da02e7049f01f78104202d3113d03fb8215c0ff6083f0589814a410460f0102ab804840a8605410296814ac0ec6055f02a8815cc0ac6055b028e815940a4e053503fa8155402d202df040280b4c059e051b029080ccc0a2a053101898148c02e2015f8114808f4049e025100af8073c03aa077300b9828fa02e3056d02ac815340ae20ca102b0813cc082204fd01d580d6c22a2087b01f8814ec0a5e054b02a7815240a22051302b7813840a71016983fb8215c0ff6083f0589814a40f22082307808155c0242054302a0814b41052052b02b98158c0ab6051d029a81cec0aaa0517017d80b24002a0301018280c0c0636051902988147c0a4a016901148127c047a0d050128809140fbe01cf03b881e8c0f3a092307258250202d3056d02ac815340ae207fb06508158409e60411027e80eac06ba115101f7821ec07e2053b02978152c1a0a054f02a481f7c09720511026e815ba02cf06eb039d831e408f2080b037781bc4001603e5009080f1c0d5601f500f781ba40ff2066303fb81924145e0681037181bb40ff60dff065f821040f1e014b00f5807b404a2023d02528086409e6041102618059c05a6090900af8055402a60a6507d9804540e62114f03d181e74194d016780fa807bc0e760c7903408198c0c9206e3037581bb40ff6080b017d80b24002a030305bc8434402f60d0500aa806b407da0971037281e8c0eba113080a5c1a040dc606ed08998073c00930a0f08bf400861402117c800bc0024018a00bf006184b340dd600c1034a802f40da206ef03768306c0de2000b079b83bd40e760c79004e8202c002e077904108209c105a084f042684b74009200c70096809f404d6002102278257c04a20239053380a440dca03bb01fb8454407cd0021896680024017e06eb03768306c013a080b006081a54017a06d100628030c0dde06f100058005c105a12dd03bc83cdc104208270427821340092012d013e809ac0e760c79006381fdc0ff20ba3077a80084100e03bb040480bdc0dca033700cd80d8c039e04f301288307a004312cd0004802fc0dd606ed060d80274101600c1034a802f40da200c5006181bbc0de2000b000b820b425ba0779079b82084104e084f042680124025a027d0135809740e760c79006381fdc0ff20ba3055283bd40ff603e701f08220c0042014500e78094404760ed1011c83bcc09fa04f30533837ec08220ac7077880fbc10f606ab026d834141bfa035b025c405160de2094700cd845540dc9002184058002401860f370062802fc259a06eb006081a54017a06d1037781bb4183606f1000580f8407ce0883004e8005c105a12dd03bc82084104e084f042680124025a027d013581cec18f200c703fb81fe417460aa503fd837fc1c9a0021016e8043a025b12e703764043e06d604f301ac80062004312cd0004802fc0dd6073b063c8202c018a00c3006081a54017a06d1037781bb4183606f1000583cdc07ce012101f08220c002e0821041684b74018e009d03bc8209c109e084d002481fdc0ff20ba3055280bdc05920aeb000a80c7c0d56001f0010809ac04f900c7837784b5c0dd9004983fb81bc40ff20ba3040582a940dda0c1b036881cec18f206eb03fa81fec0dd202d101e08323422be0cef057c80f9c05320251023780c7c0242027d00e780744176e0d0101358251c035e0b97000f8341410f60033824f81042002f00090062802fc018612cd0375803040d2a00bd036881bbc0dda0c1b03788002c1e6e080b055283bd40b6e02f3017a8427c0dd207ff04028201c059a02d3016a811e417e203e7035f8448c004a001700d78113c07fa01d50128808e414ce029101fb81b92002f0009005f81bb4017a06d100628030c259a06eb006081a540dde0c1b03788002c0b6e06e9077a82fc40d7e1123001281cec18f2012103fb81fe405aa0ba30237811e4002a009d04058005c1046085d019181aac0042027d01358007c005a0d8f076882284004d002d81278094402be017100ea4009e0dde023905638381a004b06f100cd844d2004306eb037680a540041) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x51f02a18016c0aae01cf00f68094402be01690087806bc07fa018300aa8453c02e30a6d0372405a60dde0229011e8299c0426098703724043e0a5a051b0295815440a66053502a981fdc0ff60ca10087820fc02e60b130692814a402e1010f82b68146c0aa205710299814d40aa607f903fd834a41c9a0dff02a78043c0a7a0d2501b0814bc0191) (ReplayFast.packedGroup 1 0xb7077904108209c105a084f042680b9c05c20ab1059e83964065e0ba3028b8150407ca0311018980c2c0a6203050181804840a46))))
def a19 : List (Nat × Nat) := [(7,0x7e036c0fd07803801b20d606483001700b7050026410a08003f01e40ec07403481600a004802000d4050018), (11,0x1fa0f807803801b00c9060026410a07e03c81600a0035), (16,0x1b18b7a0c00510108080022), (18,0x7e834019e0c9063830016e0a004c823010a07e03081740aa040), (19,0x2e00fd07803701a00c40600230100068028010006002d), (22,0x171070035010007703a01840b805802b81540a0014), (25,0x7f83ac1bc0d0067832811c04e), (36,0x2be83681800a204f02700c205a0210100044021), (45,0xafa2000fc07d83e81f00f407803b01c80e006f035019807f83f41e00e807003641ac0d4068033c1920c005c02dc1580a90510284132092045022010a08003f01e40ec07103481980c806102c015c0aa050024010808003901b00d406002f01680a0044007), (99,0x7f83c01c00ce06002dc1600a904702000d005802b8140080007), (100,0x10007f83f41f80fb07d03e01ec0f407803b81d80eb07503a41c80e307103801be0de06e036c1b40d906b83581a80d306903301960ca03b81d60de068033c11c04e), (106,0x6f406a02d), (150,0x5e41fa0e0068032418008504001c40d005802a8140080020), (162,0x7e83d81a00cf06383101800b704e023010a07e03081740aa040), (165,0x15f42c00e006d030014409e04e02000b805802b81540a0040), (179,0x9602b00d803c01d80bc05a024), (184,0x7e83401940c40600230098040), (185,0x7f83ac1bc0db068033c11c04e), (200,0x8003fc1fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea07383901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301960ca036c19e0cb), (225,0x10007f83f41f80fb07d03e01ec0f407803b81d80eb07503901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301960ca03b81bc0db068033c11c04e), (230,0x1bbc0d4066032015c0aa053)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e8800bc02fc0dda06eb00d5803040d2a00bd036881bbc1dea00c50405811e42242113d03558005c078203bb037481b940336021300ea8009604a20c30800bc02fc101600c1005e81b440d2a0479089e81aac0dde00c50890808840e760c7903b181bac04c206ed00d583bd40186001703bc820b4105e09e7059e8262403be01ed012880c4c0616012100bd830c400de0741002b8291a002f080b036881a5408f2113d035581bbc2242022100fa807ec03de06eb013081bb403560ef5039d831e40b6e06e9000b821ac1312012100428066c004a00c7840a81b92010b06e90375809840dda01ab037781cec18f2068103718075403d601ed01288263402f60c31000a8082c042602fb053280b4c022a09088012c0f1c10d606ab037781a040cc60649037181bb40ff6094700c98066c033a10eb03728299c07f2048d0240830c408020d0501288091c106607df04c58215c0ee2079d05c08007e12460970800bc16dc0dd2080b036881a54224206ef077a81cec18f206eb037681b9c22461055008d820c4031e017b04bf8003e002a02fa8005c0024018200bf034a802f40da206ef077a81bb41836073b063c84b340dd600c3004e803141016056b037883cdc00160017021481ba4001e0085001281de41042082704168213c109a02e70170804b4018e02c90575809f40d56026b000f806bc089e095f0658837fc04a206e501b4837dc063e03f701fe80f92003f06f1037781b440dda001f00e7809441da2023905638382a003f030303fb81bc40ff20ba303688251c03360145037280f9407f203eb023780c7c003d0085837781a5407760ab101e281b9410ba019b03558009e187a0ac68012c15ac259a0009005f81bb4183600c3079b8005c001e04290374803140dd600c1034a802f40da206ef03788002c013a010f0013806bc010a00250135809f4052e02990192402160dde06ed0409820540d5606e500cd84874158d002583788115c089e0695036881bbc1dea06ed03fd8202c004a047302378021403aa0251011c8299c052206e501fb8356407da04030682820cc06460e008042c11bc08e60457022781fe40cc607f70324828bc13d206d1034081b8c0ff6094700c98066c22f610eb050781b9404a2024505338280407f2048f02408257c13fa04030355834140ee2079d0687820cc128208cb01918014417ea0e008012c1a540dde0ef503768202c227a03e503558009407fa01d50128808e4158e018a8013c4b34001200c50060802fc013a00c3005e81b44002e04290374815ac0dda0c1b079b8003c021e06eb034a81bbc0de2000b077a81a040cc60649037181fdc0ff601390042809f4052e02990096844cc047609790768845ec047207a303ce8075414ce01a90013811cc08de03d908b08103c134206ab04118206c103a02ff088980d0c0d7e0dfb01f783064043a020f0682805560fbe09708013c1a540dde0ef5014c808e414ce06f1076881bb41016113d01f281aac078e116100b482b1c004e02110181811ac1bf604d3026c837fc09ed0085806280304017e00c30375802f40da20695037781bc40016000f009c8027404ba026b0042404e6085206e9037781fe40cc607f70324828bc0d2a06ed03fd8202c0ec20829040f820441026081504008374c0d5606e5019782fc4197e019b05638084c07b206bf0125809440312013900a58032607e204128042c10a40dd206eb034a81b440dde06f100058151c1dea06ed02a981cec10160155006480f64010a0823046580c9c031202c9020780b4c005a0c1e8042c1bc40d2a046f03fd811cc1a3e06e9036881bbc00160ef503768149c1016083305978206c0d7e0189004282014059a02d3019b800b41da202390606813f413420a6701ad837fc07de0875043d823041a0a0ef1026d812e2010b06ed037781afc0312052d037881fec1a3e056d02ab815040aba06e902a8815cc0ac606d1039d831e40ab60533028e815940a7e053503fb815540a2e02fb016482bac002a0301018280c7c0a5606ab028c814c40a3e0525006a80744003e083f0589814a403220c1f012880914005a01cf004281dc4162e0d8d0533837ea0323054d02a2815a40ab20571065081584181a09a101d580d740a76052f00c8407460d5606e9037781bb402d202510122800b4039e008503b882c5c1b1a06e500e1c299c1ab10169837782b1c004e043d0372403260dd206eb034a81b440dde06f100058151c1dea06ed02938202c2242113d01f281aac078e0169041180624019202cd0169800b41da2002706068104410ea0dfe8064c1bb40dd606ef00c48215c1046073b063c804840a8606ab006a8155c0a82055d037481bc40ae6056303688156c0a3a0565029f8155405f602c9016a8005406020305018180c6c0a320531028f8032407fe0c1f012880914005a01cf004281dc4162e0d8d00c5c1b9414ce03f68064c1fec1a3e056d02928145c0a5a052b02b4815440ae20533029a8154c0ff207f706508303409fa03a301d580d741626053b0297814a403860d29000f8153c0f1600c90682812e409b204db017e406260352121d06c7405a60de206d1034a820cc12fe0331020580bec06c60c0c80aac10a40dd206f1036881cec0ff6080b04a38066c033a10eb001281b9407ca03f901f58123408de0d1f00aa8101410660327019180b2405be02cd00afc37fc06d101558606813f41bfe04df05ff4043e0dd60695037781bb4183606f1000583bd40e760c7903fd8202c0dce112300d481d9402360f07064081afc11961121065d83bcc17e203a70239811bc103e0819040280bfc1a3e02fb03558005400b6026b02798117c10f2087300138093404a2109d00ea8222c033603f9048f4016e134a027c8007c02fc085206e900628030c0dd600c1034a802f40da206ef03788002c0a8e0573077a8158c0ff2066303fb81924145e073b063c81a040dc606ed02ad814cc0a3a009d02b2814fc0a4e07fb04058155404e2047900f7807d40ace055f0890844f4224606ab006a8016c001d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5300a9825c40f46075b08984005e10e2073b063c81bac0fea07fb040581bc41e6e04ff068f80f9402420d01024a8330c08fe0d250702813f41072083b02048393200170009005e802fc0da200c1034a84b340dd606ed006180274018a06ef060d83bd4001601ab01308005c04fa0297014c8262c03aa08a504bb81de40dce0a6702db821ac21d6) (ReplayFast.packedGroup 1 0x2160c9206e304058088403de01fb00fa8262419de012103748478403aa01df00f682c2c00d6006f04c68060c01da))))
def a20 : List (Nat × Nat) := [(5,0x7e83e01e00e0064830013208503c81600a0035), (7,0xb8050026412808802b806002e007), (11,0xfd07c03c41d00e607203581920c406002dc16009904602140fc07902c010006a018), (15,0xf005602000e407103301900b405002100e806a03001780b404401e00e004801800a), (18,0x16107801fc0e206c030814006002f), (19,0x1e00cc04001c40d005c028013408802d), (45,0x7c035810007903b01d00d005e02c015c08c016), (66,0xfd07883a01c00d606803241880c0057026410a08003f81e40ec07103481840bc05802b814008003501800bc05a026011004801c007), (99,0xc00468214098040), (100,0x6f036c1a00cf063023809c04b), (170,0x7981a80cc06402d010807402200f007002400a), (175,0x1fe0f606d02e016e0a604e025810a036), (196,0x78038010007103401840b805802b814009e02f), (225,0x3f41a00cd06202740da04c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc11046281e9424ce03cb00258015c0006019b06548078c03b20297012882e941ee208df002ec097c015a08a903a88006a00af09290535820c41056091106f783234106a11a3068181284044e080d068283e1c097a0da106364012e124a0831041281e940e9a07650724823f418d6001509378066c03b20ca8800ac24441bde0d050004c12f419fd0005840581fdc0ff212cd000480314018200bf004e8030c017a00050429821bc085608c3017981ffc059a001502858015c0d3e0693016a82c3c0d22005d03528098400d608670419824ec009610528035c1a8c00a60f5b092c401760a16085303fc81fdc1d8e037908188254200af02f30166820140ffe08630544820cc066e093b042280454069a0e0f06f240056001200c500618202c000a0853021580bcc059a080704028230c10de00bd004e802fc018212cd037581a540da20b55016a82fc40dde06bf000a8098400a6047900fd8427a00a702b7000fc26fc151d0015839d831e40dd6042b04378214c0fea07f903fb81fec101606f1079b814041746109f01f382a9408de0121068081114002204690005c10b41bfd00058004802f40186009d005f80304018a12cd0005821440b6e000504388141c10ce08c901d7824ec07020015035081a7c0d3a069306e2823fc057201ab09178270c161e01d5034880ac4052e08d90553811dc19b90015843382144018600c100628202c08ea0dcd04e88296c1092034d077740016001200c300628002c10a205b7005e80274017e00c109668001400a606a1070681a7c0d46069d034980ae400ba0a8903bd8216410be069103478007c002a002d858082a9a003f06a301dd80f140d32019b010982bcc04960c30800ac1a8c03ea01ef07ad8383410a206a103498017415120859034881d8c0442085f0347820a41046077b041881a7c03560261015c81fd40ff6080b04c48337c002a03c700358007c03aa02b100ef807b404a208d904e382c2c02f6098d00c1830c401da074700a981fac159a0cd7002b81e8c2261001f8351807d403de0691011081a3c0d4202b9031f81a5c0cee065904a3806740326019b001681a6407da03f505338123418620d05015980944048e07df046c8279c161600ed03b88007a00d70e0d034881d8c0d46022103fc819640fee063f0517819dc0d42085103fd8140c1d8e038106de832fc12a21003061880944048e09e70585836aa002b069f00d581a4c19b60d0100c782224110e017b000a80da200bb069f00d580984057208ff01c980e3c0d2207b5011081d8c112e02ad015780ba400d5005380028002c10a20009005e8030c013a00bf006080314259a080b07938218c15120053083b81b740e4601b9052d8045407be0d1a8029c218c10a205b7040580ae400a6038901ca80e4414b60dd301c7811e400da026100d5809f4056a0283014b80a64055209e700ea81f640ee2077703d181e74128e0115055880f74022e0719087c8066c0f9e07c7038380fd4091e0a67002e81ae2022f09470547825dc0d8e0a6700cd80fd40d850115817980bd4100a0363019b401b610c6085103fc81fdc0e7607fb0405819bc0d0e071f0679819440dee07150364828bc0f6a0a8f011080944048e006d0435833ac0ed2006b0189837f4066e06b504028202416160a1704f881cac143e008500ea8073c036a01a703d182fa41946008785098361a010b094700cd81c0c07f203eb0420825441301006d838f81b24151e02470128809340566022103da81bdc0ca20687033781c3418ea01b103b3830fc1bb202a700ea801b40f46079d03a581f64163d00538431821440b6e080b036f81b6c0db20017017d81ffc100a02d308c780cdc154e12cb014c8309c00a30a8f035e4005e108a0fe88002c0024018600c50005821440b6e00bd004e802fc018212cd079b800140d420e0d034f81a8c0d3a0693035280b0c0726050307ac83b1c23920a89058780e04070608310411820a40d220051000b8245c00a60dbd0780813dc09f20f25060f4014e0d4606a107f081a6a00a3068f034e80eec078a069900cd82bcc02da013f00ad8021c162d0017834981a942392068f01c180e040a06039303fc819640fee063f051781a8c0d3e0e0d033b81a8410a207f503fd8202c19be03e5000b836f4197e095108338129407fe002d0801808f404a2024500ea8073c035a077103d180174143200510671400b6128e019b01fc81a62002f06a5034981a7c0d42069b0680806a4110a088904438387c06d1000580048030c018a000b0428816dc017a009d005f80304259a07f503fc81fdc0ff6080b07938218c0e4a0721073f81c9c0dc20a890161806e407120391052d8374c071e06cf000b821ac000a080701ed822c2000b07f503fd81fdc0ff20e7f039281c9c0586001703da81c6c00a60085014c80944048a01cf089981dc40f3a00050016809f2000b0a05064a81cc40ff2067503fb8195c145e068d037e81cec0ff602d3000280b2414c20d2e8042c1c9c0f6a07f903fb808e414ce008506f582b1c10820d5903844021610c606bb017f83bda00a7085103fc81fdc128e019b038480fe407d6084104a883a12002f0727039283f840e25000b8004802f40186009d005f80304018a12cd040581bb40dd6069503688002c10ca047504e882d5412fe031104048200406060017015c806ac04c20053013e80a5c13ce01d503bc8478400df05b703744014e0dd602610376806ac0572080b034a811d42242113d035581ebc0e760c7903b182d54060608010404827440616031301888219410e207f9033181fdc0c920a2f034081b8c0ff60085045a8317c045e11e1098080754056201e900ef807b4112e0b0b0037803b400a6011503bc8395409220d0503ef8045c18fe012500fb807c4148e018307d981d6c02a610f6808bc07b410e206eb01f28048402f60741052381d7c0dca048704c340456101602fb041980b54002a10530205805ec021f011701f2402160dd602610376806ac057207af039d831e40ec6087103408198c0109) (ReplayFast.packedGroup 2 0x835000a8347c1a06033d02418203c08f9004b800282a44125208310615821b4121e086b04938249414d6082b0412823140f4a004b01e882484106a0d03040682fec06a6030f02508089c1f0e0d5d065481094033604c104888015e077e0d048025c2a44000a09290418830ac1cfa01f500f7811e410da090f04358249c124a0fa106d3832ac14d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x28b06ae832a41126094507b883584128e019b048883e04002a03d1049081094083a04ef0276801ae09ce03450275400561522091100fa811e424ce0c6d064680f2c097a) (ReplayFast.packedGroup 0 0xac21b4121e086b0493824941f420c11046281e9423ba035700a08078c0492))))
def a21 : List (Nat × Nat) := [(2,0xfd07c032413208503c81600a0035), (4,0x7e83a01ca0d506202b4152064), (5,0x7f83f41c20dd05f82dc138085), (10,0x3fc1fa0f807803a01c00d806b83441920c005f82bc1520a204c825812808604201e40e206903301900b0056028012008203801b80d4044019), (11,0x1ac0bf05b025c10a057), (15,0x7c03c010007f03c81d80e807103401600a002f), (22,0x7c03c010007f03c81d00e206802b81540a002f), (37,0x3f41f00f007003601ae0d1064830017c0af054826412c09403f01e40d205802b014008203801b80d405c019), (40,0x2e00f005b02b810007f03881a00a0036), (41,0x3e01e007f03c81d80e807103401600a002f), (43,0x3c81d40e606a832418a0a2), (46,0x23007903b81a80cc06402c010807e03801b808804001900a0048014006), (53,0x4001fa0fa07a037015a07c), (55,0xc906002e01400990428150080018), (66,0xfd06b034019e0c406082e814009e04a024811808a03081740ac055), (67,0xc960da06b01680ac042), (135,0xe8068032418c0c4044015c08e007), (138,0x6c02fc1700b705802a41400990440214050018)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29700f680944174a0d61013d83fbc1ee200db08c08298c119e00348001c3044118a07a501b880ddc000a0003033f822f40dba06e1036f82a440d7a001b006b803b401fb06df07688363c1a6e06d68070c078c051600d0806bc11e40219001b81b8819fc000a08bd054881af4079a06df0369819f40cc20647036e83044118a07a5017180bc406ee080b0412820ac1062086b04368046c0dae06d5018e80c5414d2076701128391401ae00e1000d8363c01db02990128803461e9a0892800dc3044118a000509338006c138a00fb06a883dec01a2087d019f83f5c14ce0955069a4006e03ea01ef04628078c0492028b06ae832a4176e042500ca83e3c098e00158129809ea00070c11046281e9405c602eb017880dc406ee000504058005401da0003000d8208c10ba032106a88046c04920a6b0494824ac1da20d8f07d54006e1016000501bb80b8c0f4a08c5000a80bc405d600ed00018020c11da001a8041c30440e46072503658036c01fa0fc307654006e182208c503d280b8c05d602f101bb8020c079a001b039381b3c01b600fd00f1809241126023b06a1802ce193a08f2800dc231406e2000507c88006c0bbe091d07cd8029e05160f9c800dc00141f2203cd039e80ddc182208c504ec81e9405c602f101b980dc4011a0d5d06548224c084a094707a681f54098e028b013f80a64174a00fb05fc808ec1f2e0f99006d803741b3e00cd052f829740d82097307cf81d440002014305228006c0eb2073f00538238c0345008d839e830440f4a037101bb8078c03b2029700f2809441f360ba5007d809d404ee097903aa836741f2e0f9906cf8095c011a0267002e4020e182200050535824ac01660d4f00414000e06ee02f1017580b8c002a00ed0608823140f4a037100028202c08f2011300018208c10ba032106a880424029e01e3012480a2c1ac2011b0492832a4022e0892808dc1cf411a5011783ea8202c1252092b00fd8036c12ca09270112806cc1efa023c8001c11e4101608ed06168000c1e7205df00fd8040c0e4501138393829ac021b01fb079c4040e08f20c11046281e94000a080b000181ff4079a0f3901f4807ec17920655033981a2c0df606cd0398828bc01b610a7007e8078c1aba0425026381304098a027b012c81c64077203bf005a83414102e05d9024f83ea201db0c11046281e94000a080b05488215c14d6092504768000c01660083013482474174e08e701458037408aa01a500d483e2201670005049283044118a07a504058319c18a60c2d00f180a2c19520893055682f84128e0e75048880f5418d9008380028249414d60c11046281e941a06083504908020c1aba0ca904498109c0faa095b01458031201070005053580a5c1f4e0aad05f080f5c083e09108001c0014125209250608823140f4a080b023c830ac03de01f500fd84a641a060b9f04b2819a40006026905db80a5c0106027b03328096417bd000380028340c106a080b04b282494182208c503d2802cc0cca03b901de82f7c04b2000304828064c018a01e301458357404f604c7021340316174a00fb0060c03741f1500b38681820d4124a08c503d28020c1aba0ca904498109c128e019b00ca8131c12220fa507dc8108201070d030334839f41f4207a500f1807ac052e01e700f480944174a00fb05fc8358401ba00cd073d83e0c032a066d012c8044c159500158608823140f4a02e301b880ddc000a080b0412820c410d6086d000a8177c04d2000d0060802d4018600db007e8040c021a01e30145802cc04f6008305d681d441582037101bb811e418560e8b05db83ddc124d00c3813483044118a092b036581b140e7a03cd05db80b2c052e08cf08c0809ea0183000d013483044118a07a501b880ddc152205ad053583e84124a092904938243c18ba01a905db839f411ce01e300ec80a5c04a201ef00fa803ec16c2027b07b88023423020a6305d68233c0e9a0034800ac21b410d608250608823140f4a02e301bb80014002a00b5005f801b4018200db007e8078c0492028b011d8363c12b6107d04938240c1e3e10ac8060c21b41062082b041283044118a07a5017180bc406e2037700028202c12560c5d036581b0c0e7a03cd069d80b2c0d8e031d018a834d41ef601e30145835741cea08928036c001406ee08c50608821ac10da00b50418830ac00d900bf83d2839b40e260709036781d640ea200db05d4803f2016b07a5073581b340e22070703ac81d4401b6076707e8401b608f2086d043583044118a07a5017180bc406e2037700028202c03de01f500fd801b401b600fd014583584000e0e8b038781c140eb200af83a882ea2000f024900f180434021200db0436821ac104a08c503d2835741952089303ea802f40e7a03cd016581094119e04c704d1802bc016a068303798199c0dfe064d0003801de00ee0f8e805ec21b410d60fa104938243c1cfa0f7e8036c21b410d60831041582094182208c503d280b8c05e2037101bb800141016092b032e819ec0d8206c5032181b0c0e7a03cd0490826740596031d018a8233c017a0d3501df80f0c00da0f7b0682839e408a6010d014581f7418de0d6104548131c0eb207510000809ec1a8a00b4805ec1b0c0d96092b046283de41af206c68036c190c0cba065f0322828bc13d20005049580f3410da06c3043581b140d82067b0365820c410560c11046281e941a6a041501df83dec1a0a01e3014581f741952089306b083ecc033e019500d981cc414460ca704f583484145100158436821ac1062082b0608823140f4a02e3017580bc406ee00050548829ac124a092904938243c002a0d3b07448244411fa0c290036820d41a06080d0025802b601b60d8f004ec09241749006d864680f441241004b8418820ac104a0bfb018e82272002b086d000282a44121e086b0493824a4124a0fa10535820c4182208c503d2830ac03de01f500fd839f4002a004b006d82e9403c6028b0654835841efd0015854880014125208310615839f403f601f500f7811e40029) (ReplayFast.packedGroup 3 0xd601f60bf9006d8037406aa00cf006680d440942003505db844dc0e16039905cb83dba006b08c5033781a1c0ca206f7038181ad412e608dd0485836441e81002384628224c195207a500858092405160d61000082edc226e1139060581c2a000307d5033781a1c0ca206f7038681c0c03660f7100cf839cc12e20001001183502001b02e3053f80f3c061a073d0435820c4104a0c11046281e9406e2037700f180a5c03d201ed05d28477401f60bf9006d80374019a0351025382a6401da026900068269c04f6017d00d2806a423020783052c81a0c006900ed840583dd40e19001b846281e941f4209250494824b4124e090f073e807bc03ea0269000682edc03c6))
def a22 : List (Nat × Nat) := [(0,0x17009a03c01ac0ce06602d014a08003901c40cc064030817c0ba056028010407003701a80c0032006), (1,0x3f41f00f0070035c1920c005c82a414009903f01e40b005002080d4050019), (3,0xa083fc1e00e006c035c1a20c905b02b81520a204b022010807903901c40cc06403081600ac050024010407003701a80c005e019), (6,0x5841fe0f807803a01c00d606883241800b905782a413208703c81c40cc06403081600a004101b80d4050019), (10,0x17807c02000f20760398160070035), (13,0x3e01e00e006b03381980c005b02a414408604201e40d2058028010407003701a80c0050019), (17,0x1600a083e01e00e006e03601ac0ce066031016c0b405282500f207103301900c2058028010407003701a80c0032006), (26,0xb005001fe0fd07c03c01cc0e006e03601ac0ce06603241880c005f02c015e0a905302941440a004a023811808804001e40c205a02c014008203f01c00dc06a03001600a0040006), (37,0x1fe0fd06882e415e0ad05502a405c02c), (54,0x3fc1fa0f807803801ae0d106483001720ae054828013207903481600ac05002080dc06a019), (59,0x2e00f004001c80e206603201840ba05a028013408403701a80cc06002f011007802400a), (65,0x7803801ae0d0064830015c0a904b022010808003f01a00c005002080e006e020), (70,0x16107f83f41f00f006483001720ae054826410e08003f01e40e206803081600ac05002080dc06a019), (78,0xb883000f206102080f8070030), (83,0x2f216007f83f41f00f0070030016c0a904c821c0f207103401840b00570280120082035), (86,0x1e00c004001e40e2068030814009e04101c00dc06002f), (87,0x141038813c06002f0100064018005), (89,0xfe06f034018c08703f01c40de02f), (90,0x1e00ce066030015c08404001c00a004101c00dc060019), (94,0xa083c01ae0d1064828810c08404001c80e206603201740ac05002400c005e020), (95,0x1fc0ce066030015c08404001f80e204101c00dc060019), (96,0xa204302100b404101f80f406e035), (97,0x7c03c01c00d706703241800b605702a412c08e04402100f205802b810407003701a80b8040016), (98,0x5001800a20430210100079030816808203801b80d4060020), (104,0x2f016007f83e01c00d7064826410e08003c81a00c205802800e0040019), (107,0xd7068032415209904381e40e2069), (112,0x14107f83e01c00d7064826410e08003c81a00c205802800e0040019), (118,0x2c20ff07803a01ac0ce064830015209904382000f207103301900c2056028010406a028), (126,0x17007f83c01ae0d005b021c10006802800d806002f), (129,0xff07e83e01e00e006c035c1a00c906002c015c0a9051026412c09404501e40d206102c01580a004101c00dc06a019), (134,0xe806b834019209904381e40e2069), (137,0x3f81e00e806b834019209904201f80f2069), (141,0x35c1920a604b0238110087)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 0 0xd817580bc406e601ef00fa800341952089304a381f5400460ba508ee827140069
def a23 : List (Nat × Nat) := [(6,0x7f83f41f00f007403981c00d606883381980c906203001720b605802bc1520a60528288140099047023011008704001e40e206903081600a004101c00dc06a0300140080032006)]
def s24 := carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits4 (runProg 6 (evenMask 34) (s23,get4 s23 0) p23).1 a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step23 {f : Nat → Bool} (h : Good4 f s23) : Good4 f s24 := splice4 h ok23

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s24 := by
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
  have h24 := step23 h23
  exact h24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2436 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2436 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2436 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2436 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2436 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 19, outRef (320+i.val) < 2436 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 339) : outRef (i) < 2436 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_3 : i < 192
  · by_cases hp0_1 : i < 64
    · have h := routePg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · by_cases hp1_2 : i < 128
      · have h := routePg1 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
      · have h := routePg2 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
  · by_cases hp3_4 : i < 256
    · have h := routePg3 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h
    · by_cases hp4_5 : i < 320
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 339 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 339 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 339 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 339 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 339 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 339 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 339 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 339 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 339 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 339 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 339 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 339 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 339 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 339 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 339 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 339 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 339 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 339 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 339 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 339 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 339 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 339 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 339 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 339 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 339 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 339 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 339 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 339 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 339 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 339 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 339 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 339 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 339 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 339 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 339 → wantedMask (newAt (2176+i.val)) = get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 339 → wantedMask (newAt (2240+i.val)) = get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 339 → wantedMask (newAt (2304+i.val)) = get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 339 → wantedMask (newAt (2368+i.val)) = get4 s24 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 4, newAt (2432+i.val) < 339 → wantedMask (newAt (2432+i.val)) = get4 s24 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2436) : newAt (i) < 339 → wantedMask (newAt (i)) = get4 s24 (i) := by
  by_cases hp0_19 : i < 1216
  · by_cases hp0_9 : i < 576
    · by_cases hp0_4 : i < 256
      · by_cases hp0_2 : i < 128
        · by_cases hp0_1 : i < 64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases hp2_3 : i < 192
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases hp4_6 : i < 384
        · by_cases hp4_5 : i < 320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases hp6_7 : i < 448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases hp7_8 : i < 512
            · have h := newPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases hp9_14 : i < 896
      · by_cases hp9_11 : i < 704
        · by_cases hp9_10 : i < 640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases hp11_12 : i < 768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · by_cases hp12_13 : i < 832
            · have h := newPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := newPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
      · by_cases hp14_16 : i < 1024
        · by_cases hp14_15 : i < 960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
        · by_cases hp16_17 : i < 1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases hp17_18 : i < 1152
            · have h := newPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := newPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
  · by_cases hp19_29 : i < 1856
    · by_cases hp19_24 : i < 1536
      · by_cases hp19_21 : i < 1344
        · by_cases hp19_20 : i < 1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
        · by_cases hp21_22 : i < 1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · by_cases hp22_23 : i < 1472
            · have h := newPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := newPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
      · by_cases hp24_26 : i < 1664
        · by_cases hp24_25 : i < 1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases hp26_27 : i < 1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · by_cases hp27_28 : i < 1792
            · have h := newPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := newPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
    · by_cases hp29_34 : i < 2176
      · by_cases hp29_31 : i < 1984
        · by_cases hp29_30 : i < 1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases hp31_32 : i < 2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases hp32_33 : i < 2112
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
      · by_cases hp34_36 : i < 2304
        · by_cases hp34_35 : i < 2240
          · have h := newPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
        · by_cases hp36_37 : i < 2368
          · have h := newPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases hp37_38 : i < 2432
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f h i hi
  by_cases he : i < 6474
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-6474 < 339 := by omega
    have rr := routeEq (i-6474) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 6474+(i-6474) by omega]
    change Replay.Sat f (wantedMask (i-6474))
    rw [ne]
    exact good _
