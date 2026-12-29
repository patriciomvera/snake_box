import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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




namespace C6NextNew
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xa70e332ef8bbc3288c8d056c1d40748c9c326c1cf07381cd3214c830730c7d31ec1cb31e4bd92f340972fa4be803e80f92f3cbce03dcbc82f180f62f1422c08b8230093c23b1fdc5f417c86ce1b306d707006d81b4c6d206e81b91b286c917fc5f618005f917e00e203845f017bc0e0 else 0x9e4a7769c694f91a14c521a706861a306ec1bac6fe3294ca49d267194fb45a62e685bf16a85b61838bf6182cbf515285514bf52f44bce74812c44da12fc51e1474c911470c8f9d1e71741903e80fac4180ffc46d1190f182f767273ca438d3c8cf223c48f119c582920a4c2950a582a9) else (if page < 3 then 0xba42e362581e564901e364481e1644590007798f807758f663d409c0278110043810d62c010c62bc10a04258a1626d89a9c6caa12a951dd29914fb299d1ae472d4ed281ca3041993f1411d0464184a25411560941653e34110917212c84a2444847231884323a48e821148e722f8df2 else 0x9dbe7509c81d9f1a998e51a9c6b61ab471c649472d1c9591a1c919219fee7979dee74f9c7dd0162045c817505ce630455571ddc7471b9c6d71b27f39f8a7a19e5a77a9db674e9c798d913b450c13f59139d3442611104309cb83930e59a7669d5a6c69ada67699679f9de274c9c702db)) else (if page < 6 then (if page < 5 then 0x432d0ca6d2dfc76560ed068c4e753b31a2e39d1fa83b25a2d39c9a297d65a2b7dba7519c85c392c00af77018a717684a746fc9bfb7651e8b700ca707679bf16cf4a35740ca386caca336ca9e4828d1d0028ddcfe7885b3473e994b270896073c49af26b5a04267280a9ff27e49e8e77c else 0x5151d1d50b9442743945150b5d0d83a14507461f6050b144c745144b744e811a0327fe9fde7e69e9679a9dfa7719d4a7224a312904aad29e4a5e03e80cd24c707122048f5c104901c13706921f80f1244705df727049fcb7fc50d142990c84341b544295ffd4335b50431db487d710a4) else (if page < 7 then 0x5bdd70480fd6f87a62040a0e28329fe679c9dce7549c91e305921644590163658f96838015688864d6165855e2b58420cc865561478a9fd0832e831a04a80d9ffe7e79d4e72356315a3563959e565d5db5561db954e154876ad55176c955754dd547843955476d1f765541db150bd429 else 0x89f2497295ca108b589fa27c09ef27b49f727d86bb1afc6bc1af47398ab23e08aaa2a98f722a88f605de17645da19be27619d23b589d22738ebe27289c63aa144444d05b80a0828983882920a885b683aa0e6833a05280fa0067fa9ea279d9e067749d5672579c16c95b156c35b096b9))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x94fe53e8ded15b45f515c45bd167496d25f93063858e1e4ba3fb90153fbd0053fe90e08dbd0e4929236b8db649e3c20f0a3e4a4ee93b62de351cd493564d4f3bb8c6d31accd88ad4cd78acccd68ac8cdb92de2b1336a2b092c8bb22eb8bb030d8c2e8a064a389fcc3330b0c32927227d else 0x95b2448946d718947656a593d69d5a4a42f5a5a50a90a9699956642c941969b962a508955e57c56a95ef90355e8936240695564099352568902e4d657aa40895454af53494b052d556c55ae4c4951e3e8930e5534e393b14e7d3904e5a4aa8f0a3bb8f064a7518e543929a3934bad340) else (if page < 11 then 0x6975a5e6a81a9f6a7661498466058b8198d663999466465fc972e5c863b193764f22bc64d62bb64ea2ba97999398ae65e297865cd6211886633d8cd8a198d28a165ce634628491897965ed17a75e8d79d5e6647094c652d91c653295ee53095e56d2947171a5c3e44b5c4e51f9119716 else 0x99a1e099059e0f907241598126019062666980e41a99d25ff998a6757605d5d7579d628fc9dc477423f877263f197d666472edcbe74a23c897723cb995e5d88e51c64719a65972526539949bb76ee5bc96f09c3270ae38d97bdc2e8e3e5e96b99ae86be5af46db63739759b6f8dca5d1)) else (if page < 14 then (if page < 13 then 0x9449fc37e51f887eddfba7efa4e193824e6982a4e3981e6ae98266b67d51f047c41f0c7c21f07991a695991268079e644d98de6357a8deae914dea7913a63a7aaa45099e26367ab268d98e267678d9e3579824337996431798a437799e43298a9e6a90d266a9899e669895e6c9a2e628 else 0x85fe5829a266c496126c28406119848657195ce67b95d611c848257095ca67a849a67e9af257499f26de83660f183d655d957e0fb958e6709ad256199ba6dc82fe09b8266097825609280aa028809a0259486523816264094965277f99fe17f79fdf804250c944601394525109436513) else (if page < 15 then 0x31ca4922ee63fa8f486c38e945e4a0ee83ca13684ea13e85da18223b96c623d96ca6a696ce5b896d25b78862217885a5a688965a788b21e587821de87761dc87b659887be1f3966659a863e18d863218b86266909a4a19e95de16a858a1618576160857e17695fa17e96066849a22178 else (if page < 16 then 0x252c948251c926248c809201c6149bba2399bb66ec879e6ea85b26e584266e183866d79b4a02d9b31fec7e65f229a75e8278fa67f99c6661738665098c5be69881b17983d9bc97818f2971588f5ee65a35b72595596257856d2564536a5504efa53c4bc2516463a4fe409a4ec93364af else 0x159d3831599173159100c158cd6c8e64b8886d03b2819c3b07b303af72cc3ab6b683aa66743a861e54a10e8d3820e8914b0e84fe40e80d6b0e7a3552e1c5780ed92313728dc736d8dad36a0d9e27ac9e2271c9ba26e09b726d89b526c89b1266098825e497725d497425b496b259495f))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0x44010fd43bd0ec3f68fd43f14fbf3ef8fbb3ed4fb13e84f9d3e68d253468d0e342cd073410d0233eccef33acce7338a1b92e1606d2e09f122df8b7b6c0cb7a66a4b792dd93aa2dd51772dcd0102dc8d742dbc7881dfc75386d457681a85737b3857272d056d6c0056c668056b61e94a3 else 0xa2728948179eba0001d3b72a9ca2727dc9a6e61b946e11b7b6dd9ac86b19ac36af9ab06ab5aaa6a9996c65a99696599957653d94d652194361dd87461c186c6c2d86b66b98695ca5497522948851f947c51ed47951e13714da93674d893574d593554d4934944d112844711154441104) else (if page < 20 then 0x15c4a7629a4a3a28a439b157ca171595c634b64b382cacb180c3448911d846014684591504528145c51506cc1b106bc48b11c045d116c0dc03680d80ea43350c60305033c0cd032c1a606901a207541b003fc0ea039c0db03640d703241e904481db07201b406a00a3a2ee8baa2aa8a4 else 0x8a9229d8a0e27b89be266894933d72460c972420c33dacf856a4da926a45fc932f192e333992c30398c96321f5a7d620cf7f51f797d89f756a21c8569f1c8378759e96fa9868619cf4058316054b14de340f503b368919936f8b6d1fe87f828687e91fb451678b561829eca3f58383ae)) else (if page < 23 then (if page < 22 then 0x8d5243690ba35390905798e7639a8e5a3958b1a53491d646b8bf62f68de23718da22e38e4a38b8e0e2e48d8a38a8e0637f8a8e2a18a7e3708d9a36489b226a89a03b58d663568bd62ea8992262898229c8a6a2b68ab62ab8a8a2a08a7a29b8a6628289de27589ae269899e25f892a2af else 0x977a6b297766af91fa6ca9aee6b89ace6b09ab265d9a3a61b997268c986a65b9a2a64797fa5fd988e5fa98d263397ee58d93de549962e4f6952258994ce4d293465039466518921a48192024728ffe3fe909a444910a44c8e0a3808f8a3e190c23678d963b78eda3638c6658e914a44a) else (if page < 24 then 0x28b9b105e622c25ecd27a79157b06c24d0d7ba817813919965674d537afcd5d108c3d55e4cd2a1e7949d65b46950589b2f0408feb076207040e00414a19edd7ffd15538109910dec35d953265e9b766db93f261e9b264fa9b1e6c593264cc97e24cb9aea4ca97da6b79ad64ab92ba5df else (if page < 25 then 0x8d09ff600ee37d5681afc8e7c68e00d44e00a982717bda34097100260875ed65ea61445dd43470841795122a1586fe09fe07d5cac8ca424216cc9ab7b8513a818db9c7e4dd5f0fe840134e417972b5acc4dd56a65aa4adf86a04d17c35acb86ca2d24778fdc34011418ccd9608cd1248 else 0x87a58d838b06af13397815660c4a00e689f6f8220e020005355799b48cb02bd8c9527c7c7d2990901eee7c609058c2c09f02762c805f8bec8b301e774817821291602639d88865d13b06bee3a18d0e25b7ac128b8b852915e2111a1ff0a1300443590d3cd1b8211ef18cedf0e666417d)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0x7871be46c51b1566e99b966edf207c861e6a2f28b8a2de8b6a2d68b2a2c28a9a2a28a5a28e8a2a2868a0a27a89ba26a895a24cb8b7c29f1578e5432400436158701fd296640351b40504e84b9753096de586523558c8e105dd88d94e7122a376c3512e396dd5d142b50084bc2514975f else 0x318cc5c2ea8ba36954ef73bf0ef812381eb08041f607dc1f4064818c061818e062819306140b802c80af02b00bb0e1c55b021c149816a0c1830a09d7d45f667d4df527d591864624a462db0b6b2da0b672d989ff296ca5c2858a152851865618d8626199604580d601408101f74c5e1b) else (if page < 29 then 0x1fb0a4445b1b8b808c0be4e5c6983ff16002908b6a387199044655f1654deaf14255fea274bd35e5175412100318a94338664a2e23fb22566ab08f86a9117129f1efb06645cb7dec43c7be61cd8cfc3b486a4cd57f0199c80801182d70b572d5436e0db436a0d98054014804c4b9d2e6 else 0x27f03c70864859215d75508c4279385c7f116f575e65c508307156277bf534d13d800b58a47ee529c0421aa57af08fe34665441d90768a436181e2f0e9cb70242973c13e1e198d120ae71bcc66040407f06d4bc75abe2ae8a5111b1521487443522715f890c8adc01f2da417b06a9cd8)) else (if page < 32 then (if page < 31 then 0x42c89095d488f60058bf47b049b48c0034a19dc130091c13b19e420f7de88d504dcbbf4e911f403b513e2935e736ef4415452625086a922446891f344b81390b1090703c617074e8b632804a025d61ecb44e4143123185e5a85ee923045905cedef34dfcd336388cfc41f9ab9726c8d6 else 0x287989889e48c007182c6895026309911ce003437c5d8d60f0245234020c27b5b3497d45d175c43acfac89b5964449883409702233f083427b0cfb446d91f90f804037c7632d3f9576589b9f143f390ff443d1130450db982ac6c213bc8035c8d0b30d783954131ff286acfb24d7e2ca) else (if page < 33 then 0x70f974f5e41e3806d91e07be23064f457515c8892e29144de2d941455c84b8f119c13228341365ad81357b14134031502736917611fa801804cc7ef5ce413f069d7a4018c21a006483b5c7cdc5010014105111a8421400a20b57378d2013e91f11bc151d1bb2201b8911200ec4205cb0 else (if page < 34 then 0x51c8000de8b6409fa29621f10af6fb629300b5d4e753405f0185472019892d010d73a23c49d86cc485520b0e675d1173d5dac83e20c09292ca596e37e83928a548364e013a95d4d76820fc7ff2e59eca11bcfa712a547d20e08317f09b2040d083751cd7675c917648d1c4e6007575b else 0x28bd24a0155201092b24a8fb35d694865cc4224224c92c263d28921008480cf19b7))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x81569a7d1a3b5212154259a097336e92630ad800103cc6492129ce10699ce06ea81e7215240a0b1cbdb2f7803202f40f408a600a038c8a50318120213552b096531e06ac11e35d571049ad359215825807cd418213887a075889964f098a4df0bd9071898d1b008572124855263098b else 0x1b9ea06011c12116f59d34cb9869a8182812f000e20328b831b4548f35e45ee303885917a41bd482c1bc0a74c7924756bd5644bdd702cdb47028206141c1d8062888d69f2406212cb9d419d78b03f0f856ae164c8bf43c37ffd7894be0da2455123767c21854730b9a2e0579c17203bb) else (if page < 3 then 0x3c652d31860a994998a7e67bca4a4b142b3a819a886112343213c5d74c5014c5e10aad72d024d077837550da07539ac71e4484e522c441a35de02fa5af2a060be5df8622e2754368a5f1b7814e10fca882bbd806029d85707d178a8d01bd2286496fa8189d9603580e36248d869d82e2 else 0x48a565048b53440c55f8c2e206c4057c6eb4ca008e1d58177171ce682130a60111c0f7a81a0427280013a818858150a4573a505836921dbba8193392179827044e0393c69b9b255e44539ba33f56f81ca1b80aa7475d1d68e1dbbd2961d076079c378e18584675092e0bd12b660a0304)) else (if page < 6 then (if page < 5 then 0x3641b907c55afa81aa06a81aa06674aa06a81aa06a81aa06a81aa06a81aa06a8182cf60e631986622043124df92e6dfe74d16a066e8da4629a038268e5fef077e023082e1c6a818bdf86bdf752a8031b5fe1ba1a819a8443965bf075e0d22d4c0100a91ad621e59607fe13462964151 else 0xa819847a8190cd64f5ba7a818549a81aa06a81aa0664faa06a7b02e6491851f6a52a06960aa064fee408a81aa06a8184f312f6a06840ea06a81933b8ffc53ea81aa066d12a066a4ea06a81aa06a81aa06a819aab4ca414aa8180f548a166a2d480da29d2a06a81a5830dfa39659b24cc) else (if page < 7 then 0x550ce8b8721b9c1301445a81a31d68daa060542a0668dea068af2a06053ea06a81aa06a8184bb5e3094ea81aa0621d2a06735ea06a81aa065b96a06a81aa061866a06a81aa062e0aa06a81aa06a8191dda81931ca81aa067fd2a06590aa06a81aa06a81aa06a81aa06a819c000df5a95 else 0x4bf425fa819ffca819408a818abd0579f47a819833a81aa065791c3ea81aa06a81982ea81aa06a818ac44cc2a06553ea0647423d8731d0558cedca7728832f82eaa060cb8967a819aa7a81aa06a81aa06a81aa063606a06a81a0138322684a81aa06a81a5c7a81aa0687b6a06a81aa06))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x2f700f1a818203a819c14a81aa0680a903d5fe845f1f1dcc93a8dbec81d14a2970c3c40cc0c1a5fe4be3970a2bf61607a27f956bb60ed77fa81aa06a81aa06a818aba5e02a06865482b1e8ea06a81aa06a81aa064306a06a81977992211960ebaa067021c074bfaa06430aa06a81aa06 else 0xa81aa06a81983da81aa06362c59806e831829fea06a81aa06a81aa06a81aa06a81aa06a818aafa81aa06a81aa06a81aa06a81aa06a81aa06a81aa062aaaa06a81952f671e3fe81e4d87376836a376cddc69eaa06885d4332f91404a81aa065974beb8c70be10014bbe2fb0be0564993b) else (if page < 11 then 0xa81aa06a81aa06a81aa06619aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa061306a067ddaa06a818452a8188dd0582a064deea06a81aa06a81aa06a81a30060dea06a81998a02008537032a066e92a06675ea06a81aa06 else 0xa81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a819438a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a819e93a81aa06a81aa06a81aa06a819540a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81a09ba81aa06)) else (if page < 14 then (if page < 13 then 0xa81aa06a819863a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a818a55a818aaea81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a8197a0a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06 else 0xa81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06049aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06) else (if page < 15 then 0xa81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06900ea06a81aa06513ea06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06 else (if page < 16 then 0xa81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06 else 0xa81aa060036a06a81aa06a81aa062272a06a81aa06a81aa06a81aa06a819ecaa81aa06a81aa0640e6a06a81aa069706a06a81aa06a81aa068b148410276a06a81aa061be577aa81929861c4c6ca81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0xa81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa0676fea06a81aa06a81aa06a81aa06a81aa06a819ed1a81aa06a81aa0624a1149181aa06a81aa06a81aa067f6ea06a81aa06a81aa06a81aa06a81aa06a8195b0a81aa06a81aa06a81aa06 else 0xa81aa06a81aa06a818840a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa067d02a06a81aa06a81aa06a81aa06) else (if page < 20 then 0xa81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa067b26a06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06 else 0xa81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06)) else (if page < 23 then (if page < 22 then 0xa81aa06a818d95a81aa06a81aa06a81aa06a81aa06a81894ca81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06 else 0xa81aa06a81aa06a81aa06a81aa06a81aa06a819e94a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a819435a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06) else (if page < 24 then 0xa81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a819da9a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06 else (if page < 25 then 0xa81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa0650d2a06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa0650c6a06a81aa06a81aa06a81aa06a81aa06 else 0xa81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a818ae7a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a8184dfa81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0xa81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06 else 0xa81aa06a81aa06a81aa06a81aa062b96a06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06) else (if page < 29 then 0xa81aa06a81aa06a81aa065142a064242a06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06 else 0xa81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06)) else (if page < 32 then (if page < 31 then 0xa81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06 else 0xa81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06) else (if page < 33 then 0xa81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06 else (if page < 34 then 0xa81aa06a8181d9a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06a81aa06 else 0xa81826d9716a066a640bfa8180c5a81aa06a81aa06796ea06a81aa06a81aa0679a6a06a818a62a81aa06a81aa06))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x4a015006801c00c00520240045481a4072029a9014809c04bc80a404e025af05380bc04f520a7014809e4c0a603300d8050027011001a9c06e027003d380bc04e007a701b80bc04f9c06e02f013ee02f013801e9c052027003e7014809c00f4e037014809f380dc052027dc052027003d380bc052027ce02f014809ef014809c00fb80bc052027a905280a404bc80d40520259202900c80340140094044004a501a80b404b9406a02d012ea02d012801694052025002d280d4052025ca03501480975014809400b4a02d0148097280b4052025b4052025002ea02d01480963005801c008003201600a00223009801c008003201600a00223009802c008003201600a00223009802c00e004001900b00223009802c00e004001900a00226407202100ccc8084032015e404201900acc8084032017e404201900bd902b806402f5c06e017003cb815c0320179701b806402f5c06e01900bd700c805c00fb806402e007ae01f00c805f700f806402f640aa01900af203500c8056540aa01900aca80d4032015aa03500c8056a806402a005d4032015002d500e806402ba8074032015e806402a005,0xd330ccf0ca00c710c440c150be60b820b530b240af50ac70a9a0a6b0a3d0a0e09e009b309840956092908fc08cd08a0083c080d07df07b207830754072606f906ca069c066f064205de057a051604b2044e041f03f003c3039403670339030b02dc02ad027f0251022401f601c9019b016e013f011000e200b400870059002c0000) else (0x9b84d66e12f9b8467f81dc07e0379b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03e01c00dc0640169b02d80ec03801b80c804c0169b02d80ec03e01c00dc04c016ee037013805ff01b809c02fdc06e03300bf701b80cc04ff80dc0660279a84a66a119fa07501e80d6680b401e00e006a0320120052680b403a00f00700350190092680b403a00f00700350190052680b403a00e006a0320120052680b403a00f00700350120053a80d404a015ea03501980975019809402be80d40660259902c807403601a00cc0440129902c80e403a01b00cc044012b303980d4067cc06e035019f603701a80ce5e1299702b80dc03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00ede02f013803ff017809c01fbc05e02b013de02b013803ff01780ac04f2d094cb4233f40da03d016cb015803c01800b40540240064b015806c01800b40540240064b015806c01e00c005a02a0064b015806c01e00c005a0240066d01e80b401bb405a025006ed01e80b4057b405a02b012cac24b5e0ab01780ae540aa03500e805c02b011002aac07602f015eb01d80bc057ac05e02d015f602f01680ae521199401a007003001480980480089402a007003001480980480089402a00d003001480980480089402a00d003801480980480089402a00d003801800a404c008,0xfd00fba0fa40f8e0f600efc0e980e340dd00d6c0d3e0d110ce30cb50c880c720c5c0c2e0bca0b660b020a9e0a3a0a0c09de09b10984092008bc088d085f0832081c07b8075406f006c206950667063a060d05f705e105b3054f04eb0487042303f503c70399036b0355032602c2029302650237020a01f40190012c00c800640000)) else (if page < 3 then (0x14806401a00b005002481180114806401a00b00500248110011a4092047022e3815c08e007c7033815c08f8e04f023801f1c0ae04f023d7027811c00f9c0ae04f023e3815c092047ae049023801f1c09e049023cf024811c00f9c09e049023d7027812408f4406201900a804802281080094406201900a804c02281080098a05502280171409a045002e5026811400b8a0550268116a813408a005ca05502681172812408a005aa049022801728154092045ca04d0248116a8134092045a084668008002080f80780380180082800c002080f80780380180082fc0fe03f017ff01f80bc03f7e07f01f80dff80fc06e01ffe03f01b80bff80fc07602ffe03f01d80de780bc03e010007a03a01a0072f40fa03d00ede81f407a02dbd03e80f406b7a03d01a80b7e80f406a02dfa04101e80b6080f406a01d8203d01a80b6f40fa03d01dfd01e80ec05bf407a03b01afa03b01a80b6e40f203900cdc80e4052019f20390148066e408203900cc101c80a4033e407203500cf20350148066e407203700cf901c80dc033c80dc0520198203901b8067901b80d4033c80dc06a029,0xcf10c8d0c290bfb0bcc0b9d0b6e0b3f0b110ae30ab40a860a570a2909fb09cd0969090508d608a70879084a081c07ee07c0079207640736070806f2068e062a05fb05cd059e05700542051404e604820453042403f503c60398036a033c030e02df02b102830256022701f801ca019b016d013f011200e300b50088005a002d0000) else (0x2ae12dab84a6ae119fe07702f815eac07602f01600ae052023005aac0d603b01780b0057029011aac0d602f01600ae052023005aac0d603b01780b0057029005aac0d603b01780b0057023005b5c0ae04700beb81dc0ae047d702f815c02fdc0ae05300bf702b814c08f7c0ae05300beb81640ae047aa853eaa135aa84beaa129aa8467e81d40ba055aa03500e805c02c01540a4044aa03500b805802a8148088014aa03500e805c02c01540a4014aa03500e805c02c0154088014d503a815408b5206901c80ac0540298108025a607302a814f4c0b6055029e9815c0aa053e605702a814ed815c0aa053a785369e149a784de9e135a784be9e12da784a69e119a703380dc05e028013c094046a703380bc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ede05f027811e9a129a603300d8050026812808800ca603300d805c028013409400ca603300d805c028013408800ca58496940ca035016809804b021002a940ca035016809c04b021002b2c0b604f025eb02d813c0979605b026812f5816c09a04bd604f026812ed813c09a04ba484de9212fa484a692119a401a00b00500248118088008,0xdb20d9c0d860d700d420cde0c7a0c160bb20b4e0b1f0af00ac10a930a650a370a0809f209dc09c609b0099a096c090808a4084007dc07ad0749071a06eb06bc068e0660064a0634061e060805f205dc05c605b0054c04e80484042003f203dc0378031402b0029a023601d201a301750146011800ea00bc00a60090007a00640000))) else (if page < 6 then (if page < 5 then (0xfa06d03580b7881b40d602de206d0358137e81c40da06bb403a00f007003481980c8048e903c81a4053d20790348127c81a4092029e903881a4053d20710348127881a4092029e903c81c40d3e40e2069014f903881a4093a40ca049014f10348194093e40e2069032f1034819c093e40e2069033d842536108cd801c008003081780b80580285801c008003081780b00500105801c008003081700b00500106f81fc0be04ffe05f027807f7c0fe05f02bff02f815c03ffc0be057027ff02f816c09ffc0be05b02bef81fc0c205fdf030817c09f840be04f00fef81840be057c205f02b813f740fa05d026fd02e813403bba07d02e8157e81740aa01ddd02e815409b740aa04d00efd02e815409bba07d03081770817409a01ddd03081740ab840ba05500efd03081740abba07d02e816fe81740b604ddd02e816c0ab5806c01e00c005902b0150091b206102c806708164092019f206102c8157c81640ae019c205902b8067081640ae049b205702a8066ae155ab853eae149ab84deae12f,0xbf80bca0b9c0b6e0b400adc0aad0a7e0a500a2109f209c4099509670939090b08dd08af08810853083d082707c3075f06fb06cc069e066f0641061305e505b705880559052b04fc04ce049f04710442041403e503b70389035a032c02fd02cf02a102720244021501b101820154012600f800ca009c006e00580042002c00160000) else (0x1ea07d03a80d7d40fa07502afd03a815406bf40ea06501afd03a81940abea07903a80d7c81d40aa035f20750328157d40fa07903afd03c81d406bf40f207502afd03c81d40cbd40e605501afd03a81cc06bf40ea07302af903a81cc06be40ea07302adc42af710aadc429f710a6dc42937109bdc426b71097dc425b71094dc42337004001c40dc06c03401400617007801c40dc06c03401400617007802000e206e03601400617007802000e206e03401400617007802000e206c0340140061e20ef03881be040fe071037f781fc0de02fef03f81bc09ffc0de04f017ff037819c05ffc0de067027ff03781ac05ffc0de06b027f781c40de04fe206f02780bfbc0fe071037ff03881bc05ffc0e206f027ff03881bc0cfc40de06b027ff03881bc0d70207d03881b7b40fa06d016fd036813405bf40da065016f681c40da02ded03881b409bc40da04d016f681f40e206dfa07103680b7e81c40da04de206d03280b7881b40ca04dfa0710368197681ac09a02d,0xb950b660b370b090adb0aad0a7e0a500a2209f309c509970969093b090d08df08b10883086d08570841082b081507ff07e907d307bd07a70791072d06c906650601059d056e053f051004e104b304850457042903fb03cc039e036f0341031302e502b70289025a022b01fd01cf01a001710143011400e600b8008a005c002e0000)) else (if page < 7 then (0x7f03d817c07ffc0f607701fff03d81dc0df0207f02f80fe040fe07702fc081fc0ee06fbe85e6fa171be8536fa135be84b6fa129be8466f80fc04001f40f40740360172f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc03e81e80e806c02e00f2f80fc04001f40e806c02e00f2040fa06d01ec081f40ea06dfa07b03a80f6040fe07d03dfd81fc0f603bfb03e81ec077f607d03d816fe81ec0d603bfb03e81ec0e7f607f03e81eff81f40f603bfe07d03d816ff81f40f606bfe07d03d81cef2171bc855ef2155bc853ef2149bc84a6f2119bc02000f207603a01a00b0038bc03e010007903b01d00b0038bc03e00f207603a01a00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f903c81dc073ee07f03b80dfdc0fe07702bff03b815c06ffc0ee06701bff03b819c0affc0ee07301bff03b81cc0afee07903b80dfc81dc0ae037f207703380dfdc0fe07903bff03c81dc06ffc0f207702bff03c81dc0cfe40ee07301bf903b81cc0afea07502a80d7a81940aa035,0xc930c650c370c090bda0bab0b7c0b660b500b3a0b240b0e0af80ae20a7e0a1a09b6095208ee088a085b082c07fe07cf07a007710742071406e506b60688065a062c05fe05e805d205bc05a60590057a05640500049c043803d403700341031202e302b502870259022b01fd01ce01a001720143011500e700b9008b005d002e0000) else (0x5682a414a085b505682a414bbc0be050027c12c08e00f6e02f014009d04a0230039b00b8050026412c0940446c82e4132019d904c82240337209904480666412a08900cec826412e019b904c825c033ac09e04c025c12408600b6b02d813c09804b824802dac0b604c025c12408600b6b02d813c097049021802dae097043805f5c16e097043eb82dc13e097d704f825c10f6e09f04b821f5c16e09904beb826412e087d704f826412fa80b404e026012a09200a6a02d01300950490210029a80b404e025412408400a5a825410a015d505a825410b6a09d04a80575416a09d04aea827412a085b504e825410baa0b504c825754132095042da826412a085b504e826412b9c0ae04f023c1140860076602b013808d04502100198c0a604b023811008700362029012808c04402140090207d03c81c6040fe071020c081fc0f20718103f81f40e30207f03e81e6fe17dbf85e6fe171bf855efe155bf853efe14dbf84defe135bf84befe12dbf84a6fe119bf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebf03f80fe07a03b01b80bc03e,0xddb0dac0d7d0d270cd10c7b0c4c0c1d0bee0bbf0b900b610b0b0ab50a5f0a0909da09ab097c094d091e08ef08c00891083b07e5078f07600731070206d306a406750646061705e805b90563050d04b704610432040303d403a503760360034a0334031e030802f202dc02c602b0029a0284026e025801f40190012c00c800640000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x1e60b705a82ceec16e0b5059f702f81600af055029811d7c0b005782a814c08e0177702f81600af055029805ddc0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e0175f82bc11e02fbf057829c05fde0bf057829efc15e0a7047df82bc15608fbf05782ac14f780b005682a814808c0167602f01600ad0550290059d80b005682a814808c0167602f01600ad0550230059d80bc05802b414808c0165e82b411a02ded05e82b411b7a0ad05280b7b417a0ad052de82b414a08dbd05682ac11b7a0ad0558296e815c0ac055828811402aea05d02b01560a204500abac15a0ab015f582bc15a0abbb05782b4157d00b805802a414c0a40445c02c01520a60520220051d00b005482981480880147402e01600a90530220051d00b805802a41480880147482a414e029e605b02b81500a7051009b9816c0ae053828810c026b7053821c04fce0b7053821ebc14e087013db82bc14e087a9053821c04fce0a9053821edc1520a7013f382dc1520a7b7054829c10f5e0a9053809ebc1520a7043db82bc1520a7e405a02b01500a50510093901580a80528288108024e405a02b014a0a204200939416a0a5012da829410a025e505a829410bca0b50568296d415a0a5042f282a414a025a9052821404b6a0a905280979416a0a9052da82a414a085,0xf410f120ee30e8d0e370de10d8b0d350cdf0cb00c810c520c230bf40bc50b6f0b190ac30a6d0a1709e809b9098a095b092c08fd08ce0878082207f307c40795073f06e90693063d05e705b80562050c04dd04ae047f0450042103f203c3039403650336030702d80282022c01d601a701780149011a00eb00bc008d005e002f0000) else (0xff06082fc16f820bf05b827f0417e0b7057e082fc17603fc105f82ec15f820bf05d82dff017a0ba05a02b013803cfd06082f407b820bd04e80f7f41820bd04ee082f415a03dfd06082f415b820bd05682770417a0b501efe830417a0b5c105e82d413b820bd05a82b70417a0bb01efe830417a0bbc105e82ec15b820bd05d82d6020f906082e7e01720b605a02a0130038f906082e4073f20c105c8267041720a901cfc83041720a9c105c82a4133f20c105c82d7041720b504ce082e416a0a9f906082e416f820b905b8267041720b7054dc82dc16a039b905b82d4133820b905b82d6f81700b7059029812c036f605f02e016e0b205300dbd81700b7059029812c036f605f02e016e0a604b00dbdc16e0a701bdf82dc14e037f705b82cc14fee0bf05b82cefc16e0b304bdf82dc1660a7c105e82e416b780b805a82c814809401a7a02f01700b50590290069e80bc05c02d416409401a7a02e016a0b20520250069e80bc05c02d414809401a7a82f416a0a5f505c82d412b720b50528256f41720b504afa82d41660a5bd05a82cc06bea0bd05a82cef416a0b3052f902e816c0b40598288125e40ba05a02cc1440920195b82d4166033,0xdbc0d8d0d5e0d2f0d000cd10ca20c4c0c1d0bee0bbf0b900b610b320b030ad40aa50a760a470a1809e909ba098a0934090508d608a708780849081a07eb07bc078d075e072f070006d106a2064c05f605a0054a051b04ec04bd048e045f0430040103ab035502ff02a90253022401f501c6019701680139010a00db0085002f0000)) else (if page < 11 then (0x1d40da066032c18408a02575036819c0cb0610228095d60cf065812f6c19e0cb025ed833419604beb06d8334197d60cf066832fe41d20d9064f403601a00c90630310111b00d006483181880880247403401920c60620220091d00d8068032418c0880247403601a00c90620220091d20d90688327641a20c9062f4832418e0c5e606b033818e0c2043011b5c18e087023eb833c18e047d7067831c10f920c7043811f9c1920c7043eb832418e047d7064831c10fce0d7064831f3c1920c7023e7832418e087e7067832418fae0cf064831f641aa0c9062f203301900c50610210089c80d406603141840840226a831410a045c9062821408bca0c90628217541920c5022ea832418a085e506a832418b9a0c90628117341920c5042c001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700b00204001820be05e02e014004080030417c0bc05802800810006082f81700b00500102000c105e02e01600a00204041820bd050c041820bd058e082f41720b180830417e0a180830417e0b180830417e0b9c105f82f4163820bf05e82e7f817e0ba05b02b813c03eff05f82dc15ffe0c105f80ff0417e09f01fff830417e09fc105f82bc07ffe0c105f82bf0417e0af04fe082fc16e03f,0xe890e330ddd0dae0d7f0d500d210cf20cc30c6d0c170bc10b6b0b150ae60ab70a880a320a0309d409a509760947091808e908ba088b085c082d07fe07cf0779072306f406c5069606670638060905da05ab055404fe04a7045003f903a2034b031b02eb02bc028c025c022c01fd01ce01780149011a00eb00bc008d005e002f0000) else (0x7083741b60d5f906c83240b3f20d90648267e41c20d902cfc83841b2099e106c8324133f20e106c8327e41b20d5064f083641aa099f907083641abf20d906b8327841b20d704cfc83841b20d7d906b8354193c20d906b8357e41ee0d906bfb03781b00d706903180adbc0d806b834818c09602b7b03601ae0d206302580adec0de06c035c18c09602b7b835c18e097df06b825c0afee0df06b815fdc1be0d704bef835c18e057df06b831c12fee0df06b831f841ba0d906afa03601aa0d206202500a9e80dc06c035418809402a6e835418a055dd06a831412bea0dd06a8317741aa0d304afa83741aa0d3dd06a834c18be40da06b03501a60c20496d03581a80d306102480a5e40da06a034c18409202979836c1ae0d3d706a834c0a7e60d706a834f6c1ae0d5069ef034019e0ca063023809ddc0d0067832818c08e0277703781a00cf065023809ddc0de068033c18c08e02777837c19e04fdf067831c09fbe0cf063823fbc1be0cf063ef833c19604fdf067832c11fbe0cf065831f701a00cd065031011804cec06803341940c40460133b01b80d0066832811804cec06e034019a0c404601337419a0c5026ee833418a08ded06e833418bba0cd0658137341960c5046ee83341960c5,0xe570e280df90dca0d9b0d6c0d3d0d0e0cdf0cb00c810c520c230bf40bc50b960b670b110abb0a650a0f09e009b109820953092408f508c60897084107eb07bc078d075e072f070006d1067b062505cf05a005710542051304bd0467041103bb038c035d032e02ff02d002a10272021c01c60170011a00eb00bc008d005e002f0000))) else (if page < 14 then (if page < 13 then (0x3c41da0eb056fd03b81d80eb06502a80d5f00f007483981c80c80347803a41cc0e406402a00d1d20c905481a7e41d20a9034fc83a4192069f90748324153e20e906482a7e41e20e9054fc83c41d20c9f90748394153f20e90728327e41e20e9072fc83a41ce0c9f907883a41cfe80ec07403941880a40327083781b80d806802800c10007083781b80d80500182000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c101070837c1a301070837c1bbc20df06e8347841be0dd06cff037c1b40d606702780bdbe0d7067827ffc1be0d7067ef836c1ae0cfe106f827c0bffe0e106f817ffc1c20df04ff0837c19e05fe106f833c13ffe0e106f833f841be0d702ff0837c1ae09fff070837c1afc20df06b833f841be0db02fff83841be0dbe106f836c19fc20df06d835ff01c00dd06d033013805cfc06e83681a80cc04e01737419a09d02efe837419a09ddd06a83340bbba0d50668277841ba09d02efe83841ba09de106e83340bbc20dd0668277f41c20dd066f083741aa05de106e835413bfa0e106e8357841ba0d5066ee836c19a05ddd06d835419bc20dd06d8177f41c20dd06df083741b60cd,0xd9a0d6b0d150cbf0c690c3a0c0b0bdc0bad0b7e0b4f0b200af10ac20a930a640a3509df0989093208db0884082d07fd07cd079e076f071906ea06bb068c065d062e05ff05d005a105720543051404e504b604870458042903fa03a4034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7c83dc1d2079f907b83a41730107c83dc1b30107c83dc1d3f20f707a82e7e41ee0f5074ff03dc1e40e606b02d80edee0d705b81dffc1ee0d703bff83dc1ae0b7ff07b839c16ffe0f7073835ffc1ee0f305bfc83dc16e077f907b835c0eff20f706b82dfe41ee0e705bfc83dc1ce0d7ff07c83dc0effe0f907b835ffc1f20f7073fc83dc1e60b7f907b83cc1affe0f907b83cff01ea0f20720350168074f907a82d40ebf20f506a81d7e41ea0d505afc83d41ca0b5fd07c83d40ebfa0f907a82d7f41f20f506afe83e41ea0e5f907a83cc16bf20f50798357f41f20f5079fd03d81e80f306902c80e50007883b81d80e806801c2000f107703b01d00b00384001e20ee07603401600708003c41dc0e806802c00e10007883b01d00d005801c3f81e00ef075039819c06efe07803bc1d40e605701bbf81e00ef073033815c06efe07783a81cc0ce05701bbbc1ce0cf057f883bc19e0afff07883bc0dffe0f1077833fc41de0e7057f883bc1d60affc07803b41d40e406601b3f01e00ed075039015806cfc07683a81c80cc05601b3f01e00ed072033015806ced06682b40dbda0e506682b7f41da0e5056f883b415a06dfd07883b415be20ed07282b7b41d60cd056fe83b41d60ad,0xe370e080dd90da90d790d4a0d1b0cc50c960c670c380c090bda0bab0b7c0b4d0b1e0aef0ac00a910a620a330a0409d509a60950092108f208c3089408650836080707d807a9077a074b06f5069e064705f00599054204ec0496044003ea03bb038c035d032e02ff02d0027a022401ce01780149011a00eb00bc008d005e002f0000)) else (if page < 15 then (0x34e026d282934a024cc82632e096cb805b2a094ca8053fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301960ca4001fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301960ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e607283901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301960ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707283901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301960ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301960ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d906b83581aa0d306903301960ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d906b83581aa0d406983481960ca4041c20c1040c041e20e1060c041f20c1040c041f20e1060c041f20f1070c041fa0e1060c041fa0f9060c041fe0e1060c041fe0f1060c001fe0fa07b037817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1de0df05fff83dc17e07fff07b837c17ffe0f707781fe000fd07d03d01d80dc03e4001fa0fa07a03b017807c8003f41f40f406e02f00f90007e83e81d80dc05e01f2000fd07a03b01b80bc03e7e837417a07dfd076837417bfa0f505e81f7f41ea0dd03efe83d41ba0bdfd07d837417bfc0fc07d83c81d40da03d7f03f01f60f207502e80f5fc0fc07d83c81b40ba03d7f03f01f60ea06d02e80f5fc0fb07903a81b40ba03d7f83ec1d60dbff07d83cc1b7fa0fb06d81ee000f907b03d01d00d805c4001f20f607a03a01b00788003e41ec0f407402e00f10007c83d81e80d805c01e3e41ec0f407403601700788003e41ec0e806c02e00f10007c83d01d00d805c01e3e41d20b903cfc83d41b20b9f907a83a40f3f20f507482e7e41ea0e906cc041f20f506cfc83dc172079,0x1a9a1a841a6e1a581a421a2c1a161a0019ea17f315fb1403120b10130e1b0c230bf30bc30b930b630b330b030ad30aa30a730a1c09c5096e093f091008e108b2085b080407ad075606ff06d006a106720643061405e5058f053904e3048d0437040803d903aa035302fc02a5024e01f801a1014a011b00ec00bd008e005f002f0000) else (if page < 16 then (0x3e418a09903c8114033ba0c504c817408a019c9062826409204500cfc82fc13207901f80675c17e09902b80fc033920a504c812404a019c5052826408a02500cd682a412a02d014805601080402080ff83fbfa0fcfe81f3f60fafc81e3ee0f6fb81dbea0f4fa81d3e20f0f783bbde06ef683b3da06cf481a3c2060ef837bbe05eee8173b20d8eb835baa0d4ea8153a60d2e7833b9e04ee683339a04ce5832b92048e3831b8e046e283138a044e081037e0bedf80fb7a0bcde80f3720b8dc80e36e0b6db80db6a0b4da80d3660b2d980cb5e0aed780bb5a0acd680b3560aad482a34e0a6,0x71a06d10688063f05f605ad0564051b04d204bb04a4048e04780462044c04360420040a03f403de03c803b2039c03860370035a0344032e0318030202ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x2d806c013b404980d2d0068013ae04980bab805c013ac04980b2b0058013a804980a28c12726023fc04581f3f00f800bf004581c3c00e000be00458183800c000bd404581533809c00bcc04581333009800bc804581232009000b8b021db022c06d6c036005da022c06968034005d7022c05d5c02e005d6022c0595802c005d4022c05150028005d1822e2c0471601393005fc835415e07902a80bf1c15e0a902380bc0537a0af05480f405e029f905682a40f202d014ea82b415205501680a71415a0a902280b40535e0ad05480bc05a029ff07c82640fe07900cfc83c41320790388067e41ba09903c8174033f20d704c81e40ae019f106b82640e205700cf7835c13206f02b8067b41ae099036815c033d20d704c81a40ae019df06b82640be05700cee835c13205d02b8067e41a609903c814c033ae0cf04c815c09e019f906582640f204b00cf8832c13207102580677419609902e812c033ae0cb04c815c096019f906482640f204900cfa832413207502480677419209902e8124033ae0c904c815c092019,0xc420c200bfe0bdc0bba0b980b760b540b320b1d0b080ae60ac40aa20a800a5e0a3c0a1a09f809d609b409920970095b0939091708f508d308b1088f086d084b0829080707f207dd07c807b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then (0x32015c04801757010c05d6c0ae01b00bad015c0340177e02b00f802cf005601c0059c00ac03000b3501580540166702b009c02ccc0560130059900ac02400b2b008602cb605600d8059680ac01a00b2b815802e0167e02a00f8028f005401c0051c00a803000a3501500540146702a009c028cc0540130051900a802400a2a0086028b605400d8051680a801a00a2b815002e0145602a0058028fc05181f3f00f8023f005181c3c00e0023e00518183800c0023ce027008f3014604ccc026008f20146048c8024008ed806c023b405180d2d0068023ae05180bab805c023ac05180b2b0058023a805180a2a0050023d604c0158031980980260062b813002e00c7e024c0f9f807c009f8024c0e1e0070009f0024c0c1c0060009ea024c0a99c04e009e6024c0999804c009e4024c09190048009c9810ed8126036,0x9d209a309810952092308f408c5089608670838080907da07b80789075a072b06fc06cd069e066f0640061105e205c0059105620533050404e204c0049e047c045a0438041603f403d203b0038e036c034a0328030602e402c202a0027e025c022d01fe01cf01ad018b016901470125010300e100bf009d007b0059003700220000) else (0xbf45e7b4c593fc07801f00e1f80e003e0183c01c00700307003580c0056fc06a01f00a9e00d40380153801a806002a6b03500ac054fc06701f009de00ce038013b8019c0600276b03380ac04ed4067015009dfc0cc03f0133f019807c0267c03300f004cf006601c0099c00cc0300133581980560266a03300a804cce0660138099fc0c803f0123f019007c0247c03200f0048f006401c0091c00c80300123581900560246a03200a8048ce0640138091980c80260123f00f8043f0038010f800c0043ce027010f3018604ccc026010f20186048c8024010f3018004c0207e02d80f8036f005b01c006dc00b603000db5016c05401b6702d809c036cc05b013006d900b602400dad8086036fc05a01f0069e00b403800d38016806001a6a02d00a8034ce05a0138069980b402600d32016804801a5a010c0696c0b401b00d3f015c07c0177802b80e002ee0057018005da80ae02a00bb3815c04e0176602b809802e,0xb100af80ae00ab10a820a530a2409f509c6099709680939090a08db08ac087d084e081f07f007c1079207630734070506d606a706780649061a05eb05bc058d055e053c051a04f804d604b404920470044e041f03f003c1039203630334030502d602b402850256022701f801c9019a016b0149011a00eb00bc008d005e002f0000)) else (if page < 20 then (0xb6013b601fec03f6c03bd8077a00be804fe01dcc027a2051b1018d08086880871010c2009a200dc401b080361007f80363c01f3c05e00f9e01f007de01f007cf007801ef007801fe00f003c68036680b401b3403a00db403a00d9a00d002da00d002f401a0059600b89004c90148026900c80264802400b4802400b900480164802400f4802400f9004801e3809c00f3803c00f1404a0058a015002ca015002c5006801650068016a00d002d401200587003c280161801e3003cc00f6007e005e2c703e046efc9c63bc48611,0x660064c06380625061105fe05ec05da05c805b505a0058b05760562054f053c05280515050204ef04de04c904a80487046704460426040703f203d103b00390036f034f0330031c030702e602c602a50285026602450225020601e501c501a40183016301420122010300e400cf00ba00a600930081007000600048003000180000) else (0x49821e2c10f86085a3042c982162c10b0e085f6073019f7039814fd81dc0e7d40e6053ee075039eb02580afd81ac057ec0d604bde06b025ed035812fd81b40d79c08e027ee067023ef033809f4819c08f9408a025ea065022ed0328117a81a40cbb40d2065f3039f581af9c0cfca065e6067f605b025fb02d814ed814c097740b6053be05d02df102881278814409f1c08714087ec07602bf603f01dfe03d01df102080c7880c4053c406202d82031016e202d014f101880bf101780a65011e10108066080840330404201d8403a0198403e019fc03e00fdb02ddd80ee7c03f3a01db603bb600b,0x7370722070d06f806e306ce06b906a4068306620641062005ff05de05bd059c057b055a0539051804f704d604b50494047304520431041003fb03e603d103bc03a80387036603450324030302e202c102ad0299027802570237021601f501d401b3019301720152013f011e00fd00dc00bc009c007c00670052003d002800140000))) else (if page < 23 then (if page < 22 then (0x27c117b609dbb04ece822e7c13b26013d3049d9824e5c1272a093d0058028011c08c0446882c744143620a1d1044d882274411b6208da1046c682274411f6208fa1047c782263c11b9e0af047e7827c11f5e09f047e7823c10f5e08f043cf823c10f9a0ad046e6827411b5a09d046e6823410b5a08d042ce823410b1600bcb045d5822f24152089a904c822724112085a9044821664112085c9044821ea4112087c7053821f1c12e087a704b821f1c11e087a7047821e5c11e087c7044821e9c112087c505282171412a085a504a82171411a085a504682165411a08595044821708144092045021810946087,0x762074d07380723070e06f906e406cf06ba06a5069006470632061d060805f305de05c905b4059f058a05750560054b0536052104ff04dd04bb0499047704550433041103ef03cd03ab03890374035f034a0328030602e402c202a0027e025c023a021801f601d401b20190016e014c012a010800e600c400a20080005e00150000) else (0x3b41ca0c5f50768397a41ca0c5f50748397c81d40e60720308145e60ebf3073f5839fcc1cbd60e5e7072fd836c1a7f60df06def836c197be0db069fd83741b7ba0db065ee836c1a7be0dd06df883841a3e20d1064f08344193c20d1066e88334193e20d1067f0834419fa20cf064fd82fc1777e0bb055df82ec167f60bd05dde82ec1577a0bb059df82f4177e20c1058f882c4153820b1054e082c415be20b1057e082c415f660a3a7051d2828f841820a1e1050826704142099c105082778414209fc1050827f7c17e09fdf04f823efc13e08fdf04f825efc13e097dd05e82777413a08dbd04e82377413a095bd04e82567412a08dda05d02781380920456d82ef6c13f7609f,0x832081007ee07cc07aa0761074c07370722070d06f806e306c1069f067d065b0639061705f505d305b1058f056d054b0529050704e504c304a1047f045d043b041903f703d503b30391036f034d032b030902f402df02ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa0088003f002a00150000)) else (if page < 24 then (0x1f80e0056018007a01dfd076036c1a00cd0650310099fe0c105e02e01600a00206802c014008b0447e83841820b805a82c008170078032010006e0340140090030fd07083601a00c10300177f41c20c105c02c015a040fd06e034019a0c40568133841b00d506803041500a003e0180051fa0e106c03541a00c105001834418c0a604b022010e006fe06702000fe07603701780a004f02300f801dd00d806a83341920880245c41f008003c81d80d005801c5c02d415a0a90530220051c00a20490218108060f107382e01520a604400a2980cc06401b00b805002401100197104e017007802000e80500190007f83041700b705802800815008604200a26010c08400c5b0218108036c80430210091fc0b604001fc0ec05e02780e006e02f014805a8c0c602b012008e042013801b901a80cc0628308108055026ca015006801c00d4060029002f602c014608c0164a015006801c00c005e029003fc83c41dc0e106802c0152070b802000fa07103701a00a0030016f203501980c804201100480140060025c01e008003f81c40d004f0184001c20dc06c0340132060c105e82d4146071036df02c014608e0175e01f008003e81e40d005801a80a6c00e004001e40c205e0280066fc0fe06502000fe07d03b01b80bc04c025810803c01c009002b280d405a026012c08403a00f007002400af507982cfd41e60d3fb07a83cfdc1ea0f3fb07582afbc1d60cbfb07783afb41d60abfb07683afbc1da0ebe7063829fdc1ce0a7f7073831fbc1ce0a7f7077839fa41ce0a7e9073831fdc1d20e7ef074839f9418a0a5f50728297d41ca0c5,0x1281123811d5117f114310ed107c10260fd00f7a0efd0e9a0e440dad0d570cf30c9d0c540bfe0b8d0b290ac50a960a670a380a090972090e08ab0847080b07a7074406d3065705f3059c0553051704a60442037602ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (if page < 25 then (0x6d03041740a1049022b0414607d03881b7501980c805702a814c084022009002800c004ee06f036c1a00cf066831811d7807f83dc1ae08003c81a00b0038fd076036c1a00cf0668230099f20c905c028013209604a5e416c07601f00e006e02600b6301980ac04e023810804401200500180094e06701c40bc050027811805e00ef805402000f207403401600700300148098011c009804001840b005702780e006e02000c8022000ff07083601a00cf0500183f41b40c105e827812408a8003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e6072038c1c00df06f03701b60da06c835c1ac0d506a034c1a40cc06583280c4e4066032010805e02d015808802400a0030012e20ae037014006002f016809804a0200070022000e106f03401920a004c8183fc1e20c105f02e01400408003e41ec0d806a830416a0788003e41820be05802640815406a02d00e805802b01100780380120055602a00d806801e00e006002d01480900180088003041760b80580280081a00b0050023811000d8003fc1f20e806c035c170078e606b033818e0c2043015c09f6f8b2609e04e00780392902800c004000e0060023841ba0cd04302100a9b40c105f82dc1380920455a02a00e806801e00e006a03001480900280088c82d00e803c01c00d4048014d404e026012a09204201540330006c034017a0ba051828013c060ae043021005de008604201c33810c0840277c03c01d20e4064031c0d1fe0d806b834818c09602b7802b010007d03881a00a003c01800b404800cb882b00d803c01800b404800ce706482e01600a9044021c0519e0c905302581100870036a0218108054cc04302100996808604200d2fc0fe07002000ec071030015c09e03ebf03f810007f03b01c40bc04f01f5801c008003c81840ae0500278083f41f00f407803b01c00dc06002f010007c97032015c07f038812007c030013003bf41e20e106c0354140060cc051024810c0840264001fa0f407602f015609e04e024811407ccd06482c015a0a00470223f817e0b601f80beb010c0840167403601a00c905c02c01520880438120051dc0be05802bc14c0870177f83681820bf04e0248115d20c805481e40d2048fb06f82fc1380920457f03781a00c604701c40de02f,0x1a1b19d219961900189d182c17c91773170f16851614157d14e61482142c1234119e110610a2104c0fe80f910f070e700e190dd00d6c0d090cbd0c660c1d0bc70b300acc0a6909f809c9099a096b091508bf082807c40761070b06dc06ad067e0600058f051e0494041603c0037702ec0296025a022b01a1014b00f500ac00630000) else (0x3f607f03ed2013208903401600a00490237302d81500a7051021806e029bc83580ec05e02c015c08c0169702b80fe07101b80bc04c00e80030416a0b005682a4140040bc03e00fa07903b01a00b00389702b80e204f01f00bc04dc80cc0640278134096042011004801400600264c2f4f7037819e0ca063013a000ff07703741b60d705f01fad0108074037011007803801900b8048014004a981080440120050018009fc0bf05d02d815c09e03f80dfa01b00c90630310091be0dd05f82e81380920454a015006801c00dc05e0290046d030417e0af04e02481157003f81f40e206e034014009a0308003841bc0dc06c0182fa0f004001c40d806802800c2300e1050816007001900a0022000e106f03601920a00307883841bc0d80608182d813c09804b824810c03700ced02fc15609e04e02481154407001900c005402401140094406a83240c80540240114084004d006082bc13e08c04464831815e0a604b021c00dc00a9052818005a025cf06682c014009d0470222900c803401600a004f024801ff01c00dd06d035013807d02aff83e41820be05802a4140040a703380ee06e02b814009e01700764a31082e80755606b01fc0e605e02c015c0aa046d406603141840ad0548294089d00e106a83401920880428123541780b805a82c8148034ec070836c1a00cf0668230099b80cd05e028013a094e806102e01600a905302901440920456683241480940440217bc1c00af03881bc0c17007802000e206b0340140061840a90510248114089b803c00fe07103601a00a0030fd07c83041700b00568280081c00be05802a814c08e03000badf164c13c09c0108067701820ad050027412801cb404201d008803c01c009002800c004fe07d03d81980c804201100780380120057203501980c805a02100e804401e00e0048015820b103800a3c41dc0e807083041600708003841b00d50680334140060da06082f416a09e049022bfc1e20e106c035c140060e806c035c19e0c904401231815e0a904b023410e006,0x172e170b16a7164415e0157c151814b4145d13c713af13661302126c121511b21169111310af10590fe80f9e0f3a0ed60e7f0e360dd30d7d0d190ca80c5f0c090bc00b6a0b060aa30a4009cf099d092c08c90866081007ad076406e7069e065505f105a8054404e1047e043203dc036002d70241021201bc0158010200ac00560000))))) else (if page < 30 then (if page < 28 then (if page < 27 then (0x6c706d016b631a7419c04ed3c67506601333b8330099a78cea0c802469c33983200919dc190048e046ed07001837783800c1dac1f807ced4743ddc6c7dd86c5d8c69fd8869dd3c677d38675c98625c94623c74613c445fbc405f9c3c5f7c245ebc205e9bf05d1bec5cfb78595b4857db882b015006c03400f005a0290130093fc1fa0e106d8340140060ff070837019e0c10307e03801ba0d406601735016809c04a82100aa035ec06082d41600ad0548230059f407c03d81c80d405a01d00780380120054001f80c105c02d01600ac050027008003ca781400600200070030011c20d705f02dc14009f047007b5c1aa0c105c02dc16a0a904cfb03041700b7053025807e036a281080440120050018009e80bc05d82e016e0b504a00d2580ac03e81340780300168093d81ea0be05e82e016e0b504b00da000c105c02dc1600a002000ff7719d41b403bbf03f810007f03d01d80bc02fbe03f010007f03e81d00b805b01e7202d01500a5051021006a029ff078830416e0990205e01f008003e81e40d005801a8067d01820b805a82b415209401a5c01e007f03e81c40d8050017f302b81500a7051021805e029be03f010007f03e81b00cc06402e010807802200f007002400a9402a00e204901c00a4049820bc05c02dc1600a002000fe000f907403601820b805b82c014e0a003c0102500a803400e006a02d01480235019008403701a80cc05202701100480140060027602f01600ad04600d4058029012c001f20e806c035417007d03a80d7fc1fa0da06082e01600a004e0248114040,0x11ff11da11a811761151111f10ed10c810961071104c1034101c10040fec0fd40fbc0fa40f8c0f740f5c0f440f2c0f140efc0ee40ecc0eb40e9c0e840e060db00d670d1e0cc80c650bdb0b500af90a960a3309d00979091608b2084207de07ac074806d70674062b05ba055704f3049003c4036d030a0272020e016b00fb008a0000) else (0x17107301d80dc068033811804d2907301d80dc068033811804d7107201d00d806803281100492907201d00d806803281100494f06d01e80bc05c02d81480953505d01e807c03c01d80c80557f05d01e807c03c01d80c80554105d01e807c03c01d80c80551904f017807c02000f805801d3805c02800f006002000e805001c00c0045c40a0030010003801800896814006002000700300112f02800c004000e006002232050018008001c00c0045c410c046013005801c008003d2410c046013005801c008003ca410c046013005801c008003d3c10c046013005801c008003cdc10c046013005801c008003de410c046013005801c008003c6410c046013005801c008003dc41080440120050018008002d241080440120050018008002cd41080440120050018008002ca41080440120050018008002dfc1080440120050018008002d7c049022802400ab24569049004ab4022810800a0025680450218014006e820f207801c80e1da8e820f203974307901cba183c00e1c0c1d40e607201a80cc064e8471707503980d4066e8470307503900d4064e8470307303900cc064e8070307201930917a415c02ec205fb05700bae8169414409e011007af51704144022bd05bf051008af316f4144022ba05a7051008ae71694144022b8059504f027003c01cb7c59504f007ade169c13c01eb7c59504e0072de164c13801cb4c57d04e00733b1934184042ce864b061010b391924184042c9e0c202164e31282e8075930c460ba01d64830f82e8075840bce0ac0165fa2e882b0059b141b40d602d015b771b141b405a,0x124911e51181111d10b910550ff10f8d0f290ec50e3b0de40d8d0d360cdf0c7b0c170bb30b4f0aeb0a870a2309bf095b08f70893082f07f007be077f0740070106cf06aa0685062c05e005940548051604e404b204660434040203d0039e036c032002ee02bc028a0258022601f401c20190016b0139010700d500a3007100320000)) else (if page < 29 then (0x2e209e03f813c06e02000f806777164c1840a204f027008402200f77030416e0b005782a411c02efe07803981bc0d0067831815c08e037013bf81e00ef073032c15c06eb882100880350148050018008002fe83d01820b805a82901280349b02d80fe07601c00dc05e02900b7e83b01820b0056829011802cc985fb05d00eb26169c1740a204f00e804401ec445bd051008a5c0e005701fc0e206002780dc053b00d706783241880880247f03c01cc0e006702f81600af05302380dc0600176ee326188c18405a02100eb801b00d4068032c18c0c204682100c0048e004682140e206d0305381c00ce03f81c40c005e028011801d930bce0ba01d6222f3f002d414a0600148096000c105e02dc1600a00204001b40c105e02c015e0ad04f024811a08a0207e03c01c80cc05e02c015a0a4036013401baa0c90320150090045021008802400a00300132418c0af054825810f5a02580ac04502100d803c01800b405200c0056c035419a0c90630220091920c20510248114089bf05e02c015e0ad053829011802cd506482d414808c0440217f01d80e006a034019a0c404e02300fa0550265e01f008003f81e40d005801b8067b81d80db068033c19a08e0460138099dc0c105d82c015e0ad04700bb771b141b401f8003841bc0dc06782800c161043015c08c0370130038010007aa03500e605c02c015c0aa04400a4001f20f607a03c01cc0e406402e01500780345301fa0e106e81b00a004d0220032000e106f036019e0a00304001fa0f907603701780b503e7e83841ba0ba04f024811514086042002ff010c08403e54829c108027f107481a664112048fd07681b6380e406a033019009c042017008803c00f005001ad207203501980c804201152c0e406a0330190084022a281c80d406603201080454b02d00e803c01c009002a8e05a01d00780380120054f40b403a00f007002400a93816807401e00e004801559021008802400a00300129604201100480140060024cc084022009002800c004bf83c80f407603a01cc0a4032be83c80f407603a01cc0a4032,0x17be175a16e7168415fa15a4153314d0145f13fc13ca1364133212c1126b11c7116e10e4109b101d0feb0fd30f8a0f330e9b0e110d7a0d310c970c410bf80b880b320a9b0a2a09ad094a091808c1085007df074706d6067f061b05c5059605670538051604f404d2042e03d70380032902d2027b022401cd0176011f00c800640000) else (0xbf457d051027813802200f0072e209c03e813407802000e80500193805c0280134078030010007402800e0045e01f008003f81e40d00570148066f00f804001f40f206802a80a4033c20da06b830416e0b5058027012408e04501023009802c015c03e01900a00225006801a80c005a02901300640117107301fc0dc068033811806e029b882780fe04f01b807c0333405a01f40f203c01a80b40520148003f41be0da06082e01600a004e0248114040e506c03401920a904402140914c06e83300fa06c028013408802db8821809e04601b80a4032007be03f01ba08003e81d00e204d01e70836c1b00d706a8340140060c105e82d00fa03d01a53819c07f038815c0a004f023003a580ac036016808403c01800bc05a022010806402400a0030012f80fc04001fc0fa06c02d81540797104f01fc0ae03e017807c0337c0bd05c02dc16a0a604b025406dfc0fa07b03501980c804201100480140060025581ac07f02c015c0a404600b7e83841820b705802b40816f0afa11805b827012e05802b80e003201400470837c1ae0c105e82d412408afe06f83681b00d606803241600a004a822010a05e0244a015006801c00dc060029003dc41cc07603701a00ce046014801f77164c1840a204e016808402200f6ee325836818405a0215f01f808003f81f40e807103581729c0ce037014008c00b9402a00d003801800a40477807c02000fa0790340154070019fd07083601ae0d006082f816009204501800814e06701fc0dc05b028013c08c00ed3e0da02d7083741aa0c105f82bc12408afe07803bc1d40e606701fc0e3bb8cea0da02b81540a77107301d80dc068033815c09e0269402a00d003001680a404c005b883c81c80cf064831c1840a204301d80e406e034019008402f014808802c0120050012e208602300bc052016003ea832416a08c044021405a029012df81fc0e0068032818c0af04702000ec071030015c07dae0c905782a4132087d706482dc14c08e044021fac1c00be05802bc14c08e03000bb7715a41840a204f02701240420110078025c00c105f82bc0c0036eb068033c18c0b0057829811c04e0175c01e008003f81c40d0050017c6013005801c006402c014bc03e010007f03c81a00ae03800ceb832416e0af054821fe814c07c03d81c80b404201d00b805002701100480140060025fa2de8288045ae0c6053027c1100870035c410c04601b80bc03200e003fe83d01b60d806b8354188054,0x1c041b9e1b2d1aa31a3219c1192a18c6185517e4178d171c1684162115b0154c14db1478142f13be12f21281121d11ad111710b3105d0fc30f600eaf0e4b0dda0d670d1b0caa0c600c090b980b010a900a6b0a0809a5095908e80884076a071306a305f105a8055204e20455040c038f032b02d40263021a014f011d00c700630000))) else (if page < 32 then (if page < 31 then (0x2e00f004001f40e206802800b6f00f803e81e40e206802a80e0033a00cc06082e016e0b505802bc1400880438102f00f804001e40d005701b8067f81f40f6042011007803801200500180097c07e037410007d03881340780350198097841b00d5068030417e0b9057821c0c17807c02e410007f03c81a00ae019da05e82e813c092046822ba81a80cc06402d015408403a01a808803c01c009002ae209e02f00f805e01f00c805ae209803e81c80e206a03401980b405802a81080740290110078032016009002800d1804c01600aa01d00c80580117103e81c80e206a03401980b405502100e805202200f007002400a00346013005802a80d405201900b5c40a004f01800bc04000c00476a3a083c80cf7807c01e40ec06802a80d40335406a01f40e406a03301700b0055029011008402200c8048014006b805802a414c08801a80b4050025f405f82f01760b805a82500694e06701fc0e2057028013c08c02fb882e01600a9053022010804d02200d4032005ee05f02dc1600af047021c05d6f0afa09e04e01f40ba04d00f7f037c1b40d6047821c0bddc0e106b834019e0c6047013a580ac03881b007803501680a4019dc0da06082c015e0a604e024811c08a0176602b013808d0450213f01c80d4066031418408403e5381f80c9063821c0fe07c037015c0a002fa7032418e0b404381fc0dc05702800d005f4e06701fc0dc057028013c08c02ffe078039819c0be05802bc14c08e03f81c405d940b404201d00a404a02200f007002400a0034a01500a703400e006e0300148022500c805b829c10e07103401200700199602b00d803c01800b4048005fc07802040fe079f6070836c1b00d7068031814006002b6ee2c983081740a204f0270084022c9859305d028813803a011007311164c14409c0110073681820b805b82d41600a004f027012408a0207083681b00d7068030417a0b90568248114060da061030416009c049023811408604200bb901a80cc04201680a404a022009002800d7104f017807c01f00c805801d4406a82140c805402401140852e06402dc1520a7038813c09003efd07083541a00c906082800c11804c015c0aa03701a80663009802c015c06e03500c8053f41c20d806803041700b004902280c0040e106d83601aa0d006782800c1cc0d6067031c1840b404300d3981ac0ce06383081500860145381a80ce05701fc0e205e02a014008d4e06702b815007f03881780a00460145301ba0cc03881540a004d02200b73015807d03881b4099c20dd06a01f40ba054bc03e0100079034015406a019,0x1d621cfe1c8d1bf61b921b091a7e1a011990193a188a1826171916b515cf156b150714d514711398132812c5125411bc115910f3109d103a0fc90f3f0ef60e930e080d7d0d0c0c750bdf0b6e0af00a8c0a5009d3096008fa08ae0817078006f6066d060905a5053404d1047a0416038c032902c6026301e5016700f600ad00640000) else (0x4b015807d03600c005a02400eec03541a00c90630220090045dc05e02d414009d042de01f0079034015c0aa03701a8066ac0d603b01780b0057027806400f28056829410a06801c00c0052008c405682a412808c04402163009802c015407001d00c80223009802c015c07001f00c8022fc0fe04001fc0fa07603700ec05f7c07e02000fe07d03a01b00b8042016808803c01c009002800c004bf05381fc0ce04001fc0fa076032015c0a004f02100bc04401c009002a000e106e836819a0c105c02c014009e04902280817c07e02000fe07d03a01b00b803bbc83f01e00a804001fc0f207003601a80d005702a80c005e02d01480640097e07f02fc10007f03b01b80bc02fb4057027811c08403a01100780380120050012d815007f034015c07003701780a4032008fe05f82d815c0ab04f00fa300d606a033016c0b404c01300331806b035016c0b4057026005d0006d03041780b005782801380920450103b81c20c906082c015a0a804701c409c0310174001d80c105e02ec1600ad050023008002cd006482c015a0a00470217c01b00d4068033018c0c204201c0091fc0f0074833817c0b005302380fe0700175b02a012e08703f81d80d003801b80bc052019b605401fc0ec06801c00dc05e02900b0022b815007f03701a007003701800bc05200e0047603841b00d006082e41600ad052024811e08c0450180059fc0fa07b033019008402201080780320120057083601a00c105e82e415a09204782280c1f80f006c03401980c905e02c015a0a404402140d80480165f81fc0df04001fc0ec04f01b80be9c0ce03f81780a004f02300bfe016c0a804001fc0f2068028013c07003701800bc0520190065f415806c01e00c005a0240064001fa0e106d83601ae060e106f833c17409c049022bb01780b0056822c0590007e83681820be058028013c09204501034019a0c9058028011c085fd07083601a00cd0608183f01980ac03881b40599008f027012005d2608f02700bbf81e00e906702f81600af05302380fe04f0174b015807203601a80cc04201e00b40520220090030014006e405602a014a08701680a7f01f008103f81c6000ff07f03f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e907383981ca0e407183881c00df06f03701b60da06b83581a80d30690330194059005a9c0ce03f814009e04a023003a680b403c81d00aa03c01a80900337007803841a20c806082e016008003f81c40d00500240102e00fc07803401600a0044021410007f03881a00a002dca035016809c04b02100e803c01c009002a8a0ca035016809c04b021002af80fc04001f40f206c02e00d405bc20d506482b410c08403e81c40dbf80e606b033818e0c204301f35819c0c7056011c0590107a03781b40d806b83541920c706082e016a0a4050022811008502a00d34019e0b00578280118088,0x20a3203f1fdc1f931f221eb11e401dea1d861d221cb11bd81af21a4d19dc18e9187817e2175817021691162d15a2150b1480142a13ad1323128c1202116b10ad10170f8d0ecf0e5e0dfa0d2f0ccb0c740c1e0bd50b4a0af40a9e0a550a1909ea09530894083e0802060a05a60535047603c4033a02d6026501f50192014900560000)) else (if page < 33 then (0x2e00fc078033015008003881b80d00508003741b40c105c02c015e0a00428102000c105c02dc15e0a00207e03741b40d406602f40b93605b01d807c03801b80bc02c0078003f81be0dd06082e016c0b005002140fe040017c001c20d806b833c140060df06d030417a0b504b82481157804001e40ec06802c01540700358003741b40c105c02dc1600a00428103f81f00f006101a00c00500240103f81f00f006101a00c00500240100033930b260ba051027813802200f4b815c07f03700ec06002f016803b25164c1740a204e008a580ac03901b00d4066026810807802d014808802400a0037f03e01e00c206081a00c005002401025c12c05702b00dc06c01f00c005e02d01500925c0ae03700f806002f0150036e210007e83701a80c105b82d4162098049022810807f03e01ec0e406c033015c0aa04202000e406802f01680a404e02200e006402400a0035502000fd06e03501820bf05b82d416209204501fc0f807b02d81600ae05500e4a02300a804c01fc0f607203401980ae05502100e006002d0148088032012005001afc0fe04001fc0fa06e02f016c07d7107f02b015008404001fc0fa07603701b00d005702a814008403901800bc05a029011006402400a0037083601aa0c105f82dc16209c04902280c17107f02b015008003f81f40ec06e03601a00ae05002100e006002f01680a4044019009002800d29066832418a08402a80b40480190040016e00f003881ac0d005001800bc05bf00f004001f40f207603881a00a003501680a6000da06082f01700b7050027012408a0205c40fa05501680740337e07f02000fe07d03b01b80ae042017808803801200500180097107e030417a0b504282000fe07d03601700ae05502100bc04401c00c8048014006b882780fe057017807c0330007e83841b00d006082dc16a0a004902280c0040be03f01b40c105e82d410a08003f81f40d805c02a810804401c009002800d7107e02b815008604001fc0fa06e03601a00b805702a814008403001780b405202200c80480140078003f41820be05b82d4140040bc83f81f80f007083601a00a004001e40e006603201800ae05501780b40320060027d02a814006002d00e806401c008bf03f810007f03e81d80dc05e02100bc04401c009002800c004f807801fc0f2071034015c0a002f0148067f81f00f006103040d006002b0140090040f005702a00fe07903881a00a003701780a6f80fc04001fc0fa07403881b00cc06402e010804401200500180097c07e02000fe07d03a01c40cc05c02100b40520250110048014006fe07d03d81a80cc04201680a404a022009002800d4e06702d80fe05e028011806c02fa603841ba0d504581b00a0044016cf026812c08403a011008403c019009002800c0049402a00d003501680a4033fa0e106c035c1a00c105b82d41400850300103f41c20dd06d030417e0b7049022adf0278138092045021803c01c009002800dd40e6072030816e0b5059828afc0fe04001fc0f207102f00dc05f6f8ad209e04e024803c01c0095f81fc08003f81d80e205e01b80bfe01e008003e81e40e206802a814007002d00cff03c01cc0de068033c19a0c605702380dc04ea603300ea06c02a814c0a004d0065c418a08402a80b4048019002d3019807102e014009a044016fa03701b00d506482d410a054,0x25f2257424f6249f244923d8233322dc22792208218a211a209d20371fc61f7a1ebb1e3e1da61d421b7f1a7f1972190117b3172915f5156a14f9146213d7138d12c111b4115d10b80fc50e840e200d130ca40bd80b4e0ac40a3a0961088807e50774070306600609057205020475041203a1033b02ca0233019c012b00c700630000) else (if page < 34 then (0xddc0c205d028813c09c049022810c0420110048014006c985930b8830417a0ad05102780fe04f01b80880339407f03e81ec0d405a026012c08401e00e0048015bb8b260c206082f416a0a204f01080457108083e41c00d706603241840c105e82d410c07f03601800a004f01800b4032008d706482dc15e088043cb82500fc07b03c01c00d8068033c1980c206082e016e0b005702a014007f03401800ac04802000b00334c070032418a08503e81b00c0050016ff03d81c00d806b833818c0b704f021c0fe056027e8033c1600a0046022010f7c07e037410007f03e81c40cc064027813409604201a808802400a0030013d81bc0d806b832416e08702b7b03781b00d706302dc10e056b240920450048014006002568045002800c004f606d035c1820b805b82d41600a6050027012408a02000dae20fc070037419808003f81c40cc064030014009002d0030013f81e00e106103040fe06803001580a00480200067cc0d4066032010804401200500180090007e83841b00d706803041600af04902280c0040f005702a00fe070034013c06e019f007083741680ac05401f40e006800cf140aa04df006602d01580a804981fc0e206802800a4033e00a803f81c40d005002680d405a02900ccb01900bd05a02b00e204d02400a7f41f20e106e83681b00d706082e016e09204501e00810007e83841b80d806b830417009204501800810007e83d41c20dd06d03041700b70490228081e00cc05b02d01580a803f81c40d005001b00c0052019ce05b02b815009303f81b80d003001780a4033fc0f0070830818208003f81a00c00560280120080019a703380dc05e028013c094021e406402d01580a505102100912c06402f4158071026812006a029a5037419a0c5035016809804b021002b741b40d006082fc1600af050022010fe00a804001fc0e206802800dc05e02900cee83681ae0c906082fc1780b805b82d414808e04380d3741780b805a82c814809d01a4001be0dd06082e01600a00438102000df06e83681820b8058028012408a02064c0b883201820bd05d02a013c08603f81a009e04801b80c0052019c985930b882e814409e04e01fc09e0370110066580ac03881340780300168092000e106c035c1a00bd05d028012408a0305381e00d806b834019c0c904402140e006e02f014009002d006c001820bc05802bc15a0a4050023c1180400165702a00fe06e03400dc06002f014806401d4c06e832418a0b605602180e205001b4a015006801b80bc052019fe07c83d41e00e607203841ba0da06703081820bf05b82b81580a804f01fc0e006801800bc052019fe07e03c81dc0ec07583681940ba05501fc0fa06ada06703301960c2045013c09b740ae05602ac14408a01780b6500f005702a010007f03881a006e02f0148066000f606e83681820be05c02dc14c0a004f024811404001b4001ba0da06082e015e0a00490228081f20e106f83741b00d7064830416008703c81200810006e83681820b8058028013c0920450103741a60c105f82f416e0920457f035c19c0c906382000fe07603701780a004f01f003b901a80cc04201a80a404a022009002800c0048003f41b40c105802bc15a0a004e0248114040,0x249c23e82341229d221d211020c71f791efb1e571e011d0e1cab1c481bef1bb01af21a2619821905186017f01773175016b9162f15be150d147513dd132c129511e41180111d10ac102e0fb10f270e760e130da20d170c3c0ba20b3e0ab309e7094f08c5084707f006b0060c05a9054604ae03ef037102cd024201df012e00980000) else (0x5c42000f907803801b00d7067032418c0c206082d81600af054028814009e04c024811c08a044021c10807f03401800ac050027812008003801b80d40520190034001f20f007003081820af054028013e08703f81a00c0056028013c09004000cc001f20f0070036018c0c206082e015e0a805002100fe068030014009e04802000dc0320069403801840c105e82a013c084034018005a02500cff03c019c0c206082b81500a003f81a00c00560280120080019fe07803381840c105402180fe06803001580a00480200066000f907603801ae0d006103041600af04f027011808503e018009002c8003f41b40c105c02c015e09e04e0248114040f9070035c1820b8053027c0c00368003f41f20e006483041700b0057828010a0710368180081f20e006082e415c0a803f81b80d006001800380112807003081820bd05682a013c09c04301a00c00300178066020fe07803081820a803f81a00c005602801200800199403e41ec0f407803981c80e006783241840c105f02f01700b0054028410808003f81a00c00560280067f01e00e4070032418a0bc05802140fe06803001400612807002b414a085034018006002900cf002d00c0039014806777030814409e04e02481140860278108044012007802be41da0e506c032418c048,0xeeb0ce70be70ac00a1b0950089207ac071406a405e50541048203d0028201d10153010a00560000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2195 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10429 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x2000000000000000000000000000102010001018042460041810541044590800001010041810101a0020002000040
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10430 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10430 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10430 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10430 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10430 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10430 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10430 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10430 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10430 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10430 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10430 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10430 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10430 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10430 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10430 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10430 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10430 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10430 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10430 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10430 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10430 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10430 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10430 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10430 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10430 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10430 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10430 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10430 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10430 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10430 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10430 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10430 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10430 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10430 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 19, refAt (2176+i.val)<10430 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2195) : refAt i<10430 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<10430, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2195) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10430, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2195
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28f0149844b412f2095906e3832fc0b060dc902558449c18a20f2c8255c1a04158e097504a48151c169606490891816a2086b0b3105398265411ba09b5080d8020400fe091902168131c1d0a111f02914032620d610dd0886804ec0d02099504a4825d40bd608930431823041c8a0c830331825dc11ba0a2504da8241c019208f3059a812ac13d20adb059282c8c163e0ae504948041c19ba0057085a8022c0596043501d4832741852097901f08386c09d2003700198117400260c1305d4c1b0412dd0ae5859182cd40bd604c10370843a40c8a0c7f0621813640a5504ab886e8032411e60b3504bb8241c054a013b0835844340d020ac704a4825d40bd608930431823041c8a0c8303318151c11ba0a25088c8304412b204ab064e833640522097902748326c1ca605270383805040c430511028ec2d240e7d04ab847982cd4120e094905a58237412ea05eb016580b3c21360929026081b84193610f28064c4374120e106b0886804ec0d020a7304ba825240a8e08930431823041c8a05eb073282d2c12ee08dd051282ea4193a0e91014580a3c052603ab04bc8256401920adb057282c8c163e0c750632812ac125204c10621814aa09570907015282374144a09b504498252410c608c10722835bc127608bf044882184020e0fc50896827441d2e0dc68064c25dc051e09590145825e4052609070152829cc1292097502f58224c10c608c107228320c0cc60547073282374144a09b506b7824ec117e0891043084464226600c9026881474222207070896827440e720dc7031083a5a019308c104ba8224c129208630722823740a8e05eb06418198c120e111904bb80a3c12b2028b04bc80a94158e0a73073282d2c144a09b506b7824ec117e089104308032412520107088e804e41f8a112d0804827441b8e064506e4831941cfa0529057d814420193094904ba8151c112608630460839140bd6028f04ac8391c12de028b04bc82b1c14e60995073282374127608bf0448821840dc203df074d81c5421d205db036181b140d720645048c816cc18ca010d080d800ec001601c70294844b401c600d5006b8128c09560e05008d8032222670ac702a3817ac197e112702928314402820b07028881914223706e1087444466158e09950503819241d0a03db002e80fec09fa043485d4c2b1c14e6097502a382374136a05eb04498218c11820e4506b7824ec117e0891043080b2c2136101b049482464098206e101ef843a41d3605db03248191400ba00810753804541b8e0715062c837240d860ba904b7825f412f205b306d28410c038a0d4d06c0835541ac60d5f06c9844261ab60d5704bf8369c1b320d9d06f7c2bec199b09fb065a41a061292097502f58224c10c608c107228320c0cce0663073282d2c12ee08dd051282f7c1516053104ac837bc16620acd066282bac16460e8103408327405120291088c41a06112608c105ef83a0411e60b3105458218c1c8a0b4b056682bac16460b25066282a4412ea054704bb82374144a05eb01b880b2c21de04e9022d8118c0d020b7708848110c0da604c1063f824a4199a110f83228176222130b31046e835bc118208930431824ec117e089104308445c160a052b0796813ec1b92092906e2843e6020e0ec48877c14dc12de053104ac825dc12f2110901d480a24045604df027580d6c05f609188740c14c412b20a910547825dc11ba0a2501478433c193a0919016b8131c21e210ee86f7c25241126086304608391412ea05eb073282f7c0a620959054882a2c1906066703318151c16960977046e82894120e02a50689837bc222a02cb07408426c15ca0b230494813040dc210f904798443c0a56045b08848310c0d02064505bb816c60b6205de887cc237412ee0a25054582a440a6209590152844540596109b04948130405ae0a8f087c4445612ee0c9d066c80a3c052209790479839be166a0e6e8740c25d4112609490431823041c8a0b4b02f58399417be0a8b029882564120e0c830331823741a260def054882a3c12ee02d7016580b3c21360929026081b841d020b350479843e6051e10cf08788246421df09790739c1b0c1ce50e818483823742136092904bb80a94129208930431823041c8a0975073282f7c0a620a8b05a5828941ade093b045f8224410c20aeb02918149418a209d700a0802ec00b20dc506e483cb421f204ed048c8406c21e50def84bb82374144a0b1f056582bac166a08f301478433c193a091901658131c21361114809dc443421ba0977046e82894136a106b04a4825d40bd608930431823041c8a0d6f049d822fc1122086104b380a8c22360a7302a883a0413d20ad3056d82b9415ce0b25059182c7c0ada056903318199c21de09290083844741cfe0bbb064e80ea412f20e1b022280a3c225a095906e38391c1b92096f073e80054027609d30126837bc226300370009800ca088b097904608224c10c608f3027481174088a0c130897c1ae416ed112d846e82894136a09490147800f4137e0959003f8391c0a66096f0894c00241b9d0e7f808382654136a02c90165839fc0102007f073e810b41b9203b3087180f84224b099f001b4447611ba090704ea8427a21df06e1087743a0621ba097504a48446c0aa20a7304ca8259c221a0977046e82894136a106b02f58224c10c608c10722835bc127608bf044882184223a0b31087a82b141252010708908131c12321123089282eec193a03a904bc8386c224e09590147823cc09d20527027b844a41d020abd022d834740cce112b85c2833821d0304f702638246412920551053982654136a05eb06b78230411260863049d822fc11220861066d83cb41b9210e300038010c13820dcf00ad8055419c2096f038383a022253007f05e38011c1b8e045b06e482af41e59112782f582d4415d6056d02b4816240e0e06fd039c81d0418ca0b6705b4c2da40bbd112584b38448c1292097502f58265414e6055104498218c11820e45087a824a4224204c7048c8133c11ba0107056282cc42249) (ReplayFast.packedGroup 2 0xc7506e4825bc222e0e7d0263800541232000b001b412ae166208dd04da835bc118208930431824ec117e089104308406c00fe0919001e8447c098e0dc702958372409ee0f2c821ac23741292097504498218c11820e450340843d412520107059882b1c14e6054702f583994169609770512835bc127608bf04488218415d604350165832740516))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb3105398151c0bd60e6505a5825dc144a09b506b7824ec117e08910430810d413d20adb059282c8c163e04ab004580b2c193a028b014780a4c225a097904ac8371c1c8e) (ReplayFast.packedGroup 0 0x56020e))))
def a0 : List (Nat × Nat) := [(10,0x4001f20f0070035c19e0c9061030415e0a8051024811408804381fc0d006002b014009004001b80b4052019), (100,0x1fc0f0061030415c0a803f81a00c00560280120080019), (157,0x1fc0f006703081820a803f81a00c00560280120080019), (546,0x8003e41d80e607203801840c105802bc13c09c04601f00c002c), (654,0x8003f41e80ec05f82f017607c), (728,0x7b03cc1bc0db06c035c18c056), (784,0x8003f81fa0f407602fc1780b605702780f803e), (832,0x10007c83c01c00cf061030415008603f81a00c00560280120080019), (1460,0x7d83d81bc0db06c035c18c056), (1492,0x1fa0f907a83800c0054), (1638,0x325188417401f), (1783,0x325188413a01f), (1847,0x3f41d80c1056829011802c), (1849,0x7e83e41820b805a8290128034), (1855,0x37705c41ae0c606102bc1500a204f0270130092047022811008703f81a009e04201b80c0052022010006402400a), (1856,0x1f20f0070032418a0c105402140fe068030014005a019), (2167,0xbe03f01e00e4070032418a0c105802b410a07f03401800a0030), (2172,0x9402a00d003701800a4032007), (2180,0x3251884b4e593051027804401c), (2183,0x7b036c1b00d7067831812c056), (2186,0x17007803801820a404601fc0dc068030014009a030), (2189,0x7c83781b00d706482dc10e056), (2194,0x11804c00e004a02000c8058010005), (2196,0x129042015408802400c8030010005), (2197,0x3a01ca0d8064831814a048), (2199,0x7e83e41ea0ea07303901840a2), (2200,0x8c02600aa038010006402c008)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23506e4808641d820c9503f883a3a0d7709c706e58351c1b5a0d4d06aa835a41aca0d6106ca834a41ffe011f06c5832d41aae0d9304bf8357c1b4e0d6306ce825f41b2e0dc9057e8438c1b02015b0234c087403390455822a81aea002b0371003a8437412ea106b04a4817ac112608630460839140026067106418259c09960b37049d835bc1ad20d6506b08365412ee08bf04488218417be052b000a8149418a20523083d8140c12520469056f82d4412b2071b04798326c07fe0583087e810e419c20dc902a983b8c1b89071b84498252410c608c1072282cdc0996067105ef814ac059a05eb04e380a3c0e360979064d8138c09e200a3048c833041053003b021c41c6e112608c105ef8264c059a02d704a48218c1c8a0c8304b3835bc127608bf04488218421e2024d0670810e407620553077182c2c21fd046982b382a2c15220aeb0234811020a570a250511810e4078303ff04794005621ba106b03aa825e40eba0893046082f7c06e2007504ba825240bd6086307228004c0ce20c8304b38132c166e093b06b7835a41aca0d6106ca825dc117e089104308005411e60ab901ff814ac0b060439022082d4419c2041b04ac8154c125202890771837141b9203c1087e811b61c86052c81e0c2bdc140e05030760814b40686021d003dc13ac06bd0015886e825d420d6094902f58004c09960671003a81d54002a097904498230417be0993016680b5c10c60e45064182cdc12ee028b08788159c19c20ad7056f82d440a9e055304ac809340762043902658224c10c608c1072282cdc0ce202cd05ef81d5412f20959012681104083e02cb04b3835bc127608bf044882184136a007b027b8140c09f6092907718041c1b8a0dc9079680f040112024f801d82462049b0cc101ff810041a520129048c401ee136a075504bc825dc051602cb04b380a8c09960b3702968398c21ee041f077882462002b097904498230417be02d901b88252410c60e4506418259c166e097706b7824ec117e089104308275400f608f301ff814ac0b060439022082b5c19c2083302368106c1f72052d04948093c048a024d026c8139c1d060015087f401ee12920c8304b382754112608c105ef80b3405b202d7059b80a2c21e20567067082d440aa6095907dc80914049a007b021d810e408da0cc101ff814b40d77012f0694401ee138e0893046082f7c132602cd049d822fc1122086104da820a41bd60a11003d824a41d060c93008f83b6200f70829059b813ec0836052d0220820c419820d28803ac437412ee09750835825240bd608930431823041c8a001303388320c12ce02a3026582cdc10c2089106e5835bc127608bf04838287413aa007b04f482b6c15ce0b23058f815a40ace055102a982f7c0a620a9104ac810e40882111504da801d405b202cf06f583ee419e209c5012280934026e064986cb803240c8b0e6906ce401ee21ba097704838287412ea106b04a4817ac112608630460839140026067106418259c054604cb059b819140a4a0141003d815440ad20ad705a8825640c9202cf0340c327419b2028f04bc8326c11e5064984838275419e204ab032480dfe1d360928803dc4374120e106b00098132c166e097503228149402820c5104bb82874129205eb04498218c11820e4503388320c12ce0bdf003d8327417760e5d01d580ea40e22097903708326c0a2208f3058c80a3c15d602f585a88256200f70907026582cdc0c8a052500a08148c129205eb04498218c11820e4503388320c12ce0977016780b4419e20649049481b84084a0711038d810ec0756007b01bf8138c09e20919017a81b041f2a096e8324c241c1cce006d021d41916129205eb04498218c11820e4503388320c12ce090704ea825dc143a04cb059b81d540eba0bbb016780dfc0aa20569056b812ac08760e9b0733824a209570a730483810841c420cf7049440dfe12ee0907050e82524112608630460839141906096705dd80b3c05b2037104bc82754166e093b06b7835a41aca0d6106ca8218411220dcb045f82f7c095608f301ff810e4088200750678804dc0282013f0296813ac09ce04d906c58355c12fe0da7029582b5c16a2095901448160c19c2055307dc8093c048a037f000a83d3c06bd0583829d843ba0a570b3704a48159c1dce10ee8255c224c11820bdf016780b6405ae094904318391419060967048382754143a02a30430822441b960d4706b7824ec117e10650145843c40ace0ce1056b82d440aa6095907dc8271c049e02450126800541b5a0d4d06aa803241aae097f06d38367412fa0dc906e2826a41bd60a1106cb8111615f60afd009dc3afc196900c986b4835941ac20d950730400561ade08c104498218c127608bf04488218415ee0ec106e4837141d06092901ee813f407f500138835843741292097502f58224c10c608c10722825dc11ba0a250886804ec1696054706418198c0cce0681056380324166200150479812ac15b60b23058f8004c193a052b022280ea4051a0583022e8191408860c7e8222c2cc412f20e1b02224160e12ee0bbb01608328c0b45052b84bb832741126086302748136412f20c7f01d480a240c8a02c104ac8328c18f10013858f82c8c164a09e9046e8252412ea08930431823041c8a10f504948041c16620ac70539826540bd60c8303338198c0a8e0b4b04bb82894136a0d6f049d822fc11220861016480b2c1cfe109b0040801fc085a0c29074980f8416ee0037001981b4c133e001306e38382412de0dc9010c81aec1e5a03ab0386813dc09b2110a8255c005411e608dd04a4825d4112608630460839140d0210f504948041c16620ac70539826540bd60c8303338198c0a8e0e6505a5835bc127608bf04488218415d60c11055e825640956052b079682c1c1b92064508718056c0a8205ab02ef817740da606e3037e82a7416ee0fc9089083a4a0a570b310582813641ca104ab85638281c0a060649021ac0f6c07f50015846e8252412ea08930431823041c8a0681087a800541251) (ReplayFast.packedGroup 2 0x44d027b81c6c1b8e0dc904be83cb41b3a0afd06d3825fc1aae07f186ad8362c1a460d92838dc056c1ea5044d8296811341931021984ac8132c1292067104498218c11820e45059b810ec08820055016680b5c0592097502f5835bc127608bf044882184138e04550296813dc0d76082f01fe820ac12320cb107a980674105a0dc7070480874046e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x95900448015c1dda071b047981054138e028f010c8028c12f204e50415c1d540a45071b859b824ec1ade0d6906b2835841b2a08c104498218c117e0891043080ff41232) (ReplayFast.packedGroup 0 0x4330441049482d44136a0a25008382e1400aa))))
def a1 : List (Nat × Nat) := [(9,0xfe07803081820a803f81a00c00560280120080019), (10,0x5c41fc0f0061030414008603f81a00c00560280120080019), (58,0xfe07803081820ae03f81a00c00560280120080019), (61,0x2f80fc06082f415a08003e81e80d805c), (100,0xddc623061016808403a), (157,0x37718841b40c205d016808403a), (268,0x17109604a01f20e807003441920c506103041700b605802bc1520a6051028013c098047022010807f03881a00c0056028013c090040014806402c006), (294,0x2580e0054829410a07d030013406002d), (295,0x1c00b403000b4052025), (378,0xe006883240c004c), (447,0xe006b832414c08e044021c0c0036), (480,0x1c00a905282140c002c), (538,0x6f035c17c0a004f823810e01e), (546,0x1bb8c420c204e816808403a), (550,0xe006082f81700b0056829814a0a0047018008002e), (554,0x9602f414a07d02680c005a024), (564,0x14c06601f40d805b028013408800c), (566,0x6082f01700b005782b414e0a4050023008002c), (597,0x25c0e005702a414e08703f81c40c000e), (661,0x1d00e005c02c015208804281c40c0031), (705,0x5f01f80f0070032418a0c105802b410a07f03401800a0030), (802,0xc445a7051027804401e), (804,0x37715f41840a204f02700b404201d008803c01c), (832,0x17007c83c01c00c105c02c014007f03881b80d00600280134080030), (861,0x6ee0a604b01980c506102e81580a204f024811407d036014009a04201800b404802200f0048014006), (1016,0x1bb8c9862306d0308174042), (1044,0xe805c02c01520a404400d405a025), (1045,0x7e83e41820bc05c02c0140040)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x141027a80e14068a034306bf835941ac20d9506c58355c1b0a097506d6432661652075b02948423c162606e5036a82c1c1a420b7705a182d040682067c863cc3e140abd004d853b829d420d60b5502f98004c0eb60b29032b8092c0cc60015059a827ac0cce065505ad80b2c05ae004d02b6814f40a6e0c6103408235c12be0901080d8186421360913084e8310c20690c61829b814f415220a8f053b829d413260b5b012580b2c05ae03a101b882ca40eb603a9014583b94117208d70444824d410b2090104aa8406c216a02a501198244c213a01e10643814a4092e0141036180bf410620383081b83af4062e0bbd0812837ea03c30b5b057b82c74206a06248026c29dc14ea106b0331801d416aa05f3000981d6c165206570125800540caa0b5b016e8158403c20f0d0466818ec0b3e059502a68013411c20c65078c8389c0a5208db027a8082c11a20ae5800e807b6063e01ee8026c235c051e09c7053b829d405ae03a10594808dc1dca019f00f6814a418ca004c80f6c0ea4054a08a3041f8234c14ee0a7500a0820c407060385018f80c5c0682034304688065c18860e1503078054c11b5004d811b80ea4051e09c7041f8234c14ee0a7504c982cd413d602cd01b88321c025e08cf0051802941dc2035f00268023c05f6034307c68058203c30561053b829d41326106b0331801d416aa05f3000981d6c16520657012580054166a0add04f58195416b602cb080d807840c76059f02ca8166c0a9a01ed06308426c15ca092304af8244c18eb1017081a4318614ee0a75059481d6c121608f906328389c0d86052905a2c2d1409390ae581658406c14ee0a75059481d6c21360ae5030c831941c4e052905a28310c218a0c3b836181276093a0c1385468126a15cb02cb084d80a3c138e101b04da829dc14ea0993016e80b3405ae0b2903ad82474118e0869049f82264125a0c87029480c941886068104b982c34145f0153010580ec41966004100428029c00b600590630407b60596101b053b829d413260b5502f981d6c1652065701258198c002a09eb032a82d6c074203a90145807b411720889049a821641202091301528426c190e09230294813d40a02032506218389c070a095505028186c206e034501a1826ee19260975800b83daa03db028b01d4829dc14ea0b5502f981d6c1652065701258198c002a0b35056e827ac0cce065505ad80b5c074209c7011b83b94033e0a2f04dd807b40e620737078c8389c0a5204f904188217407060387015280a74067e0343045582414032e0153070a4217606160321038a407b605ae028b04e3808dc033e09bb0772828bc075202cb080d826d414ee0a7504c980b74059a03a1059481d6c03da08770455823e4190e0529019281894120a0b0d01058054c07620cb30020801fc014e01070533823ec0a02083105de83854003601970419c06fc1d9d0831815081066063603828192c29dc14ea060f01e481b241eae0b0680f6c0a2c0d22023704e380ea40596101b04da829d4132602cd016780e841652075b01528344c213601ed031282bec16260b0d0849814a407620141002080e0c20ba0385003f81064064a0321004780d1c0e2a067d010cc1af416ed01ed8145829dc14ea0b2903ad8183c160e01ed08628321c079206c907ab814a203db0a75053b82c1c1652075b0621814a4211e012f05a182d040daa00a505bb8023c0cf901e185ad8092c059a02d701b88192c0abe0f0f057b82c741462017300bb805e40a52088d045e8217412a60d2d027181394138e028f07c38028c075202370772800fc204a062500e58331a00eb106b05aa817cc0026075b05948195c04960015059a827ac059605d502e78174c20e6056d00f0801d415e20871043c80a941a26109b02588430a03c302cf016c80b24112a093d04328230c11be0909061b823d412d209b5015a83ee413aa0993029882a3c0a6e10a300f0807b402e201a908328256c18e6097106f58062c1ece0a0f0649401d60eb605f30594841cc16aa065701258195405ae007505ea8232c13260531029e814dc0432082d83408235a00eb075b02f982ca420e60b55032b8092c0caa082d07d48182c0a620e23061382a0c18720c0d061a8410c156a0839041d8214c00ea082f801e84012105b09b503ad817cc1652107305aa8195c04960655016780b6405ae082d0541830e4181a0c35061282ad41072083b042980a941f7209d504e380a3c02e201a90832837ac03160a0f05088324c007a100500ad8407c184d082d84da81d6c165205f305aa8195c0c6a107302ea8195416b6024b016580b6405ae02c904c9829d4151e0a91029e814dc18e6082d0477823a4108608730453823c411c6020b07dc8426c03da109d07b183d9c11ca0075080c823da105b02cb016b8406c0432068104898257c190e071b83618125a0d0309c70147806741c5a03e18117825ca043302d7014583b9411720889049a821641202095508218254c00eb03a9016c80e8405460fb900f5805c42081001583ad82ca40cae065505ad80b2c07420c51029182fe40a4a0b13058e830ec160e0aef0578829dc112e0871043c8344c213602a500a082f44096206e501c180ea41c460bf105fb83ea421a1001388358437410c20891045f824ec10c608930460835bc12ee094904ba839141ad205eb06b2835841b2a0d5d04c08353c1b520013059b8132c0ce20c8304b380a8c00ea001504f482b6c15ce0b23058f815a40ace055102a982f7c2206052b029882a4412b20439022084454136a041b06f5824a4138a0eed077184052002b0075086e825dc12ea106b04a4817ac112608630460839140026067106418259c054604cb059b8005404320bdf02a8810740ad2043b05a8828940d020958810cc19c409960b3704bb814ac193a0bbb03ae80ea422260978800ac01d421ba09750835825240bd608930431823041c8a001303388320c12ce04cb059b825dc059602cd000a8265414e60551072583a74083a0e8b0562815a419c203db01f0808640875) (ReplayFast.packedGroup 2 0x48300228016c035200c706774326611ce0a75053b8210c10e60dcb06a380a9411da0667033182d6c049605f305aa82ca40eb603a90144808dc1932056d029b832fc0c4a0c43039b814a2197f0af70589832c40a510c9984738210c10e60dcb06a382d6c049603a1059481d6c18f2063b02ca8166c19620529064c831940d210cb18453823a40742))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8cb04748210c10e608a704768238c136a02a506898426c11ce0c99047b8186418860529081a8319409b608e5031d82c5c021a08ef0257812d41786007f0040827540daa) (ReplayFast.packedGroup 0 0x13605b20993053a829dc009a))))
def a2 : List (Nat × Nat) := [(9,0x7f03c01840c103f81a00c00560280120080019), (10,0x2e20fe07c83c01cc0e106c03401820b805802b815008804301fc0d006002f0140080019), (38,0x17109404001fc0f907803a41cc0e106f83741b40d606603241840c105c02b81580a8051028011008604281fc0e206803001780ae0500240100060019), (58,0x2e20fe07803981c20d706483081820b805702a014408804301fc0d00600280120080019), (240,0x80037c1ba0d4066030416e0b5050027c0b8040), (246,0x15606b01fc0bc05802b811806e016), (268,0x7c83d41d40e6072030816a0a2), (402,0x7c83841ba0da06a82fc1780b805a827810a034), (496,0x1f80dd06a01f00ba04d), (524,0x17e07f02000fe06e03381780ae03e), (590,0x3d01780b805a82c810a034), (832,0x5301c20dd06a03300f8071028013408802d), (909,0x7e83e41780b805a8290128034), (1046,0xa603841ba0d406602a00f8071028011005a028), (1047,0xb8831410805501680a4032005), (1048,0x17e07f02000fe07103381780ae03e), (1049,0x15606b01fc0b605802b815408c016), (1070,0x8003e41e80d805c01fc0ee057), (1210,0xb882780bc05701f00bc03e019), (1245,0xb882780bc05a02b810807c03a0178088038019009002800c004), (1303,0xab04b02500d606202b0150094046022010a07f03601a00bc05702a813408c04502100c005e02d01480880320120060028010004), (1394,0x15606b01fc0bc05802b811806e019), (1442,0x7a02fc1780bb05c02d410a034), (1545,0x7a02f01700b5059029410a034), (1565,0x7e83e41780b805a82c810a034), (1584,0xb883f81f20f007203841be0dd066032418a0c105c02b81580a804302140fe07d03881a00ae05002000c005a019), (1594,0x8003f41c20dd06d030416e0b50500248114040), (1596,0x73035819c0c706102b010c02c), (1624,0x2d285c41fc0da061030417e0b7056028813c08003f81f40dc05e02b80bc058019), (1631,0x2d285c42000fe06e83681840c105c02dc1580a2050027410007f03e81b80bc05702000bc058019)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a50614414ee04660f028254c2ca4215e0ad5053f829f416b60ec90859814a20933091700ab8244a064b02a501658406c0eb60b2902f982d540caa0657085782cd415aa09eb04ca829fc14fa0b5b016b82fac0c1e05c102df822b4209e085d045c82224126a085904af8244c0a5203a9014581264190e104d058b80454076604a9062c40586054a02cb084d8406c0eb60b29085782cd413d60a7304ca82d6c049605f305aa80b3405b202d702b6815440a960557055082a7c1e7e064b079e83aec163a088d045e824e412a609250294840d4095e09c70147813941e8206e5005180ea41dca0af1001e800fc009b0d2d00b0400560026106b03ad82ca40be60b55032b8092c0caa02d7041e801340ad2056702e780054166a032504f58232c11be0bd5029d832bc0a7a05310630820b2064b106b000981d6c0be6083d0026826ec16520b55032b8092c0ad205cf000a82cd40ace0655016580b5c074203710192830dc187202a506068406c184608b107d48185c0c160e23061380ea40516038300a0814a409ca035b036680bac0e1d09bb818580c840e2108b18612822b4184e022f00ab8400a115b053903088400a002b075b0594817cc16aa0657032a82d6c0a4a0015058e815240c95032585aa817cc0ace0b5b016b82ca40eb60caf029e814c4064a0909048282404045e1003047182cd419361079029140c9616aa05f302b3814c4195e0a77053a829e40ad205cf05ad8092c059602d7019e82ca40eb6109b0456841b4166a03250478823d41086087301058372c1a8e08b10863820e40e1e085d047280eac022a106e8458c0a9411da08f10117823dc0c4a03a9065f40c960eb60b29016b80b2c213608ad050d8406c064908ad883a824ac166a109c8192c14c415160a77053a82d6c1652075b083682cd4115a0839045880c9412f508b18298814f40a7602d7063081a0412bd08ad8298814f40a7602d7048d8244c18c20680841ec1d6c165205f305aa8195c049602cb02688133c098e04c10429820f41872086f884d82f4210a702c901d082ca411be08cd046782344063e0f1708068236c07520bec841ec29dc14ea0b2905aa8195c0caa0b5b016580b24136a083b041e8242411c608f9047d82894166a0ab907fa83f3c1e2e0fbf058d824140a4e046303078332a107b083b04da829dc14ea0b2905aa8195c1436109b003f8239c121a0047059a82ae41f9e0fbf058d8149c08c6014107ed420ee136a0a1f080d8020411f2005704864013620d6066303ad82ca40be60b55032b8195416b60013012580b2c002a0b350026829e416560b2d0597820f410de08a50454822b42036109b045882f44096a051502eac42c4188504b58294841c40969007582ea8174c0961004d883582d540be6001303ad82ca40cae024b033180054166a0add04f58195416b602cb003a8013410ce0897046f82424186e08f5080d8344c2136091b0495820e412f60325030a8310c0a52012f05598321a10730b29063a40c9612b608f501658237c2036091b05ad817cc16aa02cd016b80a5c1dca053d02b680c9409c608388192c14f411ea09c7046f80b2c2136092b080d8246c132609b5044b8219c11860865049e8225416b6024b016e80b341652075b029482c7418860325032582c3412e2054d0517420e6046e0b130097818941d420d288026c41ac0cc6007505aa817cc0026075b05948195c04960015059a827ac0caa02cd016780b2c06e2004d07d48185c0c1609bb05ea830e4181a0e230613826d4203602a506898426c0752028b08218308c17a20aef054182ad415fe0839041d8214c206e0af1018b80c6c10ba02fd01ad80d941d7a1025008f80d0c06fa0085082e83d9401660cb1800b83c7a15e310510826426ee0c160615033182d6c049605f305aa80b7405960b2903ad829d414ee053102b6826ec1196084304398238c11ee08f1063c8372c054a0d13084d80ea40416063b02a68351c11ce0b0706588423c0a5206e5059f807bc004204b484ddc29dc14ea0615033182d6c05960b2903ad826ec1f0e08e10485818ec2036109b048e824b4190e104484ddc29dc14ea060b030b818540cc60b5b012580e8406e20b2903ad80ea4051609bb07868233411b6063b015282bc40a52014106218326607060af9818f8234215e30a77053a804bc190e035b017d8233a1377028b01d4829dc14ea060b030b818540cc60b5b012580b7405960371059481d6c203609bb043b823f4108e08ab047c82414041610430578814a4163a0c430325823ec0a9a0ae48578c29dc14ea0c87081c818ec02f2055e84ddc0a2c07520a77053a8264c0c160617030a8199c0cc60b5b012580b2c074202a506898426c15e20b1d00a08310c160e0385048f8213c10fe08b3049382824068610370821826ea15e302cb084d8406c0c16061705ad8092c06e20b2903ad814a4025e035f01ad80cfc15e2091f0427821fc1166090d0493840dc208610388578c1d6c16520529053b829d41326060b030a82d6c1566064b05838321c211e0b3f048b8212c121e087b045781b940daa04b5017b800841d490ab3858082c5c0e6204f3025a8121c19490731858082c5c1da604f28026c41ac0cc6007505aa817cc0026075b05948195c04960015059a8195416b602dd016580b5c0742004d05ea830e4181a0c25080d80a941a26109b04e380a3c18460bd1057782a0c15660aff041c820ec0c960731055a8214c1c460f1905f9838b40d86103506138067c10ba014101058055402ae038102b68298c147e059f02a68065c03de001b070341cc6051e02a50125817cc16aa02d701d082ca40eb603a90772808dc15e20731081a821741fc10af1857c8199c0cc60b5b03488189419320ffc8577c2bb415de0af1025a812c40a2a06f5024d4326616b6024b055982be415620aff03128192c0d92059b042e834840706034101a3805040cfa0b770241c1b54018f047f02594013620d60663003a82d540be6001303ad82ca40cae024b000a82cd413d6065505ad80b2c0099) (ReplayFast.packedGroup 3 0x88d862f802fc13ba002b004d8023c1c620f9e843dc0ea40516035f01ad80d04068e06cd033e81c54109706d505bb420b6054a02cb080d829cc132a0371048b8212c121e087b0457824740752028b076e82bc406b602fd042e40c96054a02cb084d829cc132a024b016c815440a960557055082a7c1e82064b079e83aec1e1603a9014582c74111a08bd049c8249415e203210257405860596109b0333829cc0be6075b059482d540caa0657016b805840ac203250491822b40953054100ab8249a064b02cb080d81d6c165205f305aa819540cae10af059a83e7414e60995053f829f416b6024b0192815040932083907a1812a40a7601e103128192c190e0b0d02948127c0946))
def a3 : List (Nat × Nat) := [(10,0x2e20fe07803841920c206082b815008804301fc0d00600280120080019), (38,0x3100c80540240114084022009002800c004), (58,0x6f835c1700b705902980ae036), (99,0x7b03cc17c0b805b82d414c036), (176,0x17107f03e41d20e106603241840c105c02a011008703f81c40d006002b814009004001780b4052019), (402,0x5c41fc0fc06f83681a80c906382e015c0ac054021c0fe071034015c0a003001780b4052019), (577,0x7c83cc17c0b805b82d414c036), (588,0x1a80cc06282d008a034), (596,0xe406a033018a0c205b021009a036), (602,0x4001be0da06082f81700b705a82c814c0a00490228080036), (669,0xe106e83500fa05d), (746,0xdd06d030417e0bc05c02dc16a0b20520248114034), (920,0xfc06f82f817a0b805b82b014c09f04e0254078036), (1046,0x17108003f81f80f906c03501820bd05c02d01580a804381fc0e206802e015c0a003001780b4052019), (1052,0x4001fa0e106e83681820b705a8248114040), (1053,0x2500b605a02b815006801c00b4052019), (1054,0x17107f03e41e00e106483041720ae05402180fe068030015c080019), (1061,0x7c83dc1d40e6072030816e0a2), (1065,0x2e20fe07803841b00d006082d81680ae05402600fe06002f015c050019), (1079,0x12805b02a010c08403400bc052019), (1085,0x5f02000fc07c83b81d80e607203601940c205c02dc16a0aa05101fc0fa078038817007802d), (1094,0x5c42a812e096035015c0ac03701980b805802b81540a004402100f007203001780b405202601280880320120070028010006), (1110,0x5301c20dd06a83301920c5038814009a02d), (1112,0x5301c20dd066032418a08604201c40a002d), (1245,0x8003e41d00d805c01fc0ee057), (1369,0x7e037c19a0c905f02f41700b7056029813e09c0440214078036), (1400,0x17107f02b015008404001fc0fa07603701b00d005702a814008403001780b405202200c8048014006), (1404,0x16c0a803f81dc0ae028), (1612,0x5f81fc0b605402000fe06e02f015c07c028), (1624,0xb882780bc05701f007c03200e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb29059882fe416b602cb01648214c10ee083f045583c5c115a0c270307822f40b3a0f230469c2bb415e605c6845ec312c186908ad859882ae41f9e0cc505668192a11570c230787816741f9d083f84958243417a20a2505e383fd4107d087782e782cc411ca08e7043a831e411520f17067d816740b3608f10757811c210a7056d04da82cc417f20a1f080d801fc01020c23043e824341e1e003d00208018c1d8e059d02cd80ec408e20ab7066d4211e0ada09b501658286c2136007f04868406c178e00470473820fc17a2054b02ab80782107f0ec7041dc2ae4076104f9859482d5416620bf903ad817cc0cae065505ad8092c05ba02cb016980e8420f610af0291841f40a4a108d05e8830dc17aa0507028180074063e109b008382894136a00f30077801fc00c6016102b6813e41f520589071182bac07520c1f07d1413e61652075b029180b5c06e20c25045883034193604df02758388c184603a907ba4058616260b5505fc82d6c0b9e064b02ce8166c0a9a0aeb023a807bc1392044f010583114076900158009841ac0eb60b2902f982d540cae024b032a80b2c05ae02c901b88005414fa0a7f04ca829cc02c204d102678131c0982085304da820ec107e04f902b48199c0b0e0909043b823f4108e08ab047c823ec144a0bc7000e83c5c00fe008104828011400c20beb0305818440a72090b048080ea40512102700ce8034c13ba003682c3c26d416aa02cb016b82ca41436109b003f8239c121a0047059a812a415820c1102c383f0a0953092302548248c166a092b05aa82ca417d60611029c824b40512019d04e48393c11470fbf0575413e60596083b04da8265416aa02c90594815440a960557054d8155409f1083f8165820ec136a099502f981d6c16520b55032a80b240ace056d0331815440a960557054d813e603c20877047e8211c11c608f9048183f5c11f60b35060882fac1202090b048480c96059602d901b88289400fe0eb905e380114054601ad077780ea421d501e1816580b642136102080b0c005414e60a7f053e841ac0eb60b2902f982d540cae065505ad8004c049602d9016b80b6c074210af059a8058411be08cd046580a9403c2056902b68199c064a0fa9030a8185c0c16058b02998160411c208db01d48082c116608cf041f818ec190e0b070294813d409f20c988446c0c7c0705083f847080a2c075208cd01528228c107e08d3012580b6407420371046c83c2413aa016f00d4821fc025e0529058e805040c9601eb01c1421fe06be0341045e40c9611ae08ad05e48236a03c3054b02ab83c2202c3106b03ad82ca4002a05f305aa819540cae10af059a8004c049602d900b0815a40ace09bb00f0821fc11c501e1859482d540cae024b032a82d6c0aa2054b032582c740a520a0702aa8155c059602d901d08406c064a0909043b823f4108e08f904818078409c602a303058162c0b02090b00d6824140752104305d740c960596101b02ab8152c165210af059a827ac14fe0a7d05ad8092c05b202d7084d8213c1f7209150492820e4064a060b04568254a02c309b5083581d6c1652001502f982d540caa0657085782cd415aa09eb04ca829fc14fa0a8105ad8004c049602cf016580b6405b6066700b0823d411d2084304398229c11c602a506c78426c11ce087f02b6822340b16053302c083ea40c2a06170305823dc188608f102948082c116608e5026b8321c140e063b058b823bc076609d507dc80174017601a900b780214017e013705338363413020d8706d38247c0012099b00e6807441bd602e300df828441ec9091f85398265414fe0a7d06e38381c1b9201990487c27e41b3108bd876b80d7c06b60199019f80bdc1c2908b38005822be05f601cc8446c29cc132a08ed04468150402ae08f08446c23b4054a08a704398210c11d2075b0594817cc16aa065701258195405ae03a105f58184411ee03a90144814e40b7e019d042e82704138a102e843fc152c0aae0fb904774058620d6066303ad82ca4002a05f305aa819540cae10af059a827ac14e60a7f053e82a0416b60013012580b2c203601610484821dc11fa08470455823e41b1e098306ac836c41b5201e107d4818540c2e060b0485824142086087f02b6820bc1b8e0dc906cc8369c12fe0daf04c0835741b2a0d6106b2835fc13fa0a03062482c041b19087f848580a2c075208ab0423823f410ee0995016680b6406e2055102a58155c0c960903050382c740546052900d38139413b200a3005283b5c06be003d043dc28b4192501e184558211c11fa087704ca82ca416aa0657032a82d6c049602dd016b82404138e028f043d824140416022f08018067c02ae015300aa815b40aa2054b02ab8192c12060cb300f080a8c031a0bbd0777823ea10f7090104558211c11fa0877059482d540caa0657085782cd413d6099505ad80b3405ae037105f581844115a090b0801815b40752055102a58192c163a05290272834a41dc2003d001f8072c1c99016181658406c136a106b03ad82ca4002a05f305aa819540cae10af056a827ac14e60995053f829f416b60013012580b3c05b202d7016d8426c02c20895049e821941186091b0495820e412f6084f02b6821ec0a660615030b8182c1886097102948082c20860c870503818ec162e096901d982754056a005d083280204010a0ea706498317c037e002b00e8421ee12b609c7014b808dc033a053907e64213e0a9605570416c3ee412d1016181658426c2036106b03338198c0eb60b29000a817cc16aa0655032b842bc166a0ad504f5829cc132a0b5b01b88004c054a016107d4818540c2e060b0192815b40b0e053302c0820b4121a091f0427821fc1166092d049380ea405160af1018b80c6c10ba06cd075e84094200a0dfb05de420b6054a09b504ca829fc14fa0a81016680b3c059602d9016d80dc41652075b0621814a4105a04d702728321c2126063b058b81a9c0766005d004080214022a0a19043d821a4127e089904b9825ac04160f3d04ea805bc1119) (ReplayFast.packedGroup 2 0xc2501448067413920e4f06628058211f30b55060682394195e0877878b823c210a70b55016580b5c0592101b06118246c195e053d02988245c1e0e0fd88423c2d6c12560bd1045684272107f04c102638133c09a20b3105ad8092c0be60b5505948159c0ada066303838173c108e083f0562842dc0a960aa1079d83f2a107f0b5502b68173c136a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9b5059882d6c04960b55016e80b2c05ae02c905948211c003a031f084d8214c11f208ad061b8308c144a0f17003f80204184e0047003182fac0c1605350308814e41c46) (ReplayFast.packedGroup 0 0x3c3052700f082724161e0589029ac11e4089e03b480b0c15840b9e))))
def a4 : List (Nat × Nat) := [(10,0x17107f03c01c20c9061030415c0a804401fc0d00600280120080019), (176,0x5c41fc0f0070837c1ba0d8064831c18a0c105b02d015e0a804c022010c07f03401800ae05002400e0052019), (240,0x171080037419c0c506082f816c0b005782a014c0a0047023411408403f81a00bc0500230100052019), (402,0xb883f01cc0dd06702a00fe07d03881a00bc050027813408c04201c00dc06a0290090028010006), (596,0x2980f007203841ba0d8066032418a0c206082e416c0ad052024811408804201800a0036), (636,0x5c41fc0f907803841920c105c02bc15008803f81a00c00570280120080019), (666,0xcc05f02f41600af053027011c08d045021005c00c), (707,0x2e20f007203841ba0d806483141840c105c82d81680a8049022811008403401800a003801780b0052019), (1046,0x14e07803380fe07002f014008c02f), (1053,0x31015a0a404a022010a004), (1055,0x2e20fe07c83c01c20df06e83241880c206082e415e0a804401fc0d00570280120052019), (1063,0x29c0f0064831c10e07f03801780a002f), (1083,0x11806a02b013005701b80d4058019), (1085,0x1ec0b4042015808803c01c009002800c004), (1087,0xbe03f019408003f81f40d806602e015409804b02100f004400a), (1094,0x17e07f02000fe06e02f015c07c037), (1105,0x1c20d8068030417a0b905802b41400920460228110060), (1109,0xe606f83581a00c906383081680b0056828010c034), (1110,0xfe06f83681ac0d0064830415e0ad050022010a05e), (1111,0x15406a01f40b805802a811006a014), (1113,0x15406a01f40b805802a811006a019), (1118,0x73035819c0c70610218108057), (1129,0x1e80d806a8310126054), (1159,0x2de164c13805b)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d901668252c11aa08ff01658426c124204c104ca819e416520515032b419e610ae0887027c8253c075202a50512824c4110a08b5042a82ca415d20b5305a68394c0a4a094104a18137c09ca01410144808dc13aa01a9047580d7c1a52083100c68408a0a2b094b03ad8215c110e08d50165823fc21360921027c8253c07520a7304ca81304054a09b50512824c4110a08b5042a80b34059e03710594842bc15aa0b35047580a2c0a2a0945029d82bc420860317018d8217413760b790366819e41d7a035b01b28409417160b8d008f80d0c06fa0085082e80ecc1eca00b3001080f641e3d0515847582d6c0eb608570443823540596109b0490813e4129e04c1049882214116a0855016680e841652060b030781b2412820c43042e8271c0a520d21082681394190e033f01a0834a40c760f9f003c8250c148a0ea880f0c23540596109b049082214116e0887042b822d410aa101b008682f1c11d60dc7059a837241ca60c51029282c4c01e30141027e83b5420cd00d1846a80b2c11fe109b049081304144a02c901d082ca40eb60bcf0078803440bda05f702fc8251402c20659012580784122204a9059a8161c0a2a08ea82c3c092c110a08b704438215c116a0855016c82c1415fa0b0303158250c13aa0fb900b8837141b921067000b814fe027e0f1e828ac264c110e08570594814fc0a2a0ffb0621414fe049608ff0152824c4110a0887042b822d410aa02cf016c80dc416520529081a81394190e094f0503818ec0752028b08218250c1dae09d507dc841941fbd04a9812580a941262088504438215c116a0855016c80e8416520e53029282fdc09c20141027e8253c188603a90505818ac0706083101c28250c062e034501a0827541f720cb1065b805c41ed101e1846a8426c124204c10152826d4144a09310442822d410aa0b2903ad8406c021a08eb003f802041fe20fef059a8326c008a005b02928253c1922014101d480e1202c3094505e78264c11aa02cb047f8426c124204c10152828941262088504438215c116a0855016480e8406e2075b00b08244403c20b350475813e4129e04a901d480a2c0a76104300fc840dc208104f98301820e20953094500f082cd411d60bcf04c982354059608ff084d82484054a0a25049882214116a085501d082ca4129e03a90145814ec208610370820840fc062e031b02948050409fa038501a280aee0682034304ba83d9203c30bcf046a80b2c11fe109b049080a94144a09310442822d410aa0b290729841b417ee04df03028253c11d603a901458410c206e103e80b0c2354213609210260826d4144a09310442822d410aa0b2903ad8406c021a08eb003f802041fe20fef059a8326c008a005b0729841b4129e0c91027581814075202fb01b0403c6110a08b704438215c116a0855016680b6416520ae905a982d341ca60c5102928250412860141027e8091c13aa0fb900b8837141b920cb108338139c09c210cc8068c2f3c11aa02cb047f8426c124204c1051280b3405ae0b2903ad8195c0caa024b05ad841b4166a08eb080d8244401e2060b0308803441282053f0801403c60eb60b29046a80b2c11fe109b049081304179e106d059a823ac10ae0887080d824441072094f014580ea4132602a50512824c4110a08b5042a80e8406e20945029d840dc208610390817814a40636085d04dd8310c16f206cd030a8409c204a094100a9837ea01a308570443820e4129e0b29083682cd411d60add04c98182c0c1e03c904a08310c07620529002081152002b02cb016980b2406e20b29083581d6c00260b5502f98195c0caa024b05ad8005413720ad1057082a941c3a0aab061b82f54144a0161006881344098e04c1003f83ae401020c2305e88018c00be0061002b8406c1e2e0bc7002280074063e0c0d061382fac0c16061107118309407520f890066803cc027a052705da811e409d60ab1077080d7c1c4a0e45017280d0415ea00f08066c03341ee900d185ea82894059602d301d082ca40eb6107b02918149417a20507000e80c7c213601070762803bc01e6007f075c8018c00c209ef00688308c09c604df0711830340752003d001f80e0c070e029d015380cfc08ea0ab107128423401e3088305de4034617aa02cb016480dc41652101b078b803c4019a00d106068309c05760c9b03058388c1dc20c2480b0c30dc0eb60b2902f982d540cae024b032a80e8406e2083d061c8148c0a4a02a500a0803c4184604e3026f813941c460c0d01d480a2c0706030b01908217418b206cd029d80d6a01e30b2903ad8148c17aa02cb016d80b2407420371080d83034193604eb071180ea40706085d017f83b84184a061703058309c04160f6300058020e03ce01ce800ac41ac0eb60b2902f982d540cae065505ad8004c049602d7016480e84002a0b3105fc813e4099e04c702608020c11be08710467823441e2e031f046d82fac0c16060f030883abc11c208d7029380ea40512100d0078814dc0a720bd500ce82b14189d00f185988092c0ace056d03318173c01e20ac502a582a841f4208d88078c233c11c2012d059882f541e1a08ad02ce8166c09e600d385a0811ca0107106b00098005409f204c102638133c09a20b2905aa82cc417f2075b02f98195c0caa0b5b016580b4c05ae02c904da820fc02c2056903338034c14fe0a730562842dc15d6052704e482c3c0b1203b5022c81144089e05870254811e4003a031f021680204010600f104f282894006e00cf048d4034e136a0b31059482d540cae024b032a80b2c05ae02c901b880784108e0853061b82f4418460a25000e83c5c00fe0c27002382fac0c160611029c8388c184a03a901448067413ba0e4f001b804b401a60ee08429c2ca416aa0b3105fc8195c0caa0b5b053b82a2c152208ad07e783c942141084784738303411ca0537043b40786059602d7080d8308c1236053d029b814c4122e0f0704894058616520b55059882fe40cae065505ad8092c02c20a730562842dc0a96055705508078415d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x31b041f804bc023e052900a0813f405760384841fc0c6c062e037101ad80d7c1dae02f701a280d0406fa0c8f041ec281c12e90679842b8221c11aa02cb084d8248409f2094f014580ea4054a0a25049882214116a0855016680e8406e20b29072981494162604df02728050418860af101af820c40c02031701a0841841281051583ad80dc40742) (ReplayFast.packedGroup 1 0x15dc248409f2094f01d480a94144a09310442822d410aa03a1059480a2c20860679059a82bc4062e))))
def a5 : List (Nat × Nat) := [(10,0x5c41fc0f007083241840c105401fc0d00600280120080019), (65,0x2a80d403b81d00b805802b815402e014), (102,0x2f80fc06e82000fa07102680d4066025), (104,0x32605c41fc0f907083201820ae054022010c07f03881a00c00570280120080019), (105,0x7702f817a0bb05802bc11c02e), (120,0xc985930b8830417e0ba05b828813807f02b80bc044019), (176,0x17107f03e41c20dd06a03201820ae054026010c07f03881a00b00570280120080019), (240,0x19302e210006e83201820b8054028010807f034015c09004001a80c005e019), (349,0x17108003f81c20dd06403041700b5054024811408403f81c40d005e02e015c0aa050024010006c02f01680a4032006), (596,0xb884001fc0e106f83201820b805b82d416009803f81c40d005802b81540a004802000bc052019), (636,0x2000fd07083741820b705a8248114040), (650,0x5c41fc0f907803841ba0d8064030416a0ae054022010e07f03401800bc0570280120080019), (671,0x17104f01fc0bc02f00f806402c00e), (707,0x64c0b883841be0db06402180fe057028012005e019), (1054,0x5c40bc05701f00bc03e019), (1055,0x5c41f808003f81f40ee06c02f01700ae05502100f005e02200e006402400a), (1065,0x8003f81c20d806483141820b905782b4110085030017808002c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2905aa817cc0cae065505ad8033c15aa0b3500b0824140516028f0423823f410ef01b1013e80a3c05160a2504da82d6c04960b550594814a4206a0b13027282edc09ae090b044d821ac12be0b0701528185c0c16063b04b9825ac13aa0fb9084f8001402e60171015d821dc0ada0a73001e8412a120b08e3043a821141d22083901d4823da108f075b059482d540be60657032a82d6c0516028f0423823f611f60615030c8257a11f704f5027e823ec1f52085b044582c1a11f7089b04358310a108f0287013e80a3c05160a2504da81d6c16520b5502f98195c0caa0b5b0125814a4206a0b13027282edc09ae090b044d821ac12be10a505838426c054a0617030582c5c0c76097304b5827540576000504ca8242c12d609d501058426c136a0847043b826fc1d4e005d025780ecc0dca055707a08081c1a6a08f98013807ba10ef090b04b58275412be089904348231c10d6089b07038438c1b920d9906d3825fc1aae0d8b050184194036a0f4100d4842e40ad9000585088270c000a0dec8423c226410d208c7003f80204007a005d002d80ecc177a055707a08081c196502bb8541814c41566056d00f0c2e5c1a250161847280a2c051e091d07d48244a019f0b5b059482fe40a4605250857841b416260c23061c8310c17ee0e9101d48226a002b0b29083581d6c002602c901658005410aa08b5042b8221c116e094b06b982214126208d5051283654136a00cf057182b841c3a0161009982484003a01070762801fc03c2024b01248090c0cae065902f6817e4128a0e8f078b83d9c133e091106498438c098e0a0906e48148c0a4a0b1302818419a03c302cb046a8289402660921008383b14063e001d04428221c10ae0855016980b2407420b2903ad80784098e0911080d82f1c1e2e08eb0871825141b9205ed032b819541d5e05ff03078149c09b208470583818ec128501e1846a804cc12420107059481d6c0a4a0507015d803ca02c30e1d057082b4415c608d504438215c05960b2903ad823fc2136092102608394c0a4a01e101238092c12860657032c817b40bf20b1300b08310c152a03c385af816a203c308d501658426c12420b290292813f402820c51072982894110a08b704438215c116a085504ba803441222101b008682f1c11d60bc302738438c031b106706e44034616520525027e8050412ea0c51072980a94136a0a25042b8221410aa088706e5824c4116e08b5016680e840cf20bf702708139411d6094f01d480a2c1062038301c280c5c068a034106c58355c12fe0da706ce8365c142209c306f5827341f3d00cf800a82354136a0d7304988365412960a25016580b241652106b03ad8004c01a20133049080074063e109b008383b1400fe008100318018403c204cf02638244420360bc7002283c5c11d6094502f68033c048e024b07158250a019f088704428215410ae10e306e482514116a093106968248405b202d3016480f0c179e0ac5043b8141c1ee600f305a982d34018a00cf04a08250c177a0037015180634217d0877859882ca40a4e047904238113c1286072385a682baa078709450598835cc12620d95045b822d405ae0371059483c740e46065505a68250c108e0527027b8140c21520a0501e183252108f02a306b9824c41b2a08b7045a80e8409b204e90273843f420c6094f05818364c07520d7701c583594107f034306bf41c8e1662093104428221c10ae08b5042a82ca41d5e05ff03068182c0c1e061102938253c128204d9027580ea405120b0701af82f6c140e04a984e28324203c308d5009982484020e031f000e82cc4144a0887042b80b2c05a602c901d082ca40eb60c510291814940a0e00f300f0829cc158a02bb01238092c12860b4d0575819640cae09c90587842341d5e060102fb80ed4128a04df01a8c3c5c122102bb859481d6c0a4608d50512826d4020e00810030801fc1d8a09310442822d410aa02bb048882fdc09be094f047580ea407060387014ec0a74204502bb846a82894136a010700408018400fe0ec5049882214116a0855080d82f1c008a00c5047582ef41936029d04a780ea4070501e1828180b2c11aa010707628426c166209b50442822dc110e0857045a8215405920b2903ad82f3c1b8a10ab06e483e9412860b4d057582adc19b6106703158195c0bee05f907f7404ce1652075b0078c130420f500d1846a8252c144a02cb059481d6c11fe109b04908130401a2099505398078401e2013300eac091c04960e3504a1404ce0eb60b29046a80b2c11fe109b0490824440cf208eb02608252c054a0a25049882214110e0857045a82154059a02db01d080aec0caa065902f6817dc0bf209450254807540a520141027e813d412ea051504a781b0c0e72073d014982d9c17360c030502820fc0756013301c081c8c06420b6f05b9838ba0267105701a88324c1c1a003d04df804cc0145083f81528050409fa0975028a82894059602db016480e841062038301c280c5c20ae105501a88324c20b20ea6828ac0e8407521043041880e0c070a031701a280d0406fb034307b24075611d602a5046a8289412620885045a8215406e204e302728253c0752028b082183b5c15e20317018d820fc03aa036301a280d0406fa083d07b240aee165206790475823fc136a09310442822d410aa02cd016780b6415d20b5305a68394c0a4a0bf704a08250c09ca0141027e8253c138e0d2904ea806a4007a10650658840741bd500f1846a80b2c213609210442822dc110e0857045a821542036010d05e3823ac1b8e0b3506e48394c18a205250273803c203c3094b0068829cc132a08d50165823fc21360921026080a94144a093104428221c10ae08b5042a82ca40eb601e10488813e4129e03a9033c823ac051602bb01238092c03f20943057882d34128a05ed032b40aee0eb60b29046a80b2c11fe109b0490819e411d608570443813e4129e0a7304ca813041296051502f6825140a7602ba833cc2cd409be0e52815dc215c110e08d501658426c0575) (ReplayFast.packedGroup 2 0x663033381b840daa0b7703e18192c0b6e0dc102b9819f40f7a0db303d9816440b42059b04c2814c40a6607b903d78388c1a7a07a900e882654037e00c906ab825fc1b4e0ecb03bb830a418e6005d025681de40efe079703b64211e16520657032a82d6c0a4605250857841b416260c39074880ea41c4608fb05f880a3c181900cf8512832740eb6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8c904af83a44054a0a09058082cfc16860b4106e58185c0c1603ab03ea81e440fca078503e381f0412e607e301058002c0ee20c41018180b9c0fba085d038781c540fbe) (ReplayFast.packedGroup 0 0x1d18463821a41132))))
def a6 : List (Nat × Nat) := [(2,0x2700b805502800f006002d00e806401c008), (10,0x2e20fe07803841840c105401fc0d00600280120080019), (103,0x64c0b803e41e00e106483081820b805b82b815008803f81c40d006002b814009004202000d0052019), (104,0x64c0b884001fc0e106403041700b705a82c00fe07102f015c0a004802000bc052019), (120,0x4001f20c105b82bc140040), (153,0x1f20e106082dc15e040), (176,0x1c20d806803041680ac03881b40c0034), (198,0xc9856905d028813c09c049008803c012), (232,0x76a10007f03e01ec0f407803bc1d80e607203801be0de06e03681ae0d606a03481700aa04602000fe07e03e41e00ec070837c1ba0da06c03401920c205e82ec1700b705a02a014009c049023011408803f81f00e206a03401900bc057028013008403c01c00d406002f0148090032008), (234,0x2000e106e032014007f030017c0ae048), (240,0x6382b81500a7051021805e029), (334,0xfe07d03d81c40de06602100b40520250110048014006), (349,0x1f80df06c034019a0c906102f817a0b805b82b81580a8051027c138092045022010c04801e00d805e029), (424,0x11806402d013005702a812006e019), (446,0x5c40fe07d03d81c80e206a03401980aa04201d00a404401e00e0048014006), (481,0x6f03741b60d0067831811c04e), (596,0x3f81f40f6066032013408402200f004801a00a), (650,0xb883f80fe07d03881b80d005e02b815408403e01680a404401e00c8048014006), (828,0x4001820b705a82b4140040), (913,0x38419e0b00500238118088), (1055,0x6c706d01fc0fa07b), (1059,0x2e010007803841b00d006082e016e0b005701fc0e206d03401800a0040), (1083,0xc9812908003841be0dd06c03241840c105f02e016e0b505702b015008803f81c40da06802b814009004202000b4052019), (1148,0x2ac0d603b01780b005702300e4042019), (1150,0x3841ba0da06c03401820bf05b81f00c004c), (1154,0x17008003c01c20dd06d030416e0b505702b00fe071034014008002c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c507228230c10ca093d044a81e3400260657012581f2416b607cd03d881f3c0fd607d90292814a415aa0add05898321c025e0ec9026b8281c162e063b0849825a40f0a10d704ea80ad40faa0161030b8182c0576097104ca8082c206201bd03da816840b16036900ec806c4015e00c107dc806a4109e016f02b680ecc0a660581002e822cc10fe00bf079880d4c011e00cb01ae8028c05c602f70353c26fc1779058b83ad817cc1652052904338225c190e0b17031d825a421ae05a1046f82424143609d504bd826d412e21031010580ad4140e0ec9029282b54118a0e4501258406c08c2011502c54168606420d27042e4162e0fc6079304ca825c40f8207c704848219c112e075b0594814a4190e063b04b480ad40faa079704ea8231409ae109303c281eec162e0777076481f0c12f6012f03cf8281c0a4a0ad503d281e240fa20cff03f481e7411be0a1b072281e34049607c902f981f140f0607ef03e781fac0fb207a703ef8032c0ef60085002e81e04096a073101d98120408fe048903b9831cc0aae078f02db81f740e1e077903d6812b60f7a056106314032e12f6012f04848286c112e0867046182194118a093d044a800fc007a0e050871837241b320da704bf8355c095a035300658324c20ca013701c980e020197097b0461824f4112a0a0300df8362c1b2a0d6106b2835a4130a058b036681af40d8e048901ae836cc01960e0106e14162e1b7a070f038a8198c0cce06d506da836cc0b0b0a4106e1412b6208203a501c983b5c09171065064941186132a08df04848286c11860865049e8225400fe0081001e80174095e03b303728155c109e01b5010384194042301f500e8c06fc192501bd830581f040c2e07c703cb82d6c0eb60b2902948321c0c7607bb058b81ddc1d9207c303cf82c4c0f4a078903f481e740be607c505aa81e0c0fde07b103d38162c0b0a10d302b3815b40f66066702ab82a841f3a07ad03c0812d40e6204af03be8120408fe048b024481dcc18e606e5037f81e3c0b6e079303ee81de40fbe07e303de81da202c3090904b480ad413aa08c504338424c12f60b5503ad82ca40be60655086a8237c143609b5044b8391411860865049e822540cae0b5b01258256c138e0237084a818940d92085d00de83cc40422016101c78068c015e01fd062383b941a520ff705088268c2081016181088237c022a0f3104bd8286c136a0b5505e1801fc01020161001f800f400b602eb081980cba037b06c9062c81c3c0dbe06d5033381a9c0d220b7705238425a02c3095b046f8286c11860865049e822541786007f004080104007e003d002e839041a5a0c37066380ecc1dca01bd04274024e16aa106b03ad82ca40be60655032b800540026009304528210410e208cd072283a44143a03a9064e823840c320fa9078c82fcc1c3608d7046d80a3c041608cb059a83b3409d20bf104688149c099e04c706018233c0e7e000b078b81c1c0d8a01d702b38055c0399009385aa841ac0eb60b2902f9819540cae0015000982894193a009302638130403a204ad059a8168402c20fa9078c8386c09d2052707d782c7408c20e270288821e4027208808230c2d24168e073f022e811840e0e06bf056c82ae416560567068e812640a8105a1859a8327416520b55032b8195416b603a9063e80a24051a0bbb07488212410f209030480839140c760615060882b04160e0fbf07e84112e168e05268049c0054144a0c9d05aa841ac0eb60b2902f9819540cae0013004980744089601610256815ce166a0c9a8256c26d411c600cf04734112e193a0b5b059480ea405120bbb07488212410f209030471824040c760b3507f340746136a028b0147805841f52090100678248a02c309b50485824b4019f001d018f8041c1f8d0093800a82894193a106b02f982d540eb60847059a82b84012608e9014580a3c127e0fa9049a4024e1b1e106b03ad8005416aa05f3051283274108e0b3505948195c0caa0b5b00098092c01260d9506b0835941afe09f904ff82804140600cf04718229c10ea08a90422824141d2202a5047280ea4021a08f7030c83ea4188608ed02948136c18ca0d8d031d8260411de0d8704ea8062c1b4e01a906cc806c41b920bc705e18438a019f009306ca835841aca0d6904c2841ac0eb60b2905aa817cc0cae065505ad835fc002a0a25064e8211c166a0add056a8004c0f9a07b103d380a2c051e027d0143835e41f52061503058242c1136086b0621825cc054a07a502948082c037e00cf00e880582019f0d6d06b5821ac11360c4304648242c049605f305aa81394190e0ec9058b818ec12d609d5084f80aec019e042f0550815a40cce0db706da836cc16ea0f5e8067c2654095e03b303728155c1e82020700fa4027e136a009b004f801e4017e020106f38009c03e10093883581d6c002a0b5502f982894193a0847059a826d416520657032a82d6c002600cf02568238c108608730453821d411520845074880a941b9603ab01d4823dc0c320fa9078c82fcc1c3610c70621823b411e2070f038a814a404f6000b03318199c0daa04f103968136c18ca0b77031d823bc0d4e09d5084a819f40896009306c58355c1b0a0da506cb828441df504ad88358004c002a00cf0512832740eb60b2905aa817cc0cae065505ad8433c051608fd08358004c002a00cf080d8030403620a25064e80a4c050e027d0867800ec021a075b05aa817cc108e0b35056e826d416520657032a82d6c049607cd03d881e9c0f4a0529043b82c4c025601d107d483c6417e6072f03968136c120210d1042d8222410b208b9045d825541d2202a506328424c001603ab0503818ec1882070f038a8254c05ce0663033381b5413aa0fb9035382ddc000a01a90832805bc0cfa030380ca8323a03a3012b03cf81e5416260a25064e80a4c0fa6028b03f38433c0f6a003b03bd8406c03b2008b0143809f4021a078903ce826d40f1a024b03e482d6c0be607c505aa81e0c0fde07cf03ec8242c09e60d6d044d821ac03a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd1303be8125c093e0781038481b340d7a06f50252812040fc607db02db81f840eee0c7303c781ef40ef2076a80b0c219c112e0b5b062182c3409fa0c87046f82424143608c507228092c0be60b5503258173c0ad2056d03318199c15221099024b4032e0126097b05aa841ac0eb60b2902f98195421aa07d1067f8237c12120a1b04da8219c112e) (ReplayFast.packedGroup 0 0xdec1e840f3a078d03e281e0c0f62059f02cc81ebc0ad2056d03d98198c1522))))
def a7 : List (Nat × Nat) := [(73,0x7f03c01c20c9061030415c0a803f81c40d00600280120080019), (79,0x1ac0ae03b01b80da05e02c015c0a405001c80c005e02d014809403200e), (101,0x1fc0fc07803841920c206082f81700b705702b015007f03601a00c0050024010005a019), (103,0x16c0a803f81a00ae03701780a4032008), (176,0xfe07c83c01c20df06e83381920c206082fc1700b705a82b81580a804281fc0e006802b8120068019), (222,0x8003fc1fc0fd07c03dc1ec0f407803bc1dc0eb07503981c40e006f836c1b40d606a83280f906f83681b00d606a034019e0c906102fc1780b805b82d415c0a80510280128092044021810a04f02400d005e029), (232,0x2b81540a604201d008803c01c009002800c004), (264,0x15606b01d80bc05802b815408c04201d008803c01c009002800c004), (385,0x19607203501980c804f025810807402200f007002400a), (549,0x8003041780bb05802ac140040), (560,0x2500f907803581920be05c02dc15c0a804b023811008703f81c00dc06802f01600ae05502800e006c02d00f007001c008), (581,0x12e05701fc0dc05a02100c005e02d0110078038012007002800c004), (598,0x2000ff07f03f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e707303901c60e006f83781b80db06d03641ae0d606a83501a60d2066032c19407483481920c7), (697,0x3f41f20c105c02b4140040), (706,0x74107903c00e0067), (720,0x10007c836017c0bd05c02dc16a09603f81dc0ae036), (851,0x1c80d4066032010805a0220090034014006)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x881078b821f2037b0b31056082f1400fe008100de8068c1562084d00238117a037b0b310440821f41f4600630023811c40a26045a80d1c2d5416520655030a82cc40cae0b5b07228336c18220fbf0293405be111e0963042f82b341c8a0aea80b0c2894193a0b310473823a4108608730453821d4108a08f70472823c419b603a90141809e405f60f17029380b0406ce008b009680a8406c20bc7076283b4202af0015051283274136a00130835817cc16aa075b059481954000a0133005a8133c098e00bf03c38134416620657012581f2416b60fa700a982474125a095f000e80c7c0522077507e381f7c0fa6015704b9808bc1e2e0625004582af409ce0d05003f4055e0f16089b0464821ac1c8a095f03db81fa4098e0795026781de409a2079b009981e641662075b059482d540be60657032a82d6c0f8a07ef03e681ec40f9e07eb03ec81e9c1d5e060f030881e940a4e07c7026c83efc1e4a04eb058383f3c15d607c303cf818ec1c46044f022881eec12d6109503c2811cc08f2077d015182eec0f660b91075682e7c085a0aa103ea80eac16ea07e503bf81ebc0ad2056d03f1812140e0e05c102dc814e40b86079103ee81dcc0f7a07a903df81d9202a70c9d059882d6c16aa0b2901d4831f405120bbb016083a4410b6088b04a980a9c1c8a063b0566838e415d60b110583402fe16aa0b290511832740516028f005f83ea41e3208d704898248c12aa101b0065c022c1e2d00bf847082474125a095f080d8182c01160f1704b9402d616620b2905aa8195c0caa0b5b083e8148c215e0bd105ea8041c136a0a25064e8024c181a04e9026f813ac1c460c2301d480a24051a0283013c83e24177602c10612814ec184e0c35015082b040416000b017d82b3418820aeb050c8010c008e0e1d022f83c54156203670045842341c4a0361076282bd411060ed08049c0a2c051e0e2307d483092000b001308358024c1212009b02608004c01260909004d82d5420d6075b0594817cc0caa065700658001401570b35047a4026e11be09b50067824aa000b0093046f82424143609b5044b8219c11860865049e8225420d6075b059482d540be60657032a82d6c0026024b006582cd40136061907d483c6417e6083906218256c12e2091b02948271c021a101b001d8002c02560c6500d8802bc18820a07031d8028c015203010173825a40502008d04ea80ad403520fb900028062c013f016f06474026e20d6075b059482d540be60657032a8024c01960b35046f82424143609b504338225c118a0e450432822541b960dbd0461824f416b60013012581f340fd6097b086a802d4052e029500558256c0c2a061703058310c12e2052901058321c09ae0b17031d825a421ae09d5015a80aec0b42103106cb836941a9a0d55004d80e3c03b201b1006083fa4109e0fb9083280d5c0ad2056d00b7832d40cc606670299836d41b2601d304c283aaa0137075b02f9825ec165200cb059a8435410ce089705ad80a5c12b606150621814a4190e0b17031d825a421ae05a103ef82d5411be08c50722802ac121202bb04ca80ad40faa0a1b0305825c4136a09d508188135c21260785050383b240416061703e380a640fa607b5013f833fc15aa08c30432824f4112a078d012581f240f0607b103e781f642036046103c98045402a6056d01d98160400ba008507538026c013e0e07005f806fc033201b500d44054e0fc6079703ad82ca4188605290643818ec0f760b1703bb83b240f8607a503e081e7c0fd2078903ce817cc0f8a07ef03d38155c154207ad03c0812d40e620481023f8121c09120773063981e3c0b6e077d03ee81c3c0ef204ac8065c2d6c20da10af061b402d60126097b046f8242414360867044b823141c8a08c30432824f4112a106b03ad82ca416aa05f3032b8195416b60013012581e9c019604fd06218185416220b0d03078256c12e209c701058123415060993005a8068c015e01fd0772814f402a6056702b680ec40cc605cf00208192c014e054d0047832cc01720bbd018d8016c05660dfc805cc26d4003609cd002c8377a016b0867044b8231416aa05f303ad82ca40cae024b032a82d6c09fa0c43030a8183c091a0a8304ad8271c0f6e0909027a8424c0f0a061b058682c440a0207a304bd84354190e08df03e681fac203601bd00b080abc05721073005a80dd406f6085d04dd81b340d7a06c7033180d9416ee0727034880dbc0cfa057b00cf402d60f860909015c81f5c056a07b901578237c20360793084d8219c112e08c505418264c12e210d303e081f1c0f42078903e8825ec19fe07e907228230c10ca093d044a81e340f9207c503c181fbc0f6207cf03ec812c40fc600b502b4815b40cc60a9106898125c093e06bd037a816dc0f7a04a501cc402d6056602af080d8082c138e0a1b04da8153402ae01c1002080214017200b50053807fc11f20de880e0c264c093e03b10253815840e21015784c98286c00fe0bc3002083c84076201c10171832cc02ae020981048074a0963020b04bd8237c14360f31008a80bac1fc6032e8246c29cc1f9a05cf00fac152c0c9501bd83ea8237c1212109b03cb8406c0f260b5503ad82ca40be6065504338225c0cae0b5b06218183c12e2061504ad8434c0f82061b03e382c340ee607b70462813d42126078504bd8435409fa0c8703d082c44140a050103d181e240fa20cff03f481e7414360e45046182194127a089503c68092c0f9207c503c181fbc0f9a07b103e781fac0fb20a8300b0841cc0f8601bd03dc807d406160321042e826ec0fc607e1036681af40cc607db02db8344c0f7a078101cc80084094a077503c88127c1522004102b681dec0b2a054d03d981eb40ec5039983c081b340fb607e104c981e5c0ee6079d03bb831cc0ef204b10240812340f1e077d01d881d9c0ac207ae80fac264c0416035301c880e64073e0ee5029e815b40762054d0020807bc03ea0d29000d8005c037e011f064940d4e0706035301c0406f60f86079303e081dcc0379) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2a7046c82b341fa5015780098005420d605f305aa81d6c165206550002804cc016a04cf0263802fc09a20b31032b82d6c144a0c9d00ab818540c2e060b00b082b040d1e0bc500b780ea41136086b00d1405be144a0c9d034782cc416aa0b29032a802fc15820bc50305826d4177602c1074880a9c02de01bd0045807040346084d078b821420383) (ReplayFast.packedGroup 0 0xa9c2cc40cae015704528210410e208e104658068c075201530748841fc0546))))
def a8 : List (Nat × Nat) := [(2,0x3f81e00e106483081820ae05401fc0d00600280120080019), (73,0x1c20d8068030410c08403881b40c002d), (77,0xf005b02a00fe070034015c05e019), (79,0xe406a03201680ae04f023810807402200f007002400a), (85,0xf006082c40e002c), (90,0xb804001e00e106c03241820b805b02bc15007f03881a00c00570280120080019), (92,0x9482180ae04601780a4032007), (95,0x5c01e00e106e83601920c105b02d015009803f81c40d006002b814005a019), (101,0x4a413005702a80dc06a019), (169,0x17008003f81f80f007083741b00d006483081820b905782a014007f03881a00c00500240100058019), (209,0x4001c20d806683241840c105c82bc15a0a204902280c0040), (224,0x8c02d8168098049815c0aa019), (250,0xfe06f83681ac0c9063827810e05e), (260,0xab83500e805c02c01540a4044), (425,0xbf03f80fe07d03b01b80bc03e), (582,0x7f03c01be0da06c03501a00cc064830813c08703801780ae048)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4cb02928148c18a20a25004e8075401120921000e80c7c020e00d104a7813a417ee04f10276823ac1222003b006a83274051e0e1b04a082d4c1f52065902f6817dc1806094503a08002c1e2e06c5061f4035609d202c90166842ec12820b5307d4817b40bee0f1704a2403461242013d051282ca4075201a3047f8140c011a02a305dd802a6074203528046c221c10ae0fa504a182d340cb20aeb031583dba01130013083581d6c16520015004d8132c12620d7306ca8027403aa0a25045b8221c10ae0b3702928148c18a2107b027e8140411fe00d104a7813a417ee04f102768319411d60911001d8043401120c9d01478386c12820b5307d4819640bda0c0305b2825140e82058f000581c140d7e06c5055d8105401aa0bcf06538038c1e69008984888043409d208eb001d8221c10ae0c650505813b409e20a2504da824c4110a08b7045a82154059202cb016680b4412ea0089085d8419c00b2005b04a08372421c60b5307d48264c137e0007073a817b40bee05f907a4802a401aa0a5104a283fc404fa008d07b64034600260015004d82ca420d604cb03ad841ec11fe02a5059b814940a0204fd0498835cc1b2a009d00ea826d410ae0887042a822141b960d47045b822d40a460c5101d483a44074202c904ba80344070a0dad048880d1406860d4d0086804b41b160d5506ab832d412fe0d9306d3835dc1b3a0d6506bf82bf41b2e0a1100018058412820b53032a817b40bee05f907f88251202c309c5077e40276144a0b29059b8148c013a0921000e80c7c020e0161027482fdc0c2608eb048882504051e10bb00dec0b3419390161849082894110e0857059482cdc0a4a052304a780ea402c208eb067a813ac122201a3047f842341d5e060104a28250405f60289066a83b8203470e7100b7c0b4c1d21016184a780ea41242013d049882214110e0857045a821541652028b07bf804bc06e202d70169839c401de08ff00308017c211a0eaf030281804128a035b01af825041dca02e3017b80d0402aa0bbc804ec2ca4166e0523058982894110e085702928314420f604fd0621823fc1c4e060102ff80a94129e094104a28336407520371004e823ac19ea04eb04888054e05f60ee0804ec0b5c06e20b29029182c4c10ae088702928310c0c0209410628813f41c4e094f014480ea40bfe094505af818141416107b047f824c4110a085500978271c20860ee101af8067c05f6034501a08244401a20247012483e3a0137106b03ad82ca4166e04cb02928148c18a20b5502f982abc0ce20657032a82fe40ad20567012582c7416b610af05898173c160e064b053b816740a920aeb04e481624111603b5067a82fc409d6045104558388c087203a90144808dc144a02bf031280dc41a060ee0800ac2ca420d6075b0009800540136085704438252c11aa09b5051283274013a0b31009982484003a031f008383f1c02a608eb00b08253c1c3604e9064d8149c099e04c7027b8140c12220e27039d81ce40e1606c1032a8196c128a0adf06018002c08b60a05064a82a34079d01618475824841662094b046a82894193a08b704438215c165203a9014480a3417ea0bbb04a080a9c1f4a094305a982b041c720cab057580584140a06150273832540b1a0523022d82a1409220b85068e8244202c30b31066d82c1c08e2063b0549833ec02af0b9702d14054e11aa075b014580a3c0526094f04a082d4c1f52061302f6817dc0bf2009f04a2824441ec600b580458406a013b094b046a82894193a09b50594823fc1d2203a904a78027411d60b3507668326c124204d107ee40276129e0e1b047f80a9411aa0a25059481d6c051e027d01438250416a60fa90309817b40bee05f9032c82514013e0911004e8406c01960920804fc138c1c51009d82608253c1282061305a98386c11fe08d504da8221c10ae0b2903ad82444021a101b001d8002c011601b100608038c1de6003107f88276c20ca009d0095831040d8a074105b3802d4013e00bf856e8163a013b04c1070d82ca40eb60529039c814040d8a00bd004e80352013f08d50488800ec0496093104428221c10ae08b5042a804ac18ca0c41031d80b9c12860fb900d480654013d00b58729813b41dd1009b83c182ca420d6075b000981f3c16aa05f3032b8195416b600050598804cc016a08c504338225c11be092b004d842341c8a010702678131c0f3600bf03c3823d402a6061908404054e0eb605f305948219c16aa0657032a82d6c112e108d04628068c12b604c7048d804cc1256031f03ef800740eea04cf07228092c0f92097b011b8054c12e2062501058002c1e2e02fb057b8075c091a01cd061b814f4115a05cf02b64054e16aa075b0594817cc0caa0867032b82d6c112e108d04628068c12b6097b011b81f1c19fe07e903db8131c12360795026781de40f160e45009981e64166207c503e681ec40fd607d903d383abc0c1e07a50293813641f7e0f25009682c1c1f9e0aeb03e181e7c0c760c3702278115c08a207bb04b4842540f0a0473023c81f4c0efa02b703d982e440d56042d055081f5416ea077f03d7815a40ada0485038681c1c0b8205b9029c8170c0f2207e303ee81dcc0f7a07a903df81dba017f091b05948219c0cae065505ad8225c211a08df05988406c01160f1704b882fac1d5e097b0293843541f7e04590575402d620d60005009982cc40eb60b2905aa817cc0cae065505ad80054002600b502688133c098e00bf00a9818641e3201570420821c4210208ca80abc3ea416520655030c82cc40cae0b5b04da82894193a0e1b00ab813a40a4e0faf02838336c15ea083704368220c1102087d04458223c0382001d018f80a1404f6008b007d802041d8a0bc70683803ca02af0a2504da83ea416620b29032b8092c11ce08e90421821cc114e08750422823b411ca08f1000e80c7c21b20285013d8082c1e2e008b00fd802041d8a0bc700f88018418f5015380098005420d605f305aa81d6c165206550002804cc016a04cf0263802fc02a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd184a780ea41652107b047f82874166e05250280824c4110e0857045a821540a460b1306218282c0c0a0b5f0300817fc1282094501448027412220cf50272823ac1dc20d2901af83b94138e02f7020280d0402aa019f021f801441e36019b00cb40276025a01528044c004c002a009b0498835cc1b2a0857045b8221c193e106b03ad82ca4166e) (ReplayFast.packedGroup 1 0x1ab0a11057e8244409e6000300b08250416a60ac1032c82d940b0e058f02108114c087d))))
def a9 : List (Nat × Nat) := [(10,0xfe07803841840c105401fc0d00600280120080019), (68,0x1fc0f0070830818207f03881a00c00500240100052019), (70,0x2000e106e032017a0ba058028013c088030013809002e), (77,0x3f81e00e106483081820a903f81c40d006002b8140090040), (78,0x2f80fc06e82f410007d038815409a035), (79,0x8003f41f20ec06e030416a07c), (84,0xb883f80fe07d03b01b80bc03e), (90,0x46415006801a80b4052019), (95,0x3b01b80d0066832816204c), (104,0xbe053025c12c08003f01c20dd06403041700b705482200fe0710280120080028), (106,0x32605c42000fc07083701b60c805e82e81700b705a02c01520a004401fc0fa06002b814009003c01780a003a019), (171,0x77039c1bc0d0067829c11c04e), (176,0xb882700fa04d01e008003a014), (183,0x9b83c010007f03881a00a002f), (209,0xf005b02000fe07603881a00a003801b80bc052016), (222,0x9683c00fe07103601a00a0030)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8930722825dc1ade093b045f8224410c209590144808dc0c4e0d3f0582817c400a20dc906e38438c1f7a09a704d282d2c0119000d84a48218c11820893072281d740eaa097904bb82374144a0095016580b64136a0d6f049d822fc1122086100068139c09be04d9048c80144021a0bc706e4802041b8e10e304d280164134e0907004682d2c00f30acd07e7400361292086304608224c1c8a075d03aa825e412ee08dd051280254001a02cd016580b641ade093b045f8224410c208f300978406c0516091902708135c00a20dc900e98256416a2009d05758275c00f20d450051826fc1b8e10e3074080164134e0593048383314159a0b0704b38072e0aee0f96803cc23740596101b048c80b24136a09490431821841caa003d06e38438c14e60e8106528072c0036017701e580eec04160de3003c83a3a03a708dd0165823cc2036091903aa825e412ee028b016682894136a075d04a48218c127608bf0448821841a5209c7001f800f41b8e10e30740805dc032e01cb00cd8283c13960dea80e5c25bc0be201c1836484002033703710821808ac1a210197852280a8406360ec280bbc252402e2017904b382d2c0207056d02b8815aa012b0977064e83dfc1d220bbb0144823cc120e096704ac82b341821000d8589825dc11ba0a2503aa825e40eba086304a48230411260e4506b7824ec117e0891043080dc405ae02d9016680034123204df02728135c11e6005101458372400ca0b51004a8241c013a0aeb04eb82b14159a0dc504b380356054602470068c05c4034d009d84e482aec1c910095844982244117e093b0460835bc00a20dc9047980dc412f20d6906b2835841b2a086304308372c012a0d9706d2835341aaa009d05818182406be034506c58355c12fe0da7081e83672013b097906b7824ec0136061f01af80d140686013a804dc25e41976096e804ac0b34136a0a1104e183ffc1bd6003d04e68438a00cb0979047980a2c144a08630430825641dca0237069483b840c4e0d3f001e81b2c03960b5d02f8814e41b8e03c902e340036059602d901b882c4c12ee08dd0512826d410c6094904608224c1c8a0d6f049d822fc1122086100868406c178e0081003f823cc008e0045026c801441b920dc7087182ae40b06001b04d38016400ca09a501d88241c001a0c1105668023612ce0247072d40036001a0979009680b5c05920371049d822fc12b20289011b83b84013a035f069f80b94068203bd0709800dc1992008984ee8067200a30d6906b2835841b2a0f2d050383b04009f09f9050183caa0007106b03ad82ca4002a0b370265831440a46052500018252c10ce089705aa817cc0caa065705898337a0007106b03ad82ca4002a0b370265814940a460c5100098026c10ae0887045b835cc12620c9f06ca8022401a20051027482fdc09da08eb05118000c193a028f01458386c12820b5307d48184c0cb2019b07744000e124209110081813a411d60a230276813c4027a031f000e8215c110e085504428372c126208b7045a8132c166e0b2903ad80e84059202d30166803cc01de00c500618362c1aae097f06d38025403aa00d5047f8140c19b6041f00468282c0876043f015183bb40cd2004f01a980e041b3a10bd085381c741b2e099304a083a241422000305a983ea4135205f702fc800d201ab08eb051182444116e08570036810ec087e06690027842f4214e0a73054482a4412820b530575819640b2609d7058d811bc0b2e03b6804ac23ac14460887042b82cdc1c4e061302818250411fe10a7003683d6200a3075b059482cdc099605250490804f4063e0887042b8148c18a2094f01d4801441efe0e9107c9823ac11fe0cf502738140c12220cdb004a807540caa008d02f6817dc05460945078b80266071a0352804ac253c110e0857059481d6c1d5e060105ad825141282065701058002c013a05f701b383c5200a3094f01d481d6c16520b370265814941242013d018f8148c18a203a1002880754201a0353047f80a8c0a06008c8028c0b3405ae037104a780ea412420887042b822d410aa075b059482cdc09960525029183144162600d5067a8139411d60a230145805dc11fe108d0757818140c02094501af80d6c12820ee501a280d0405f602f706948271c02aa04050052810fc00a20465004c8025202ef094f014580e8406e203a9009e80c7c10ae0887042a822141b960931045b822d41652075b0152840341fda038901238092c0492024306c580cfc0682094306ab82d3412fe065706d3817b4128a053b082180d6c1b2e02f706ce8323c16060503058c8291400d60dff0312805dc201100d5859482cdc0a460b13016980e8406e2094f01d4814941242013d018f80074110e0857062882444025a01030279803bc01aa08ff084683abc0c020945004e8250201ab031f0806801b4048e043f04a180ffc08a20b4d087682f3a01a300890009800540136093106b98365410ae08b704438327c20d6075b059482cdc0996052502918314420f604fd0280823fc143a00d1027482fdc09e204ed07138319411d601d5006a8065c193a028f070d8250416a60fa9032c8066e18060b6503a08163c0e0a06bf055d842f40871019780ea8244411d608ff050e82214116e0887045a80b3c059a0975083383724032e10a704a082d4c0cb205870539810840876043f033481052032f08ff050e8215c10aa004f0025810fc21c6042500a9c2734183100d581528287410ae0887042a822141b9608b7045a80ea40e6602c101d0825d406a60385042e80d140bda0d8b04a28355c20860efe8068c004c002a009b0594841ac0996075b083d823fc054a0a1d059b814940a0204fd00448215c110e085504428372c1a8e093106b983654116e0c9f045a8148c18a2094f01d480b0406e203a1016b80b3c059a00d100ea80d4c12ea0385018580c841b5a034501a1835341b160d5506ab832d412fe0d9306d3835dc1b3a0d6506bf82bf41b2e00d5067a823ac208609450098c17b418b100d584a7804c401a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa250165801fc008e0bc7016c8252411820893049d8224410c20959034b808dc16d6066705bf834fc076205f105ef8159c2202099502ab82d2c12ce02a3012383cf4064a0e9504834074e11e6086304a48230411260e4506b7824ec117e089104308074c15820c11023182c6408ce0b4707968241c1b92005908714074e11e609790431825241182) (ReplayFast.packedGroup 1 0x23c020400fe08f300238011403a60abd05868116c08c6028d05ce807541822061d03118329408ce096f05ef8241c05f60995002d8409a03ab097904bb80a3411ba))))
def a10 : List (Nat × Nat) := [(1,0x7f03c01c20c206081fc0d00600280120080019), (6,0x10107c83c01c00c206082f41600a805001fc0d006002b8140090019), (35,0xbe05c429c12807e03e41e00e006e83241840c105f82f01600a8051028012408804001fc0fa07103401800ae050024010807003501800b00520220090028010004), (39,0x1930b260ba05102700b6022), (40,0x377164c1840ba0510270084022), (50,0x15a02f814c09603f01f20e006e83301920b505602701000710300140078029), (60,0x68033c1920b005782b4140085), (68,0xa603300d805c0280134088021), (70,0x29c0e006701fc0e206002b814008c00e), (74,0x2e00f007003241600a004402000fe07d03401800a0030), (76,0x8c83f80fe07d03b01b80bc03e), (77,0x3f01c00dd06d0350138060), (78,0x2b404b019a0ac04682280d803c01800b405200a), (104,0x14e06701b80bc057028013c01c007), (106,0x14e06701fc0e2057028013c01c007), (129,0x3e41a00c90630310110048), (152,0x8003e41ec0e106a830416a078), (169,0x4b81900ae03f81c409003e01800bc04c007), (187,0xf9070031011006002b812008e007), (203,0x17103f81c40d006702b8118052007), (205,0x2e20fc04001fc0fa06c03301900aa04d02100f005a02200f006402400a), (224,0x7c83701b00d506482d410a054), (229,0x29c0db067033419607f028013c08c00e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff01498237403b20919050280684078a0c95047940766021a0bc680d0c224c1182099305ef8281411ba101b07538246400ba03c5036480fe409360acf025280eca011f03a101478410413a201f90140401960eba094904318230411260e4503aa825e412ee08dd051280254059601fb016780b64074209b5049d835bc1ad20d6506b08365410c2089106e5822fc00a20dc9003280764182209d7058c809ec160e0907050580a94028200bd005d808cc00b210e306e282704137a0ac704b38091c03520cb101c2815dc14ce10fa8032c1d74059601fb01b8825dc11ba0a2503aa825e4129208630430825640512008f00d082624132a001b06e38160c00c901a184bb81d5412f20959014480b2c05ae03a103ae8252410c60861087183714138201a10483808dc0527096f0148c08ac04ff015500ce408de0eaa097903ae825240be2023680d0c2564138208dd0512826d4112608630283813ec19b60ac5049480c7c020e0c21003f8259c13460b4b02a5806840af20e9e811bc25dc12b202890165807ec05b202d701d082374144a09b504318224c10c2089106e582524118208bf015280504216a01ff0494813ec09fa0c4301198275c13aa09d104b382d2c0ada053900ce80684046a057906cb816a41b3a024b06d380e1412fe03450736408ce059e03a106f5802f4141e0a1106cb836741b4e097f06ab8362c1fda0a2d00eac07e40709008f8165825dc11ba0a2504a48218c10c208f300ea8438c1b8e0995000d83a0400cb017707518241c09f610f904944011e0eba094904318230411260e4503aa825e412ee08dd051280254059601fb000681e84059e02d9016480e84136a04d5049d822fc1122086103ec8011c00ca008f050282bdc161a0237013f825bc04160233069f8304413ae027b048380a94028200bd005d8016400b6028f04c98002417be0ac7054b8259c18e602470610832dc03520ef301c280c5c14ce034501a183da2051f03a10820807e41962028187bb80e1204ff0919016780b2c074208dd0512826d40eaa0979026a81d7410c608c1044983914117e08910430817c40d920497024d8102c1caa040d05ef801fc132a01150083824a409f6050102528129c08fe04a30483830a40e2602a504b38198c048e09d505bb832c4070a00bd05238111c068a0343062a408de161a0af7050280b3c059602d9016b80e8411ba0a2503aa825e40eba0949049d822fc11220861011b830440c3a027e811bc1d5412f2028b048c82374144a09b5026a825241182089304ac83b94046e0d3f02f881b240a720497024d8102c00820bdf003f82654020e0929027d81294094609070152807fc03cb0be902b64023e123202cf016580b6405ae02db01d082374144a09b503aa825e40eba086304a48230411260e4506b7824ec117e0891043081fac00a20dc9004781e1c05020c1104eb82c6404f60b0704838282c0c12060701528050412de00bd005d8082c00b2005b08718371400120ac704b380234048e01a906108079419620385053380c5c039e0f5b01a283d9406aa099d0508837b205030919046e828940eaa097904a48218c10c20959011b8189c1a7e0b5d05af82d6c0f6607cb0147824640d9207dd04a4817c40f8a07bd03e381d5412f20959014481f440f6e0793046e82894136a0783067f813540f3a075d03f681fa410c6086103e681ec40f9e10e306e282704033a0155029c8268c134207bf02e381eac0ef6007f004281dc4077e0115008381de40fc607970494813ec0a02043103c68241c0f460781015281f5403fe07af02b68338415ae0b4b037c83a6c076607bb03f081f0c004204a507cc4023e059e03a1046e828940eaa097903ae8252411260863049d822fc1122086101408304413ae0b19013d82c1c120e060701528050412de00bb082180164011d028183aa825e4051602cb016b82374144a075d04a48218c10c209590772808dc0c4e0d3f0581817c40a7202810147c26241b8e11070142c2ae41c81028184e380b2c05b203a1046e82894136a09490431824ec117e089104308438c1b8a003d07538056400fe01070494813ec0a02090701528016c03fe056d05a58259c048e09d5065880e141f820dea80ffc152c0aae0f3d04b340196008e000d04a48218c11820893072281d740eaa097904bb82374144a0095016780e84127608bf04488218411e60065050282bdc16220b0d00ff82d440c3a0aeb013fc25bc13ae027b048380a940282008f013ec01640175027b8283813ec159a092904b3809e6063e0c208047c275c059e03a1051280a940282046f0832802f40176008f002d808bc0492024300fc83d94067e03888117c32c40a2901ff83aa825e411e6028b048c80b34059602d701b882374144a09b5026a81d74129208c1049d822fc1122086104ac83b94046e09c7069f817c40d920497024d8010400fe0085005380454020e0929027d8129c120e0713002c8016c0166066706f58105c141e099307f58294421bd00658023824640eba094904318230411260e4503aa825e412ee08dd051280254059601fb00ec8019203f708dd04bb813dc09ea09070848824a203b3094905a8825dc11e6028b016c82374144a093b06b7835a41aca0d6106ca8218c118208930722822fc1122086100288372403aa0dc70871829cc1d020fab000d805dc13ae0ea3004682b34120d01d5847980b34059608dd04da8218c1126086104488372c118208bf001e826fc1d4e007f005183ffc014e0107008f8365c12520d8b027d813f41aae090704bf802cc1b4e0deb05078367200cb08f3016680b5c06e20a2504da825e412760d6f06b4835941ac20d9504318224c10c2089106e582304117e0959011b8271c0c4e0b05058182d7c16b6005106e48019417fe011f06cb8362c1aae097f06d383674141e0deb04eb8274c1396096706e282d2c03a7054b02d44011e001a094904318230411260e4503ae81d5412f20977046e82894012a02cb016c80dc4136a093b045f8224410c2010d080d82f1c008d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8dd0512826d409aa075d0431825241182089307228141c09f6027b049480c7c020e0c21003f8259c16960aeb055e82adc161208f305ef8406c0082054b048c8125c1d3e070303648397a0343097703aa825e412b20289057b82814059602d9016b82374144a04d503ae823041126093b045f8224410c202a500a0842d41252008f04c98270417be) (ReplayFast.packedGroup 1 0x28184eb82b1c12de00bd005d8259c0416005b01238308403520ef301c280c5c14ce034501be409ee00b2023784e6802ea03f7))))
def a11 : List (Nat × Nat) := [(35,0xe004041fc0f907803801ba0c206082fc1600a805001fc0d006002b8140090019), (50,0x4041fc0f907803801840c105f82c01500a004e01fc0d006002b8140090019), (71,0x2e20fe04f02000fe07d037015c08403e0178088038019009002800c004), (208,0xb884041fc0f907803801b80cc064830417e0bc054028013a08803f81a00c005702800bc032006), (233,0x6f034019e0ca064823810e04e), (234,0x17e07f02000fe07a03b81b80ae03e), (236,0x9402a00d003501800a4032005), (242,0x1b00c9063031014c096044021c090006), (253,0x2fc12808083f81f20e0061030417e0bc05802bc1500a004e81fc0e2068030015c090019), (255,0x5381c00c9063821c0fe06e030015c0a002f), (279,0x17107f02780fe07d03881b80d005e02b815408403e01680a40440190090038014006), (281,0x1930afa17107f02e815c0a204f027010007f03e81b80ae05001f00c005e02200c8038018008), (283,0x9702b80dc03e01800bc04c007), (316,0x5f81fc0e004001fc0e206002b813c07c037), (317,0x9702b80dc03e01800bc052007), (318,0x12e05701b807c03001780a401c007), (319,0x14c06601b00b80550280134018005), (320,0x2fc1710a704b82300fe070035015c098047821c10007f03e81c40dc068030015c0a004201f00c005e02901100700320140090028010006), (322,0x3541920b50568290110085), (328,0x14c06601f40d80550280134018005)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2cd04a4819c4166e075504bc8135410c60e4504bb8218421c60dc5056180104120e0503020e814b408760441051280154089a08f300978029e05160f328020c218c10c208930448822fc127608c106b782c0400a20dc906e282b0c059e02d901d0825240ce20b3703aa825e409aa075d0722825dc143a02a500ff800ac00820c2b021d81074084204ab04948019e13aa031f04b3840341696024b073c40106129202d904318218411260891045f824ec11820d6f0580801441b920dc500ff82b0c21c609af07228010400920b5105a58256412ce09c107b040126166e0aeb04e48003200830b03058080b6410c6094904608224c1c8a086104488372c1ade093b045f8277413b60a1100068365c16a20b4b06d28256412ce0d4d0123806a41aaa018b009d400ae026e00a68006c26bc132609490338813541126056b02b4817ec0a8a070304b780024187a082f00ae823cc1cea0d17048c400060006106b03aa825e40eba097704498218c002608dd0512800ac001a09e9056982b6c15ce0b25059182c7c0a3605210000832741efe0e91016082eec0512028d04798241c1946096704ac8117408860e3b063f40006112608910460835bc127608bf000b8372400560977046e82894136a04d503ae81d5410c60949072282184059202cb0024800041312001b06e3801040a62006704d280204010a010d048c8395402b1006784a4814c402ee001b04ca82624120e02d90164825dc144a09b504bc8224c1bd60de300468017c00ce0929074c802c412de020b07b1800d41232000f01d88102c081e08f301458271c0d2a0e3e8058c17c417ca0e65037c80fa4095d0041800d82624059602c901b8825dc11ba0a2504da8252412b200b1080d8271c1d02091906f582694010a004100acc0ec41c8203cb04b780556041600348058c25dc12f20959014482894136a094904798441c0b0603b107de817f40be200350032c003c12dd0001848380b2c112608910460835bc127608bf000b8372412ee08dd0512826d410c6086106e280004194604710216810ac0102010704944000611ba0977051280b2c10c2086304498224411820d6f049d822fc002e0dc908718076412320dc5048380b5c059209b504bc825241c8a0dcb0000807ec026a096f0059802c400ca0d96809ac26d4041600090018800d4020e00210494802de08560cc28032c241c05ae03a101b8825e410c6094904608224c1c8a0d6f049d822fc10c209590144827041bd60a0d06ce8369c12fe0d57003280324026a03450514824a406be042b011583a6412de05f102b48198c0df206670809812ca00cb09c1012180d0c043a038b00cf80674062e031b00c78062c02b20e188024c0dc4112608910460835bc127608bf000b8372400560977046e828940eaa0979026a81d7410c609490722821840092098904ca8006c1d46006506e3805dc0b0608f2800bc39f413fa00b68000c0b2c05ae02db016480e8412ee08dd0512826d410c6094904608224c1c8a086104488372c1ade093b045f804fc016e0dc908718371403b2091900ad807ec002e0d970000826f4016200b304b78082c0462003505ec8055406aa01e380f18073a002f08bf0460824ec0742013f06b78056c068a00c906ab825fc1b4e0d9d00f38005c04920f1e80fdc241c0a960aa102aa8398a03cf08bf0460824ec027e0d6f00ad80d1401920d5704bf8369c0682033f0483836941b3a0d4d01248274c1aaa083101a98259c063e03210494810ac09660471074c811f408fe06a3065a836fc1b260db906af8261c03ab0d6306b88359a02b7038500fc80e22016f0051073e8282413e200c907944012605b202d701d0825dc11ba0a2504da8218c129208c104498391410c2089106e5835bc127608bf0152842d41252103d073e8372421c60dc500ff8012401620d9706ce8369c12fe0d5700ad804dc016d015b809f8029c01910049846e80b2c03b2091904c980b24136a086304a48230411260e450059825bc04160009061e800d4004203b3002e810bc010a0ea70024823cc08b6049f024b81a340d060bab05bb402de059602d7046e8289410c6094904608224c1c8a086104488372c1ade093b045f825640162028904e08365c1bd60d9d005b8369c010a097f04d18355c033a021d00644055605b603a101a980e1403ce035500e7402ce0be20e468058c252412b2028904e0808d4033a015500ad825bc0be2056c8053c3fb4068a01d48015c25dc11ba0a2504da81d5412f204d503ae824ec1ade0d6906b2835841b2a086304498218411220dcb06a38252411820e45045f82ba415aa0b3505988146411e60907014583dfc054a10b501d080b2c059a0065001582bec140a0af7057e8023c007a09bf07538028c014e011f0059802c41bd60a0f06d6835341aaa0cb506c98357c1ac60d81009fc090c20a5008f88718023c1b920137009f806861cd6097c8032c2374129208c104498265400360ea305ef83a0402ed002b846e823cc0596101b048c824a4059a02d90483826d412760d6f06b4835941ac20d950431825241182089307228218411220dcb045f807ec12b2006504c9800f4137e0ea705ef801fc014e005d0058807fc016603b306f580f640056023306ea811f40a6601a08032c438c1b920051003282c0413860e7d009f8023a03f708dd047980b2c20360919049480b3405b2090704da824ec1ade0d6906b2835841b2a086304a48230411260e450430822441b9608bf04e3801941b9210e306e28264c007a0ea700ff801fc014e005d0058802cc07660deb01ec800ac04660dd5023e8056c034304b3037d815b200cb0d6906b2835841b2a0d5d04c08353c1b5200510580839f4192e004784e8837aa001b000304bb82374144a09b5083581d5412f204d503ae8218c129208c1044983914127608bf044882184002607a7004a80e84059202d9016580b3c001a052d002380194140a0af700fd8241c054a0141013d8023c0342099300ec82d44157e0ca905ef8246415d603c501dc80f1c0501) (ReplayFast.packedGroup 2 0x19b05a582bac1512043900cb800fa0337096704e780232007f02cd04bc82524127608bf04488218415d60fcf07d5827241cba0a8b0479825640ace012f02f88028c12de003f00cd4063e1352099504e683a8c1d060de3021d810941251015984a4805c402ee0967054582d2c01630acb05754010611260891045f824ec11820d6f0580801441b92))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1033882cdc09aa075d03aa8218c118208930722825dc1ade093b045f8224410c2001305808281c00a20dc900208262400360dc7029580564031e0907028182b240a5a) (ReplayFast.packedGroup 0 0x566137e09990220823cc0062004181fe84412007f02d908358000c1292))))
def a12 : List (Nat × Nat) := [(0,0x10107f03c01840c105401fc0d00600280120080019), (6,0xb884041f20e006803181820a904e02200c00480148064018005), (11,0x377164c1840a204f0270084022), (21,0x17e07f02000fe07d037015c07602f), (31,0xb884041fc0f0061030414009f04e01fc0d00600280120080019), (32,0x7002b41520a503000e4052019), (35,0xb8814006002f010007c018008), (36,0x17108083e41c00d006303041520a004e023811006002400a4032005), (50,0x1c00d404a8180032015), (51,0x2fc0fe07803981c00c906302b811c08003f81c40dc06002b80dc05e00f), (71,0xc9817107f02e814409e049022810007f03e81b80ae0420178088038019009002800c004), (83,0x12c05601f40e203c01800b4048005), (88,0x34019e0b0050027c118088), (89,0x3e41aa0cd0648318110048), (91,0x32418c0b7057825810e006), (154,0x4601c00c906302bc130087030015c0aa029010006400c005), (159,0x17e07f02000fe07d037016c0ae03e), (170,0x11804c015c0aa02000c8058028008), (172,0x11807403801700b00548298130088030016005202000c8034010005), (173,0xbf03f810007f03d01b80ae03e), (199,0x17107403801700b005482200c0046017806402c007), (205,0x29c0e006701fc0e206002b814008c007), (208,0x326164c1740a204f00e804401e), (234,0x3811a741c0060), (241,0x2a80d403a017c0b805802b815402e014)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa93057540ef6158e03bb82ac8168a077309ab04d88438a060308b70499822d41262097d0157827e413e2030081a5c26d417620259812c802020123009101a5837c2076f0b7105b6819ea076709a904d78438a075b0b03057e82c141262093306b983654116e08b50157827c420cd039985a983222071b06d1036b82dda06fb04e9085d4083e142e020f063440dee0d6a0ae9035940dd609be04c7024b40b4e08fa04bb065640abe12fa02af057d82bdc15fa02da8157c22dc126608b5049880abc14120a03083180b4c1b26036f858180d9e1d620d768163c278413be02bd815e80b1a06ab09e104ee83072064b0ae9056b8143c1ea1022981148188c0c2e0609030f8026a062f052307298134a05b708b70499822d4126202db0501827ec06030d7f06ce835941b4e0d77017bc25fc05cf0d930171c356c1aad02db845a822dc1b4a0d4d06aa824c412660d7306ca8362c196a0d5706c9825fc1aee0da7016bc35940513028906ce40b4e1262093306b983654116e08b50157827ec20cd02d185a682b2c05770b21057540ace169a06030713815fc159605a48157c22d4116e09310499835cc1b2a0d5d04c08353c1b520d9906d3825fc1aae0d5b06c58364c051e02a186b2835da052f02a5018580b0c052b033d01964084e04260293811080942024f0a210093830ba00fb007d021d808560cee026d00e14044e042a021702b34044602220113021f4025e012e04488147c2c04160a0c490144c27f41afd0281856982b540a5d006d803682a640865024d856a82b4417120b95021d4092615ae0ad303ad808d60bce06568118c2d3c1676069d0115c1d440d5d021d82f08320a041706d9036d825b4003b001d0077407fe075a01fb815280b1a03cf089f00a4c007412ad0147830981834146a0149034040416020a0a15078b8048e0246014380a38050a03870675060282532033f0daf00cec2b1408e9019b854182a64031f0f450575405de17c60e9080a2c099c205101258509804940289013580e1816d200470023083b4025616760bdd05c882e341915008d835881ab40e76073905c382e9c173e0b768033c0434178e008b00244014612fa001106d282bec15ee0afd000b835341aae0d5504bf8369c1b3a09fd04fd804ea009309af0086800fe000e0037801880096004a0036800bc2bf415f60d6906b2835841b2a07f08008c0144160200168006c000c10c6094904608224c1c8a0977083581d540eba04d504bc80004166e0671000683dfc1d2208f304838004c193a02c1004a80a3419460ad3056d8146c0a42045b023880ffc0021001384608224c144a052b021d80046083a0bde8006c41ac000609490000819c4166e04d503aa8218c118208930722825dc1ade093b045f8224410c200130164800fc13d20adb057382c9416460b1f028d8005c1b92000d04c48006c13520dc702958019c0ace05fd02f8800d40066096f00078004407620021820082462001b02c904a4819c4166e04d503ae825dc10c60861087183714135e002102b5815a4001a05fd02a2810ec12de04210004824a4003a00348010c0b640742097702a58155c1542096707aa8067a001b09af016780b2412920671026a815ac0ad2000d02fe81bec0a8a09d904cc825bc006a0135000e80084095604af0494400fe05b2106b00018252400020671059b813540eaa086304608224c1c8a09770009800fc00920995000d82f7c0a560ab70033805dc031e019b04838015616960f808024c00fc059a106b00018252400020671059b81d5412f204d503ae8218c118208930722825dc0026004904838015408760439020e82f7c0a5603ff04798093412b20b51004683eaa00ab00030009825dc10c6094904608224c1c8a106b03ae813540eaa09790000819c4007e0049048380b3407420b37002a82d441696095904b380a24033a052d0273813bc09c208f3048c8271c1e9100558001825dc144a09b500098218c129208c104498391420d6075d026a81d5412f200010338800fc00920907057b82bec059a02d7016480e84166e0d6f049d822fc11220861004682bac161e0abf055e82adc0a5a0959047982f7c09f60289020e824a40882019f0083801540ad60569035d817f40bf60fee8046c0b641292097704608224c13ae0ac505668023417be096700338062e02e6056a8024c2bf415ee0a05057d80b3407420b37049d835bc1ad20d6506b08365410c608930430822441b960d470460822fc054a103d00158023c1b5a099306a682f7c1aaa0cb506c98357c1ac60d81009f804e40282092902968108409ce04ef0270810ec11e609190145826fc1e91003f816e80b6420d6000304a4800040ce20b37026a81d740eaa086304608224c1c8a097706b7824ec117e089104308004c007e001706e4801241312001b06e3814ac00ce017700cd82d2c0ad6056702a3817f40bf605f1038183b3c12de018b00c7810e4120e0a8907c04062e16960995016b80b2406e2097907518241c159a0fcf07d582bac11e6095904e483974150e0a890803808ac1ec6035b048c804be025e04968033c0b5c06e2097904bb8160c11e6028b087840126112608910460835bc127608bf000b83724059e03a104a4819c4166e04d503ae8218c1c8a097704308371400920c2b021d8107408420a9905508241c0956092901528019a0093086304308224c112208c106b7824ec117e001706e48371421c602cd01d0825240ce20b3703aa825e409aa075d0722825dc144a018b048381074158a0441002a8067c00920b5105a58256412ce019d02968113408aa08f280cfc241c158a097702a58155412ce0f3b00cec141c09f60c21018f824a203170a2504308218c112608910460835bc127608bf000b8372421c609af06e280b640742075504bc81d7412920e4506e580a94207a01ff00158012416a20b4b04ac8259c1382024704ea806a41bd6018b050881922032f064506cb405661d0e0d9c8024c26bc05920949033882cdc09aa004902b480034153205fd02fd8277402b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x47582ba82ff208df0b6105b38196206c7072505ba81c9a068f0a0705658168c0bae03fa812ac0d1c16ce0ba30392408361ade020d012a40cfe067e008501b140be607520bbe80a5c26dc008a02f900a5837e400fd046782ad805b41141046582d182d940b4d046385488347208c3058d05af81642014b105b005240216067e0a6901c44014e0102005300424117e1b6a0dbb05ba836fa08bb033f017280d8a02030101066e4116e0e3e072105bb41166178e0ec508714115e136609ad0871411461aba098106a7836a41a920d9f06d3827ec1cb1044f837581b9c16ed042b844e810ac0891044d839582c140e510449844e82ccc1811044785948350c0c7e0c648221c2ca40a4604ed031583ba2088303a90219c0cfc02b5042f85d281d640cda0b3905ac82f040d5a0b8f05cc82df416ed042d855482ab415460bd2820bc18fc1c4d024181378070c11a9023f8498824cc116a08b7042a8221410ae088706e58351c1b460d4b06a9836241b220d7506b1835a41aca0d7706c9832d41aaa0d4d06d28365c15ee0afd071b836b20323019102bf408ee0476023f01208251c1286064704a84105608e608fe8207c2d4c081b061305f74102e0e8a06d501ffc303c0a2103fd84f48009419a502af845b824cc116a0931015780c0413f20b0106bf8418c1aca0d7706c940fe60bee0bb881f4c310c0982052881ecc2cc41fa903cf851980a8c058503cb836a812cc1756071680cac06540af903c7860480f161532) (ReplayFast.packedGroup 2 0x248c36541ac20d6506bf827f41406048d86cf812261b1a048786d4826041a9d0485823f8363c13060d5906a8836ac15f60b0106cd836841b5209fd0240c353c1afe098106b2835741ac20d94823fc35241b4e097f06ab827e413ee09f106bf835941ac20d9506ae8362c13020b0106a7836a41b3d047d84d08265c02f9047984d6805ac02fd))))
def a13 : List (Nat × Nat) := [(6,0x8083f81e00c206081fc0d00600280120080019), (8,0x1bb8b260c20510270084022), (9,0x1d00e005c02c015e0a904401c40c0031), (11,0x6ee311830813a042), (14,0x13605b01d80ae03e01c00dc04c019), (16,0x1c00a905282140c0034), (17,0x13605b01d80ae03e01c00dc05e007), (18,0x11804c01640ae0380100064028008), (27,0x8c02600ae0380100064028008), (31,0x11804c015c0700350100064010005), (36,0x8c02600ae0350148080032005), (40,0xddc5930610288084022), (41,0x9402a00d003501800a404c008), (42,0x33c1920b00578280118088), (51,0x150098034015c06a0300148080032005), (54,0x7302d815c0a7051023c06e02f), (62,0x5c02c01520a604401c40d2039), (66,0x17e07f02000fe07d03a81cc0dc03e), (70,0x10007e83c41d80e406e03401840bc05802880f8070), (72,0x14105d01f40d603e01e00ec06402f), (74,0xf107383841820b805482200e0028), (75,0x7502e815e0ac055828811402f), (82,0x9704b015c0ac03701b007c03c01800bc05a02a), (128,0x9402a00d003701a80bc052008), (130,0x30013005702a810407c03701a80c005a019), (136,0x5802a414c0a40440104072019), (137,0x7403401920c404401840b2019), (145,0x119060010407c03801a80c005a020), (146,0xa0020008203e01c00d406001d), (147,0x3c015808003e81c40d005002080b404800c), (151,0xf405c02d414809403e80f406802d), (154,0x6d03581a80d306102480ae055), (161,0x8c830008203e01e00e0060020), (162,0x1e00ae05401fc0f207102800dc05e029), (163,0x2980fd07083740f807102a813409202d), (164,0x1ac0cc02600dc032017), (165,0x7202a00fa06c034019409a04901c00d4060029), (172,0xbf45a7051027804401e), (187,0x7c03c010007f03c81d80e206802c014007002f), (197,0xe8068032418808802b813c090047), (199,0x1a00cc05802b014009c0470228110084), (200,0x7503681980cb06102280b604d), (202,0x75036819c0cb06102280b604f), (203,0x31115f414409e04e008803c01c), (205,0xd006603081600ac053828814009c0490228110084), (206,0x3b81600af055029810e02e), (207,0x30817ec1dc0b0055029810e02e), (225,0xe906402a40d2048), (243,0x1ac0cc04c013006e017), (253,0x17004001fc0e206c034014006002f), (255,0x17003f81c40d8068028010406002f), (261,0x9b03fc1f20f706a02d80a803e01c00dc04c019), (262,0x6ef0b0038010005e02e015c0a0049), (263,0x1c009804001840ae04f01c00dc032008), (265,0x16007002000fa07903081540a0020), (266,0x7482a40e2069), (270,0x7c83dc1d00d70678324110048), (276,0xfc06e83340fa05d), (277,0x7f83c41dc0e80680304160070), (280,0x1fe0f1074033c182070), (282,0x8003e41c20de06b8340140060), (285,0xdf06401840be048), (287,0xddc0c805d012007401c), (288,0xe906401c40d2048), (292,0x3e41c20de06b830411e060), (294,0x1ee0e705c02a411e028), (298,0x7f03f01f60df05d02ac0fe07d), (300,0xb082a00d003801800a404c008), (320,0x2000c105f02f017008f), (324,0x6c72de169c1b409e), (327,0xd8e5be2c982ec13801c), (329,0x16007002000fa06102c01540a0020), (330,0xb883e010007903b01d00b0038), (331,0x1f00f004001fc0f207403881b00b005702800e006002f), (336,0x36319d4190048), (343,0x59306d0320138048), (345,0x1fa0ee07503841bc0dd06783301840ba049022809c04a), (349,0x3841a00b004f8238118088), (350,0x17007883bc10007103601a00a0030), (355,0xb803c41de08003881b00d000d), (360,0x1c20cf058027c118088), (361,0x6a82f01760b705a8290072034), (363,0x69f2de169c1b409e), (365,0xb4e0da06402e813c048), (369,0xc945fb), (371,0x33a17ec184042), (379,0x33a179c184042), (380,0x17003f81f40e206e034014006002d), (384,0x59306d032013c048), (395,0x4001f00c105e02d01600a80500260080038), (402,0x3fc1dc0d105b82bc10e02e), (415,0xbf05f01fc0fc04001fc0fa07303701b007c03c), (419,0x1ee0ee06f035c1a00cf05f028013e04e), (421,0xe005402000f206803081780a003801800a404c019), (426,0xb00380100079030815c09e00d), (433,0x1fc0fc07d836817407a), (435,0x67506d03200b4048), (439,0x675064027c0b4048), (442,0x7c83d01820b50568290128034), (445,0x2000f107703b01d0070), (446,0x2580fd064030417a071026812006a029), (454,0x3fc1f20f707503901840a2), (460,0x4001c20d806a8334140060), (470,0x2c9836c190048), (473,0x5680450064014009), (475,0x1f00f007583a4190068), (476,0x56804500a4014009), (477,0x7703781ae0d0067823810e04e), (478,0x3b81bc0d7068033c10e04e), (482,0x1a00b00538280118087), (483,0xee06802f81600af050023010e02e), (485,0x2000f907983a017c0b805b82980f0036), (487,0xb803c010007f03881b009e030), (492,0x2000da06082f015e0a004e0248114040), (500,0x4001f20da06082f016e0a004e0248114040), (508,0x4001f20e106e0340132060), (510,0x118070828413005701c0064028008), (511,0x3f817e0ba05b02b813c02f), (517,0xf907b83cc1be0bf05d02b813c02f), (518,0x3f41c20d0066831015a04c), (519,0x1fa0e1066831015a04c), (522,0x77032017c0b0055023809002e), (523,0x7f83f41c20df06e82e812408a), (533,0x7883b817c0b704c021c05c018), (534,0x2a4112018), (535,0xf907b83d41e20e106102a4144070), (537,0x17e07f02000fe07d03981b80ae03e), (544,0x17e07f01fc0fa07303881b80ae03e), (545,0x4001fa0e106f833c1820b80580248114040), (547,0x1fe0fd070837c1a00c105e8248114060), (548,0x7883b817c0a604c021c05c018), (550,0x1fc0fc07d83c81d407a), (551,0x3fc1ee0ea072030816e0a2), (552,0xc9859505d028813c022), (555,0x5680450124014009), (556,0x15a02500a804501a007003701a80c005200a), (557,0x3fc1f60e6072036c1840a2), (558,0x17c07e02000fe07d03981b0078035), (559,0x1c0c1cc0e403901a80cc064), (560,0x3b01b60d0066831011804c), (561,0x7203141680a8052828806a029), (562,0x3b81b60d0067831811c04e), (563,0x19e0c704c012408e018), (567,0x4001f60e106d8340140060), (570,0x7e83b01d60db068033418804c), (572,0xa403200d005802b8140092007), (574,0xa403200d0058028012402a005), (575,0x16541b40c2051010804401d), (576,0x5e906d03080b4042), (578,0x16541b40c205d8288084022), (579,0x31216fc144022), (580,0xc9c5bf05d0288074022), (582,0x32716541740a204f00e804401e), (584,0xc9c64d2ca83681840ba0510278084022)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x257032a80fe40bea095d00d68250404460265011cc08e403dd0203850a824bc16760a1704ac81d7c16b2002f001482844141e09e704f28276c13c609e904458216c1246023d0095809440caa025701f88133c099204c504ae8235c1226022300f780cec0406020700fe80b241636063b031f82c7412a6096100d3839c4054602b7048081abc08e20e1f0170c018c00a502c984898235c12ba0b5b049782cec0ebe0b59045c822ec126a093706bc836541aba098106a7836a41116085b04448216404e60afb06248372408b20e1f01388099c0d5e094102b48166c12a6064b015cc1a7c034d027384ae82d6c125e0b3b03af82d641116085b071382c1c12be0b1303078127c19e6052701968387c04ce03a7035781d2412c1025785ad842b204a3023d00958248c142a092f059d8285c12b2075f05ac800bc005209e704f1827a40bee03f502fa80fcc12ba052506288250404460b1d00f7808e404ca0e1f013881abc11ae0749021d8258408d60ce28095c2854125e0b3b050b825640ebe0b590017800a413ce09e304f4824dc1116085b045d81964199e05f701fa817d407e6095d02918250404460b1300f7808e404ca0e1f013881ab411ae0735021c810ec12be045300cd8094411da0401009583b72047b0a1704ac82854125e02430667817dc07ea095d0111808f20487024b032082582047b0a15049782cec142e095903af82d6413d2088b042d8148c18a2023d02fb80fe4199e0b5b05898190c160d023d850a824bc167609e9050b825640ebe0c5102928148c12460b590017800b400520a11042c8222410b6088b06e5824dc126a08b9045d82574006204e30789813c409da091302f78365c12aa0da50179835341aaa0121032c8389c0c06050902858258404860d7f06b2835ec1b260cb500618036401ff00ff0079404860ebe0b3b0291813b40c5e0ee88018c2574142a092f059d827a4142e095903af831440a4a052305ac800bc14220a0f049a824dc1af20d95042c8222410b6088b06e5822e41176095f0018825840c820509032c8333c0b920b13029d817d407e6095506cb8419c128202eb06ce837241b4e097f06ab8362c0242023d06798387c04e208d7021c810ec04a202650129c114c0d5902518497824dc1116085b045d8066c08020d36811ec285c12b205f504a082554005a085b042c809420063095f04ae82854125e0b3b04f48285c12b2075f06288148c16b2002f00168283c126a093706bc836541116085b045c8222410b208bb012580e9c0cb20ccf02e482c4c0a7605f504aa81894128202eb058180cb420ce0339001883724047901ad850a8257412b60223049782cec142e095903af82d64005e002d001482844141e09e704f28276c13c609e9049a824dc1af20d9504458216c11720889042c822ec1a360e53025f825840a4a0c51027e806b40496065906678172416260e2702fa8255420ce0b0704af825041b920605017580e9c065a0251819c800c4047b01cd0100c053c21c501ad84978256412b6075f025f841ec12020b3b02928140409fa0c51068d825841ca6095d011182d641116085b049a8222410b201ef01cf8081c04020239070f81abc057200bd01c080d4c14ca0a2d04af8389c18ca0659050582d940c560e1100cc806b412a50239810280cec12ba095904978222c10b60cf304af83c4c0bea022580bf825020447092f018580c4c00730961068d8248a00630029045d8222c132a0c1505538285c12b20a1504978279c13b609e3019a817dc07ea05e902fa8257412ae0941023c805ac04e2026501398376411ae0c8d002c810ec083e0900800dc26a4042e09550005800e40062001b0110c17a412ad021784d4817bc0bc6003380198069600360956808dc257416aa0b4d05ac8250412a6095b013280c9c066a0cbc807dc096c04be0bbc8070c0b84014303050196401c6021e0115008c8244c11ae006f8200810e2001f0b5504ac8227c142e021704d482d2c12a609230007825540be205e504ae8255c02120c688007c248c16aa0959044f8285c042e09a902b1815941696095304e782d5c12b60ae9056f827b41176088b04ca830541556098900078095c05920253011c8255c0bca05eb04ae801bc144a0267002f80b04034a0dd68037c248c113e095d008482564142e0989045d8222c132a0c1504d48003c04ae025101128088404460253011e828dc066202c9007d80384139e095b04c7826441316098d046b801bc122602f3000583c04065a025b012f80c1c00e203b107f98101c11da0f9505118046c1bca0c8f005080a7e053e02c28038c244c11ae092304c58263410b6088b06e58351c11760995060a824dc131e0991054680f44087a0afb057b82bf400e20dad06bf835341aca0d5506bd8364c196a00f7806180364145200f68037c235c12be02c904e78256c1176088b04ca830541312040101d8810e4087a04c302498123c00e2092f060d8375c144e0e1b001ac06940585000f844f800d40066000f00058041c0762091302008235a00b300590037813ce087608d68277c26ac00be0e328113c089c044609548275c25f413e20a0506ad8418c1aae0b0100ac408b614f60a79049d835bc00a101798113808b412dd01758316827e41afe0a73053d829dc14ea0993053c827c413ea09f30319818e40c7e055f0518805e402e6017506c18438c1ac60dc906af825f41b2604d586ce8356c1cd101798518829ec14ee0a7504c9829e413e209f504f9825941afa017906af8438c1b260dc906ad812ee0c8a097c8259c29cc14f6059d02e68157a09630b27039140abe075a02ae8257c1a2c0cbd04ad846a812ae166e04388253c19bc094b0b39021c4128e16ae066b02b34127e05d602ed048b411fe1b1e047f024dc2c1415fa048d858181216090a09f704f88123209230d4f06d44121613060d5906a8836ac1b420d9b04fd8122208ff0d8f023f812140922049b057b8280c09120d9a824dc12441afe0af706b28366c1ac20da906ca833b20923048506c78124408a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5230628806b616160b0680d5c0eac04ce0bba80ccc133c12ba03ab013383dc20063002f00148285c12b20a15049782844141e09e704ed827a41116085b049a8222410b20b5903af82cec0062081f02f483214199e0655083982584102e0815012b8254c097e04cf0264813141246095d046b8244c063e012b04808436412be02ed01d380cb406e60337019d806ac034e01f7053082024103a0a3b03588066410360fe50708404ae1f7201b90738400c6142a092f059d8285c12b2075f05ac827a41116085b01018346c097e096102928314409fa01ad032c8333c02560e2702fb807e4006101ad850a824bc04060d1b04b0812fc16760a1704ac81d7c16b2002f00148279c13c609e904458216c0496) (ReplayFast.packedGroup 1 0x92e14ba0a2b011ec28f4191d020384ad8258405460935045c8222410b2076103ab81d6c079e0bbb01c58257c12ba0283012d832420373))))
def a14 : List (Nat × Nat) := [(7,0x1b20d1066032416c098040013002c007), (13,0x4601c20d9066016009803801a8080032007), (24,0xf106602640b00570260118042019), (25,0x4601ac0cc04c01600980380100064010007), (26,0x2e00f004001c40d805f028013c08e030), (28,0x78833018209903f0130080036), (44,0xe806602e016008802600bc04e007), (55,0x7402e016a0b0054822010a028), (56,0xe806602c011008503c8130072019), (80,0x17807c02000f207403981600ae038), (112,0x17807c02000f207302c015c070035), (123,0x9b04d016c0b403a00ec07003701a809802c014), (125,0x1e40e407103501a4084022009002800c004), (127,0x9a82d80ec03e01c00dc064016), (141,0x3e01c20d106602000e80580280130070007), (144,0x3f41e20e106f83041700a004902280be040), (149,0xce05b01fc0ec05e028013c08c03801b80bc052016), (186,0x7f83981c20df063821404401d), (188,0xe006a017409a01d), (204,0x5e01980c105c82640fe07102b8130052019), (210,0x1ac0cc026006402e007), (213,0xb803c00fe079038813c060029), (214,0x36817a0ba04f025412408a), (220,0x4001b40c105c02c014009e04a8248114040), (256,0x15a01140550248114014006), (257,0x5f82e010107f03c01c20cc06081d80bc04f02600c003c01c), (267,0x4601c20d906a83300b004c01c0080032007), (272,0x1c20d906602640ac04c), (273,0x78833013207903b815c098040), (274,0x14806603200d0058028013008c008), (275,0xd406601840ba01d), (278,0x59307002140c0022), (284,0x7c03581a00cc05c02c013207603401800bc05802b814009804602000e002c008), (286,0x7b03901a80cc064029810807402200f007002400a), (289,0x1c20df066017c0ae04c), (293,0x7b03901b40cc064029810807e02200f007002400a), (297,0x10007883a01a00bd05802b414a070), (299,0x2000df06e83041700b00500248114040), (313,0x17807c03c41c20df06e83301740b405002780ec0580260100070029), (335,0x17007802000e206c035814009e030), (343,0x2c98320138048), (348,0x29c0ff07883bc19c05e028013c08c00e), (368,0x128054029c0d003701a80c0052008), (575,0x5950610288084022), (578,0x1938b2a0ba0510278138022), (582,0x1938b2a0db05d0288138022), (584,0x30816fc144022), (589,0x64e2ca836c144022), (591,0xd405a01f40f2075), (593,0x3e41e20d80648310110048), (594,0x3c41d00b80548290110028), (595,0x3c41920b80548290110028), (597,0x3a01820b80548290110028), (598,0x7403201820b80520220090028), (599,0x7e83d01d00e506202b4148064), (600,0x38419e0b004c8238118088), (601,0x3981be0c704b823c10a046), (605,0xc44593051027804401e), (618,0xc945a7051027804401e), (629,0x64a2c9828804401d), (631,0xb082180ae04601b80a401c007), (633,0x7403301700b00530220098028)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd43030c8301c1a020529056a80f4607f60c64818dc2854125e0a1704ac800c412b6000500f780b7412ba005b03a9800bc13ce09e304f480c6c0cae05f502f7805fc12aa03b1819a83df206370a15050b800c4000a01ef016e8257412b603af04978256400b6075304f38278c13d20b5505a6805fc04960953019a80aa41ef20901049180bf6097e107a816ec24bc12b2075304ad827a41116085b02fb8133c04720cd7057182ba416aa0b4d062b8148c18a2094104a9814240a0a0b13071382c1c1202095f02ff80aa40496026b01368235c087202650164c255412be04cf02fb80a0c0e1e0ba5017e82e0c04a3049503674092e13ce09e504f1805fc048f02d50102c0b0403f3029b0162407be000a003104ad8285c12b20a1504978279c13c609e904b0807bc03f2030b018f80b7412ba0923011c804cc16aa0b4d04808250403e6026d00fbc06ec02fd01ef84b0800140062095b0017800a4142e0959050a824bc14220a0f04f38279413b609e304f4824dc040a02c9012380a8c03de01f702f482044049601a703ad82084099e023901cd806ec19ae0ae901288315c0a46081903fb81c3c06a6072f04af40b2612c2095b00178285c12b20a1504978279c13ca09e304f4824dc111608bb04a982d340472095d00c080eac066a033d002d8000c05820177067e805fc054e0901059882b340b46054b02fa830540cae0fcf03ab83e4411d9023983ad8081e0bee06568102c25640676020700c081d6c0bee065705a683b6c12a5018184ae80eac0652005b813480ec2000b003104ad800bc00520a1704ac82854125e0243016480f44000a005b04b080b7403de033b00c08257403fb03ab019440606142e095904f38278c126e03d100188016c142a092f04b08000c0486002901648001405ba01ef0102805fc16aa05f5067e806040ff6056f04ad800bc13ca09e904458216c0eb604cf01fc8201c04720b5b084680a0c0e1e0b37059a82404174a0b93047680a9403fa06f2816ec0c2c0642095d02fb80a0a00b70a1704ac82854125e0639016e82cdc1662005b048040b76142e09590316818e40c7e0a15049781d4c07a202c90121800c4005e002904f48222c10b6048f025f8133c0992092304ae8016c0626090100f7814140676052706798066618ca095e8002c0f4405920a1704ac8090c0062002f001482854125e09e904458216c0926000504b081d4c0c7e063903168016c12020b3102828123c0a4e0c57025f8319412ba092304af80c4c19f20cf28002c124c11ae000501e880b24142e09590121800c412b6002f001482854125e09e704f28276c13c609e904458216c126a08b904448216403320239057482cc4166a090104768016c054a109f03158248c03fa01ef018580c6c12ba075b02fb80fe410ba10c704af80ea405f2028b01b880b2c05aa007f05e1805fc03020a5304d18200c100a102680fec235c12b6095904978222c10b601fd010280b741a12017f016080be4122605f503b0840ec12bd0199825f806641246033b00f6408e607a20a1704ac8090c0062095b050a824bc13ce09e504ed8278c1116085b011c8254c054601a700dd80b6402fe0bbb05aa817d407520f1304af408e607a202c9050b825640486003104ad800bc00520a1504978279c13c602388249c001407a202c9050b825640486003104ad800bc00520a1504978279c13ca09db04f182cdc0992048f04b08124c04730b4d027881d6c12ba030b011c413c6142e0959031582d34142a092f04f38278c13d2088b042d8148c0a4a0257058e8110c0caa03f906438257c1f3605f504ae8244c1a3204ed819a805fa0927092f026482cdc12b6095904458216c12a602a300d3806ec05b2017f05dd82d540bea0671078983e6a091f095b04978279c13ca09e904458216c0ea6063f031c818b417f6052504a983194180e050504af8139c120208ed00f980aa4051602d901624001607a20031050b82564142a092f04f3827a4126e088b042d8250416aa05f50002841ac0ea60655024782cdc099202568247c285c12b2062d031c818fc142a092f03a98257407a2003104ad8279c13d2088b042d8235c00b60901059881414211a0527025f81314088e0b1304918244c12be0b07018980ebc09b2104704764016e11ae095301e880b24142e09590121800c412b6002f001482854125e09e704f2824d411720889042c807cc055201b1016c8016c213602c50160823b41246029b0235c2cd408a70ecd04af40016142e095904a082d5407a202c90121800c412b6002f001482854125e09e704f4824dc1116085b049a822e41112085903ad8133c0ce203f9046b82d6c04ae108d059a8240411da005b00f9818e4000a096080f9c279c13b60c6d04a94016e13ce09e504f1806c4040e02d90040801fc178601ef00f98412400b60a6f079040f460062095b01e8809a404da095d03398250207a302c900188256c142e0959050a824bc13d2093704458216c117603b104ae81d6c0bee04cf038780a0c174a03d101358235c193e0b37021d8315c1a160b9503a28248c0de603e3818f8258207a30a1504978133c142e095902fb81d6c0592024300188256c005a002904f3827a4126e088b042d825041c3a0b5502b380fe40ad20b5b012b8423417260b350480823b407a20a7305478157c18e60639031d8258407c609bb0863807bc12be041f816e8101e05160d1481e8c16fc170209370445830940a820a9f03fe80fdc161a03cd036181892060b08ed046b8222c11760f9d018240ec6111608bb01338099411ae0941070e82cdc0992043905aa817d4073f0c0b02b380c1615220c148164c285c12b2024300188256c005e0029050a824bc14220a0f04f38279413b609e3049b817a40ba6063103198254c12c202a300d3806ec040e0251040c80a0c061608210125807da0507095d03ad8133c0e21025180018200402fd024b84a98256c12c202a300d380b64066e039b049a822e41112085904ae80eac065a03cf05dd82f9c07160a4d05358096c0495) (ReplayFast.packedGroup 3 0x9e304cf0264813141246095d046b8244c0626027500ec8124e06660cf280f7c2564117208bb049a824dc1af20d9506ae826041a9e0da904458216c11120859078c8186412aa0c4900aec372421c6003184c9805740a810005850b82564142a092f04f48001403de075300188250406370b55062e400c6142a092f050b8256403de075300028283c13d2088b042d80c6c12be0031066b8195c0c320603056b82ba407a30d01060380fac07a205268018c0c6c12be0a1504978285c12b2003104ad8001403de02dd04ae8016c0ea60a0f04f38278c13d2088b042d80fb407ea05f502f7805fc12aa0335024782ba40a4a0bf7027f8244c1ff209228247c1d4c0cb2))
def a15 : List (Nat × Nat) := [(2,0x6602640b00570260118042019), (24,0x3901a80cc06283080aa005), (45,0x70833018209903c81c40d204c), (174,0x2c903901a80cc062830812408a02a8048014006), (192,0xbc03e01c20cc06082640fe0760388160098038), (204,0xda066030417a09e04902280f804c), (247,0x3f41c80dd06803301920c5060828013c0600260078038006), (249,0x14e06703300e205e026011805e021), (251,0xa783200d0058028012408c008), (252,0x17007802040fa07103701a00a0030), (254,0x17807c01fc0f207603881a00b0038), (258,0xb803c00fa07103701a00a0030), (259,0x8003e41c20de0680280132060), (284,0x7c83841bc0d00608280132060), (291,0xa483c00fa07103701a00a0030), (293,0x1e00c803e81c40dc06802c012408c021), (296,0x7e03d41e40e406a02f414a074), (321,0xf607403841b00cc06082640f004c), (356,0x10007e03e41d00e106a03301820bd05282640f004c), (366,0x7f83e41e00de06602640c00580260118080021), (382,0x4001820b70578280132040), (386,0x3901980c505602a014a04c), (397,0x4001c20de0648280132060), (463,0x3a01b00d006603241700b005482941440920440130090028), (472,0x14907c01f40f20710340154070019), (488,0x8003fc1fa0de06d03041600a004e026412408e045010003c019), (497,0x1fc0cc03b815c098037), (515,0xb803c00fe07d038814005e02d), (527,0xab83c00fe07d038814005e02d), (553,0xe1066030416e0b005681f0098040), (565,0x7083301820b705681f0098040), (583,0x1fe0fd07083781a00c105c028012c092045018008001e), (585,0x9483e00fa07903b01a00b0038), (630,0xbc83200d0058028012408c008), (632,0x1d20cc06082e416c09903e81600ae04c01c00c0032005)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f02998256c00b6095d02678095c15c20b37046b809ac04de05208299c27a4142e095902f481954142a092f04458216c16760e1f012b80fc4099e04c904ae8235c04e2052184a08141e0aa6056880afc27a4142e095900028255c0bd203ed01f9819540c660961031b818a4005e0029050a824bc14220a0f04f28278c1116085b049a822e41112085900af8256c16760257025f8133c099204c504918257411ae0913018683f1c120210d904af80e9c19e602ed01d180ccc18d6007f06848296c008a08ed064883c94070e050702934057e13d20a1704ac8001412ae05e901f680fcc0caa063304b0818c412a60637001782854125e0a1105078279c13ca09db04ee8222c10b609350444821640546015f059d8095c097e04cf02648248c12ba08d7018680eac1f6e0181048080e8c066e10d900d48257c101a0bae80afc285c12b2000504ab80fb40c620953031982584054609e902f480fcc0caa0629050a824bc13ce09e504ed824dc1116085b086e805a402be095d02678423404ae0901057082cdc11ae109f04918432c07ae06e104af8176c07ee071502dd8123e161a0371829d8189202bf0a1704ac8001412ae03ed03188254c126e063304b08285413ce092f086e8059c02ca09e902f480fcc0caa06370314818d4005e09e504f18222c10b60935045c8222410b203ab019080dc40742033d016580b54082604cf04118201c211a025700be82404166e0b3503ff8404411ae007f04768248c14a609a3028d834b412be102501758057a082703f3050b82564000a09570319825840c52063502f4800bc142a092f04f48222c10b60e3d0491812fc0a3603d7012b8257c15c20eb7068c80fdc07eb095501df8244a07e70a1704ac8001412ae063304b0818c412a605e9001782854125e09e704f28278c126e088b042d81d840eae075b03af8194412be095d04ad8016c1776102b019e80b2c1c7a0d19075b80c9c1246091304aa80bbc097e0ec9069880efc092e08d7003f81714082607f5020881fcc0a8503ed850b82564000a095702f4800bc142a092f04f38279413d2093706678195c0472095b03b081d4c12ba005b04b0840ac0642033d00c0838f4061e092301eb8176402d2055b04a940c8612b60bbb016083a4412a602a704808156c00bb0acd07a540016005e0a1704ac82854125e0a1104ee827a4126e088b042d822e411120859045d80014011e0321002e817dc07da03f502f4817d40bde03f304a08255402d6016300b68254c07de064d029982c0415ee0b0305658143c211a05a902d18355c12020ba104bf8123c0afe0da701688202c1b32062506e482fc40a41053384a98283c126a093706bc836541116085b045c8222410b208bb029982c1415fa0b5f0833816a41b920ac706e2414ce142a092f04f48222c10b6108d048084224091f095d050b82564142a092f05078279c13d2088b042d82cdc16760b35046b8256c11da026b081682584091e095f0298c0ebc201503ef84ae8285c12b20a1504978283c13ce09e904458216c0cb20d410121818ec0c56096101f7824040a5e0b37059d8235c12b6026b0816414be125e088b042d822e411120859045d831440a460b07028782c3c1aae0aeb04bf83d340a330da706e28367409e3097d06e440fbe16620acd06288148c1ede0aea8190c285c12b200050047800bc142a092f05088279c13ca09e9049b8222c10b6076103ab81d6c0ea6075f04af8257412c2095b01858016c03020177082f80cf41202016300b683dfc05820b3104a9823b4054e0acd02d1838e408ca0651031d82c1c157a0c9500b8c0fbc15d5008f85aa82d341282016304a940176000a002f050b82564142a092f05088279c13ca09db04f1827a4126a093706bc836541116085b045c8222410b208bb032b8195416b604f104b0805c402d6016304a9818ec0a5e108d012b82404166e0b3b059a8235c12b608ed013580a941f8a0923028d8257c07520519017c80c8405960081003f80174007a108f027a8023a0a5f002f001482854125e0a1105078278c13ba09e9045c822ec126a093706bc836541aba098106a7836a41116085b04448216407e204bf0267813241246095d046b80c4c04e20fc7048082cc4159a0aeb058880f6418920b0706e4813640a4310e304c980ed20a3706190632841120a3302a504f3827940752028b082680be202e30961050b8256413d20657032a82d6c005e0029050a824bc13c6088b042d825041c3a017302b6815a40a220257025f8133c099204c504918257411ae0313013a83f1c02e2090080b9c05cc0a9a095280b8c258412ba030b04898235c1c3a09410017800b414220a0f050a8279413c609dd04f4805c403b2004304c980ccc1b9e0f5d028ac14e412a9017184898235c125e088b042d822e411120859045d805c407b2051306d3825fc1aae050f026d8136409ba095f047683bac01c60d088289c372c1b2e0d9906ce83724198a0a8b06e3405c612c2092f04458216c11720889042c822ec15f60af7058982c440a1e0d5704bf8369c1b3a097d06e48438c02e2095307298149c00aa0ce304914144612c20a1704ac82854125e09e7049b82cdc167608d7000a809bc12b5050f849a824dc1af20d950287413c6142e095904f48195c0caa0b5b000282854125e0a110507824d4126e0d7906ca8222c10b608b90444821641176063f031c8254c02c6017300b8825041c3a056d02b482dec03de04f1057d8183c12aa003108718372412fa0d9d06d3825fc1aae050f86ad8362c1b260a030285c3ac41af504f184af80014142e0959031c8254c02c6094100b8818fc16b6002d050a824bc14220a0f04f38279413c609dd04f4822e411760935049b835e41b2a0d5d04c08353c1b52085904448216c11160dcb06cb8301c18920d9d06e48369c21c6097f04c98355c1ab60d9306bd835941afe021f0312814e409e2108d012b814a418b60901059b82cd4190e095b046b823b4122602a90137839d4051602c48278c00bc142a092f04f2812fc09e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8bb01f68256c16760e1f012b81abc07e204bf026781324098a02b704918257411ae01a70186809c40256033704a0815a41202027302a88436415f60c1504af832bc06e103ed82f4824bc1116085b002d82574099e0257057082cdc11ae026b0137825040ad205cb01414057e142e095900028255c0bd20a150497827a41116085b01f680fcc0caa) (ReplayFast.packedGroup 1 0x4e7095702f480fcc0caa063304b0818c412a606370314818d402be002f001482854125e09e704ed8222c10b6))))
def a16 : List (Nat × Nat) := [(2,0x33013205802b8130042019), (46,0x7703841ae0d0067831815e04e), (71,0x1c20d1066015c098047), (175,0x680330132058026011c042019), (184,0x6802c014009904a8238118019), (185,0x1980c9063815c098047), (313,0xe106f83401980a004c81a40c005802b0130042019), (400,0x17007803841ae0d006602000fe068028013008e030), (440,0x7e03841ba0da06a033013807d), (503,0x4001f00dc06b034019e0cc05c02200ae04c0248084032006), (505,0x80837c19809902c0130042019), (506,0x19809904a8150098034), (521,0x17807c037c1ba0cc04c82000f206802c0130042019), (583,0x7e03841ba0da06a033012a07d), (632,0x2d315a4124012), (643,0x7403601ae0d00648220090047), (645,0x67506d03300b404c), (647,0x62306d033017404c), (648,0x7f03a41980b10260120042019), (649,0xb780d0062830415e09c049022811001e00e0048014004), (650,0x1980c90628150098045), (652,0x179814409e049022810c02200f0048014006), (653,0x10007e83841ba0da06082e016e0a004f0248114040), (663,0x10007f037c1b40d606803301700b0050027811005e026010003c006), (664,0x3e01e007d03c81c40d005502800e005a019)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52704918235c122602730045806c4030a02cb00d3806a402fa0cbd064e8023c02ca0169052f8386c149e0739035c81b0412aa0f6300a78007c177a05db00e3816ca04e708d7050a824bc141e09e504458216c11720889042c822ec2136045904808372409ee097d02878191202a302a304f38279413c603a9012582eec02ca016701d080b54070a017d01a180d1402a1018984f48279413ce006b04ac8195416b2095b05aa825040c66096103188254c0c6e092f049a822e41112085901398257c031200f90491813041a49027384ac818cc12c20629031a824bc1116085b08648319409820527009e8248a031302a304f38279413c603a9012582eec02ca016701d080b540716017d051580d0c02a30c9100a88324a030309e904f28279c142a0a170035825640caa0b5904ad82b5c0c66096103188254c0c6e0629031a824bc13c606e3036e81b4c0dc2092300c08042c099604c7037b8235c1226018901d48057c177610b5009e80b2c12020f37079d406261116085b04af8319412be08d704ad8279c13ca09e3049b822ec0e72073d070d82e6c193a0b77016581a2c030f0d0904764057e0546015e80c0c25640c66096103188254c0caa0b5904ad80a8c0c6e092f04458216c0a4a10c9009e8257c02bf035301d4803ce07420bba8035c25640c66096103188254c0caa0b5904ad80a8c16aa09410571818dc0c52063504978222c10b602650135809b412ba08d70265810ec0a4a0c510291843240e220d0b05838257c0dc60923027380ea4027a08ed01c180a2c005303a1016140016142e0959050a824bc14220a0f04f48222c10b6000504ab817a402be0ae3057482d54169a0b5904a08254c12b60029002d809ac04da0261012e8257411ae028303ad8133c18ae0439037181b640dc2070f029182584124602a3009e801ac19ae0635031481744037203f68035c12541226096104ae81d6c126a08b90444821640e5e095f016480ea41922012d017f800be0c2203890016c0e9406c10029850b8256402be0b4d04a982d5412820b5905748001412ae05e90017800b400520a15049782844141e09e904458216c0302095d03ad801ac12c20633016e81b6419ae01690139401ae125e095904ae81d6c15d209e902678148c18a20b5904ad82d3412a60b5504a082b8c12ae05e904f38279413b609e304458216c126a08b9044482164054603d5066b80f3402fe024b00c4806ec030e02d504af8069c1f2e0bbb064e8180c21960c9b05fb8091406f20377052f84234124608ed0489803cc01de0901083280a1c018a006b064740f361626094104ab817a4125e088b042d822e411120859045d8059c07ae095f03068180c17ee0e27028780f4c1aae03f704bf80f341b4e099301f9c366421c903d784a08059c02d20b1304ad822e411760935049b835e41b2a0d5d04c08353c1b52088b042d8222410b2073701d482eec05aa017d01f98255c0bd2088b042d82c1c07a603f702ee816f406e103d58574827a4125e0c5104ac82d6412b60b4d04a982d5412820ae302f48222c10b608b90444821641176064f031a818a4219201b902878257c07ee0d57012580f5412fe0167028c40f461b3a097c80c0c285c12b2015f05ac8256c169a095305aa8250415d20ae300028255c0bd20a15049782844141e09e704f28276c13c609e904458216c126a0889042c80f44054603ab00c080b040eb604cf04138315c074202d9016a831440a4607f900bf805f4197a016901eb8193c0c6e10c900d480e1412be080f01a18104e068a034105d640f5e142a092f02678285c12b2075b04ab817a414220a0f04f4822e411760935049b835e41b2a0d5d04c08353c1b52088b042d8222410b20cd7058980f5c07e70b0301f5c17fc1892095506e48080207af0b0701e980fdc0bb205dd02de81b4c102605b281e8c285c12b2015f05ac8256c169a0953057482b5c000a095702f482854125e0a0f04f38279413d2088b042d825840ea60633066b80f4412be03af01eb80cf405820f7f015480aac11da0901071c8141419d20527029282c4c07d603f181fd82c1a07a30753030c8180c07a103d7850b82564000a095704b0818cc0bd20a15049781d4c19ae015f05ac8256c169a095305aa8250415d2002f04f38279413c609e904458216c18ee027300b4805fc05aa02c1015480aac120203bf828281d2a04e705d902ef80fac16ba0bfb029282c4c180d0181850b8256402be0b5904ad82d3412a60b5504a082ba415c6000504ab817a4005e0a1504978279c13ca09e304f48222c10b602a301d580b04067a02d500c0838f402fe030f0491805a4097e03d702ed8176407ee0b63031a80fcc0371015f850b82564000a095702f482854125e09e704f28278c13d2093700af809cc199e0657011c8256c0ec2075304ae8258400b610c101df80cd4067a017f05dd80b041d2209530153824040a8e005c81dfc2854125e0a1704ac8001412ae05e901398333c12b609e9011c8257400b6065703a9825840eae095f03b081974005e088b042d83adc1a320e3d04aa8244c12460edf030780efc097203d701fb82b4415c20ef48139c057c142e095900028255c0bd2002f050a824bc13ce09e504ed8278c13d2088b042d818c40c520633031b80fcc12a60961032a809cc07e202a300d380cdc036202d9020982574099e108d012b82404166e0b3b059a83a4411ae08ed01d48427c1a12095f0491813e412250413850b82564000a09570319825840c62095304f280eac17760825020940fc604e609e9050b82564000a095702f480fcc0caa063304b0818c412a60637031a8057c005e0029050a824bc14220a0f04f38279413b609e3045c822ec126a093706bc836541aba098106a7836a41116085b04448216412b60b3b012b812fc099e04c902628248c12ba08d7048980c3402560901086c8257c074e0cf3017680dcc0666033706358116400fe0d0900d38295c1b920045047680adc192e0c9103588186c07db068901b2409ce13d20a1704ac8001404e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x88b042d8195416b2095b00358060412ba03ab05dd80cf41c7a0923072983b2418ca091300c4c346412bd018184f48279413ce0a15050b801ac12b2063304b0818c412a6065505ac8256c05460b5504a0818dc0c5206350002824bc14220a0f04ed8278c126e088b042d824d411720889042c806040312015104af8432418ca04c102658131c09a2) (ReplayFast.packedGroup 1 0x30304bd025b83c9411ae01870489401ae142e09590319825840c6209530314818d4142a092f04f38279413d2))))
def a17 : List (Nat × Nat) := [(2,0x19809902c0130042019), (20,0xbf83c010007103701b00a0030), (22,0xbf83f010007d03d01d00b803c), (23,0x1fc0fc07083741aa08003f81f40f407603a01b807c03c), (53,0x4001be0dc06c035c1980b002c0130042019), (121,0xbf83c010007f03881a009e030), (168,0x3f81e00c803f81f40e206802f016009e04902100f804402100f007002400a), (175,0x3f81e007f03e81d80e206802f013c07c030), (192,0x2500e106d03601ae0d0066030417a0b905b82481140680300130070008), (196,0x5e01f80f806602000f206802c013006a019), (313,0x12806d033017e0a804f01a009803801b80d4042019), (479,0x8003fc1ec0ee06f030415e07e), (488,0x2de164c13c01e), (501,0x5be07083741b60cc04f027012408a026012408a01e00e0048014006), (502,0x2f80fc07883b415a08003e81e80e805c), (504,0x3781b40be05d0280138096049023811401e), (505,0x5bc04e024811401c009002800c004), (521,0x6501fc0fa07b02d013009604200f007002400a)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1704ac818a40c9e0633031b818c412a600eb07928149c11ae0961031a8087c068602e5015a80a8c056e037904808256c0d6201b3075781a2404e6095501b480bec06b902e5850b825640c66096101a1818dc0c62095300758235c0c52063504f38276c13c609dd049a822e41112085901a980e94071e039b01398069c03520a5500c9806cc04de026b0131805ec02ce095b035681a2406ba02e505de80a661326000700218373204df093704458216c1176032a80d9c09bc1c3e095a8075c235c12c209e504f18277411da003b007280d4c071e039106848028c0516029901e64039611da08d704f28278c13ba02a3015b80de412b606b1070f80a6418a500ad850a824bc10b6088b04f4801ac04ae00bd02658235c09820923050b825640c9e063304b0818c412a60629031a82844141e08b9045d824d4126e0d7906ca8357413020d4f06d48216411120dcb009c804f412020527075a83c94214a0b1305a081374167e0b4304af8365c18920d9d06e48369c12fe0d5706ad8364c1af60d6506bf8087c06860625005680a8c056e037904ad811cc08ee06610562833ea015b0a1504978131c122604cb046b823b40076095f02608248c09a20a1704ac818c412a6063703198001413ce09e504ed8278c13ba085b042c8039406ae02990051802b4036600af00d38021c01d609a701b5c3a3c06bf0007087140d5e11ae08ed001d8257c12c209e504f18277406ae00a301b5802bc06be0d0901d480f3612b60397870f81ab206af08d704b080d5c0516038b04ad81ab4071e0e1f068440396122608d70476800ec12be0961009c82404126e08bb007280e2c0752095b019780a640d6206ad05c381a640cca06fd038382ddc072b0a4901c3c16b40d6d032f84f2827741f6a035c8072c279413c6038f01ca8021c01b700e5006d4086e142a092f042d8222c13d2006b012b802f4098e091302658235c0982092302688285c12b2064f0319825840c620953031b818a40c6a0a1105078216411120dcb049b824d4117208bb038680c3404360901086c8257c074e02ed01bc80cbc027a05270589804b41b2e0d9d06d3825fc1aae0d5b06c9835ec1aca0d7f010f80d0c005a038a81bcc0a8c056e06af04ad40cbe12c203a704a98279c13b6093704458216c1176035305f380e8c065e02710195c25041c8a0506810dc285c12b2063304b08248c061a08b9042c8222410b6088b06e58351c141e08bb031a836b41a9a0d5503188254c0c6e06290508824dc126a02b5009c8015c04360d7f06b2835ec1b260d5b06ab825fc1b4e0d9d06cb82bec0c320cb504af8030c06a60397007a4086e12460057050b825640c660961009c818c412a602b501868193c0c6e0635050a824bc14220a0f04f4822e411760935049b835e41b2a0d5d04c08353c1b52088b042d8222410b2032b010d8255417d6060f04af83124074e02ed06e482f34065e001901388371421160940810dc254c12c202b5050b82564142a092f04f28276c13d2021b00ef82fac106a095f0164c02ec0233039301a9402f610b6088b04f482854125e006b012b8285c12b2064f0319825840c620953031b818a40c6a0a1105078216411120dcb049b824d4117208bb04ae802f40592092301868046412be0beb05f98186421b20eb504aa8365c1202013d06ce80ad41b4e097f06ab8356c1b260d7b06b2835fc03be091302618235c04e20267013a8250412b606af0356839140ad20b9902a781a9203bf09e704ed80bcc001601df01c080e6c073a037780d480cde147601ce80efc279c13b60a3f051e806a403be01ce8195c279c13b603a3019b80e0405e30a3f00d440b7e061a0fbb0141c0e8c06590119850b825640c66096104ae827a4142a006b03278216c1116092f012b802f4059209230186804640c620953031b818a40c6a000504f38276c074e02df02618244c05da032d01b980e8c06620fbb048084364050502df83198258412ba09230186818c412a606370497824dc1116085b045d8235c09a602710133809d41d92094104ad81abc0a4e0e45015b804f405bb108502b440b2612b20629031a824bc126e088b042d822ec1ca604bd07928319411ae08ed04af809c404ce027504a08256c0d5e06ad072282e64053205670161c2dfc0d2500bd842d8222c13d20a150497801ac04ae095d008c8285c12b2064f0319825840c52063504f1802f412460e53025e812dc03020c65046b8244c0666095f00e3c0e9c176500bd842d8222c13d20a150497801ac04ae095d008c8285c12b2064f031482844141e09e704f28276c13c600bd00c08071a017b095903198258412ba030d0327818c412a60637031a824bc1116085b049a822e41112085901c780ccc036200c1067980cac12be0beb086c83ad41c4e09550480804f4141202df017880ad41f7200bd005d80e0403520a5b053380a1e147e0c8e80e3c285c12b2063304b082574061a085b0445827a4142a092f00358095c0232064f03188254c0c6e0629031a82844141e09e504f1824d411720889042c8071c12be03a7067980dcc0746033107dd82404050604c307648235c1d8a007f029380204027a006101c38324406860345079c40a0e12ba096104af80e9c061a0119000282854125e0a110507827a410b20889042d8222c1b960937049a822e411760913026980bb4193e0283029382c4c025a0d9706ce8369c12fe0d5706ad8364c1af60d6506bf8087c1a3d028384b080014142e0959050a824bc14220a0f04f48222c10b60935045c8222410b208bb009e83abc216e038704aa830540686034500058264c19ce0e8e80e3c285c12b2063304b082574061a085b0445827a4142a092f00358095c0232064f03188254c0c6e0629031a82844141e09e3042c822241b960937049a822e411760beb05f98186421b20eb504aa8365c1202013d06ce80ad41b4e097f06ab8356c1b260d7b06b2835fc030e04c3048980bcc1eba000b01d180ce4039e0a3d01c04061e19ba08d680c0c2564125e088b042d806041ca5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd7f06b2835ec1b260d5b06ab825fc1b4e0d9d06cb8183c0c3608b304aa40ac611ae0961050b82564142a092f04f38278c126e088b042d824d411720889042c822ec0366027301c78061406a602b5015180adc056202ad04808256c0d620eaf0342819ac0cc2067f04aa82504197a017d05bb8053c029a10da8172c27a4142a092f042d8222c04ae) (ReplayFast.packedGroup 1 0x75c18d414220a0f04f38276c10b2088906e5824dc126a08b9045d803ac1e4a0527015880de406a6038f01cd80e7404e601a70137809ac02f6095b035681a1c05ca))))
def a18 : List (Nat × Nat) := [(86,0x80037c1b00d706602c00ec05802600fc042019), (94,0x4001f00df06c035c1980b002c0130042019), (109,0x2680b403a00fc07803801b80d404e024), (114,0x4001a00cc05802b015007f03e81bc09e04c01e00e0048021), (117,0x8003f81f20e106f83741b40d806b834019c0cc06082e41600a8050024811407f03e81d80c005e02c013c09804001f00f007003701a80a4042019), (140,0x9783f80fe07d03b01b80bc03e), (192,0x12808003681b00d706803301720b705802800d00600260100070008), (195,0x12806602a00d004c01c00dc05e008), (217,0xe906601a4098029), (227,0x17807c01fc0fa079034016006a029), (239,0xfe06a03380fe07903b01b80bc05c02d81600aa04f01f00d4042019), (269,0x4001be0d806b833016007902c0130042019), (311,0x7403601ae0d00660130090047), (321,0xbf83e010007903b01d00b0038), (323,0x7b03901a80cc064025810807402200f007002400a), (332,0xbf811006a02900c8030010005), (344,0x10007f03e41d20dd06d03401980bf05802b415009e03e81d80bc058027813007c03801b80d4042019), (353,0x3f01da0ea066031415806c), (356,0x7f02b80fe07d03b01b80bc03e01800bc04c00e), (366,0x1fc0e806c035c1a00ce064822010007f03b01b80bc050027812007c00e), (367,0x7f03e01be08003f81e40e805802780e006e02f), (376,0x14e06701ec0dc05e02d814009e00e), (407,0x3f015807d03d01d00d805c01e00b4048021), (411,0x15406a01d00b805b02c0154096014), (431,0x15a011403500c8054014006), (437,0x15a0230098045016007003500c8058014006), (443,0x55029c0d406701d00dc05e02e016c0b0055028013c02800e), (444,0x10007403401980b003f81bc09e04c), (451,0x7d03d81e80f306b8354164072), (458,0x3e81ec0f4079835c1aa0b2), (459,0x4001e20ec06802c00e0069)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38b054880c34087204bd0491401ce01820a1504978285c12b206310319818dc11160889031a818a401b20dc9005682cdc10b60937045d8327c12c2095303af8256c0546075b04ae81d5c12be065303b082844141e09e704f28276c13d208b9042c80034177603a1019e80b64059e0e3d068c8069c1246091300b380594097a0ec906e2814b408420f7b028082404070a0cf101a180d141c1600728060c2854125e0a1704ac818c40c6606370445822240c6a0629006c83724015a0b3704b08254c0ebe095b015181d6c12ba075704af81d8414220a0f04f38279413b609e9049b8216c126a08b9042c806ac022a026701d080cf405b2000d071e80c9c176601a700b28248c05d209130648812f41d920d0d01c2402b612c20953050a824bc142e095903af8256c0546075b04ae81d5c12be076105088283c13ce09e504ed8278c126e085b049a822e411120859046b806ac022a026701d080cf405b202cb0006838f406520327004082ecc034e0165049180c3c05d209a70489832441b8a04b701c280f7c08620d2e8022c222c11120a1704ac818d40c5200d906e4818cc12c2063104a982854125e09e504f18216c10b20045057482cdc16760b31059a8235c12b609010476802b412ba01ab008a8099c059600bd85e1800f600fe003d0871402b6142e09590319825840c62095304ad80a8c11da0901046b827a40caa088b0444818d40c5200d906e4818dc142a092f05088283c13ce09e504ed8216c00760913026383b240a52014100568248c00ae109f005d806cc04d601b501378069a015b090104b0824bc0a52014104a98256c0546088b042d824d411720889042c8146c07d2095f030780ea405160955068a80e8405b202cf01a980e14034e1065005d809ec06860a6d01a0807ac14b20dc507078323c1eca055d013182f2a007708ed04808256c11ae0a1704ac82854125e09e704f28277413d2088b042d80434007600870491813040a36095f009480a2c185a0d148043c279413b609e3009c8015c0176006b80608021a008b088b04448285c12b206350314803641b92063304b0818c412a60a1504978279c13ca09e304f48216c10b2006b03278095c017a04c102658131c09a20923046b8244c015a031d018c80114056a02a3015680de41202095b00d9819ac21b2045904a08257c01c60185065e805f421c600e704d08010e008600dd806e8035e01be00d68022c285c12b2063304b08216c111609e9050a824bc00d60257005e81304124600ad0191803e4043604c704898132c11ae04d10327822240c6a0629006c837240c620953031b8001413ca09db042c80474008a095f05f582fcc21b2095504808002c00ae109f005d806cc03b60719013781b1402f7017b00e64047613ce09db04f18069c023a10e3002fc265400be001906ee40476036201af04f28278c000e00430747803b601da0086806cc283c117208bb049a824dc1af20d9506ae826041a9e0da904be8325c1b3a0afb0062c369c0187050f072b40116142e095903198258400d6064f050a824bc10b6088b04f48095c017a04cb026881304124604c70489802b401f2031d018c803140c6e0629049a824dc0c620635010d8030c1b260d7b06b2835fc0686038501d48256c043e0d6904c280c8c063e08d704a98001413ce09db007a805a402ce004500d4806bc1bee00d9000f8176c038a05af04aa40366126a08b90444821641d1e0f6300038255419ca05af00e44011602ce095b010f8244c11ae0a150497827a4126a08b904448216403260a3b00738036401be012d009480d640a4e08ed00228047404e6005700d98098c12020719035681abc0cfe0b7d00a6c1a6c1b75004584898038c008a00070074c010c01ad0045850b82564117208bb049a824dc1af20d9506ae826041a9e0da904458216c11120859087182ef41b920a43013180114192e0df903078053412a900e7846b80014142e095905088283c117208bb049a824dc1af20d9506ae826041a9e0da904458216c111208590073803a4023a008b074783d8c000e095508718183c201d011d84f28278c0102008701318010c177900d984898235c142e095905088283c13ca09e304ee822e411760935049b835e41b2a0d5d04c08353c1b52088b042d8222410b200d90307831241b9210e304c98001c008600dd00718374402f60458807ac25040cd6026e806cc244c12aa000b017d8036403ba01ce8061c244c11ae08b9042c8222410b6088b06e58351c141e08bb06d6835341aaa096104a98285c12b20a1104f38279413b6093506ad8355c12fe0da706ce825f41b2e0dc9057d8183c0c32061b065a82554068a011d00618002c05f60385006c80ea406da01dd00db8038c1bea035d04598069c0352045905338292c02f601b30075c385c04ed00c5845c821641112085b04458372c1a8e0a0f045d8285c12b2063506d6835341aaa063304b0818c412a6063703148284413ce09db049b824d4073601a700d48031406820a6700c9835fc1aca0d7b06c98356c1aae097f06d3836741b2e0afb065a8047401860df28062c0e3c11ae09e504f1824d411720889042c803141d8a007f05e38420a018b0935045c8222410b201b301378098c02f60167014c82ef2015b0a1504978216c111609e900358095c017a04c704898132c11ae04c1049181344142e09590327818cc12c2063104a9818dc0c52063505088283c13ce09e504ed824d411720889042c802b401ea00eb006f804b40252011d0293823b40562037901a980e3c0736027300d3806a404de0a550131805ec02ce0c91014c8324c03260a3b05de82924018a0e02814cc278c13ba0298807ac248c12b2064f0319825840c620953031b818d4125e088b042d8222410b2095f030c843641d6a0e27060182404141202b5002b802ec072600fd00da80e0401ea01a90531828fc14e20d388075c02b4142a092f042d8222c13d2006b012b802f4098e091302658235c0982092302688285c12b2064f0319825840c620953031b818a401d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2eb025e8130c124609130186822cc00e70339019640116142e0959050a824bc14220a0f04f38276c126e088b042d824d411720889042c822ec0c6206350314818cc0c6e095304b0803641b92004503b081d5c0eb6065303af8257c12ba095b0151802b4193e0b370060801cc04d2025b01328097c1282026f02b3832440ad201a702a880e6c182a) (ReplayFast.packedGroup 1 0x15b026901328250416aa0569032e8159c0aa20c150038832bc0a7a0a9104aa814ec0872))))
def a19 : List (Nat × Nat) := [(29,0x8003e41e00dd06d033015c0ac05402780fe06e02600d4042019), (30,0x2b404a015008a03400e006002d0148028010006), (33,0x13405a01f407003501900a4028005), (34,0x6f83601ae0cc02c0130042019), (47,0xa7811806e02900c8038010007), (53,0x9782a00700300148098048008), (57,0xaa83e010007903b01d00b0038), (67,0x15c0a803f81b807003701780a4048021), (86,0x7c03841bc0d806b83301820b0054828814009204402000fe07d03c81c40d206002c0130050019), (94,0x2b404a015008a03400e006002f01680a4014008), (97,0x5e706d033017404c), (98,0x16f41b40cc05d0288098022), (107,0x13405a01f407a03801a80c8048014), (108,0x164c1b40cc04f0130042019), (110,0x9a02d00fa03801a80c8048014), (116,0x13405a01d007003501900a4028005), (117,0x3a00f007203801a80d20660320120084022), (118,0x2500a803b80e006e030014809002e008), (122,0xf907883601ae0d00660130090047), (166,0x70307883bc1d40e405781a80cc064), (189,0x2a80d403a01a40b805802a812408e014), (332,0x5fc0880350148084032005)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85b045d8327c166e0009000c81d840eae075b03a98257c12ba0961008a8099c0356033d071e80c9c1d1a0329068c83bdc124602ef01878244c12aa04bd008b82d5421d2065d076f830540c1e10e10200814dc086e0f8302b74045e00120a1704ac82854125e001903ab8257c0ec2004506678256c0eb6095d0133827940ea6096100d580cf41dee0955008a80ca4061e0e3d049183a3405aa093704f3800340546088b042d8222410b2024b065e805a40bb205df01ef80f740b56002f86e2803641b910019800482854125e0b37050b82564008a0ccf04ad8279413d2065705aa8250404d6002f000c8045c097a04c302658248c1226095d018a806c201bf03ab05f1806aa0033002f00048285c12b20a15049780114199e095b04f48195c16aa094101358335c166e09e704f28006412c2011d036c8248c0352095c800cc285c008a0959066b82854125e0b3704f48148c16260c510292800bc00120ccf04ad8195c16aa0941013582844141e09e7000c8043412ba0503008a80eac061e01770480400be00120a1704ac82854125e004506678256c13d2065705aa8250404d60cd7059b8279c13ca09e304458216c005e0961000c82574022a03ab00d580cf405aa0e3d0746805fc12460169025e8394c0bbe10870292400be00120a1704ac82854125e004506678256c13d2065705aa8250404d60cd7059b8222c10b6002f04ae8132c00320cb902918314403260509028282c4c12be0b07048082d74055200de8017c27a4142a092f008e8248c00120a1704ac80114199e095b032b82d541282026b066b82cdc13ce09e5008a800bc035204c302658244c036300e301d5806ac035f033d071e406a612b6092f04458216c0a4a0c510284814340a0a0e2704808257c0552005701d780b04059e0cf0808ec2cdc097a0bd68017c0024142e0959050a824bc008a0ccf04ad827a40cae0b5504a0809ac19ae0b3704458216c061a0313018880c1c0326095f00178148c0a4a0b1302828301c12020b5d01548177c02d2024a8017c285c12b20a15049780114199e095b01d780024022a0b5504a0809ac000a09e704f28278c126a08b9044482164098604cb04898346405da011c8004c2854125e0b37050b82564008a0ccf04ad8001413ce09e504f1827a41116085b049a822e4111208590017825840ea60657066b82d54128200a30004812f4098604cd02658248c1226095d007180c540626031101838064c12be02ed01d783464023b011b019a80cf4023a017d015f83284000e0a4f05de4064e0ea6061903018301c0a4e0165839681d3a023b09e704f180cc4066a0e8f00bf8007c02d205d88071c2574142e095904f480114142a092f04b081d4c0cae0b5504a082b5c19ae0ccf000282844141e09e704f28278c1116085b04448216401c6095507ae8002c06620335078a83a3c02fa017f065e8007c029e016906188438c16ba0dc9006c8142407f500e384ae82504125e096103a98256c1116085b049a822e41112085902ff818340c22060f04af8301c05da03af06798149c06e60335019e804b406b6017d00bf80b04194203610527805940556074d01a680d3c06920c8e8004c2854125e0a1704ac80114199e095b0017825840ea609e9032b82d54128200a3066b82cdc1116085b049b822ec193e0a1105078279c13c609dd045c824d41af20d9506ae826041a9e0da90444821640a460525062882c4c0a12050506038389c1892090102ff82d7412be0dc90154825540496008f00b3805a418620dc508718177c14e60a9d00048053c0dd206d9021d810fc02fa0dd30204819ea0147026501368257409960c4c8017c2854125e0b3704458216c126e08bb064f8285c12b2004506678256c14220a0f04f4824d411720889042c80a8c0146075b02658195c19ae0523029282d54128200190132819d404c2025d038781c440956072f05c181b8c0db206d303708125412be0923048980ea4192202ff009e804b4005e06ce800cc285c12b209e9002282854125e075b032b82d5412820cd7059b8132c0a460b13062881494199e095b01518222c10b60937045d8327c14220a0f04f38276c13c608b904448216401c60923008682c0c0a06050f04808355c12fe0da706cc83724023a095f03068326c17ee095504768244c0016012904ca8059c197a001900a0c01a41bc1012984f38278c13ba0dc50871829cc0097014f00258047e1ba6017c808ec0a8c13ca09db01d48092c1776016700b480b3c1b8a0e850214833da021b094104ad80a8c13ce09e504f1822e411760935049b835e41b2a0d5d04c08353c1b52088b042d8222410b20e27062482c1c12be0dc902ff80ea40496095505dd8059c05aa00f988718039e029e017c8071c2d541282095b04458216c0dc204fd06218389c16ba095f006fc092c011e016902ef4028e142a092f059b8285c12b2004506678256c14220a0f04f38279413c609e9045c822ec126a093706bc836541aba098106a7836a41116085b04448216412ba03ab00518195c19ae0b5504a0809941776033d016a838f402fa0cbd0491812f41ca605250589813f407d60c428060c080412a900a3850b82564142a092f00228333c12b6095d01d580a8c166e088b042d824dc11760c9f05088283c13ce09e504ed8277413d2085904448372c1a8e093506bc836541172075703a98257c015a000d05dd80e84067a02d9016780b341c7a0d1904918244c097a00c1021082f84087e08ed020280a2c014604e5008f814b40a0204f5027e8362c1b5a0d5706a6825fc1aaa0da7065a836741b260d9706bd82bf41aca0d7f01228414a0183092f025e80a8c166e088b042d824dc11760c9f049a835e41b2a085904448372c11720c150200810fc083604250480833c4026e014102968138409ae0d9706c5836941aae0d4d04bf835541b4e0cb506ce836641b260b030699837241af60acb06e28359402ce0eb306bf402b6142e0959050a824bc008a0ccf04ad8257407560b3704458216c126e08bb064f827a40159) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9046b8285c12b20a15049780114199e095b04f38279413d2093704458216c11760e4505aa8195c0cba076103ab81d6c0ea6095f04ae8417c12c2011500d580cf4059603270746834641dee0d0f0177843a412260955060a812dc1dbe060f020880f24092e0e41028f82b3c1de90009850b82564142a092f00228333c12b609e504f4824dc1116) (ReplayFast.packedGroup 1 0x5f016700b48176407be03dd0017406c6054602ab04b0806a60ea60117827f81d2a0033))))
def a20 : List (Nat × Nat) := [(4,0xd806b83301520580278130042019), (12,0x7b03601ae0cc06482dc0d00580278130042019), (23,0x1ec0de06d03601ae0cc05b82481140560278130092047010806402400a), (37,0xc804201a00b0055028012406a02d00a0030010005), (81,0x4001fe0d806b83301820a903881a4098049), (86,0xf806c035c1980a903f81f40d205802600a0042019), (96,0x56806a033011404c0248114014006), (111,0x7c03c00fe07903b01c40d005802780e0060029), (113,0x7c03601ae0cc05801f80ec06802c013c09803801b80d4042019), (115,0x14806401a00b00550280124010005), (124,0x2b4052019008a03401600aa0500248028010006), (134,0x7803841ba0cc06402e813c09c03f81a00b004f026008403c01c), (139,0x8003fc1ec0ee06f030416e07e), (142,0x4001fe0c105b82a4140040), (143,0x6402100d0058028012408802400a0030010005), (148,0x56806402280d005802a812406a02d0108050014006), (160,0x149043011806e02f00b0038010007), (178,0x10007f83f41ec0de06e82f817a07e), (201,0xff07e83d81c20de06e83041600a004902280fc040), (212,0x7f83d81dc0e106f030416e07e), (215,0x17107c02000fe079034016006e019), (216,0x1ec0e106f03301820b703881bc09e04c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x953021f810ec08060401033d83094170e03bc805dc2854125e04bd059b8222c10b60937045d8327c12c2095d050b8256412a60b4d04ad8279413b609e9020d8108c084a0421048083054054a0071005d80edc0a0206a902968168c19d60b13056582d7c1e4d00e384ae8285c12b2095305a68256c14220a0f050a8279413b609e902a3802b4067a02cf068c8244c01c6010d871e8248a01c7092f046b82cdc126a093706bc8365410b20889042d8222c1b9608b9045d812f401c60901015280434084a00bb0280804dc0a5a04d705898362c1b2e0d5704bf8369c1b3a0acb0699404361116085b049b822ec11ae0c9f021f81004184a0ac7074d4038e1116085b049b822ec11ae0c9f074580154083600df860a803061512043e8056c254c12b609e704f280b041d2202a7048080186159a05a28017c0064142a092f050b8256413d2000904a9841cc0ea6096103ad825740eae095f002282d340cba076104458216c06520e8d068c83adc061e091304aa817641e5e060f01ee83c9a00330a1504978285c12b209e900048254c20e6075304b081d6c12ba075704af80114199e095b0133802b411ad0009850b82564142a092f00228333c12b609e900048235c003202670135825741282075b066840066001208d7050b82564142a092f00228333c12b609e5000c800bc124606e1037681bc412ba0961008a8037a005f0009046b8285c12b20a15049780114199e095b05088279c13ca09e304f48222c10b608b904448216411760107000f8195c19ae0b5504a0800bc00c202a9066e806140596017d065e80b140536095f00da818340c32095500a78438c1b9200d906cc82c040189006180178285c12b209e9002282854125e0ccf000f8195c15d20ad7066b841cc00320009046b8256c141e088b042d822ec1202006101d480eac12be095d00da818640db206dd009980f6419b60c65079d80fec07b60cfa8030c285c12b209e9002282854125e0ccf000f8195c15d20009046b8041c0032006104b0400be142e095904f480114142a092f06678007c0cae0b55057482b5c19ae107300048235c020e001904ad82844141e09e704f2800bc05820bbb01548258412020061836c81bbc0a0a00e3029381494094209128017c250411ae095b04f38279413c603a1019e80b2c05aa018700408343c02fa006100318294c005e0961036c831dc12b9002f8480800bc0117074703a1811c2005f032304ad80a8c1202092f04458216c126a08b9044482164005e095d036e83cec027a0503027b80e241c4e0c9104af400be1202095b0497827a4065206dd038083cec0a460c51028182c4c0219001f84ad8285c12b20a15049782794005d0019850b82564142a092f00228333c12b609e5000c8248c003e002f83b081d6c0ea6095d04b0806bc1775001f80048235c00320923008380114000a0a1704ac82854125e09e704f1827a41116085b0444821640cae0cd7057482d54128200c10489800bc0a4e01c500458061402fe0cbd0047805a40bb205df000f82c5416ba0e8f006c8001c21c901c5846b8041c13ca088b042d8222410b2045900e28372415ee01cd857e80362005f0a1704ac827a4008a0657057482b5c005e095f00048235c00320923008382854125e0ccf04ad8279c13ca09e300e6807a4030a02d500c380204120200630238807ae0556020480f4c285c008a0959066b82c4c0182091304f48195c16aa094100178257c00320923000482854125e0ccf04ad8284413ce09e304458216c11720889042c822ec02fe0cbd0047805a40bb205df05ae802bc160203db0287837141aae0dc900eec25fc025b0da706cc402be025a08d7008382854125e09e504ee8222c10b60889042c80364160e0dc9026c8116411da00af00edc0a2c1e9101cd850b8011412b20cd7058980304122609e9032b82d541282001904918002413ce09e304458216c167a01c500c2805fc011e016902ec8177c162a01c985ae82c1a038b08d7008382854125e09e504f1822e411760935049b835e41b2a0d5d04c08353c1b52088b042d8222410b20187022c824041b9201bb82818325a01830a1704ac827a4008a065705aa82ba419ae002f04af8002411ae001904918041c142a092f06678256c14220a0f04f180304066a018500c382404037605230292831441626050302828043412c101bb850b82564142a092f04f48222c10b604a102638149c12ba0eaf01d783adc12a900c1850b8256413d20045032b82d5412820ae9066b8006412460009050a824bc199e09e704f18222c10b60889042c805f402fe0cbd0047805a40bb205df05ae8060c0a4e0523058a8131c01b2095d00d3837240c1e00c080dbc053c12a901a7846b8256c125e088b042d80f64180e090100a282582030704a106438059e162a05248017c006412460009046b80114000a0a1704ac82854125e09e704f1827a41116085b0444821640eae01b5032b8335c15d20b550306818641282095500178058c0116018500be805fc197a014f00b48438c0bb20dc9000f803641ec60b1504898138c0a4d0163850b825640c320a15049781d5c11ae010704f1827a41116085b00c382404211a03d90250813a41226101b0476400be12820a1704ac82854125e0757046b8041c000a09e704f1827a41116085b00b1805fc03060185078b8061c12260901027180f6200330009046b8285c12b20a15049780114199e095b00028279c13b609e304f48222c10b6001904a0806c4005e016300bf8092c030601bb04af81d5c20e60cd700d38183409f201e904aa83d8c1225002f850a824bc142e095900228333c12b601b1000c8250414220a0f045c822ec126a093706bc836541aba098106a7836a41116085b044482164005e0afd0581831241b9201b504af8092c02ce0169087383712036b075707d9400be142a092f050b82564008a0ccf04ad806c4003209410507827a41116085b00178092c12be0757032b8335c15ae0ae9030c8394c18860d330632400be1116085b044482164005d) (ReplayFast.packedGroup 2 0xb4d032e81d8413ca09e30071804f41a320e3d0489802ec1245013d819a80cf4026f032100bf402ee11ae0a150497812f4008a0a1704ac8333c001209e904a9841cc0ec2075b05a6819740eae095f03a982584003200e3059b824dc13ce105f04ad804dc08360901015283a440496033d01678156c0176002e809bc222c10b60937045d8235c193e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x17d001782cdc1a1e0bc304d1831ba01c70b31056683bd201770937050b82564142a092f00228333c13d2000904a9841cc0ea6075b04f38006420be096104ae81d5c12be) (ReplayFast.packedGroup 0 0x38e12aa0309025b83b7c0c1e00e3048080a941d22024b016580b540ab6))))
def a21 : List (Nat × Nat) := [(4,0x6c035c1980580278130042019), (12,0x6c035c19806902c0130042019), (15,0x2020f006601a00b004f02600dc042019), (23,0x17806c035c1980c605c02dc16005802600e0042019), (48,0x3b81bc0d0067831815e04e), (69,0x7f83dc1600af05302380fe02e), (86,0xb803c01bc0d0066031810007f0340138098021), (87,0x1b40cc05e82a013c09c03e81c40d004c01b80d4042019), (93,0x6c035c19805802600a0042019), (96,0x5c02c01520a6046822010a028), (111,0x6602e01600a9053028812408d0440218098028), (113,0x2f00f007083741b00d7068033c1980c806082dc16a0a0049022810007f03e81e40ee07103401800b005602a014009c04c024810808003801800a404402100c8048014008), (134,0x5e01f00cc05b02000fe0790340160098019), (150,0xbcc593051027004401c), (155,0x1700a403c01c20d7068033019008003f81a00b00500260124060008), (158,0xbc83c01c20d7068033019008003f81a00b00500260124060008), (177,0x4a01fa0dd06d033015006802600dc042019), (179,0x8003041700b0050027c12e040), (193,0x4001b40c105e82d41600a004b8248114040), (211,0x2000f006d033017e0bc05402801380790280130080037), (218,0x3f41c20db06c035c182060), (219,0x1a80cc026012408a005), (221,0x2df164c1820bf0578270042019), (228,0x3741a60ba04f027012408a), (230,0x164c19809e04e8130042019), (237,0x12c05601f40e203c01a80b405200c), (238,0xbf4593051027004401c), (245,0x17007803bc0fa071034014009e030)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32c8003c015c1226085b0445827a4142a0a1704978256412a60b4d046b8042c12ba010f059b824dc11760c9f002280024000a0a1105078256c01c60901056682bac02fa04bd04918079c000e063b01f3807c4156e0b11061281954132a041d028b832040b36047080f8c18ac0c76063d048082b34125e085904448216c11160dcb049b824d4117208bb06cb83ec419b60d9d06d3825fc1aae0d5b06c9835ec1aca0d7f00f881d5c1f5901f184808258412ba03ab04ab80c2c12be02ed01a180cb406e603a3019d80e2c03e202a7051c838e41e0a03648003c248c13d20a17050a824bc12b2095300228258412ba03ab002b8244c021e000904ab80c2c169a000505088283c117208bb049a824dc1af20d9506ae826041a9e0da904458216c11120859032b819740eae051705888257c05da032d01b980cc41fb20f15078881844000e01e90580831241b920dc7055c823b40437028b07c5407a6124601e704458216c11720889042c822ec160e050f01fd8355c07ca097f04ca8369c07e501c586cc8372202fb0a1504978235c166e0a1704ac8254c169a09e904458216c126e08bb064f8042c01c60901056682bac12b6004504b0825740756005704898043c0012095701858001413ce09e507898257c05da032d019880cf4020e02c107bf80a9c11da0e7b071c82af415720fd907d8830941e2200ad055083d1a020f088b042d824dc117608d7064f8099404d2010704a08159c022b0a8b060a4042e166e075b0265804260cae0257032a4038e12b60a1504978235c166e088b042d824dc11760c9f002b8244c13d20a1704ac8254c008a096105a68002412ae09e704ae80c2c0756010f00bb8099404d2094102b3815a40a92054b060a82a2c152200550575810e4087a04bd00368248a00af09e9050b82854125e095904a98011412c20b4d00048255c13ce09e504458216c00ae065d032a818f40c76062b03b081d5c0eb6075f06438257c12ba095b01858018c11ae0b370261814b401c609230793813ec0a020ffb048083094054a0107005480b0201c70a1504978235c09860b3704458216c126e08bb064f827a4142e09590022825840012095704ae80c2c12b60b4d00028279c03ce0109001782bac02fa0c250083805dc120200df01f38038a020f088b042d824dc117608d7064f8099404d20c0b04a04038e132a0c81020e8152c087e043b0201809a41865006384458222401b20dc904ad8257412ae0005050a824bc13ce09e5042d82164003201150133824041df20b31056680cf401c602bf016083dfc1246028d0153823b403ce0e39004082c1c157a0d3a802bc27a4142e0a1504978256412a6004504b08002412ae000504ed8009c124601e7018f8018c166e0b3b05988235c12b6090100838015c1ce200bb807e833da00c709e9050b82854125e095904a98011412c2000904ab8009c1246031f00028079c169a09e304458216c11120859005d8130c021604c702508235c12ba006303af8333c0a4e063b0315803641b92017f07e380204120203a7027b8389c12bd017f849b8222c10b608bb0133809d404e206af04a08166c02d30e4502b44020613ca09e3077c80cc40666007f8747801fc1d8a099f08714018e12ba08d7008580024000a01e704f48285c142a092f04ac8011412c20b4d04ab8279c13ca09e3049b8222c10b60889042c8256c0032026701d5824041df21069056680cc40666033d068783a3c01020ec501608267c00c602a70871811c41b92051702818195c0c5600d8805dc27a4142e0a1504978256412a6004504b08002412ae0027049180c7c169a09e704f1824dc1116085b0789802ec12be076103ad81d7c0ca2095d04ad805a400320267048083be420d20acd019a80cf41efe016d8056823b402da017f07e78152c1849016984ae8042412b60961050b8256412a60b4d04f38277413d2093704458216c117608d7064f800bc15d60b1100b4805f4184a041d05508109c120205a300c2c16a418020e7680bec222c10b60937045d8235c193e095b04ae81004157204390476809a4035e0f7e8017c222c10b60937045d8235c193e095b04ae82b1c159a0c1504808100402ee0269021c4009e13d20a17050a824bc12b2004504b082d340012095705088279c13b609e3049b8222c10b60935045c8222410b208bb025b800bc1e26095f005d81d840eb6075f04ae8256c061600e3046b8327c01be09010152805f415d60ac7060a8264c08020439021f809a4084a106900bb8009c1d21017d84b08256c054a088b042d824dc117600e3046b8327c12ba030b050a824bc096e0a11050b8279c13b609e304ee824d411720889042c82c4402d2042502108305413260401055c810e411da026907bf841a402ee002781d08009c2082016b06f1405a6087e0be1020080ed201bf088b042d824dc117608d7064f824bc096e0acd020d83dec01be0aea8071c25740616095b050a824bc096e09e704f480064022a02670480833cc09f6033d029683dfc09be08ec805dc095c0cad002f850a824bc096e09e9050b82564008a096105a68279c13ca09db04458216c126a08b9044482164166e0b3b059882cd411ae095b0480823b4054a001903ad8195c09f2062b031e818ec12be002f064380a2c0752060f02948345412aa050101d080b3c0706027b04dd806cc045d001984ad8257404ce00188022c2d340ea60c668017c2d340eb603e9032b818ec190d001984ad840b412b90009850b82564142a092f04f48222c10b6004506678002412a6107305a681d840eae075b03a98197412be095d04b0800640176011500718151c015a033d077c834641c7a0ef7019480c9c1226092304aa80c3c05de04b7076f8183c0bb205df001780f740b7a051f00a7c34ac160d00e3850a824bc142e095904f48002412a6107303ad8257401760115049b80114199e075304f38006420be096103ab8257c169a065d03b08256c13ca09e304458216c126a08b9044482164027a0ef9068c838f41dee032904898038c1245) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8bb064f82844141e085904448372c126a08b9057582c441b2e0fb106ce8369c12fe0d5706ad8364c1af60d6506bf8002e00ee0901010f8257c182e0bf304aa83f64001602f300df8075c039d021f81d380bb40686032d00bec0e8c1a410077849182574125e088b042d81a8419b603d9026d82d0412be0473023d80e9c05da0139003b8038e18e2) (ReplayFast.packedGroup 1 0xef088b04f48285c12b2095305a682cdc000e075f0084812f4124601e70667818ac0c76063d032a8015c1226010b04ae8043c008a096104ab80c2c126e))))
def a22 : List (Nat × Nat) := [(3,0xf006c03300b004e02600a0042019), (4,0x3601ae0cc02c0130042019), (5,0x2000fe07c03c41c20da06c03581a00cf06603041760b605a02c014009c04c02380fe07903b01800bc05b02c015c09804001c00d4032016), (12,0x1f00f006601fc0ae05002600bc052019), (19,0x1ba0d8067833016e0b502c0130042019), (23,0x7c03c019e0cc05c02d416008f04001fc0ec0580280130070028), (34,0x3fc1c20d80678304140060), (43,0x6c033016a0580270130042019), (49,0x7c03c01b40d6067833016a09e04001fc0fa05802600a4042019), (59,0x3601ac0cc06082a413008e045016009c04c02000a0042019), (63,0x2b404a02300a804c02280d005801c00dc06002900c8058014008), (64,0xad00f8054026011408003f81e40d005802b80e006e029010806402c00a), (93,0x9b82b80fe07101b80bc04c00e), (111,0x34019e0cc05b82d41600af0500130080028), (113,0x7c02d810007903b01d00b003e01c00dc04c016), (131,0x3601a00cc05c02c011a07903881a4098028), (132,0x8003841b00d006082e01600a004902280c0040), (133,0x3e41c20d806803041520a004902280c0040), (138,0x33018a0a2049023410c04c), (167,0x7a03681780b805b82d413c09c04a0248114034), (180,0x1d00d8068032418c0c20510248114048), (182,0x2e014807803781a00cf06602c014008e04001fc0d005802b814009c04c02480b0042008), (190,0xbc83f810007f03d01d80bc02f), (191,0x8003c41be0d8068033c1980b003c81a4098029), (194,0xfe07803bc1cc0de068033c18c0ae04701c409c02f), (226,0xb7856904e0248038012), (244,0x3781b40d606602f81740b6050027013008e0260078038004), (248,0x7f03e01c20df06b033c1980b005002700e205802601000700350170078038016), (269,0x17c07e02000fa079038817006a02d)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x34c01a4027200ef007e8376c19ee016b0357819bc1281007780048001411ae0a1504978216c00ed
def a23 : List (Nat × Nat) := [(52,0x10007883b81a00cc05b02c015c0a904301fc0ec05702600e006e02f00b0038010007), (59,0xd806602380b004e02600a0042019)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2202 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2202 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2202 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2202 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2202 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2202 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2202 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2202 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2202 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2202 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2202 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2202 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2202 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2202 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2202 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2202 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2202 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2202 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2202 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2202 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2202 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2202 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2202 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2202 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2202 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2202 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2202 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2202 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2202 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2202 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2202 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2202 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2202 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2202 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2202 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2202 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2202 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2202 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2202 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2202 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2202 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2202 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2202 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2202 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2202 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2202 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2202 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2202 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2202 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2202 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2202 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2202 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2202 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2202 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2202 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2202 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2202 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2202 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2202 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2202 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2202 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2202 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2202 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2202 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2202 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2202 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2202 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2202 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2202 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2202 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2202 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2202 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2202 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2202 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2202 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2202 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2202 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2202 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2202 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2202 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2202 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2202 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2202 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2202 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2202 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2202 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2202 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2202 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2202 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2202 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2202 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2202 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2202 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2202 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2202 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2202 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2202 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2202 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2202 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2202 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2202 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2202 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2202 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2202 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2202 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2202 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2202 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2202 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2202 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2202 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2202 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2202 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2202 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2202 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2202 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2202 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2202 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2202 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2202 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2202 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2202 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2202 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2202 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2202 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2202 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2202 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2202 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2202 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2202 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2202 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2202 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2202 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2202 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2202 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2202 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2202 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2202 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2202 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2202 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2202 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2202 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2202 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2202 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2202 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2202 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2202 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2202 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2202 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2202 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<2202 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<2202 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<2202 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<2202 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<2202 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<2202 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<2202 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<2202 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<2202 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<2202 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<2202 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<2202 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<2202 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<2202 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<2202 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<2202 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<2202 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<2202 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<2202 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 6, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<2202 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10758) : outRef i%2≠0 → outRef i/2<2202 ∧ newAt (outRef i/2)=i := by
  by_cases he0_84 : i<5376
  · by_cases he0_42 : i<2688
    · by_cases he0_21 : i<1344
      · by_cases he0_10 : i<640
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
          · by_cases he5_7 : i<448
            · by_cases he5_6 : i<384
              · have h := routePg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
              · have h := routePg6 ⟨i-384,by omega⟩
                rw [show 384+(i-384)=i by omega] at h
                exact h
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
        · by_cases he10_15 : i<960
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
              · by_cases he13_14 : i<896
                · have h := routePg13 ⟨i-832,by omega⟩
                  rw [show 832+(i-832)=i by omega] at h
                  exact h
                · have h := routePg14 ⟨i-896,by omega⟩
                  rw [show 896+(i-896)=i by omega] at h
                  exact h
          · by_cases he15_18 : i<1152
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
      · by_cases he21_31 : i<1984
        · by_cases he21_26 : i<1664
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
              · by_cases he29_30 : i<1920
                · have h := routePg29 ⟨i-1856,by omega⟩
                  rw [show 1856+(i-1856)=i by omega] at h
                  exact h
                · have h := routePg30 ⟨i-1920,by omega⟩
                  rw [show 1920+(i-1920)=i by omega] at h
                  exact h
        · by_cases he31_36 : i<2304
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
    · by_cases he42_63 : i<4032
      · by_cases he42_52 : i<3328
        · by_cases he42_47 : i<3008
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
              · by_cases he50_51 : i<3264
                · have h := routePg50 ⟨i-3200,by omega⟩
                  rw [show 3200+(i-3200)=i by omega] at h
                  exact h
                · have h := routePg51 ⟨i-3264,by omega⟩
                  rw [show 3264+(i-3264)=i by omega] at h
                  exact h
        · by_cases he52_57 : i<3648
          · by_cases he52_54 : i<3456
            · by_cases he52_53 : i<3392
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
            · by_cases he54_55 : i<3520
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
          · by_cases he57_60 : i<3840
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
      · by_cases he63_73 : i<4672
        · by_cases he63_68 : i<4352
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
              · by_cases he71_72 : i<4608
                · have h := routePg71 ⟨i-4544,by omega⟩
                  rw [show 4544+(i-4544)=i by omega] at h
                  exact h
                · have h := routePg72 ⟨i-4608,by omega⟩
                  rw [show 4608+(i-4608)=i by omega] at h
                  exact h
        · by_cases he73_78 : i<4992
          · by_cases he73_75 : i<4800
            · by_cases he73_74 : i<4736
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
            · by_cases he75_76 : i<4864
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · by_cases he76_77 : i<4928
                · have h := routePg76 ⟨i-4864,by omega⟩
                  rw [show 4864+(i-4864)=i by omega] at h
                  exact h
                · have h := routePg77 ⟨i-4928,by omega⟩
                  rw [show 4928+(i-4928)=i by omega] at h
                  exact h
          · by_cases he78_81 : i<5184
            · by_cases he78_79 : i<5056
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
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
  · by_cases he84_126 : i<8064
    · by_cases he84_105 : i<6720
      · by_cases he84_94 : i<6016
        · by_cases he84_89 : i<5696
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
        · by_cases he94_99 : i<6336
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
          · by_cases he99_102 : i<6528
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
            · by_cases he102_103 : i<6592
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · by_cases he103_104 : i<6656
                · have h := routePg103 ⟨i-6592,by omega⟩
                  rw [show 6592+(i-6592)=i by omega] at h
                  exact h
                · have h := routePg104 ⟨i-6656,by omega⟩
                  rw [show 6656+(i-6656)=i by omega] at h
                  exact h
      · by_cases he105_115 : i<7360
        · by_cases he105_110 : i<7040
          · by_cases he105_107 : i<6848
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
        · by_cases he115_120 : i<7680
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
              · by_cases he118_119 : i<7616
                · have h := routePg118 ⟨i-7552,by omega⟩
                  rw [show 7552+(i-7552)=i by omega] at h
                  exact h
                · have h := routePg119 ⟨i-7616,by omega⟩
                  rw [show 7616+(i-7616)=i by omega] at h
                  exact h
          · by_cases he120_123 : i<7872
            · by_cases he120_121 : i<7744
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
    · by_cases he126_147 : i<9408
      · by_cases he126_136 : i<8704
        · by_cases he126_131 : i<8384
          · by_cases he126_128 : i<8192
            · by_cases he126_127 : i<8128
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
            · by_cases he128_129 : i<8256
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
        · by_cases he136_141 : i<9024
          · by_cases he136_138 : i<8832
            · by_cases he136_137 : i<8768
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
            · by_cases he138_139 : i<8896
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
              · by_cases he139_140 : i<8960
                · have h := routePg139 ⟨i-8896,by omega⟩
                  rw [show 8896+(i-8896)=i by omega] at h
                  exact h
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
          · by_cases he141_144 : i<9216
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
            · by_cases he144_145 : i<9280
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
              · by_cases he145_146 : i<9344
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h
      · by_cases he147_158 : i<10112
        · by_cases he147_152 : i<9728
          · by_cases he147_149 : i<9536
            · by_cases he147_148 : i<9472
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
            · by_cases he149_150 : i<9600
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
              · by_cases he150_151 : i<9664
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
          · by_cases he152_155 : i<9920
            · by_cases he152_153 : i<9792
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
              · by_cases he153_154 : i<9856
                · have h := routePg153 ⟨i-9792,by omega⟩
                  rw [show 9792+(i-9792)=i by omega] at h
                  exact h
                · have h := routePg154 ⟨i-9856,by omega⟩
                  rw [show 9856+(i-9856)=i by omega] at h
                  exact h
            · by_cases he155_156 : i<9984
              · have h := routePg155 ⟨i-9920,by omega⟩
                rw [show 9920+(i-9920)=i by omega] at h
                exact h
              · by_cases he156_157 : i<10048
                · have h := routePg156 ⟨i-9984,by omega⟩
                  rw [show 9984+(i-9984)=i by omega] at h
                  exact h
                · have h := routePg157 ⟨i-10048,by omega⟩
                  rw [show 10048+(i-10048)=i by omega] at h
                  exact h
        · by_cases he158_163 : i<10432
          · by_cases he158_160 : i<10240
            · by_cases he158_159 : i<10176
              · have h := routePg158 ⟨i-10112,by omega⟩
                rw [show 10112+(i-10112)=i by omega] at h
                exact h
              · have h := routePg159 ⟨i-10176,by omega⟩
                rw [show 10176+(i-10176)=i by omega] at h
                exact h
            · by_cases he160_161 : i<10304
              · have h := routePg160 ⟨i-10240,by omega⟩
                rw [show 10240+(i-10240)=i by omega] at h
                exact h
              · by_cases he161_162 : i<10368
                · have h := routePg161 ⟨i-10304,by omega⟩
                  rw [show 10304+(i-10304)=i by omega] at h
                  exact h
                · have h := routePg162 ⟨i-10368,by omega⟩
                  rw [show 10368+(i-10368)=i by omega] at h
                  exact h
          · by_cases he163_166 : i<10624
            · by_cases he163_164 : i<10496
              · have h := routePg163 ⟨i-10432,by omega⟩
                rw [show 10432+(i-10432)=i by omega] at h
                exact h
              · by_cases he164_165 : i<10560
                · have h := routePg164 ⟨i-10496,by omega⟩
                  rw [show 10496+(i-10496)=i by omega] at h
                  exact h
                · have h := routePg165 ⟨i-10560,by omega⟩
                  rw [show 10560+(i-10560)=i by omega] at h
                  exact h
            · by_cases he166_167 : i<10688
              · have h := routePg166 ⟨i-10624,by omega⟩
                rw [show 10624+(i-10624)=i by omega] at h
                exact h
              · by_cases he167_168 : i<10752
                · have h := routePg167 ⟨i-10688,by omega⟩
                  rw [show 10688+(i-10688)=i by omega] at h
                  exact h
                · have h := routePg168 ⟨i-10752,by omega⟩
                  rw [show 10752+(i-10752)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10758 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10758 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10758 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10758 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10758 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10758 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10758 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10758 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10758 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10758 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10758 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10758 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10758 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10758 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10758 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10758 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10758 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10758 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10758 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10758 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10758 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10758 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10758 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10758 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10758 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10758 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10758 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10758 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<10758 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<10758 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<10758 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<10758 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<10758 → wantedMask (newAt (2048+i.val))=get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<10758 → wantedMask (newAt (2112+i.val))=get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 26, newAt (2176+i.val)<10758 → wantedMask (newAt (2176+i.val))=get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2202) : newAt i<10758 → wantedMask (newAt i)=get4 s24 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
