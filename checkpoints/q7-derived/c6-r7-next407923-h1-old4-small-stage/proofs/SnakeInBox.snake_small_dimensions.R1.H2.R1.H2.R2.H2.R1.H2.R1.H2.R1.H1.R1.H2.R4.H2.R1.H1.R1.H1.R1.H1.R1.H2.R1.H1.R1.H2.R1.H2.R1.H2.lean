import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0xae42cd0afce7239c0c583438d033100d1d059c1ec07a81e8347cd1e07981e534201e333f81e233f0095042410831b41050410c520408c4b0404c48092424b0938270096c85a214063918e071a1c6463218bc1d207447261c8472007301cb07247161928645191863f18f80e8039c635 else (if page < 2 then 0x228094725188a251e891aa2fa892a1886cd33586e81b386d51ce95bb1d5074c34a07374ed68b0a246861179cc1d18085ec17e46551a0065419e465219e058a16353a54e913a3a2be890a1804e713a051313dc4ea348288fa17c419107044a10bc4971258fb53ea4fa53e9285e0ad02b5 else 0x67d59df07fc1fe07f59f707ed9f607e81f9678c1f8676c1f7676197e026c11c667c11b045d9830459980045597fa18cb0d4dd17bb5ef927c56f124b492926956b124756dd5b52b415ab5cd4a6752b0a8a4378a8e2a154a52a256d543c549e52750db5b4897922a08a75a1896e2290922)) else (if page < 5 then (if page < 4 then 0x67fc773761e92ba37e8c3a25e867657c61a18346121aa99a01a5069366746a21a46841164c5957619d8575f5d7775da92aa37a8c2a25a866743c526149c54614d857315a99f80f143c86db2909a39e8dca3028b3a2528646c1c3060c1c3080c5030e6c2198466059e767959e465d5974 else 0x2ad8ab77ac5cfe73f5d0573e9fa47438ada742deae7aadcfc7411f5d29a4a6c29a8a9f7835e0b7cd1f3128789c26c289c02870a186c189be6c149fb26e9aeb27e9dfe6ba8a0b26f1af82825e9e6bdc9f877be944a4b28e0a262868670c6f41c106f51bec77d1da877b1da5a071dd0767) else (if page < 6 then 0x830e11683012c04badd274afd2bb746d2bc7479d254afa1644b8dd22746a098747612b6ea504a45a115f459e125459115e820916183ba0ca3608f093c19b213c160cf3d71b203c0cf576c74f563c10f596c7cf58a562953a51692da43a8eca3868c5a2668692d68b602dccb6e2d9694b else 0x59ad653599165c835e0da5a920d9884a23b57f161b57ed5f8585161a7b215fa5829eba88f96177b1209d584dec187d68ff885540c543de2a53a550c78a14e8786950b78960865419e2087ca946a4ba8e2a31a8b9a26a86a4cd1d474ce13584d2d3414e19380834137f849a0c285960c4))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x81861d58a7a982a60697ba5b695ca5268f0a32686d7e2179d5e617965e557885f51fab5f2a16985b216e5f4e16885ae980a5ea96ca55a930a32286c7d117145c3d70b5c057095d11f665d1d74684b1f3c5b6d6dd5b7df3da5e696ba56a955a51e92fa4428eea38e8c7a26e86b5945eeb else 0x8ef0cb08ee4cb697923b832d65e08ede5df2b00a70905c801200881a203ca54294ca4e294651f1c207091c3470a1c2e3e71e2e3e3187462418806bd1ada3b08eb86ba1ae64f08eb23ab93ac54c120417a027180763e18fc643604f63fe052647205b873e0646406054647a05d8745922) else (if page < 10 then 0x548151d97b539b4e753f49a211f348591f4481d1ff4bf24c9931a60993164c7980e4c4980908042a1081426108c92bd17592b117b97b2639979e5e63e7663698d4dd1374cde63764f849794f809800f7b97765dc33b0ced33ba3ef35823ee35663ed357a3ec35765fb8fae5fa978cc33 else 0x9bb97a75f957ee5f8e58e5f9e66796257ea9ad658b998e6d5999571b993d7695d7a5705d8a65295ad7659a8a56d99397679b4e65059d96735ace5485ae654e5aca620951e61d951669e987261f951a6b1987a61b9a6a6af55be60f949a60b58ce52c983a69c511944e94125f25485516)) else (if page < 13 then (if page < 12 then 0x9c8a5079c7e79975c1d717685d9e9e79d4c7301ccb7309d3374c9d3d9349d3774da48f6d4242169d1a7569f9a796d0db419c5db3b6cfe72f6cfa72d67319cb6871a1b68863f78fd672e687a3f4658d9ae8f059b18f025a561bd88f620587d61dd87364ca5b164c26c396bd93164ce6c2 else 0x7f025919e09fc3964e7c07f167d59e01f4b7e1a57895d67b27e127d39ec1eee7bc1eef7c61f147c725577c5e55d7c6e5569d3255a955274995667ae9d2255c955674b956e7bc9d2a5589eae7479eaa7c19ee9e8f79ba5329cf65369cea7af9eb1dc77721dca942672478ee72378ea7ad) else (if page < 14 then 0x9e1e17685ea66b86026719e2266d9e1280199be810996613b99726589fe665aa03a0ae82c20af837e0e298a662898ba752989a62b9d3e62a9fda75198b27fe809202d80a2027819a0709e2e06e9f267899f2a78a9e327c87e55f927eedfc49651fbe964277f7f1a7bf9df5fbc7f1e596 else 0x8aea2d49b727dba0a229b8a4e2928a462908a9a2a78aae6c99f3a80b8aa66c89b2e23288c624989362519aea7c39f162509ae62569afe7c6a0122549f1220888966a69ed26ac9ee26a59ede6aa9eda1ec99d21c586ee1c387061be9e4a794a01e795879e80887a6806853666c99ba785)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x9da27579d059d19c358945ec66de59f66ad9a6668542e6634384e5f730f253b1c4062aa68a36c8dca3739bea6fb9bfa7ee9bf26ff9fbe6fd9c027029c0e8228d5e3508d3e34e8d3634c8d6a35f9bbe35c9bc26f39bd23108c3a30d8c2e30c8c823259b866e29f7e6e39b9a6e8a05e2b9 else 0x6ff05a96f543de74b5d2b7421b726ad591f64197c75d016904b04fe33ca8f0c3bb8eec3baceea3ba0ee63b78ed93988e58385cd5729109b0264898124188c923008ae22b48ac22ac89e2194669197e8368d668348b06830a0b6210872e15584528059fb67e59f71ef87a61ded9e62779) else (if page < 18 then 0x193448e7d056e32a90ae02b4ca9e29e1d6d4e24bac4de8b9f2e2834e0cf84a81250566155448d158c552070c0de0cd81ed074c1d004280f003b40df03740db081011f0282a04a80e9eda7929dc6f09bc06ef1bb76ea1ba26e7db9968a1c0d65257fe54dd409000104e3631bff2fec7d1 else 0x8e8a3f18fa23e68f763db8ef63b18ebe3a58e8e38b4fb53ec7669d9987d21f13ff9b8583d10168268d503248caa66a19a687f60a06dedd8e6dbdf377635b787631f303f4cfbe5b60fd14eed6d43f413ba4dcce7339c50d34344e3048d5233392d0bb216c85220f083f2a44492124064f)) else (if page < 21 then (if page < 20 then 0xa00e7fb9fe27f49e967d49d8a7a39f4a78f9d1a7459df277b99026d69a4a6d498fa69199ee619992e66096d654094fe567961658f930a4c0948e52295c64a792964f893de45b9b5e595963657795be565901267c96e243e90de4b892c64a8934e4cb930e4ca93064bf8f7a3dc92923a4 else 0x600c1c620986a3668dea971986c37ac539209985b86f61c0043587937541f0808619b010a5424cb42d573542d33d89c85285d77e3a589ed0ebe6979ea2696a09e825a08e6449d9e643990a765a03e80d98526139cfe802984a73e9ffe7fd97ce5f69c9e5f59c9a7fa97d27259fd65c4) else (if page < 22 then 0x89fc6d31b502ca0a4e28289b489f92045cd56818837d94ec90c86274612586e899a4700b14256296c213007646b0946479098c264098a2ed82e1e6d176c61636fe2f30611bc62d2e02e1775bc58b8527d2f1d7bc91d247537b9872623a1a43788ddf622a00b201c51c14756633780dde else 0x8105b2380e9f63019d643901c18908058560a504da1ca16ce0308b55177da5b51a619a80102a58a5c5e392103178e30e914cce4224ce985e41787f5217585f0050b870e3438337ccda486c208e8712353359e1a558e247c967179980bda8306224833d842a015143135c2166609d16f8))) else (if page < 27 then (if page < 25 then (if page < 24 then 0xa78e9db2d6202b80d9094252c219090d6e72b0958e00c0d7b0144e0c5ec920a612931255e093789f145551592c901ac29e0bb8e69481586b606627761645330b6a1a19040def60c45ef47f470145186d0141827f61561aa616965e91de1883338fa38bde1a673b18366a902e300b6467 else 0x2f44bd02f34bcb2f1038e0e983a20010059015804b01284d0131018c0878220084819c0678198064c194064819d0668196067c19102d80b002b40ac02a80b202a43ba165c084054a1f081da08c2aacbea2f9cbe62b18a7629d594365056cf7cbdc16705ea01a7fe9f2a7c69eba7aa9e6) else (if page < 26 then 0x17418101b050f86ec941f8f2493428c88b53a688b31801423807043414b86f662241f20ed096a50de4851fee3e936e62e736d92c616f05bb25b017f2ad418677912041b8caa861d87f861b63e0908cd634108de18e3c9587ff42a152da265920234833ea21a8a920e88520bd82f4cbd2 else 0x8e3401649b578d27689500b7a3a709f45d209049317f7529691b9e4149652504caa10d24a486306903930a59484902d14825a58263701df9254c95580f94e57f68a0e1afc93382884801211f8b7310446478518e7d2529110de0b7927a3cd298588c7f9014980f54fe77d20092472017)) else (if page < 29 then (if page < 28 then 0x7ccda2861498d902898b2a9c1f103dc20b263098a5e31540622d86360f45c8482d0391149f4024a1f767b265bf07640623431812262580c138054b225983861a201860957f62638aa9145cbe28ed01ee42e8e3261f801c22697f322397f449612572370924173e3958ecc62618941db else 0x53011e2e6d3465941bbd5fe4b883604a5939b86de60e5ba3054431b5fe01d66e841d707d097307181e7362c1ba29fcdda376e21703c420380a9cc981d14a2970c3c49709fe5922183360b93308f61ca721d25c70a91445477564264f52282d4d69a2864a74498e1c61d5a3874999df8) else (if page < 30 then 0x6f4980d60388542128f196a203bb08142b335d485635e489980288570be82f92e75ce12138858212c11356f884f6e6d8576079ab80538121032820621348592f75c0b674c0f56748f1a2e0c150053db9c2131246840c2f40c11314215633b8c7531c057816067c19ef0200853703015f else 0x2a0621206c021246c40238d89)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x85b0a290c0142325f40bc08f542522c41c864701a5089472c05c448d07102ee36741cf5ea820e2f61c766bf8983387074973e1007045588a805601625d05774a7c97a23c03310b5c2d30860bc506901062301c738ab863627ada5d8a9c97c18c5169243d422813c98225fc107260491d else (if page < 2 then 0x70c18c22f01d18ac5c8471e0b8d2f942fb276237906f593308114182f7c40025e63711010648133840118909037d7897e03c559225ec1c0915861e034c30317b250b8e3419263693663c0d96502501c615283b1002c1d63a0cc132f2449773ec0f2070456e266a79e04063650315009 else 0x64e058f8f0021e0ffd0cc26027786649237061c9da6bb64a452e5b90071dc6f550c0c08fc0bdd266640f034009572b4bcb874852e762df7571d410859bcc1425d616992aa29e8a9040254aa1a50319429068636a04dc1d00011f974afa10d210808059705a486ed41d21058be0c58977)) else (if page < 5 then (if page < 4 then 0x4384527894d1e16359c9b4371f4561254240b789b7939e45d5032b215468d9506f823a6489c9a154440564bc5754a8943015bc5744392b212764081ac846acac848e0763022c63ec406ac84e6e029993a08800ce48aeb2118d1c7dac841a8ac86b2102ece5383b42dd2e8d92727b4914 else 0x91002be334422108ed93c0891c6cac86b2139f5ca22f5eb21ac85c805559e5f276eb21ac86b210f391858fe63f82f29dcb91164473866460557097815d9afc8a118bf505d52b54f9cae6646b211cd82ed7e6d8fd0bb00ef0d62b2190f851f9b8258bac847280bc90e291181240c24770) else (if page < 6 then 0x5bd84958e74cd38e824ac029d40d069ab211d101a91d0d6548a3170163788f7ac84222552629550809b823d97078a2c23808dc2a808cd2584d8228eac84e1b7adeb21507eb215084564ac8436375a5728ac85d6886fd65b71b6b21100d71031bcc70074ab21ac86b2122eeb21ac8536b else 0xac86b21ac86b21ac86b21ac86b21ac86b210352b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b210d12b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21069eb21640970016aab21ac86b21ac85c8971eab21ac84976))) else (if page < 11 then (if page < 9 then (if page < 8 then 0xac86b21ac86b21ac86b21ac84dc4ac849a0157eb21ac84351ac85939ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b2107bab211876b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac8415b0576b21ac86b21ac8466a5c9eb21ac86b21ac86b21ac86b21ac86b21 else 0xac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac8466bac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21) else (if page < 10 then 0xac86b21ac86b21ac841aaac86b2130deb21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b216146b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21087eb21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21 else 0xac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac8461bac86b21ac86b21ac86b21070ab21ac86b21ac84520ac86b21)) else (if page < 13 then (if page < 12 then 0xac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b2109e01f0ac86b21383c731ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac84730 else 0xac86b21ac86b21ac86b21ac86b2102feb21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21) else (if page < 14 then 0xac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b211656b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac841efac86b21 else 0xac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21148ab21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0xac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b2181f9ac2ac8472fac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21 else 0xac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac8594eac86b21ac86b21ac86b21ac86b21ac858cbac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21) else (if page < 18 then 0xac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21 else 0xac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21)) else (if page < 21 then (if page < 20 then 0xac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21 else 0xac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b211d7ab21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac8572bac86b21) else (if page < 22 then 0xac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac853b4ac86b21 else 0xac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21))) else (if page < 27 then (if page < 25 then (if page < 24 then 0xac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b211522b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21 else 0xac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21) else (if page < 26 then 0xac84109ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b211486b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21 else 0xac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21)) else (if page < 29 then (if page < 28 then 0xac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac85afdac86b21ac86b21ac86b21ac86b21 else 0xac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21) else (if page < 30 then 0xac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21ac86b21 else 0x2b21ac86b21ac845533d4eb21ac86b21ac86b21)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x9402a00d003801480980480089402a00d003801800a404c0089402a00d003801800a4048008a903480c40535203901880a6a40d2029012d481a4052027a901880a404fa4052027012fe037017809e4c0a603300d805c027011001a9c06e027003d380bc04e007ce02f013801e9c06e02f013e701b80bc04fb80bc04e007a7014809c00f4e037014809f7014809c00f9c05e029013de029013801f701780a404f24052019006802c01280880094a0350128017280d404a005a501a80b404ba80b404a005a5014809400b4a03501480975014809400b4a02d0148096d014809400ba80b40520258c016007002000c80580280088c026007002000c80580280088c02600b002000c80580280088c02600b0038010006402c0088c02600b003801000640280089902c80840336407202100cd9010806402bc8084032015b202100c805f9010806402f3201900b8056100c805c02b2e03700b801eb80dc02e0079702b806402f2e03700c805eb80dc0320179700c805c00f5c032017003ee01900b801f700f806402f3209500c8056c81540320159502a806402b2a03500c8056a80d4032015aa01900a8017500c805400ba8074032015,0xda40d400cdc0c780c490c1a0beb0bbc0b8d0b5f0b320ace0a9f0a700a420a1309e509b80989095a092d08ff08d208a50841081207e407b507880759072a06fd06ce06a10674061005ac054804e404800451042303f503c8039a036d033e031102e202b402850256022801f901cb019e01710142011400e500b60088005a002d0000) else (if page < 2 then (0x3901a80a40337203901b8067c80e406e019e406e02900cf901c80dc06bc80dc06a0199b84be6e1299b84666c0b601f00e006e032013005a6c0b603b00f8070037019009a6c0b603b00f8070037019005a6c0b603b00e006e032013005a6c0b603b00f8070037013005bb80dc04e017b703b80fc06fdc07e03700bf701b80cc02fdc06e033013ee033013805fb80fc06e0339a84b66a1299a8466680b401e00e006a0320120052680b403a00f00700350190092680b403a00f00700350190052680b403a00e006a0320120052680b403a00f00700350120053a80d404a015ea03d01a8057d01a809402bd406a03300aea0330128057d01a80cc02b3205901c807403401980880253205901c807403601980880256603701a80cf980dc06a033ec06e035019cbc25b2f094cbc2332e05700f806002f015009801d2e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801d2e05701b807c02f015009801dbc07e02f013cb42532d08ccb015803c01800b40540240064b015806c01800b40540240064b015806c01e00c005a02a0064b015806c01e00c005a0240067a02d0128036d015809401bac07602f015eb01d80b4057ac05e02d015f602f01680ae521199401a007003001480980480089402a00700300148098048008,0xf320f050ed60ea80e7b0e4d0e200e0a0df40dde0d7a0d160cb20c4e0bea0bbc0b8d0b5f0b310b030ad60aa80a920a7c0a660a02099e093a08d608720844081607e907bb078e076106fd0699066a063c060f05f905e305cd0569050504a1043d03d903ab0395037f031b02b7025301ef01c2019501670139010b00de00c800640000) else (0x2f815c09e047b2057024811f1c0ae047003e702b811c00f8e04f023801f1c0ae04f023d7027811c00f9c0ae04f023e3812408e007ce049023801f1c0ae049023d7024811c00f8e04f024811e7812408e007ae04f024811ec8154092045a203100c80540260114084004c502a811400b8a06502a81172815408a005c5024811400b8a06502481172812408a005c502a812408b54092045002e502a812408b4108cd0010004101f00f0070030010608204082031c1040810407f820bf02080fefc0fe03f017df81fc07e037bf01f80dc05ffc07e037017ff01f80ec05ffc07e03b01bfe03b01b80befc08203f01bff02080fc06f0407e03700fc101f80ec06f820bd02080f6780bc03e010007a03a01a0072f40fa03d01afd01e80d403b7a03d01a80b7e810407a01d8203d0168077e810407a0358203d01a8076f40fa03d01dfd01e80ec05b7a03d01d80d7e80f4076035f4076035016fd02080f40777207901c8066e407202900cf901c80a40337207902080e7c8104072019820390148067c80e406a019,0xc220bf40bc60b970b690b3a0b0b0add0aaf0a800a520a2309f509c60998096a093c08d808a9087a084c081d07ee07c0079107630735071f06bb068c065d062e05ff05d005a105730545051704ea04bb048d045f04310402039e036f0341031202e402b60288025a022b01fd01ce01a001730145011600e700b9008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x7702b814c08f7c0ae05300bf702f815c0a7550a4d5426b55097d542535508cd501a807402e01600aa0520225501a807402e01600aa05200a5501a807402c01540a404400a5501a807402e01600aa04400a6a81d40aa015d503a815408bd40aa04500add02a811402bd40ba055022f502a814c02b540a604500ad4c22b5206901c80b405402981080255206901c80b40560298108025a605b02b814f9816c0ae053d302d81540a7cc0ae055029db02b81540a74f0a4d3c26b4f097d3c2534f08cff037817c09f4e06701780a004f025011801d4e06701b80a004f025011801d4e06701b80bc050027812801d4e06701b80bc050027811801dbc0be04f007ef027811c01fbc0be04f023d280d405a027013009604200552819406a02d01300960420056581ac09e04ba4850692137a484d69212fa484b692129a48467c81a40b2049a401a00b00500248118088008a403200b00500248118088008a403200d00500248118088008a403200d0058028012408c008a403200d00580280124088008c9034816409392069024811748164092045c9034812408f92059024811f48164092047d20490238116c812408e045,0xd6f0d410d130ce50ccf0cb90ca30c8d0c770c130baf0b4b0ae70ab80a890a5b0a2d09ff09d109a3098d092908c5089608680839080b07dd07c707b1079b0785076f074106dd0679061505b105830555052704c3045f0430041a040403ee03d803c203ac03960368030402a0023c01d801740145011600e800b9008a005c002e0000) else (0x2bc0de030017c0b4056027007abc0de03f017c0b4056027007b7c0fe05f02bef817c0ae04ffe05f02b813ff817c0b604fbe05b02b813f7c0fe06102fef81840be04fc205f027807ff81840be04fdf030817c0affc0c205f02be102f815c09f840be05b027c081f40c205dae03700c005d02d015009801cae03700f806002e816809801cae03700f805d02d015009801cfa06102e8077740c205d02afd03081740abba07d02e816fe81840ba05bd903c8164033b20590248067640f2059024f902c8124033b206102c8067c81840b2019d90308164093840b204900cf90308164093e40b205500cd902a8124033e40b2055024e102c8154033e40c205902ae102c8154093e40b205700cd902b8124033e40b2057024e102c815c033e40c205902be102c815c093640ae05500cf902c815c0ab570a7d5c2935709ad5c2535708cd581ac07602f01600ae0520235581ac05e02c015c0a404600b5581ac07602f01600ae05200b5581ac07602c015c0a404600b5581ac07602f01600ae04600b6b81dc0ae017ee057023805fb817c0ae017be057023805fb817c0ae047ee057029805eb814c08e017,0xd320cce0c6a0c3b0c0c0bde0bb00b820b530b240af60ac80a990a6b0a3d0a0f09e0097c091808b408860857082907fa07cc079d076e073f071106e206b406850657062905fb05cd059f05710543051504e704b9048b045d042f040103d303a5038f03790363034d033702d3026f020b01a70143011400e600b8008a005c002e0000)) else (if page < 6 then (0x4081c40de069f103881bc0dbc40de06d034f781bc09e02fef03f81bc05fde07f037813ff81bc09e02fde06702780bff81bc0ce04fde06b02780bff81bc0d604fef03881bc09fc40de04f017f781fc0e206ffe07103780bff81c40de04fe206f033813ff81c40de067e206f035813fc41da071036db01d807c03801b40d40640265b01d807003681a80c804c0167681f40da02dfa06d03280b7b40e206d016f681f40e206dfa07103680b7881b40ca02dfa0710368197881b40d602dfa07103681ae040f2071034da01d007003481980c80480147481a4092029f206902480a7a40e2069024f10348124053d207903881a7c81c40d2029f2071034812748194092029f206903280a7c81a40ca049e206903280a74819c092029f206903380a7c81a40ce049e206903380a6c2157b08556c214fb08526c2141b084dec2135b084bec2129b08466c008003081780b80580280082c00e003081780b80580280082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b80580280082be153,0xc370c080bd90bab0b7c0b4d0b1e0af00ac20a940a660a380a0909db09ac097e0950092208f408c60897083307cf07a007720743071406e606b8068a065c062e05ff059b056c053e050f04e104b204840456042803fa03cc039e03700342031402e602d002ba02a4028e02780262024c02360220020a01a6014200de007a00160000) else (0x2f00f804001e40ec07402c00e2f00f803c81d80e806802c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e2040f2075034fc81e40ee0698103c81dc0730207903b81a7e40f207703ac081fc0f2077f703b815c06fee07f03b80dff81dc0ae037ee07302b80dff81dc0e6037f703c81dc06fee07903b815fc81dc0ae037f207703380dfc81dc0ce057f703f81e40effc0f207701bff03c81dc0affc0f2077033f903b81cc06fe40ee07302bff03c81dc0e77509ec081f40f2075ba03d00f807503901900a8034f503e81d406bea07d03a8157e81d40aa035f503c81d406bea07903a8157c81d40aa035f20750328157e81e40ea035fa07903a8157e81e40ea065f207503980d7c81d40e6055fa07903a81cee214fb88526e2135b884bee212db884a6e2119b802000e206e03601a00a0030b803c010007103701b00d0050b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030f104081c4063e207103480c7c4102071034c081c40d2031f104081c40dbe207103681a7c4102071037f881c40de069,0xd2a0cc60c620bfe0b9a0b6b0b3c0b0d0ade0aaf0a800a510a2209f409c609980969093a090c08de08b008810853082507f707c9079b076d0757072806c4069506660638060905da05ac057e0550052204f404c60498046a0454043e0428041203fc03e603d0036c030802a4024001dc01780149011a00eb00bc008d005e002f0000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x8103f81f40c30207f03e81c6040fe07d03cdfc2fb7f0bcdfc2e37f0b0dfc2af7f0a7dfc26f7f097dfc2337e07f02000fe07a03b01b80bd7e07f02000fe07a03b01b807d7e07f02000fe07a03b017807d7e07f02000fe07a037017807d7e07f02000fe076037017807d7e07f01fc0f4076037017807dfe07f03780fffc0fe06f02fff03b817c07ffe07f03b81bffc0fe07b037ff82040fe06f8103f81bc07f0207f03b81be040fe07b037df42f37d0b8df42c37d0aadf42937d097df42337c07e02000fa07a03a01b00b97c07e02000fa07a03a01b00797c07e02000fa07a03a01700797c07e02000fa07a03601700797c07e01f40f407403601700797c07e02000fa0740360170079f40ea05d01efd03a81b40bb0207d02e80f7e81ec0ba03dfa07b03a81b7f81ec0e605bfa07b03580efe81ec0e603bfe07d03d80eff81f40f605bbc85c6f2161bc855ef2155bc853ef2149bc8506f2137bc84d6f212fbc84a6f2119bc02000f207603a01a00b0038bc03e010007903b01d00d0058,0xbe00bb10b820b530b3d0b270b110afb0ae50acf0ab90aa30a8d0a2909c5096108fd08990835080607d707a9077a074b071c06ed06be068f06790663064d06370621060b05f50591052d04c904650401039d036f0341031202e402b60288025a022c01fe01d001ba01a4018e01780162014c01360120010a00f400de00c800640000) else (0x7282d414a085a9052821404bca0a90528216d41520a5012f282d41520a5b5054829410b5a0a905280979415a0a9052d682a414a085b505682a414bbc0be050027c12c08e00f6e02f014009d04a0230039b00b8050026412c0940445c028013209604a0220031b00a004c825812808800c6c02e014009904b0220031b00b8050026412808800c6c82e4132019d90508264033b209904a80676413209700cec835c132097b604f026012e092043005b5813c09804b824810c016d605b0278130097049005b5816c09804b824810c016d605b027812e092043005b5c16e097043eb826412e017d704c825c10f6809c04c025412408400a6a02d013809804a8248029a80b404e025412408400a6a82d412a015b504a821402baa0b504a82175413a095042ea826412a015b504c825402baa0b504c825754132095042da826412a085b504e826412b9c0ae04f023c1140860076602b013808d04502100198c0a604b023811008700362029012808c04402140098008002040f80780380180081020710308106040f2061020c081e40e20418103c81c40c30207d0308106040fa071030c081f40f20418103e81e40c30207d03c81c60208103f8186040fe061020c081fc0e20618103f81e40830207f03c8186040fe079038c081fc0fa041,0xedb0eac0e7d0e4e0e1f0df00dc10d920d630d340d050caf0c590c030bad0b570b010aab0a7c0a4d0a1e09ef09c0096a091408be0868081207e307b40785072f06d906830654062505f605c705980569053a050b04dc04ad0457040103ab035502f102c2029302640235020601d701a80179014a011a00eb00bc008d005e002f0000)) else (if page < 10 then (0x5e82e416a035b905a82cc06b720b50598297c81740b40598288124032f205d02d81660a204900cbcc16e0b3019f982dc16a0b3be05802bc1540a604700bbb817c0b005782a814c02eee05802bc1540a604700bbb817c0b005782a811c02eee05f02c015e0a604700bbbc15e08f017f782fc15e08fef057829c11fde0bf057829efc15e0a7047df82bc15608fef05782ac14f5e0ab053823efc15e0ab053de02c015a0aa0520230059d80bc05802b41540a40167602c015a0aa0520230059d80bc05802b415408c0167602f01600ad0520230059da0bd0568236b414a08d016f682b414a08dbd056829405bda0bd0568297b417a0ad055f682b41560a5bd05682ac14bd40ba05602ac14408a0157582bc15a0abbb05782b4157700b005482981480880147402c01520a60520220051d00b805802a414c0880147402e01600a90520220051d20b905480a7a41720a9052dc82a414e029e905c82a414f520a705280a7a41520a7052dc82a414e0a5e605702a014e0a2043009b9816c0a8053828810c026e605b02b814e0a2043009b9c15e0a7043db82bc14e027b7057829c10f520a7043809f9c1520a7043db82a414e027b7054829c10f5e0a9053809f9c15e0a9053d782a414e087b705782a414f720b50548297901680ac0528288108024,0xef30ec40e950e660e100dba0d8b0d5c0d060cb00c5a0c040bae0b7f0b500b210af20ac30a940a650a360a0709b1095b090508af0859082a07fb07cc079d076e073f071006e1068b065c062d05d70581052b04d504a604770448041903ea03bb038c033602e0028a025b022c01fd01ce019f01700141011200e300b4008500560000) else (0x2020ff06082fff817e0ba05b02b813c03ebf05b82bc07ffe0c105f80ff0417e09f01fff830417e09fc105f82bc07ffe0c105f82bf0417e0af04fe082fc16e03fff06082fc16f820bf05b827f0417e0b7057ff830417e0bbc105f82ec15ff80bd05d02d015809c01e7e82f416a0adfd06082f407b820bd04e80f7f41820bd04ee082f415a03dfd06082f415b820bd05682770417a0b501efe830417a0b5c105e82d413b820bd05a82b70417a0bb01efe830417a0bbc105e82ec15bf00c005c82d816809801c7c02e416c0b40540260071f20b905480e7e41720a904cfc8304172039f906082e4133820b905480e7e41820b9054e082e4152099f905c82d4153720b50548267e41820b905ae082e416a0a9f905c82dc153720b70548267e41820b905be082e416e0a9b905b82d4153820b905b82d70417e0b905bfb02f816e0b2053025806dee0bf05b829efc16e0a704bdf82dc1660a7f705c82dc06fee0b905b825fdc1720b7053e082f41720b5bc05c02d41640a404a00d3d01780b805a8290128034f505e82d412bea0bd05a8297d41720b501adc82d412a035,0xcd20ca20c4c0c1d0bee0bbf0b900b610b320b030ad40aa50a760a470a1809e9099309640935090608d708a80879084a081b07ec07bd078e075f0730070106ab0655062605f705c80599056a053b050c04dd04ae047f0450042103f203c3039403650336030702b102820253022401f501c601970168011200bc008d005e002f0000))) else (if page < 13 then (if page < 12 then (0x3741b20d5062ea834c18a095d906a834c18bb20d706a834fc81b40d40698308124052f206d03581a60c2049014bcc1ae0d3029ed83541a6053f306d83541a7e00e006883381980c802877034019e0ca063023809ddc0de068033c18c08e02777037819e0ca063023809dde0cf047813f7c19e08f027f7837c19e04fef06f833c11fde0cf063813f7c19e0c7027f5036819c0cc0658308115d40da066032c18408a0257403601a00c90630310111b00d006483181880880247403401920c60620220091d00d8068032418c0880247403601a00c90620220091d20d90648127641a20c9024f483641920c5d10648314093b20c90638127a41b20c9063e8832418e049d906b832418fcc0d6067032018e0c202373035819c0c7061021808dae0c7043811f3c18e087023eb833c18e047d7067831c10fae0c9063821f9c1ae0c9063e7832418e047cf064831c10fc80cc06403141840840226a831410a045e5064831410baa0c90628117541920c5042c001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700b00204001820be05e02e014004080030417c0bc05802800810006082f81700b00500102000c105e02e01600a00204041820b9020c041820b9050e082f417204180830417a0b9c105e82e4143820bf05c81070417e0bd020e082fc17a0b9,0xf4a0f1b0eec0ebd0e8e0e380de20db30d840d550cff0ca90c530bfd0bce0b9f0b700b410b120ae30a8d0a3709e1098b093508df0889085a082b07fc07cd079e076f0740071106bb06650636060705d805a9057a054b051c04ed049704680439040a03db0384032e02d70280022901d2017b014b011b00ec00bc008d005e002f0000) else (0x70837c19e05fe106f833c13ffe0e106f833f841be0d702ff0837c1ae09fff070837c1afc20df06d817ffc1c20df06df0837c1b60cffc06e83681a80cc04e0173f41c20dd02efe83841ba09de106e835413bfa0e106e8357841ba0db02efe83841ba0dbe106e836c1abf00d906b035019009802c7c03801b20d606402600b1f00e006c835019009802c7c8364132059d906482640b3f20d90648167e41b20c904cf08364132059f90708364133c20d90648167841b20c904cfc83841b20c9f906c8354133b20d50648267e41b20d5064f083641aa099f907083641abc20d906a8327e41b20d704cec835c192099f906c835c193c20d906b8267e41c20d906bf083641ae0c9d906b8354133f20d906b8357641ae0d5064f083641ae0d5ff07b837c1afc20df06c835fd81bc0d806b834818c056f606f035c1a40c604b015b7c1ae0c704bfb837c1ae0c7f706b834c12fee0d7069831fe41ea0d906af083741b20d5f406c03541a40c404a0153d01b80d50690310128054f406e03601aa0c404a0153741aa0c504afa83741aa0c5f506c83540abea0d906a8317741b20d502afa83741b20d5,0xd1f0cf00cc10c920c630c340c050bd60ba70b780b220af30ac40a950a660a370a0809d90983092d08d708a80879084a081b07ec07bd078e075f0730070106d206a306740645061605e705b80589055a052b04fc04cd049e046f0440041103e2038c0336030702d802a9027a024b021c01c60170011a00eb00bc008d005e002f0000)) else (if page < 14 then (0x3fc1de0eb067f883bc15e06ff1077833c0dfe20ef06782bffc1e20ef037ff83c41de0afff07883bc19fe20ef07382bfc41de0e7067ff83c41de0e7f107783ac15ffe0f107783aff41da0e5056f883b415a06dfd07883b415be20ed07282b7f41e20ed072f883b41d60adfd07883b41d7f00e907303901900a80347c03c01d20e606402a00d1f00f007483901900a8034748324152069f907482a40d3f20e906482a7c41d20c9054fc83c41d20a9f907883a4193d20e506482a7e41d20e5054fc83a41ca0c9f10748394153f20f10748397e41d20e7064f883a41ce0a9f907883a41cfc20de06e03601a00a00304001c20de06e03401400608003841bc0d806802800c10007083701b00d00500183841b20a1030c041c20d9030c041c20d9068f083741b20618083841ba0d9e106e83641a301070837c1b3c20df06c8347841be0dd068f0837c1ba0d9fe070037c1b40d604f017bf81be0da06b033813c05edf06b827c0bffe0df06b817ffc1be0d704fef835c19e05fdf06b833c13ffe0df06b833ffc1be0db02fff837c1b60d7df06d835c19fc20df04f817ffc1c20df02fff83841be09f,0xd260cf70cc80c990c6a0c3b0c0c0bdd0bae0b7f0b500b210af20ac30a940a650a360a0709d809a9095308fd08a708780849081a07eb07bc078d075e072f070006d106a206730644061505bf0568051104ba048b045b042b03fc03cc039d036d033e030f02e0028a0234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1fc0fb07903a81b40ba03d7f83ec1e607bff07e83ec177fe0fd07d836ffc1fa0fb079c001f20f607a03a01b00788003e41ec0f407402e00f10007c83d81e80d805c01e2000f907b03a01b00b803c4001f20f40740360170078f906c82e40f3f20e905c81e7e41d20d903cc041f20d905cc041f20e906cc041f20f5074fc83dc172079f907b8364173f20f707482e7f81f00f7073035816c076fe07b83c81cc0d605b01dbdc1ae0b703bff83dc16e077ff07b835c0effe0f706b82dffc1ee0e706bff83dc1e60d7f907b835c0eff20f706b82dffc1f20f703bff83e41ee0b7ff07c83dc1affe0f907b839fe41ee0f303bfc83dc1e60d7fc07a83c81c80d405a01d3e41ea0d503afc83d41aa0b5f907a83941abfa0f907a82d7f41f20f506afa83cc1aa0b5fd07a83cc1abf20f507982d7e41ea0f306afd03d81e80f306902c80e50007883b81d80e806802c2000f107703b01d00b00387883b81d80e806802c00e10007883b81d80d005801c2000f107703a01a00b00384001e20ec07403401600708083c41d20d18083c41da0d18083c41da0e98083c41de0d1f107783a40e30107883bc1d3e20ef07681c7c41de0ed074ff03bc1d40e606702b80ddfe0ef06782bffc1de0e7057ff83bc1ce0cf,0xe690e130de40db50d860d570d000ca90c520bfb0ba40b750b460b170ae70ab70a870a580a2909fa09a4094e091f08f008c1089208630834080507d607a707780749071a06eb06bc06660637060805d905aa057b054c051d04ee04bf0469041203bb0365030e02b702600230020001d001a001710141011200e3008d005e002f0000))))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then (0xe68333960cae483238e046e2831382040df80fb7a0bcdc80e36e0b6da82d3660b2d680b3560aad480a34e0a6d2809332098cb805b2a0148003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d606a83501a60d2066032c1948083f81f80f807003001010107083041030107883041030107883841830107c83841830107c83c41830107c83c41c30107e83841830107e83c41830107e83c41c30107f83841830107f83c41830107f83e41830107f83f41830107f83f41e30007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1f40f6077037817c07eff06f82fc0fffe0ef06f81fffc1de0df05fff83dc17e07fff07b837c17ffe0f707782fffc1f60ef05fc001fa0fa07a03b017807c8003f41f40f406e02f00f90007e83e81d80dc05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f9fa0dd05e81f7f41da0dd03efe83b41ba0bdfd07a837417bfa0f50768377f41f60dd05efe83ec1da0bdfd07d83d417bfa0fb07a83b7f01f60f2075036817407a,0xda80d920d7c0d660d500d3a0d240d0e0cf80ce20ccc0cb60ca00c8a0c740c5e0c480c320c1c0c060bf009f809a109710941091108e108b108810851082107f107c1079107610731070106aa065305fc05a5054e04f804c9049a046b043c040d03de03af0358030102aa025401fd01ce019f01700141011200e300b4008500560000) else (0xcc049813330098013cc04581333009800bff078833c0fe071027fd83c419e07b038813fc41ba0cf038817409ff60d306581ec0a604bf106583240e204b024ff83e418207f03c8107e41da0c103c81b4083e20cf05f81c409e03ff106782f40e204f01ef8833c17207102780e7c419e0af038813c05fda0c105581b408202bf106782a40e204f014f8832415207102480a7fc1820a903f8104053f60c105481ec082029f906082a40f2041014fb830415207702080a7c41820a90388104053da0c105481b4082029cf06082a409e041014e2830415204502080a7c415e0a903880bc053920af054812405e029c105582a408202b014ff83e414e07f03c809ffc1f209903f81e4033c20c704c818408e019c9060826409204100cfc82f413207901e80670416609902080cc033820ab04c8104056019f905482640f202900ce482a413204901480671c15209902380a40338a0a904c8114052019c1054826408202900cd982a413203301480670414a0990208094033820ab04a8104056015c1054825408202900ac02100ff81fbfa0fcfd81ebf20f8fb83dbea074f881c3de06ef681b3d20e8f08383be0deee8373b2058eb815baa054e9834b9e0ce,0xddc0dba0d980d760d540d0b0cc20c790c300be70b9e0b550b0c0ac30a7a0a3109e8099f0956090d08c4087b083207e907a00757070e06c5067c063305ea05a10558050f04c6047d043403eb03a20359031002c7027e023501ec01a3018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000)) else (if page < 18 then (0x1e807402bd00a80376c0b77603b9d00edb00ff601fb601df8077440a362031a1010d1018d1010e2021c4013080271006c200dc401f0803fc01b3c05e00f9e01f007cf007801ed0068016900c80263809c00f1c02e0079c02e0078a025002c500a8016500a80162803400b2803400b500680161c00f0a005e005e2c703e046efc48611bf45e7b4c593fe06601f8099f80cc03e0133e01980780267803300e004ce00660180099ac0cc02b01335019805402667033009c04ccc0640130091980c3026660130087980c002601033016c04c01b6602d0098034cc057013005d980ac02600b33015004c01466028c0999804c011e60260098018,0x7b90799077a07650750073b07270714070006ee06d906c406af069b068706740661064e063b06280615060205f105d005af058e056e054e052d050c04ec04cb04aa048a04690449042a0415040003f003d803c003a8039003780349031a02eb02bc028d025e022f020001d101af018d015e012f010000d100a200730051002f0000) else (0x9d04682171c14e087c704b821e9c12e087c7047821e9c11e087c505282171412a085a504a82171411a085a504682161c10bec0e6033ee073019f7039814fa81cc0a7ec0ea073ee075039eb02580af781ac097ec0de06bda06b015f7037819f4819c04f9408a025ea065012f503281174819408be6073e7033fb02d812fd816c0a76c0a604bf605f02ddf02d814ee816c097740b6053be05d02dfb01d80afb01980afd80fc077f80ec057f80ec067ec07a03bf407602bf4076033e2041018f101880a6080c4053c406202d82031016e202d014f101880be080c405f880bc053880bc05b840420198202100cc201d00cc201f00cdd01e8076e807401be807401b7403a015,0x81c07fa07d807b6079407720750072e070c06ea06c806a606910670064f062e060d05ec05cb05aa0589056805470526050504e404c304a20481046c04570436041503f403d303b203910370034f032e030e02ed02cd02ad028c026c024c022b020a01e901c801a70187016601450125010500e400c300a300830062004100210000))) else (if page < 21 then (if page < 20 then (0x3cc1cfe60e5eb072f38397ec1b60d3fb06e836f741b60cbdd06d834f7c1ba0dbf10708347c41a20c9e10688327c41a20cfe1068833fec1760abfb05f82eefc1760b3fb05e82eef41760abbd05d82cfc41820b1c105882a7041620adc105882bf841820a1e1050826704142099c105082770414209fdf05f827f7c13e08fbf04f823f7c13e097bf04f825f7417a09ddd04e8236f413a08ddd04e8256f413a095da05d02781380920456d82ef6c13f7609fdb04edd82767c13ba00b00500238118088d1058e882874411362089d1046d882368411ba208fb1047d0823f3c15e08fcf04f823ebc13e08fcf047821ebc11e087ad04e8236b411a085,0x7ca07b507a0078b077607540732071006ee06cc06aa0688066606440622060005de05bc059a057805560534051204f004ce04ac048a046804460424040203e003be039c037a03580336031402f202d002870272025d02480233021e020901c001ab01960181016c01570142012d0118010300ee00cc00aa00880066004400220000) else (0x6302bc14c096044021c00dda0b4052828810802d0127e83c41820bc05c02800810007e83041700b50580280081e20b8054829811006901478839c1700a90530220051fe0fd07d83981c80c20514001fe0c105c02dc1600a00207c83c41700a905302200517106701b80bc050027811801db00d506082d41400990440062000c105c02d41600ad0500103fc1e20ec0740340160070fd07883b81d00d005801c2500a803400e006a0300148016000ff06082f01760b00500103c41920a905302901100289402a00d003801800bc0520078003fc1c20d806b8340140060f907883b81c20d005802a40e1c80d406603201080440120050018009d00c105802a414c0a404cdc01e008003f81c40d004f0184a00d003801b80d406002f01680a4011fe0ee06e836c1a00cf047013a500f907883a407003001480980110007883b01a00b003c81a4053dc0d7068033c18c08e02f813b5813c09804b824810c05700cdf81fc08003f81e40dc06102b80faf00f804001f40f206802c00d40536007002000f206102f01400337e07f032810007f03e81d80dc05e026012c08401e00e0048015f60f3059fd83cc1a7ee0f3059fd83dc1e7f60f5079fb83d41e7f60eb055fd83ac197de0eb055f683ac157da0eb065fd83b41d7de0ed075fb839c14fde0e7053f7839c18fee0ef073f4839c14fd20e7063fb83a41cfde0e9073f2831414bea0e5052fa839418bda0e5052f6839418bea0ed072f4839414bd20e5062f683a41cbe40ea07303901840a2,0x114b10f5109f10490fe50f8f0f390ee30e7f0e290dc50d620cfe0ca80c520bee0b8a0b340ad00a6c0a09098d093708d3085507f20781071d06ba065705e60575051104450423040103df03bd039b037903570335031302f102cf02ad028b026902470225020301e101bf019d017b01590137011500f300d100af008d006b00490000)) else (if page < 22 then (0x8003fc1f20e806f836017e0b803c4a416c07601f00e006e02600b4bc16c07601f00e006e02600b7c02a010007903a01a00b003801800a404c008e004c02000c205802b813c07003701000640110007f83e41d00d706482e00f10007c83a01b00d505c02d40f11803081600ae05501b80d4052019fd06d030417a09e049022a3006102c015c06e02900c8052f00f804001e40d006102b80e006ffe0f106082f81700a00207e83740c205da001e40c204101f00f00534806401a00b0057028013c0920088003e41ec0d806a830416a0788003e41820be05802640810006082ec1700b00500102000ff07c83a01ae0b804c81e3fc1be0da06b82e81380920454a015003801a80c005a02901300238013006102f01700b005001c00800320140045be2c9827813801e00e4a40a00300100038018008dc03e01740b4054026010804401c009002800c004da06082fc16e09c049022ad013007402c00f007003501200800320140046d030417a0ba056827812408ab405401d00d003c01c00d406002d01480500110007883b01a00b405802a00f207401e00e006a03001680a4028008b405401d00d003c01c00d406002901200500110007e83e81e80f007503901780ac03e7c03c01d20e4064031c0d1fe0d806b834818c09602b70035010007d03081600aa05002200d4040014aa03500fa07903081600aa04400a7402c015e0a9052022010e0288003f41e80f106e02f015a07ccf064829812c088043801b3010c0840265801c008003081600ae0500278083f41e20e106c0354140060e006a02000e806102e01600aa0500220080029980a2049021810804c8003f41e80ec05e02ac13c09c04902280f9fc0bf05b00fc05f3303901a80cc064021008a000fd06082e016a0b0050010407ffe0da06082fc1380920457d837c17e09c049022ba01700b505802b41520880147f83041780b80580280081fa0e106082e016a0b00204001fa0f107403401600ad03872832415a0a90530220051d00e505802b41520a604400a3f41c20c105c02c015a040fd07083601aa0d006082800c1c20c904c825812808800c7f033810007f03b01b80ae050027811807c00efe06702000fe07603701780a004f02300f801d7107c02000f20760340160071700b505682a414c0880145c02d41600ad0548298110028,0x1a7019ff199b193718a0180917a5174116d0167a161615a5154f152014c9145813f4139d134612e2127f120e1177112b10d410300fda0f430ee00e490d700cd90c5b0c050baf0b180aa70a4409e0098a095b08ea089407fd07b4072906ed0696062505cf0586052304cd0477041303bd035a030402a1024b01b4011d00b900630000) else (0x8003841bc0dc06c0182000f107703a01a00b003c81a4093e20e106f0360182060dd06a81840bb1808a035416a09802c015007003400c80580240080025e01f008003f81e40d005702480e3401820af04f8230111920c6057829812c08700352019006802c014009e049003ff83e41820be05802a4140040f804c02000f206802c015c07003701000640114e06701dc0dc057028013c02e00e97043806402f928c420ba01d55413008402c011007002400c8050010005b003800fe07103081600ae0500107003500fa07903081600aa0500220080029d00e106a83401920880428123541780b805a82c8148034f907883b01c20d005802a40e10007f83841b80d004f818230098030815c07003700c8023fc1fa0f9074035c1aa0789a02d00fa07901e00d405202400a7403081700b005482981480a2049022ae20c803401600a00490230023541920a404a0230110085bc03e010007903401600aa035014dc01e008003881ac0d00500186102a41440920450226e00f003f81c40d806802800c3f41f20c105c02c015a0a00207e03c01c80cc05e02c015a0a404601b0059b00d505c02801320880428062df164c13c09c0108066000fd06082e01600ad0500102d010807402200f007002400a00300125c0ae03d81ac07c02f010ff03e81ec0cc064021008803c01c009002b901a80cc06402d010807402200f007002400ae8073830416e0b00548220051820b103800a3c41dc0e80708304160070f607703a01ce0d7054821c0cdfe0f107703a01c20b00384001fe0f3077036c1ae07eed07402f81600af05682a414c08701700a3fc1fa0f107703401600ad03850018008002080f8078038da06082f416a09e049022bf41c20c105f02e015a0a0bf03c41de0df05782000fe07602f00fbfc1e20e106c035c140060e806c035c19e0c904401231815e0a904b023410e006da06082e81420920457f83c41d80e806802c00f2069014c6013006102a80e006a01900453819c06e02f015c0a004f024803a520c803401600a00490230022f20fc04001f40e806c02e00f2f00ff07b835c10007903401600717904c016007002000c80580117c07e02000fa07403601840aa03c,0x18f818ae183d17f417c5171316a216591603159f153c14a51434140513d3134812d7124d11ea1194113110da107610200faf0f320ece0e780e070da30d5a0cf60c930c090ba60b5a0af60a7a0a23099a090408a10872081c07b90763070c0682061f05c80572051c049e044803f2039c035302e3027f020e01aa014600d500710000)))) else (if page < 27 then (if page < 25 then (if page < 24 then (0xbf05d1b4857db003800fe079030815c0a0020ff07e83841b60d00500183fc1c20dc06783040c1d80c105a82c015a0a904600b2ac0d603b01780b005702300dc0334902800c004000e00600233819006e03401780b0050027812408c00e0044001f80c105c02d01600ac050027008003ce106b82f816e0a004f823803dae0be05c02dc1640a601b7b01f80ee072033015808403601100480140060024001e20c105b82bc15206902000a28a04201100480140060027883241700a905300a2000c105c02dc1600a002000ffb81da0be05e82c015e0ad04700bbfc1e20c105b8264081f808003e81d00e206e03601a00b805001e00c3d81820b805b82bc15209601b5e01f008003e81e40d005801a8067fc1f20f4074030416e078f406082e016a0ad0548250069fa0f405c02d415a0a904a00d2e00f003f81f40e206c02800be300e406a0330190098042016008803800d0050012500b705782a014e06802080c00520190044a016e0af054029c0d003801800a4011cc0ae054029c14408601780a7fc1dc0b705802bc15208e0177f83e41820b805b82c01400408003e41d00d806082e016e0b005382800f0040ff07c83a01c20d805c02dc0f10007f83f41820b005782b41400409483380dc05e028013c08c00e9402a00d003801a80b4052008ff07e83c41d00b005782b40e1da0d005802b414a0a00470223b41d00bd05c02c015a0a904400a3fc1fa0da06082e01600a004e0248114040fc05a02000fa07403601700780350190090029fe0cf05f02c015e0a604700baac0d603b01840b0057027812402d7007801f40e2068030814005bac0b603b01780b005702300f8070037013005a5c0ae03f81c406e02f013003b5819007603401780b0057028012408c0160044001820b505802b41520a00207f83c41d00e105802bc0e1820be05c02d41600ad0500102f00f803e81e40ec06802c00e2000da06082f81700b5058028013c0920454001fe0fd07b03c41dc0e805f02f416007e0384b815c07102780f805e026ec05e02c015a08c03580bc05802b8003f41e80f106e030415a07cff07e83c41dc0e805802b40e1dc0de067832818c04e8003681820be05c02d414009e0490228081d00d806483181880489402a00d003801b80bc052008d4066032010806e035019808802400a0030013681820bf057827012408a,0x1ac01aa81a901a2c19d6198d192a18b9186217cb174016dd168715e31572151b14d2146e13fe13b5131e12bb124a11f41191112e10ca10260f9b0f1d0eba0e570df40d5c0cf90c880c240bc00b5d0afa0a8a0a000969090608950831079a0736069f063b05e50582051e049303fb03a4033402d0026d02240199015000ec00560000) else (0x15f03901a80cc064021008aba07203501980c804201152c0e406a0330190084022a281c80d406603201080452503901a80cc064021008ac00e005a02000e806202e01600a003c01c009002abe05a01d007803801200552c0b403a00f007002400a8c026010805802200e004801a00a0030012da0420110048014006002574084022009002800c004938108044012005001800925021008802400a0030012c209e02f00f804001f00b003a3209e02f00f804001f00b003a180a004601800980400160070030010007b0814006002000700300117902800c004000e006002232050018008001c00c00455c10c046013005801c008003dc410c046013005801c008003d2410c046013005801c008003cb410c046013005801c008003cbc10c046013005801c008003ca410c046013005801c008003d8410c046013005801c008003d3c10c046013005801c008003cdc10c046013005801c008003de410c046013005801c008003c6410c046013005801c008003dc41080440120050018008002d241080440120050018008002cd41080440120050018008002cbc1080440120050018008002ca41080440120050018008002d3c1080440120050018008002c641080440120050018008002d7c049022802400ab24569049004ab4022810800a0025680450218014006e860f203970307503981c806a0330193a11c5c1d40e6035019ae8169414409e011007af416fc144022bcc5bd051008ae8169c144022b785a704f007ade164c13801cb4c57d04e00733b1934184042ce864b061010b26188c17403ad8e0da02d69e33a83300999dc19804cddc6c7d8c69fc98625c94623c445fbc405f9c205e9,0x133512de1287123011d9118210de108710300fa60f4f0ef80ea10e4a0de60d820cf80ca10c4a0bf30b8f0b2b0ac70a6309ff099b093708d3086f080b07a7074306df067b061705b3054f04eb04ac047a043b03fc03d7037e033202e602b402820250021e01ec01ba01880156012400ff00cd00a80090007800600048003000180000)) else (if page < 26 then (0x23009802c015c06e03500c8053f41c20d806803041700b004902280c00408c02600b005501c00d4032016be03f010007d03d01d00e203c016e602b00fa0710368133f01f00e406a02f01700b505202500e8034ce05f829c11e08a0435e01f008003c81a00aa03500cde01f008003c81d80e806800cde01f008003f81e40d00570148066f00f804001f40f207603400d40537807c02000fa07903401540520199a02d00fa07901e00d405a02900a7e03e01c80d405e02e016e0b505202500f2034e106d83601ae0d506802800c12c05601f40e203c01800b404800ca703380fe06e02b814009e0460075581ac07f02c015c0a404600b7e83841820b705802b40812805401a007003701800a400ff40e406a03301900b404201e80d404401e009002af00f804001f40f206802a80e0033e80da06082e016a0a404f025012408a01a7083741aa0c105f82bc12408ad706482e0140099044021c031ae0c905782a4132087b805a82c01520a60440214051fa0f407603a81cc0e406e036c1840bc05101f3a01a00c105f82c01520a6047022010a028b803c010007f03881a00a002fbc82600b003800c80580291804c016007001900b0052f00f804001fc0f206802b80e0033ae0c605b829811c088043801abc0d706781800be05a02b013803dae0c6053027c1100870037e83d01b60d806b8354188054ee06082dc1600af054823805d3605b01fc0ec03801b80bc052016c985a705d028813c03a011007bf41820be05c02c0140040d805c02dc140099044021c0310006082f016e0b005001032418c0af054825810f920c205102481140898003041700b505802bc15a0a904401000580288003041780b805802bc15a0a7052023008002cc105a82b41520a604400a3541920b50520230110085bc03e010007f03c81a00b003700cc001c20de06e035c132060f804c02000f206802c015408203500c8022f00f804001e40d005802a810406b0007e83e41d00d505c02640f1fa0e106e82e813c0920454001fe0f907703781ae0be03f538210050027f505a81e40eb0106082040f3e20e9034fe83b40db8103901a80cc064021008ada07203501980c80420115a40e406a0330190084022,0x191618b2182817c41753170a1680163715d3156f14fe148d141c13ab131412b1124011cf116b111510b1100e0f9d0f130eb00e4d0e040da10d0a0c800c1c0bc50b6e0afd0a9a0a2909d30970090d089c083607e0077d072606dd069405fc0564050e04b8044703f0036602f50291023b01d701a8017901490127010500ae00570000) else (0x31015a0a904a0230110085db02100e804401e00e00480140060025f81fc08003f81f40ec06e01d80be320fe04001fc0ec06e02f00fa300d606a033016c0b404c01300331806602d013005702a813006e019bc82a00d003801a80b4052008d006482c015a0a00470216d815007f03b01a007003701780a402c0088c026012e05801c00dc032014ae05401fc0dc06801c00dc06002f01480380111907c01e40ec06802a80d4033c20d8068030417a0b9056824811e08a03053819c07f02f014009e046017f0837c19e0ba04e0248115c20df03f817c0ad7e07f03bc10007f03b017806e02fbf03f810007f03b017809e037017dc01e007f03c81c40d004f0187e03c01da0e4066032c0d95406a01e40e805c02a811006a0199a02d00f207402a80f006a02400cde410c04601b809803200e004001f480e405a02b014c08403a00f007002400af804c02000f206802b80dc0400190045e01f008003f81f40f206801b80d74019e0b00578280118088b803c010007d03881a00a002dbc03e00fa07903881a00aa03800ce803301820b805b82d41600af050022010e040b805b82c01520a4044021c0517807c01f40f207603881a00b0055bc03e010007d03c81a00aa03700cde01f008003c81a00ae03700cc001c20dc06d83601ae060bc03e017208003c81d80d005501af083601aa0d006082fc1720af0438182f00f805c82000fe079034015c0331804c01600aa035014806402d7807c01e40ec06802a80d4033f00f007483901920c6057825810e068da066030417a09e04902341140840066602f414a08d0450210019fc0df06d035811e08702f7703841ae0d0067831811c04e9602b00e206c01e00d405a0290067703681820b00578298138092047022805d820be05c02c015e0ad053028011c08d02000bbf01ba0d4066032c13805ca703380fe06e02b814009e046017df82580fe06082e016e0b505802b014008003f81f40ec07503701b00800300168090019f00f007483981900c50347083541820b504e8233401600af0500230110087c44593051027004401cfd070830416e0b50580103841b40d806b83401820bd05c82b412408a03072035019808402d0148094044012005001a000fd07083781b00d50305e01f00b903f81f40f207603400d6f00f803f81f40f206802b8157f41c20d506803241820a003046013005702a80dc06a0198003841b80db068033c140060,0x1b7a1b241aa71a3619d2196118f0188c183617ac174816b1164d15c3155f150914cd145c13eb1387133112c0124f11de115410d7106610100fac0f3b0ea40e410dd00d5f0cfb0ca40c330bb60b450ae10a7d0a000983092d08d708740803077906e2068c061b050104ab0462040c03c0036a02d3024a01f30182011e00bb00640000))) else (if page < 29 then (if page < 28 then (0x26c0b603b015c07c03801b80bc00fe20e707083041700a904401c00510007e83c41d80e406e03401840bc05802880f80708083f81e00c206081fc0d00600280120080019cf06482c015e0a00460222020fe07803081820a803f81a00c00500240100033930b260ba051027807402200f4b815c06e01f00c005e029003ca015006801a80c0052019002e4c2be85c41fc0ba057028813c09c04001fc0fa06e02b814007c030017808803200e0060023f81e00e106103040fe068030014009004000cff03c01c20c206082a00fe068030014009004000cdf81fc07f03e81d80dc05e01f4001f20d805f02f41700b705a82580fe07702b80dbe41c20c105b82bc0810006082dc16a0ad0500102000fd07083741820b705a8248114040aa03500ee07402e01600ae05500b8053b817c0bd05d82c015e08e0174001fc0e106c032418a0c105c82bc15a08804281800bc0400166602f817a0b0057829813808e046822810802e0065bc2c982700b75406a01f40b805802a811006a019e106e83500fa05d8003e41d00d805c01fc0ee057f907a83a81cc0e406102d41452805401a006e030014806400f5a011400a00300133016c0ae02600a404f0007e83841b80d806b83041700920450180081fc0f0070830818208003f81a00c005602801200800198003841b00d706803141820b905802bc1100870300102b815007f03701a006e03001780a403200ed006702c015c0ad0500278114088043021401d2805401a006e02f0148066000dd06d03041700af05002481140408003041700b705782800810007083601ae0cf0500182000dd06d03041700b7058028010a040fe07c03c01840680300140090040fe07c03c0184068030014009004000ce4c2c982e814409e04e008803d2e05701fc0dc03b01800bc05a00ec9459305d0288138022fd06e02d414009d042d3819c06e02f014009e027003dc01e007103581a00a003001780b7e01e008003e81e40ec071034014006a02d014c001fa0c105f02dc16a0a00205f81fc08003f81f40ec06e02f010805e02200e00480140060027c03c00fe07903881a00ae05001780a4033fc0f8078030818206803001580a00480204a015006801a80b4052019fe07c03c01840b003401800a00480205f81fc08003f81e40e205e01b80befc0fe04001fc0ec07102f00dc05ff00f004001f40f207103401540a00380168066680b405682a414a07903a015407803500cc600f205802b80dc06201900a6a832415a0a904a022010bb80bc05a828013a085d406082f415a09804a8248029a80c105e82d015a09804a82480295606b01d80bc05802b813c032007,0x1dfa1d891d191c741bdc1b861ae11a7b1a1719b3188a17f3174f16eb164615fd15a6152814aa1447137b12d712a5123411f81194113110cd108e10450fad0efc0e4a0dc00d290cd20c540bfd0ba60b280ab80a3b09d50964091808cf086b07fa076306ff063305a9051f04c8044b03da036902d2024701e3018d014400e100710000) else (0xb240e406a033018a0c204902280aa012005001b901a80cc06283080aa005f006401f40e206e0340160092046010dc01e007d03881b80d00500185e01f007f03c81d80e206802c00e3681980c105e827812408a03e0133841980c105b82c015a07c02601029c0ce06601c40bc04c02300bc043d00d806803301920b805802a414a0a204902200980480145f82e010107f03c01c20cc06081d80bc04f02600c003c01cb803c00fe079038813c060029ce05b01fc0ec05e028013c08c03801b80bc05201680037c1ba0c105c02c01400920450103841be0cc02f815c0995a01140550248114014006a4033019006802c014009804600478833013207903b815c0980408c03841b20cc02c0130070035010006400fc20d906602640ac04c8c03841b20d50660160098038010006400ff00e1068833010007402c0140098038003f4033016008804281e409803900cec83441980c905b026010004c00b001fa01980b8058022009802f013801fa01980b8058029811004c01458410c05702300dc05200e003e4a2c9828804401de806082e01520a404400a3c41920b80548290110028d405a01f40f2075a403200d0058028012402a005a403200d005802b81400920078003ec1c20db06802800c1dc0db068033c18c08e02770307303900e406a0330192f80fc04001fc0fa07303600f006bfe0fb07303901b60c205156809402a011406801c00dc06a030014802bfc1ee0ea072030816e0a2ff07e83841be0d006082f412408a0307f83f41c20df06e82e812408a8003e41b40c105e02dc14009c04902280810006d03041780af050027012408a0205c01e008003f81c40d804f0186802c014e0a0046021fb81bc0d7068033c10e04ee005402000f206803081780a003801800a404c019ff07c83dc1d40e4061028b80130080030815c09e03801b8064011f20f406082d415a0a404a00d3fc1dc0d105b82bc10e02e8003e01820bc05a02c01500a004c01000719d0bce0c20217c03c010007f03c81d00e206c02c015c0a003801800bec00e004001f40f206102a8140041700b0054829811007103480e7a01a00c906202200c205900cec72df164c17609c00e7302d815c0a7051023c06e02fff07883a019e0c10386b033013004c01b805f401980c205802b014e0a2050027012408a0440213e01e008003f81e40ec07103401600a0038017ed03581a80d306102480ae055,0x1b581abe1a6819eb1987191618a6183617c51707164815e4154014c21479142013af134c12c1127811ed116310f3107610060fa30f3f0f000eaa0e540e180db40d500cf90ca30c4a0bd90b830af60aa00a2309c0093508b70853080a07b4071006ba063d05da058404f904c7041603a5034202df0293023001e7019e00fa00630000)) else (if page < 30 then (0x6603141440920468218099f20e106c03401820a905002481140600204001c20d806803041700b005002481140600206c033016a0580270130042019f807803681ac0cf06602d413c08003f81f40b004c014808403300078837c1b00d006783301600790348130053d00d8068032418c0c20510248114048ad00f8054026011408003f81e40d005802b80e006e029010806402c00aad012808c02a013008a034016007003701800a40320160050022e014807803781a00cf06602c014008e04001fc0d005802b814009c04c02480b0042008f8078033c1980b805a82c011e08003f81d80b005002600e0051ba0d8067833016e0b502c0130042019d0067833016e0b505802bc14004c02000a3e01e00cc03f815c0a004c01780a4033fe0e106c033c1820a00306c035c19805802600840337907803841ae0d0066032010007f03401600a004c02480c0011700a403c01c20d7068033019008003f81a00b00500260124060008b803c01bc0d0066031810007f0340138098021ee06f034019e0c6057813a020f006601a00b004f02600dc042019b260cc04f027409802100ced033017a0a804f02700fa071034013006e03501080675019804c024811400b0007803681980bf05e02a014009c03c814009804001bca01fa0dd06d033015006802600dc042019f607083781980c105b81c40de04f0264001fe0c105b82a4140040ff07e83d81c20de06e83041600a004902280fc0408003fc1b00d7066030415207103481300935a019008a03401600aa04901a80b4042014005001ab4052019008a03401600aa0500248028010006a403200d005802a8140092008002d6809402a011406801c00c005e02d01480280110007c83c01ba0da06602b81580a804f01fc0dc04c01a808403364c1b40cc04f0130042019b7a0da06602e814404c0115e706d033017404cf907883601ae0d00660130090047bf811006a029010806400bd00d806b834019804c024011fa419806902600a6000d006602c01580a803f81f40de04f02600f0070024010d6808c026011405801c00d4032016005001ab4022806a01900a802800d0007403401980b003f81bc09e04cfe06a03380fe07903b01b80bc05c02d81600aa04f01f00d4042019fe07c037c10007f03c81d00b004f01c00dc05ff80ed075033018a0ac0364a01980a8034013007003701780225010006d03601ae0d006602e416e0b005001a00c004c02000e0011fc0f003f81f40ec071034017809e03e0186602640b004c0108066000ff07b03b81bc0c105781fbf01c20dd06d035019809c03edc01e00e106b834019808003f81a00a004c02380c2000f806e03581a00cf06602e011005702601240420190034001fc0df06d03581a00cc05c02c014009e044017809804000f001b841a20cc02b813008f980c9063815c098047b780d0062830415e09c049022811001e00e0048014004fe074833016204c024008403388c1b40cc05d0133f41c80dd06803301920c5060828013c0600260078038006,0x223b21e5215b20c320601f951efd1e801d981cca1bb01ae51a6819de1961190b18b517e917101678162215a4154b149a1451139f131412971240119c1111106a0fd00f5f0ec50df90da00d470d080c980c410bde0ba20ae30a5609fd098c08b4081d07c70756067d05f305aa054604e3043e037f02a6025d0214016000fd00be0000) else (0x10007883b81a00cc05b02c015c0a904301fc0ec05702600e006e016007002000fb00cc047016009c04c01400840330007f03e01e20e106d03601ac0d006783301820bb05b02d01600a004e026011c07f03c81d80c005e02d81600ae04c02000e006a01900b780360198058027013005002100cff03e01c20df06b033c1980b005002700e205802601000700350170078038016de06d03581980be05d02d814009c04c023809801e00e0013601a00cc05c02c011a07903881a4098028,0x5dd04dd046d02b702470148008a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1927 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10758 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x10002400000011000004142000000004080400000008010000180000000404180
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10759 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10759 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10759 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10759 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10759 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10759 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10759 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10759 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10759 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10759 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10759 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10759 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10759 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10759 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10759 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10759 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10759 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10759 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10759 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10759 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10759 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10759 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10759 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10759 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10759 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10759 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10759 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10759 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10759 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10759 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 7, refAt (1920+i.val)<10759 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1927) : refAt i<10759 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_15 : i<960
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
  · by_cases he15_23 : i<1472
    · by_cases he15_19 : i<1216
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
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
      · by_cases he19_21 : i<1344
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
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
    · by_cases he23_27 : i<1728
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10759, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1927) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10759, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1927
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ed8170809dc1bf2031300b1829b20283084b077082274121e089f04868224411c608e9044a821fc10f6088504f283b8c114e027701f68221c168a09d5077e8228c06a605db029583bec19fa07d303e782294114202e106d0803ec111e0ee707748222c0d6e067d03378178c163a09a302cd83c0402820e9886d0c22841146087f043d82254110a088705a28239411c608e907758268c1e020a85854280c4a109308a304878227c121a089104858242411c6010104244176e11d2090f048682244113e0ee3045383b84113a087b043f8279407da0887077e8228c06a609d5044a82214168a084b013b83a5c1216090904728238c10f2087d061a8224c1106088d0080821240d6606b1077d819f40cde05db02f18148c1346088f04dc8381c18360d63060f8308c11560c0506038305c18220c0b060983c24114e089d045180d4c13ca08a1020183c141c0602b50158836460b9e08968424c228c0fa607c703e782294066a037f01fb80e6c1cd903ed84748243c121a0891044f83b8c114e0ee1044e8239407da088b06c882234109207cd03e783b921b230e970770823a4121e090d04488227c1dc608a701f68212c111602f306b9827941dd206b70358819f40cde07d303e381f340f9e0ef70452435ce1116089d04718235c111e0e0701b3803e41ae508498425823a4121e090d04488227c1dc608a701f68222c05e60ee1044e83a5c11c608d7007f82124111e0e0701b3835ce02760cb38029832cc174700f3005142126121e089f0474827940d66066f033e81ac407da090d044883b8c114e087f043d821241dfa0525075d83bea109308e904878227c13ca06b1035980fb41116090d044883b8c114e0ee1044e8239410fe087b045183b9413ae0efb077a835ca07db08e90487824341122089f07718229c13ca0ee1043f821ec10fa09d101f6822840f9e0b7b037c81ac41df6067d033781c6c1d720ead061982124111a085f06f1835ca10bf088d04868224413a2090f044f82794114207cf037c81c6c095a010b044e83a5c111e0541070383aa21093087f043e8243c113e090d044880fb411420b7b0337819f41d720c3304e8827940f9e06f9038d83ab410f608e9077d812b4021606b107718229c1dc2089d074b821e41dd2052d02868223c11460e2b0703819a41de203fb045240fb6121a089104e88243c113e09e50425823a407da084904468217c16f606b3035b83b5c1dd2088e842fc2124111a08e904878227c13ca090d04488274407da0ee304538212c05c20ee1044e809dc1d2e08e3043f821ec0cfa066f05d182c741146035300848100c06f603f701cd80f7c14a60573042ec1f3c0b29084984748243c113e09e504868224413a203ed07718229c109602e104c683b84113a0e9704728225410fe087d007f821740cfa066f075c830cc174608a3042480d4c08060db101bd8217c1a47038701c883c4a1747090f044f819bc0cfa09e504868224411d2087f043d81f341b2206b10296836e210bb090f044f82434112208e50471823a416f606b303e981f1c0f9a031304528228c07360bd48425c3b84113a090f044f82434112208e5046f823a4112a089904f283b8c114e0ef9044683c1c01fe084b05bd81acc114207d303e381f34114a08a3077280d4c0566037b0445836bc1b42039101cd82744131a0eec8425c3be4111a0f07007f823a4121e090d04488227c11320ee30453827941dc2089d04728225410fe087b043e822140cfa066f075c830cc174609d104c683bfc11460353078880fb40806037b01c380e441e260b4504d1821241b6207cf037c8212c0d620db904dc812a41a450849844e803fc10fe087d04878227c0cde067d075c830cc114608a701a98100c06f6038501c882794121a089104e882634070e0f130474821ec112a088505a28268c1e2a039b074b8242c121208e50471821e410ba0849018980b94196a088f0703833fc1e0a000304bf830c21e2b0e9704728237c10f60879044b8064c1c82016b06178372416260003000e833021e2700ff04728238c11d2087b043c8365c14c608890618837241ae20e41044b43c461dfe08a3048682244174609d104878227c1132066f077c822341e0e00ff047483b8c114e09e5074b821fc10f608a103e781be41dea06b106dc81c6c1ae60f0b8256815021dff0ba3043f821f4121e089f044c819bc0cfa0eb9061983c1c1df2088d04f283b84113a0e9704868224411d2087b077e8378c111e0e0706c883aa61142090f044f8243411220de3044781f3413a200ff04f283a5c11ca08e3043d821e40df2071b075681b241c6a089700428067c1c820ea886c8c243c113e090d04488378c111e08e904f281f340d62087b043f83bf413a2087d075c830cc111a00ff0471821e407da0e350042835dc151a0667045283b4c1c5503ed844a821fc10f60885075680adc112e0ca702e7837dc0b9a05a9077f40c2e111e08a706b7832cc1d5a03ed038d80c2c1b210ba384878227c1132066f033e83be4111a0f07007f823a4121a089107718229c13ca0ee1044e83a5c11c608d7046f821fc10f6088b078581f341dfa06b1075d83bec0a4a088f070380d9c00a6013b06b7832cc1d5a00f305d18028c11420f0f837d81c6a1d77090d04488243c113e07cd04458275c13a608a1017183aea1e17088b077c822341e0e00ff04748243c121a0891044f822641dc608a704f283b84113a0e970472821fc10f608a3077280d4c0f9e09d7035883bd41df60d7304478381c1116088f009d8014c11c608d70659803cc1e160f0d837d8028a1ae708a304878227c0cde067d007f82434112208df0474821fc10f605230655826ec15de0d6304528151407f60bd506b9822221e17088b0447832cc0a8200f3025682e8c0e350f07877c8223411d2090f048682244113e089907718229c13ca0ee1044e83a5c11ae08df043f821ec10fa08790443827541dfa08a301a9804041e0e07cf05bd83bec0cfa066f029183ae4111e0c33070383c2c130e098d02ef83c34185d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1c900c980adc056202b904438228c0a6a059303b681dbc09620dcf03d2828cc14460bbf03ab40fb610960ee1044e809dc0282090f044f82434112208e504718235c112a087f043d822140fa607cd03e081f3c114608a101a982124111a03ed015980ad405620887044b82d1413aa052b0724827a40bb7087f043d82254110a088705a2839bc112d) (ReplayFast.packedGroup 1 0x511c21ec110a0ea503d28212602c6017507798225a0f4b08e5046b81d5e041e06b78110806da0bc7089d013b82244133a09a104f4827b41d160897045080b84036e))))
def a0 : List (Nat × Nat) := [(160,0x36019e0cc02c0130042019), (389,0x10007f03c41dc0d006602d81600a803b017809803801780a402c008), (502,0x80836019807f02c0130042019), (749,0x1d00d806803301700b00528130090028), (753,0x8003841b00d606883381980a003f81600a004f026010001c008), (859,0xab83380dc05e028013c08c00e), (939,0x6b03380ec06e02f01600ae050027811802c00e), (978,0x35819c07603701780b00570278118042016), (1060,0x7403601a00cc061028812408a02b813c098047), (1061,0x3601980580270130042019), (1070,0x7883841820be05e02c0140040), (1071,0xad00d606783301720b605a02bc0e005802600a4042019), (1297,0x4001d00d806b034019c0cc06102c012407f03b01780b00570278130042016), (1346,0x7c03c010007903b01c40dc06802c0140070030), (1489,0x9b82b80dc03e01800bc04c00e), (1625,0xb605701fc0ec06e01f00e006e03001780a402c00e), (1681,0x15a02f20d006602c015008e03401600ae04c01a80a4042019), (1721,0x3581980b605702600fe06e02600a4042019), (1736,0x7403601a00cc0630220098048), (1885,0xf906e83681980b105702a013c07f02600d4042019), (1925,0x7c03a41720b605a0260070029), (1926,0x25c0f1077833c15c03e01800bc04c00e), (1927,0x8003c41d00d006782c00e006f), (1929,0x2b405202500d006602c015008e03401600ae04c01a80a4042019)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a7047482434112207c1068481acc0ce206b1051f8228410960ee1074b8237c10fe087b01b5814740ae20a9f04478222c0cce00fd0173813bc063a031f06bb814ac1d3904ef84728238c1cf1036b843f821f4121e089f002b8229c11d2090d044881f041a1206b3033881a041d720c33042583b84113a02790358828fc11420141074b8235c11be087b043c816540a1a09bb0446826c4024e054504ed82774111202cb069280ba405ce07b50445813bc0a1e04eb0447826141c0e036b0769830bc09160173062c836021a4b08e504718235c11b60317019480c84036e009300b9801241b910d09851f82284121a089104878227c00ae08a703e08050410960ee1044e8239411ae08df046d823a410fe087b04c9827a41d16089700c980724034203270684809e40d0206710738806dc111602e902b8813ac0b2a09db028682bbc1362088d04528154c0ab608890165835241a4a040f044382db411450d0984878227c1dc2089d07458239411be09e9044b8064c033a0993051f82284121a0891002b8229c0f82084b074b8242c121208e905bf82e84114a0e7b017480b9c111605710275816540f5e04e903d88276c0a1a09bb0287827d4111a088f0781833f600060cfe85d0c24341122090f044f8229c0f8209090474821fc10f606650763819a40cc20a9f02ca8143415de0d770288811aa147f08a1048682244121e089f002b8229c0f820141042583b84113a08e5046b8237c11d2087f043d8288c1df60593056e827a41d16057502b88225c111601930173807241cf601b704528399419260b7e8511c2284121a089104878227c0f8208e50471823a410fe087b04d08275413a209d3035981ac4110e088b0444827bc0d0202e701f68229405960317018f8365c1b76088d044782c740ad6059681f6c27bc0f820669071880886153e059680e8c238c11be0ebc802bc050410960ee1044e8243c113e090d04488239411c608d7046f823a410fe087b01f68178c03a20221051182284080602b505298015c07360d35067683bec13aa08868511c288c044208e9046f8235c11ca090d04878227c1dc2084b00a080fb40bc608910471821fc10f609d7064483bec1742088b051f814ac0a3e088706df8223a147f0ba104458074410f6087f047482434121e0891044f8237c11ae08e507708212c028203ed02f18275c1df6010d067e8088419120a23044e80d4c0d6206b3013b83a5c121608e304418221411260895060783064181208ad06008309410fa08790446828fc07ee038701c980e5c036e0d8100b18225c0d9a088702a08298c1c320d9706e4826ec11120c33066d82cec114a068101fd83672174301d1043d821fc11d2090d048782244113e08df046b823941dc2084b00a080fb40bc609d7077d8043404420c89051181ac40d6609ef044e809dc121609090471822541106087d043c822141092050d04dd82234147e038701c9806dc02c60175044b8329c0d9a05d304438298c1b2e0e8704448308c0a8a0eb4851fc074410f6087f047482434121e0891044f8237c11ae08e507708212c028203ed02f18275c1df6010d067e808841912089d01a982e641a6208a505568226a1447022107708227403a20353047480fb4121e089f046f8235c11ca090d0425805040bc606b10359827bc04ee0e9704488238c10fe087b017080bd405de02f304508222c13ae0c8906dc833f40e3a010d0424814340b02078f04468229407f60d09019a80e1c072e0d8105118058c112e06cd04438150415f20d97024b822241ace04e88511c22341912088b044e8224c1106087d043c81e34110e0541057c8298c041e049706348381c00d50849871581654134a07ab83d581a620f1b0c89044e8148c0d9a088f044b8381c1741022184748237c11ae08e504868243c113e0ee104258050407da05e304488088405c20ea504eb8228204430ee1044e8212c11d208df046b82394121a090f044f8050407da05e303d48074406a606b10359827bc04ee0e970448821fc10f607a507038223c0f1a02210443827540a460efa83c6c3b84113a084b00a0809dc03a2035304748237c11ae08e504868243c113e03ed02f181ea40f4a002700db80e4c1d2e090b04848015c1cee078c83d4c225410fe087b0442821220f1b089d01a9823a4113e08df046b823940bc606b10359827bc04ee0891044a821fc10f60893043e821e4114209d7077d8288c1d4a071b038c8381c0f520a250447817641956051f03c782234114a03fb068480fdc07260a3f00dc40886113a0353013b8224411b608e9044a821fc10f60885015980aec1142089704eb8292c194e05cf051183a940e360a2500ba8381c0f520a1f0383816e4111e069904b4832ac134a0b73010bc132c084d01d1847480fb4121e089f046f8235c11ca090d07708212c028205e3035881acc13de089d013b83a5c1122087f043d8228c1dfa0887067e8266c13ae09d1045080b841ae6052500e881a64134a0e2d002b83ab4056e076d044b81e340b9a08a5030483a4a00af087f043d823a407da090f044f8237c11ae08e5048683b841096014102f181ac40d6609ef074b822441dfa0887067e8274413ae08a10170835cc113a02770292807440d3209a5071682714137e09d304448222c11c6089504498220c10fa087906df837ac02c60d1d002b8070c1bca0d97044640746121a089104e8827bc121e089f0474821fc10f607ab03408165c1d760b1d04464015e05c2027704858242411ca08e3046b8237c0f4a0d1d001380054038601c5011080ca400fa007b06d58085c1b460057001f82cdc03a20d0c867ec21ec10fe08e904868243c1122089f046f8235c11ca0ee104258050407da05e3077e8221c0d6206b3044e809dc1d2e0efb0292814b4111e088d070380d9c14460ead067e8058c041e07a5010f80b84032606c90450433f6110e0ead04f78243c113e090d04488239411d20895043f821ec112e06c90450837a40f56068102ca82bbc13760ed304524288e113a0277044a821fc1445) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x89d04858242411d2087f043d821f410f20a3f007e82684133609d504e88274c0d6606b104438222c111202790340819c4021602e7075c830cc03a201c3018f839c409de016300ba805cc0f5208a5044b8174c140a0e80807ec24341122090f044f8015c114e07c10474821fc10f60d09035981ac401fa08a50718829841c5d00fd84878227c00ae) (ReplayFast.packedGroup 0 0x3f61122090f044f8015c114e07c100a08212c1dc2))))
def a1 : List (Nat × Nat) := [(43,0x36019807f02c0130042019), (126,0x1e00d806601c40d00580260100042019), (232,0x15a02500a804501a007002f01680a404200a), (267,0x76833017a09c046822810800c), (272,0x4001fe0da06082f01700a004e0248114040), (502,0xff07e83841be0dd06803041700a004902280c0040), (631,0x5c01e007d03881b80d0021), (966,0x3c41d20d606603041720a904c01d80bc058028013008c008), (980,0x7403601a00cc02b813c098047), (981,0x6f83681ac0ce05f82780fe05e), (1060,0x4001be0da06b03381820bc05802bc14009204501fc0bc040), (1297,0x3fc1e00d806602e01620680278130042019), (1488,0x2300fd06f03741ac0cc05c82c013008e03f0130042019), (1662,0x8c02600b005701b80d4032005)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d703e78242c121208e3046b823a411260883043e821e4111e05410152806b412a2006d015f8029412b60c8080d6c222c11220893043e821e4014600a702bc804d412b605950638826ec1a3e01ac8152c0ccc121208e3046b801cc00ea02a500538355412b60cd68287c222c1122052b028f81434110e088f02ca8014c0af20505857d8028a08a306f504458228c0666010d04eb8103c0e16037f01c280e1c198200070446814ac0a3e0887044782c3c1b7501fb802b8243c113e0613044d8228c021a090d04488275c0f9e09ed074b8239411ae08e9043f821ec17f2066b033482a7c0b2a050d03c78223414ce0723019c8001c05d20cc100e0807c4070a01b700f6807ec07db0d31016080dfa0283089d04868224413ae090f044f81f3c13da08a30474821fc10f6027900a0822941c620cab02ca81414111d0141848683a5c1122090f044f81f3c13da08a3028782234113a027900868275c11d2033500a083b24111e035d010ac083c0f4a0397037b82e6406fe02c1038d4050610fe087d04878227c0d020671075c830cc121a0e97044881f3c13da08a3028782234113a027900868275c00ae08e50474821ec10f2088702a0838640bb2051d009380d4c06be00fd04d88154c111200d500038000c11360dc9031d8225c05760d9700cf82dba01fb088d00938221c121a089104eb8243c113e07cf04f68239411c608d7046f821ec10f2054504ee822240f6a003d006a81bdc0dea000300db8222c1b9201c3004ec015401010057874b8243c113e090d0448823a410fe087b043e821e4110a0ee1044e8212c02820057045381f0401fa09ed04eb82dec0d620efb013c81a040ce203ed075c8229418660215045180434013a07a90287822340a220cab029181474137601270443826c40a8a09d904ee822240a2600d500018008c1b9205d9045b80d7c08a207b5028d81bd40dda049f802e8127a01ab003d019a8238c11be08db067382b0c01aa0a4b01698024a0bb3020f03d280e5c0dee0b99015981c6a0a2708a7044e8381c0a26035d03da81bdc0f490511848683a5c1dc2084b00a08015c114e089104878227c0f8200fd04f682dec10f6087f04748275c1df60215045180274113a07a902878043410fa0681033883ae4186606b101f68229404f2088f070380d74041e07a5010c80e5c0dee0ba105be82e620a1f089d013c8224413ae08e9028f81434111e059507038141606ba057103d381e94111602d1817381c6a013b087b043f823a4121a090f04488227c01fa09d7002b8229c0f8209ed077d808541146010d035880fb4114a0ee1044e83224013a052b028f81434110e088f02ca80d740ae20b99044580336070e0dba804ec03f41912087b043f823a4121a090f04488227c13ae0057045381f0413da0efb010a8228c021a06b101f68229416f6067103408212c1dc2089d013c83a5c11ca08e3046f8236c11260883043e82234066a034306558148c137601270443826c411f2054504ec82224007a0d9701c38027401a60b99004980264019a035d01a680d6412aa02d1005bc2a8c016d0343845182274111e054101ae81b340f1a0163044b4085610fe087d04878227c00ae08a704868224401fa0b7b0340819c41d720c33043d823a413ae07c104f683bec10960ee1044e8239411c608df043c83bf40a4a052d029d8221c111e088d010a83ab40d920e35044b80aa6033e0ae2810ac3b841d2e087b043f823a4121a090f04488227c01fa09d7002b8229c0f8209ed077d81494111e0e070296822341dfa0887029d821f416f60681033883ae41866084b044e809e40d62014104718235c11be087903d4808541aee0cff03338000c153e09b106e4816540a8a08b7002c8313c05430ad704444085611ca08e3046b8021403820e3500db81bdc02170301038d403f6121a089104878227c00ae08a703e08050410960ee1044e83a5c11d2087f043e8228401fa010b04d08275413a206b302888221c111602790340819c405660ead075c8228c0f520c33073880704042a0525029682e82042b014104508212c1dc2089d04878227c11d2090d04488015c114e07c10085826840d66027904e88222c01fa09d5044383ab40f520e7100e0821fc10fa0681033883ae4186602b30451814441d2e087b05de81dbc174207a305c44042e021608a5007e82284121a089104878227c00ae08a703e0823a410fe087b0287808540d66099d04f48225c056e02b901588221c1146053505b6816440eda076f0724826ec14660505050882a7c111a065f01a181ce2042b08e904868243c00ae08a70450803f40a1e010b045282244113e07c100a08212c1dc2089d074b8239411ae0895043f821ec11260883043e821e404f2069f0340819c41cce0eb906198144414c20887015983ab4055202a1045181ea40a4a052d04478381c174201c1010c806dc037a0e71010a8083c05d202db04458258c127e074502b8831ec0f6a01ad0517817621743088d04478225410f6087f04428225c194e089d043c835dc19fe0b5d057fc000c18610a6182888225c1122089f03e08227410fe087b077e83b240a56053703698228c111e088d03d480d74081e03350703828fe041e0a0581cb80dfa0a23089f0448821fc10f602b701588221c1dfa08a28287c2244113e07c105bf81ac413d20897015b80ae4056208870451814d415fe0b6c8085c03f41142090d04488243c113e0057045381f040282084b077083a5c11d2087f043d8042c07da0b7f035881a040ce209e905778225c153202b701588221c0a6a08a281f6c24341122090f044f8015c114e07c10770822741d2e090b04848239411be08e9043f821ec0cca066903308226c153e0baf02ca8151c15de0789071781ecc0d66099304f483a2c08d60ba1044b81444033a0f0301b5c053c032d010b848682244121e089f03e08227411ca08d70474821fc10f609a104ea827440d6606b105468221c1116027901f680acc1d5a02e7045181ea40a4a052d00db807041aed00fd84508243401f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7cf035a8184c113608a300fd8229406660dd100868275c1d2e08e504718235c112a0885037b81ba40dea045105338143c111a00070660802ac01a201c100f880e14037601ed00f482e64039a094900c6806b419560523028e826ec024e088703368339c13ea088903d981b841c6501ad84468222c121e089f045283744113608a30086824341122) (ReplayFast.packedGroup 1 0x2a58660824a4000e0005059b82234116e0c4702958147c110e00590447406b604e60277002b8243c113e08e904f6824341122))))
def a2 : List (Nat × Nat) := [(43,0x1b00cc02c0130042019), (78,0x12805400e006002f0148090010007), (91,0x2c80e406a033019008403a01b00cc044012), (102,0x5e415006801b80bc052019), (106,0x8003c41a00b405802b015007d03c80f007003501680a4042014), (126,0x56807f83d81e20ce06602f817a0bb05a02a00fc07d03c817809e04c02300e0042019), (133,0x8003c41dc0e806802c00de069), (160,0x7f83e01e20e806f835819c0cc05c816009e04c0230084032016), (214,0x7f83e01e20ef074037819c0cc06482e40ec05f02c015c09e04c0230084032016), (253,0xff07e83e01e20e806e83381980b902c015c09e04c0230084032016), (266,0x10007f83e01e20e806b034019c0b003e81e40ec07402f01600ae04f02300e0042016), (336,0x4a01980ac054013007003501800a404c008), (338,0xbc84601980c105c82600f605a02c015409804602100f407002200f00700320160090038014008), (340,0x12906401a00b0057028013c092008), (360,0x10007883b81d00d005801bc09e02f), (417,0xf807883a41ac0cc06082e416c0b404c01780b00500278130070008), (437,0x14806401600aa0500248118010005), (502,0x5e01f007903b01d00e205802a80e006a019), (591,0x7302b81500a70510218052007), (642,0x5b02b80ec06e01f00e006e030017809802c00e), (647,0x8003fc1980b905a82c015c0a003b01b809804001c00c002c00e), (1282,0xab83e010007903b01d00b0038), (1311,0x7c035810007903b01d00bc05802b8118070016), (1407,0x15a011408401a806402a00a)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xec90447804d4014a00a300468021c00c60c2b054882222035b08e5046f8064416de0e6280a0c239411c602b1016c8103c17b100a7844d82434112209d704878227c0f9e09ed0451823a40dea0571038d81c8c0b2602b1016c81e3c021a050d045282234024e0dd101998103c160e0d468035c2434112209d704878227c0f9e09ed002b823a4112a087f043d821f410f20885044e8050400d6016300ba805cc112e0ca7031d81744113600a7044581bd40ae2072302ca8282c02b60e7e8053c015c121e089f044e8050400d60163044b818ec1136017504f68225410f6087f04428329c0ba2017304868224413ae07cf043e821e404f2015b0619837241cfa0a0b0053805c60dea07228053c015c121e089f044e8050400d60163044b818ec1136017504f68225410f6087f04428329c0ba2087900b9821f404f2015b06198372402ba08b50486822440f9e09d7015f8228c1d2e08df0474806b40b26010d028682234000e0339027a8223c1d92088700538080400860b6300f54056e121a089104878227c0f9e09ed04858242411d2088304428224c112a0c0f060c83024115a0c0106128056c0d6a09bb056983074135609ad075b4056e121e089f0340819c41d7100a7802b8243c113e089d00b18225c0c76089b0451822340672000700bf805c402e60e9704858242411ca08e3046b8224c1106087d043c834cc015600d100e0807c4037200a701a6807fc03d601ed00ad8057412720b37052b8045412b600cb0156c24ac014900a7844d83a5c111a0d3301c28086401a200ab045180ce4113a090d04488275c121e089f03e7827b41216090904718235c112a08930441821f410f2021301be824fc039a0a4b01568282c1cfa0b37052b8045412b60d5500378029a09eb005704878227c113a014100358058c112e063b044d8228c121a0891013c81434111a033900038043413da07cf04eb80afc02ea0895043d821fc110a0ca702e8805fc02e60e9704858242411ca08d704498220c10fa0879070380d741a0600d100e080864070a01b9010980dfc06fa093f01608299c14160e7d059b81146022a039580588032a035b089d04868224413ae090f044f8238c11ae058102b5815e4111e0e0701ae803ec035a0214813cc243c113e09ed0486822440f9e09d7015f8015c113a014100358058c112e063b044d805d4112a087b043f82214194e05d100bf805cc11460e9704858242411ca08e3046b823a411260883043e821e415320cab02ca80434111e057102bc8381c06ba050f010a822341aee054100298018c01de01c1010c8297c01d201b901098284c0162093f073e82cda0283089d04868224413ae090f044f81f3c13da08a3002b83a5c11c608d704748225410fe087b044281bcc0cf60bf7070481c8c0c26065d065380504057e0863013c82a641956059504328223c0aea0565070380d741926050f0452835dc1c8a0393820780a96070a037e813cc382410c6089b016c821dc10e606f304eb8219c1376078f03368229413ea0333020780ec40f6203bf02c0821a40ad600a300d68223a02830877044f8224417ee067b03798275c0f9e09ed0445826340ae204eb02ca81ebc0f6209db051581e3c1c7e0a37043a81e0200d7089d04868224413ae090f044f81f3c13da08a3002b83a5c11ca08df0474821fc10f6014100138381c002a088f065583b240ad6088702c98147c111a0279037a81c6c056602a50035818ec0c260897035a8064c1c6203910181c229405a3040f05ea401ae114608e9048682244121e089f03e78223c1d92088704f68275c0dea071b0159815ac0b26051f0446832ac11c608df04498220c10fa0879044d8114406720303016f82be41692049701c3801ac14c60c688152c09e40dea0e9700a08381c111e090d04488243c113e07cf04eb823a40ad60593028f822341d92088706558009c113a09ed002b80a94057e063b0228409e61d2e014107038223c121a089104878227c0f9e09d70474815ac0b26051f044683b24110e0cab044e80054003a00230013827b411460057048582424112a087f043d82214111602a50653818ec11360339015f811440dd206ed01688299c04f206b501c9826ec178a096907138132c1c09027984468243c113e090d04488239411ae087f043d821f410f202790340819c41c6201b7075c82294038e0c3300938031c00860dc881c9c22341136033904478227c13da088304428224c112a0c0f060c83024115a0c010612821fc10f6087d043c81ad41376078f04528049c1ba2066d04d7826b413ea0561056981b840dca0c330719828041b9207b3028d8010c07f604f505d640b46111a08a3044d80ce4110e00230013824341122090f044f81f3c13da08e504718235c11be08e9015980b440d6a03930452815540aba0ac7044440e4e1a8e0dd101ca80e4c03da01fd80fe806da08a308a3044d80ce4121a089104eb8243c113e07cf04f6823a40e360723015980b6405a206b503c782294024e0d4706e88103c160d02d184518243c113e090d04488239411ae087f043d809e41c6201b7045280e4c1a8d02bf837b80b42054b089d044f827b4114608e5046b8237c11d20897032e80aec0c260193035a8072404f201b70738807ea0283089d04868224413ae08a304878227c11c608d704748225410fe087b04428050415d2057102b5815e41116088f01ae803ec042a005300d6809ce168a0886810ac039401e600a305c9807ee0dee0b2680d6c014c00c60e4e80a0c2274121a089104eb8243c113e07cf04f68228c00ae08e900a081ad40c2601fb045283744035a035d01a980d7c111e0cab028e826ec0f660e3f0336406b600ae090f044f823a413da090d044881f3c028206b503098226c1146089d00fd8229406660e97032e8043413ae0215002b8243c113e08e904f682434112207cf035a8184c113608a300fd8229406660dd100868275c1d2e090b04848235c11be08930441821f410f2027300d681c6c0e46040f016c80dfc0792038501d880a940775) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x66d04d7826b4183e0c23045583014180e0c15060b8046418220c0b0606822bc02820b27037481bb400c601b901d980b4c03ff06e50444406e6116208e3046b824bc074603a1049980294034601ad015580a8c026b0e3b0614827f41859006384458225c112208e3046b823a4112a087f043d821e4110a03bf01e0806b4057602ab01518221c168a) (ReplayFast.packedGroup 1 0xc7089103e78275c111602bf04dd8226c112e0893044a8303c1832087b0441821e4110a078f0452837440666))))
def a3 : List (Nat × Nat) := [(49,0x5a72b403fc1e20ed07403841ba0d406803301900bd05701e40b004f026010004201e), (53,0x3fc1f00f107403581980580278130042019), (83,0xff07c03c41d00dd06a033017a0af0260124042019), (154,0x38b9c0c1d40e603901a80cc064), (173,0x2c983fc1e20cc05e8130042019), (184,0x8003fc1e20ec07403401600af), (214,0x15a02900c804501a00b0055027812404200a), (220,0x1c0cad00ea073032015c08a03e81ec0f206e02c015409e04901d80bc04200a), (253,0x3fc1e20e807082c00e006f), (254,0x29c0ce037015c0a6050027811802e00e), (255,0x1e20ed06601b409802c), (266,0xff07883a01c20b605802b80ec04f01f00e006e030017809802c00e), (313,0x6603081440920450224098028), (338,0x8c83e010007903b01d00b0038), (342,0x12e05701b807603301800bc05400e), (351,0x10007f83c41d00d005801bc09e02f), (360,0x17807c01f40f2071034016006a019), (385,0x5e01f80f806601e40e206802c013006a019), (457,0x11907c01f40f207603a01c40b0038), (458,0x13405a01d007803b01c00dc06a014), (552,0x13405e82d00e803b01c00dc06a014)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10d02a0821fc10fa00a7061982424027601cf035a8144c0f1e071903918100c060e04e701bf811ac070a0d6c80e7c21fc10f60895044282d14114608a701aa8275c113e09ed0474821e40cfa067704e1826fc0d0a0899044e8381c13460ea103d28073c02ea01730589830ba0767089f0474818ec0c260627044b81ad40cfa069e80e7c229c06aa09d7044f81f3c13da040301fd81c6c0e3208a5051282694114e089f0474815540f1e06b5033e819dc13860707034f8287c0a39011184418221412160879043e821ec10fe0c3504d28306c18420bff0601826b413560063045382434112209d704878227c0f9e09ed04518015c11d209c502b7815a40aee06b504458223c0c2600fb01aa8226c0a260111053d82a5c0f1e088d038c80ce4080602e301d980dfa0223090f044f823a413da090d044881f3c138a06b5002b8184c0a26089b04518018c114e0569044780d5401f6056f0445826f40aee09c104418221412160879043e821ec10fe0c3504d28306c18420bff0601826b4135609d7074b8029c186608e3046b8236c112a0893018381c6c0e3202f703718321c1112050f04ff8287c0dde0a1d044c814740d3e062f00e7809d418260c0b06088305c16ca0dab0043802bc0346009500d68044409e901cf84448226c1116088304428242c10f2087d043d821fc186a09a5060d8308417fe0c0304d6826ac114e08e3046b8236c112a089303858187c0bee01cf06098302c18220c1705b2836ac010e03eb005780254125203dc8385c2264111e090d04488239400320163073483474110e01c10295835d20d3f0899044e8381c0bb3027702c0c058c0f49051d846d823a4112a087f043d82214112e0ca704d18174412da04268287c243c113e09ed04868224413ae07cf0031815bc0ad20577002b823a4138a06b5030980c1c0e32051303718222c114e071b017b8226c1146088f007d82704110608850485821e410fa087b043f830d4134a0c1b061082ffc180609ad04d583a5c014e0c33046d8143c0a2208970317835ca0a2709ad04d283a4c1149050f84518229c111e035504458275c11c608d7046f8236c11d2050f01fd822940dc6088902888014c05760d6b0051814ac015a0a5104464144611160895043f821ec10f20885044382d1413460427045a825a4198e0dc90033c019c0935050f845180ecc06fe037b019c813d60576088d02958221a0767088b04538238c11ae0895044980fdc071203e501ef80294127a0933060982d9407470c0b06088305a060f089b04518229c111e035504458015c121e089f04858242411ca08e3046b8237c11260883043e821e4080602e30183818bc112e02b1064e80fdc0712039101f28364c014a00a300c8824f41266005f01d0c053c166d0307844580b8c11460403044d8223c06aa00fb074b8243411220d730443814ac111a0d7700adc0ce4054900a784858220c110a00a704d582694135a0e8306894018e121a089104eb8243c113e07cf0474821fc10fa006306198056c014e006b82ba8165200c7090f044f8015c00d60897031782274112a087b043f82214194e08a304868224400c608990704823a417ee09ed03e78275c0de6072300fb82294081e0613044d80ccc1ba2067b04718237c10f203070336827cc149e0b8b04c3826341d120aa906178222c1caa001501d08223c1d920887002a80acc15f103a1846b8237c00be035d018dc311c06fd030784878227c00ae062f044e8225410f6087f04428329c121a089105fb8275c0f9e09ed0451823a410f209b904dd837dc13460a990655816541116098700868223c0af20c2f016cc0d7404f3037f0139c0e341bfd006b802b8243c113e090d04488018c11320bf70309827b40f9e09d7037981c8c1c12067b074b8225410f6006b032e8170c171609f30437828a40bad006b843d821fc11d2090d048782244113e0063044c82fdc13da07cf04eb81bcc0e4601f704528382405b2067b045182254110a0e250554801ac02120273072a407de13ae07cf04f682fe40cd2078f00d7c2a7c0b29006b84878227c00ae062f045180ac40c26089b044c8242c121208e504718237c112a087b0449821f410f20dd1019981e44081e0d4701e480e44073603b101dd8064c063609570494816cc171609f305148175c12860c7100d74018e121a089104eb8243c113e07cf04f68228c00ae0e9704858242411d20893044a8303c18320879043e821ec10fe0c3504418221400d6062f03118189c112e06b5044d8018c15320cab02ca80434111e057502b8815940af20c93044582294057e0dd101998029c18660141070482c9c0dda0279015d8221c168a052b04468001c060e09a304dc8306c183e0c23045583014182a011300588032c01a201f706608355c00260e628183c001c11ae08df02148382c116e0969025983724009e014f05b1807a204f3088b045180434112e0e9704868224411c608d7046f821ec10f201ad00ce80e44033e01a305cc83a74014600e30295833040373000704464050605620d4701c8806b2014f088304428224c112a0c0f060c83024115a0c01061283b541675006384878227c00ae006b03138226c11d209ed0486822440f9e0623035a818bc112e09d704518242c12120893044a8303c18320879043e821ec10fe0c3504418221402b609bb06198306c014e088b015f8018c14ce0723015881ba40dda01ad01c88050403720ae9056e815d4196101b984518243c113e090d0448823a410fe087b0086814341a8e088d0452833c41a62040303a883b1a02830879043d8225c10fe087d00ad830cc114602b100d680694034203910485830d413760c1b04868224413ae090f044f81f3c121208e3046d823a41106088500a08301411560c23060f815d40b26010d02868351c111a08a5000380ce4022a0cf1006581554060e0931004a82222028308f9043c821ec112e02b100d680f041116089504498301c1d060c1703308198c182208a5060580ccc081e0119060680edc037208ae8031c27b400c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7a500ba805cc19520c2e8273c2434112209d704748243c113e07cf0088816540b26050d04468228c1136033900038018c114e03550086827b41d2e0909035a811ac0a26001b03c7833040e320385020180dfa039f090d04488275c11d2090f044f81f3c0222059502c981434111a08a3074b8015c13da006304538223c06aa03b3044d80ce4000e) (ReplayFast.packedGroup 1 0x1cf82c9804340b2a050d074b8150413da0057043f821f4014e0c33043d821e4076601cf04458262409ce067d033b826fc0d0a0899044e819741c0e))))
def a4 : List (Nat × Nat) := [(49,0xff07c03c41d00cc02c0130042019), (51,0x7302d815c0a7051021805e007), (53,0x8003fc1820bc058028013e040), (83,0x5930660130042019), (136,0x1f00f1074033017e09f02c0130042019), (160,0x15a01f00c804501f40f207102c015409e04901c008403200a), (173,0x11907c02000f207602c0154070035), (215,0x4001fe0da06082f01600a004e0248114040), (220,0x1980b402a8130032015), (231,0x4001f00f107403841980c105f02d81600a004f81fc0f207603701800b004c02000dc042019), (251,0x7f83f41e20ed07083741820a004902280c0040), (313,0x17905b01d80ae03e01c00dc05e007), (316,0xf805b02000f207603a01600ae03e01c00dc05e007), (364,0x7c02d810007903a01600ae03e01c00dc05e007), (387,0xfe07c03501980b905b02b80e205802600f8042019), (397,0x1f008604001e40ec07402c011807002600b0038010007), (464,0x2d015409204502100e804401e00e0048014006), (465,0xd8c64b0660308098042), (627,0xf807883a01bc0d4066027c11c05802600dc042019), (648,0x56807403981a00cc06082fc16c0b005702b014009c047013005000c), (649,0x3f01c20dd06a033013e04c), (704,0x35819c07603701780b00570278124042016), (748,0x35819c07f03b01b80b00570278124042016), (847,0x6b033819809803f81d80dc058026012406e021)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8930441821f410f2088b06ae804ec04ee00a301f28227400c20b3303178225c055601ac80e2c018c114e090d04488243c113e07cf04eb827b411320ea50474804540d6a01cf044d804441146090b04848238c11ae0893044a8303c18320879043e821ec10fe0c35044182214195609bb060d8307c184608ab06028301c182e0c11060580574192609b1060a822940cc603fb019980e7c023203b701df807140202010d0446836dc0a96088b06d582222038b08a300318229c11d2090f044f827b4121a089103e7804540d6a087b043f80444039e09d706558224c112a088304428242412160879043e830d413760c1b060f8308c11560c0506038305c18220c0b00ae8324c114a03fb044d80ccc181e0c19060a804641362066301cf80edc0792089907528015c014e0c33066a80dfc06a6089d03178225c028202bb038d81c64110e0a2505a282cbc17ca070680aec26ec135e054706098229404a6066c808ac073c1136011100318229c121a089104eb8243c113e07cf04f68228c00ae0e97043f821f4014e0c3304858242411ca08d704748224c112a0c0f060c821e410f60c350441822140c46089d032e80d4c04f60ca70185822640d320ea504d7826a418360c1f0611822ac180a0c1501f48223c1956015d00138008c002a001d06e4830bc022a088b009c8347402c6017502e8839f413f209fb050581c1c0e450139809c8238c11ae03ef00e280f74038f09330052404561132089106db812540a46051f05b88221c111a0175002180ce4022a01b700e38031a02bb08a7048682244121e089f03e78275c13da089907528225410f6087f04428329c113a0353044d83a5c10fa00a706198237c11b608e9043c81e9402c6017500b9817441b920e7d00ae822d4000a09f904fd8282c0e46070706db804340a46051f06608221c111a066f8021830da07d308a7048682244121e089f03e78275c13da089907528225410f6087f04428329c00ae0623044e809ec06a6089b074b821f4014e0c33043c803ec1c0e069f009b81e9402ea017302e8837241cfa000504fc827ec14160cc1038c81c8c07d204030265c2c640e0d030b844a821ec10fe088500e783a5c00ae090f044f8188c0cba0ca700318229c113a027b045180d4c0d3a089b008882434112209d703e7827b410fa00a706198237c11d2087903378124c15520c2f072a800540bbe0cab02c88132c1b0e052b07158221c11160d73037d80c2a0997089d000a8228c06a60d77026581a16043205e184648083a0bbf089b0451821fc10f60aef058e82294111a0e4501fd8001c0a3b0cc301bf4132e111e08a3044e80d4c1136088d06bb80ce401de038501bf803940806013b038d81be41115049384878227c0cde0895043d821fc110a0ca704538015c0c46089d013d80d4c1d2e087d0053830cc121a089104848236c11d20879045b825a41a520dc907468268c000a010d02bb832ac0b2a088f009f8381c089e0cc10559803bc01ca03f1802d8323a039f011100318229c121a089104eb8243c113e07cf04f68228c00ae0e97043f821f4014e0c33046b8237c11d20895043d821e4110a063b03098189c112e06b5044e80d4c04f604cb044382d14039e051d0447803ec1c0e044f01f88083c02c6016900b5822641b920c2f033783a3c1a52042502498121c1116052b009d8223401ca00030077833fa0aef087f043d834b207e308a304538227406a603f101cb80dec0562071b06af8222c0dfa06f9034f414760a4604b1024781234185e00150287c05a409eb0c5901074073e0996088700318229c11d2090f044f827b4121a089103e78015c0c2606b503138227404f608a301a9818ec112e011104eb83a5c10fe087d0053830cc1216090904728238c11ae0893044a8303c18320879043d830d411060885020180fec0e360719045281b8c111204f502ac8151c0a9e0c1b06b182234183e089900808308c1d4a016300e7822ac0d3e01b706028223c038a0c1505f2836ac111504f584538224413ae08db0474832ac0b2a088f027a822641d4a069e827ac229c111e013f04eb81be40bbe06ef02be8269c0a2104cb84878227c00ae0627044e823a413da090d044881f3c0c2606b5031d8225c0222006304538275c11460e97043f821f4014e0c3304728237c021202bb00e7822640cde03b3065581644111e04cb020181c6c0df206fb06b94132e121e089f002b8189c1d2e0e07031d8225c114602bb00848227410fe087d0053830cc121a08910472821ec10f20ced077880e140722052b0660839041d4e088c81d9c228c06a6087f043d82bbc114a03fb058e8225c114602bb043d821e4111a0127067580e2c07220e4100c8837241182021d802182d42039f027b045180d4c112e08e5046b8237c1d4a016300c980e440392037b00db8100c0bc2071a8088c018c114e090d04488275c121e089f03e7827b41146005704728235c11be08e90088816540b26010d02868073c0a46088701d98139c0d6a067d033b81a141132089d010e818ec112e02bb00b182fba043b08a300318229c121e089f0474827b4121a089103e78015c13ae011102ca8164c021a050d00e78148c09ce06b5033b8227406a6067d044c81a14138608870446826941d2e087f043e8029c186608db044a821ec10f20885044d8197406720ca704d1813d40996088902138048c007a08b506aa83724043a0d80827ac228c00c608a704878227c11d209ed0486822440f9e005704eb804440b2a0593008681434039e0523027381ad40cee089d01a98270c110e088d043f821f4014e0c33038c8292c08060d23069c4139e110e088d04868224413ae090f044f81f3c13da08e3046f8184c0a26089b02aa815740f1e0007019c82b14111103b3844f827b41d4a0899033e81bec0d6a0723030981e3c0a2501cf80318229c121a089104eb8243c113e07cf04f68015c11d2088f00e783a941132067d04c581ad40c2604e680e7c228c00c608a7044780d54121a089104878227c0f9e09d7047480444039d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x57074b821fc10fa00a706198242c1212087b043c8374407f6033301bf80f2407ee039101cb818bc112e027b00a080f940e32013f03c8816540b2603b702868049c1119039781cb80e1410f60879044e8381c04ee0cc106c080c2e000a0dc8813dc21ec11260883043e821e4112e01ad0129c0a8c05560b32809dc229c07f6035504718235c10f6) (ReplayFast.packedGroup 1 0x9ee111e0355007d824341122090f044f81f3c13ae09ed044c83a9411d20115035a8073c1136))))
def a5 : List (Nat × Nat) := [(136,0xf807883a019809f02c0130042019), (138,0xf807883a01be0cc02c0130042019), (156,0x29e0fe05701fc0ec06e02f00ec05e021), (157,0x2b405f829012e07f03841b20cc05701f40f206e02c015409e04c01b808403c01c), (174,0x36383741a80cc06082f417604c), (226,0x1f00f107403381980b702c0130042019), (227,0x12e05701ec0dc03e01d80c005e00e), (231,0xf807883a01aa0cc02c0130042019), (270,0x13405a01f40f203c01a80a4028005), (297,0x3f81f40f6079034812408402200f007002400a), (317,0x1fc0f807883a019c0cc05b01fc0fa07902c0130042019), (389,0x15a011405500c8054014006), (473,0x15a01f00da06603201820bd04f01fc0b00570280130052008), (504,0x53821006e027), (585,0x8003f81be0d006783301920b004f021c0f205802a8130042019), (613,0x2fc0fe07883bc1d40e606f833810007f03b01b80bc03e), (627,0xf106e83641980bd05a02a013e07902600e0042019), (634,0x6b02180ec05e02c015c08c02600b0038010007), (647,0x6b02180ec05e02c015c09202600b0038010007), (654,0x3e013008003c81d80e805801c006402c014), (699,0xda066030417a09e046821009800c), (751,0x3e01b40d4066030417a09e04c01fc0ec05802600e0032016), (752,0x15606b01d80bc05802b809c02c007), (823,0x119042011006a02900a0030010005), (834,0x11906b01d80bc05802b809c02c007)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89f00e781ad400c606710311807d6114e01d581a982272039f006104508228c121e089f048682244133a09e9044b8075405620379008483954110e01c5809b812c202bb08a102078227c022a0899043d821e407ee039101cd8057413d20897015880c4c14a60b6f017380ba4114e0c2f070d8222a02bb089f008a822640d6a06710311819cc114e089d01cf83a940233035301f34045613ca0d008046c0184114208a3002b83a5c10fe087d0053830cc121e089f04868224411c608df0474821ec10f2061303308226c114a0333020780234114e0ec902b58221c0b26010901598147c1a8e0af9044680e14070e0d3306f780446118a0dc88046c23a4121a08910655826bc11260895060783064110608850484826b412160879043e821ec10fe0c3504d48306c183e0c23045583014182a090f044f81984114a01190451801841142040f002b8184c11360333033181a9411ca08e3046f80e7c076e03c101e380f2400c60353044e818bc112e02b1076e4018e00c208a1045182434112208e9044a821fc10f6088501bf833bc02020109008682234110e0de105a2838441caa0e048030c228c00ae090f044f824341122090b0484823a41126089506078306410f2087d043d821fc186a08830442827b40f9e09d700318229c022201cf044d804540d6a00610653818bc113a035300468223c195609bb060d8307c184608ab06028301c182e0c11060580574192609b1060a822940cc6039f008c80fec066603b701e480dfc0212010d072a8221c17c20137824682ac2011b08a300318229c121e089f002b801840c5e089d01a98071411d209ed0486822440f9e0115035a8073c1136011104eb83a5c12160909007d8381c026e05df0046804ee027e0594809bc229c11460893044a8303c18320879043e821ec10fe0c35044182214135e09a903308198c183608a5060f80fec06660c2301bf822ac079203f70602804dc1829008d84878227c00ae0061031783a5c1c0e08a3007d8018c114e089d01a98071411d209ed0486822440f9e0115035a8073c1136011104eb8225410fe087b0442838040bbe0cab02ca81644027608a503348324c1c5609df04f080c1c0e360719051281bbc0f1606df03ac8280401130947039240186038a08e904878227c13da090d044881f3c022a06b500e78226c0222006304538275c1146087f043e8029c1866090b04848239411c608d7046f8236c10f2087b061a822541126088304428225c011a088f007d80d54027608a50334819841926066b02a38306c15ba059507158307c027e088b061180c1c1156071b038c83014144a06fb037781b8c0dbe0c07044482804182e094706088302c181a0c13045780184011200a300fa803cc034600e500118004c1b92014f00f480ddc0321008984458223c10f60879002f8014c185e098702884018606aa08e3046b807bc07d603f7005180294193a0061004480aac1c7501ef81f2824f407bd013b84518018c114e088f01aa803ec038a08e904878227c13da090d044881f3c022a06b500e78226c022209d704858242410fe087b06e880fec0666037f01e480fdc027609a704d782b740cda079103c981c640b2a0e2b009f80c1a0277087b043f822440f9e09d704538223c026e0883043c821f4186a0bfd04428309c17fe0c0304f68224c112a0c0f060c8324c182a0b6506028305c11560c1106118302c183e0c1b04d4826ec1826059501ce804fc0afa03bb01f281be40275013784f6823e4026e039f064980f94077606fb009dc0bf40e35008d809d8073c1d2e0057032e8225c038a08e904878227c13da090d044881f3c022a06b5044d8044400c608a704eb8228c1216090904718235c1126089506078306410f2087d043d821fc186a08830442832ac13760c1b060f8308c11560c0506038305c18220c0b00ae8324c13620c150452823ec0cc609f101cf8046407f6033301db80efc078603c901fc807541b6e088b00f780d2c06a203530046407be07f60cef06bd80ac41e1d01d58451804340a460379015d8221a011b089b04538224413ae089f03e7827b411260883043e8164c1b6e056d0445802340df602e3038d40236014a03e10046832ec05020c7f00ea8053403dd013b80e783a5c00ae065d044b8071411d2090f044f827b4121a089103e7804540d6a089b00888018c114e09d70451821fc10fa00a706198242c12120893044a8303c18320879043d830d411060885009d80d5c06aa036d01a98223c195609bb060d8307c184608ab06028301c182e0c11060580574192609b1060a822940cc609f101cf80464066603b701e0806b4057602b1044381c6c168a052302ee8164c09620141828b8187a027700630453824341122090f044f81f3c13ae09ed0752823a4022a06b500e78226c022208a30485824241126089506078306410f2087d043d821fc186a08830442804ec111e0cab04dd8306c183e0c23045583014180e0c1706088302c02ba0c9304d883054114a066301cf8046407f6033301db80f2407f2037f01f28043417bd013b80318229c121a089104878227c0f9e09d704f683a94112e01c500e78226c11460057043f821f4014e0c3304858242410f60879007d809d4114a03fb01998050406fe071b01fb80e24072206f9009d409d600c608a7048682244121e089f03e78275c13da0ea5044b8071411d20115035a8073c113601110451821fc10fa00a706198238c11ae08db043d821e40cd20661064982bbc15ba0cab02ca838ac027e088b018381c6c0e3205e5037781b8c0a220053015d8028c034601ac80e2c23a4121e089f04f682434112207cf008a81ad4039e089b00888018c114e09d704518015c1d2e090b04848238c11ae0879043e821ec10fe0c35044a8224c11060885044c83a94038a088f01aa809ec114a066903308324c0cd60c1b057782b74183e059507158308c027e088b045583014180e0c1706088302c182602750751822340a56088706b9836fc0576062f044b409ee1146006304538071404f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x115044c80184114208a3002b8243411220063019980cd41136088d031d8189c0a3e0897044e8164c1b6e02b100b1815ac11160e7b00aec0bcc114d006384748238c11ca090f043f821f4014e0c33002b8228c00c209af044982254181e0c19044182214121209ad0485821e410f60c3504d48306c183e0c23045583014182a008d00ae82284081e) (ReplayFast.packedGroup 0 0xe7c356c114e0ec905db8221a00c708e904878227c011a))))
def a6 : List (Nat × Nat) := [(48,0x7c03c41d00cc02c0130042019), (49,0x8003e01d00db06602dc16007d02c0130042019), (68,0x1f40f607a03cc1a40b2), (70,0x8003e01d00dd06d833016e0b002c0130042019), (136,0xad008a013805c014004), (138,0x4001c20dc06d833c140060), (140,0x17e07f02000fe07a03c81b80bc057), (155,0x1980b7054829c10804c), (157,0x10006082f01600a003f810007e037), (160,0xf606f035c1a40c605f82dc14e056), (174,0x1fc0cc037813c09802f), (226,0x1d00cc05c02dc1600a90440210098028), (231,0x5c025010007803301820b705001e40e2068027813008003801a80c005a008), (234,0x1ac0cc03f81e40ee04c), (247,0xbf03f810007f03b01b80b603e), (250,0x1fc0d606601e40ee04c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87b043f823a4121a0891018b82234020201c5044e82284121e08e5044a80c0c062608868181c21ec10fe08e9048682244062e088d00e282274114208a3048782394112a0109018380c0c06270ec9045380c541b29030784748243411220cab002b8243c113e00d3018980c1c0c26089a818bc32ac0a3e0b1d02b48164a060708a304878227c121a089106cb8222419b60302818ac100c16e9031384748243411220cab002b821fc10fa00a706198243c113e08e5046f8034c033e0307044d818ec112e019307458058c0d6a0899033d819f4076608a68183c228c0212090f044f8243411220d4704528336c0a9e055d04448223405bb03390167c00f41aa902c780308018c011601c5044e8228411460057043f821f4014e0c3304878227c121a089104728238c11d20895043d821e41342099b04ea8274413a6088704458222402120d9b00e88229c010a01f301c38070c063e056b016381ad417ee0e65044c839c405ce016300ba805cc09de0317044b817441b9208a50167818ec1c62089b03ca8283c1cf902c784518042400ae0e9704878227c121a089104748184c11360d4704528367c0cd6088d000380ce41a620ddd06994071611460057043f821f4014e0c3304878227c121a089104728238c11be08e9043d821e40c5e062303138225c113601c501c380e44035a019100c982264029e09e506e4830c40d6a08c9013a836dc1b66088b04ea8221c02120a5c813ac2434112208e3046f804340a46007d044340716121e089f002b8189c1136062304508228c121a08910484823a410fe087b00e28229c1d92056b03a78221c0f66010906a3822941b3e077b04468001c067202c706558336c0aba0275044440b1e13420991035a82fac192501c584878227c00ae0627044d818bc112e062304508228c10fe087d0053830cc121a089104728237c11d2087b043c8100c19e2088d028f836dc11160cc50193806b40322089900a782794186206b506d98377c13aa08a506748221a0117006104508228c00ae090f044f82434112208e504718237c112a087f043d822140fa607c703e081aac114a08a70045837e4022602c7044e8189c04fe0edf044d8223419d20d47028f80712058f0895048682244121e089f03e08229c11ca00610045837e40fa608a3043f821ec110a00a505ba833b41a6a01c5844382d1413aa0e5500e24044e121a089104878227c0f8208a703e382294114208a3002b818bc0c76089d044d80d4c1a8200a581c880e6c0585008b848682244121e089f03e08229c0f8e08a503e980184114208a3002b8239411c60895043f821ec110a02b101598225c110e0ca70317818ec13aa05230257812c4113a089b02468121406660aa904458395408de0cf7070a4018e00c208a104518015c121e089f048682244121609090472823a41126089506078306410f2087d043d821fc186a08830442826bc135208fb04d68306c183e0c23045583014182a006303e981f1c0f8206a303538229c011609d300528044c0a3e01cf02b38222c198a02b101598225c110e0ca7054d4044e00c208a104d7826a411f609ad04878227c121a0891003181f4c0f8e07c1002b81a8c11460893044a8303c1832088304428242412160879043e821ec10fe0c35060d8307c184608ab0602830540d4e008b00528274c114e08a5044680404066a0113013f8227406a6037f01c580e44058602b101598225c110e0ca7031d8148c095e0d8d044d40b0e121a089104878227c0f8208a7002b81aac0d4607d304508239411c608df044a837e414a60edb00b58170c0325027f848682244121e089f03e08229c00ae06ab03e982284114608e504718237c0c5e0627044b8226c05620edf067840296114e08a504518015c121e089f04868224411d2039b005280b1c0586027f00e7822340202033505ea80dfc055702b101a98225c0c5e089c813fc0c9c07ea0893044a8303c1832088304428242412160879043e821ec10fe0c35060d8307c184608ab060283054114e039f002b8029c1866090f044f82434112208e504718235c11be08db02b68159c111602e306f6835ec07c2089d01a580d440c5e0627063f8225c1136027f0158806b2014b032301e38224c112a0c0f060c8220c110a09090485821e410fa087b043f830d418360c1f0611822ac180a0c15045382294073e090f044f82434112208e504718235c11be08db04748097c111a01cf02b68159c111602e306f680294113a0927031380ee40666089a812fc0cd4022603b880e7c274c0a3e0b9a8045c24341122090f044f81f04114e07c7045281f4c1142090b04728238c11b60893044182224059601cf015580c1c01160d49071480c540566089901728221c022f098d065a4022e022e02cb01cf80f1c07ea032101dc80ed4012a0331019980cac04be092d0045831f406a202dd01f240c1e022e02cb04728238c11b6008705e680bf6064200948155c2284059608e50445802640503032305e64073e121a089104878227c0f8208a703e98228410fe087d0053830cc11ca087b043c8275413a20887044580424056601d10056c0c7c1989006384d78224c112a0c0f060c8220c110a090904d68242c10f2087d043d821fc186a09a9060d8307c184608ab06028305400c208a104518029c1866090f044f82434112208e900318268413aa09d104e9838fc110e088b044480424056601d101c3802b4013208a702b5819c417f207b3045281d4c1731009984718235c011b02e306d54018e135e0893044a8303c18320883044282424135a090b043c821f410f6087f061a826a418360c1f0611822ac180a0c150030822841146005704878227c121a089104728238c11ae08df046d823a41956008d008a8226400c608a5066d8153c0aba0889044680404039e089b000380ce404ea0b4507648148c114e0db701708222c1b560087005780c8c01320e6b013dc012c095d027584468238c11be0887015982b1a039f08a10448818ec0c4e0897044e80ac402c6019300cf80c9c039d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5de8163c022c00c6006104508228c10fe087d0053830cc121e089f04868224411ca08e3046f823a410f6087900e282274058e0cab018b822340202030301c380e44073603130443801f41b2e0def04448372419b6054502a980154114a09b104458103c066a0989072b83c4a062708a1044883b240a4608a706db8100c060f0cc5044540c0e1146) (ReplayFast.packedGroup 1 0x31c225410f6087904428018c011602c7015880acc112e08870653818bc0c7609d507648148c0962089d065580c5c114e059302468223406a60569061780404002a))))
def a7 : List (Nat × Nat) := [(49,0xad00f807403841b20cc06082dc14009804901e40e20580260100042019), (70,0x12e05701fc0e203b01800bc05a00e), (76,0x9702b80fe07101d80bc05a021), (82,0x2f210107803300d005802b8130042019), (86,0x9483c010007f03881a00a002f), (137,0x2020f8078033019206802c0130042019), (139,0x77033c1820b705802bc15202e), (226,0x8003e01e00da06b833016e06802c0130042019), (231,0x30417c0b705a82b4140040), (303,0x17c07e02000fa07a03c81b0076035), (314,0x2500cc05c82dc0f20680260098042019), (317,0xe805c02c015208801a80b4050025), (319,0x2020f8078035c19805802600d4042019), (320,0x9783c00fe07d03881b00a002f), (341,0xe106c83300fe07903b81c40d204c), (353,0x5c029010107803300d005802b8130042019), (359,0x2680b403c81d00aa03c01a80b4052019), (366,0x13405a01e40aa03c01a80b4052019), (382,0xb882b00d803c01800b405400c), (387,0x2e00f006602b810007f03881a00a004c), (393,0xb804001e00cc05b82a41400790340140098040), (394,0x17807c01fc0f2071034015c092038), (395,0x2000da06082dc16a0b00500248114040)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90904748225410f608930441821e4110a0dc90617822d4118203e702d38087c0c1e09f7051d828040bea0a15050c8285c03a60c13060583044182e0c070602822ac184601a700b18083c1cca0277035a8229c133207af068b82a7a034f0a3b04fb8227c10f2087d043d821fc186a0895044c82794130e0bf7035a817ac0cfa05d7060f821c41836017b84d381dfa00db0897074b821fc10fa00a706198239410f6087901c280e4419820e4101f38372200c30897074b821fc10fa00a706198239410f60879003080e1407220cff072083a9a00c300190451803ec00ae090f044f83a5c0cba0613044b8013410fe087d0053830cc121a089104728237c11d20895043d821e4110a0d3d03e9801841982019d01ab8390403260b4506178058c1d16016b044c81ad41d1e0987033e8148c094e006382278109200c3090f044f82434112208a3069e81f4c06ba00fb01be8006400ae0e97032e8184c112e004d043f821f4014e0c3304728238c11ae08df04748225410f6087904428000c001200bf06e4830c4116e016907208069c043e0327062a8083c00be0069002c8399411160887035a82744168a099304cc8279413da0899045080c4c1ab600e90453815e40b2604e90255828541a3204228026c228c00ae0e97043f821f4014e0c3304878227c121a08910484823a4112a087b043c8221400c208a100318223c01f602c100bd82234076a089701cb80674072201a7010f80134113a0e07032e80d7419fe03150681834f40c260b9901be8000c001208a703e982fdc114a033d005f837241862089900748039c116e016906c0801b40af20069002c8113404220e6504458221c0d6a09d105a28264c0b2a04b30235825cc15de025d82f88183a009b039700d28068c072201f900ce8243c113e0e97002b8018c0582017b01da8225c111a08a30447803ec00c208a1043f821f4014e0c33048682244121608e3046b823a410f608930441821e40c4e027f044d8001c06720d3106a38330406aa035b01a78038c01ba00df04528004c114e00c90065837241d8608c302ae80134111201e900f58274c126e066b012e8165417ee0c7d02b88226405b603eb80518222a072f090f044f83a5c00ae00630160805ec076a089704468228c111e00fb00308228410fe087d0053830cc121a08910472823a410f6087901ab82754072e0dc900098390416de089d044c8188c0c4e027f04f281ad411360007066080e141a620d4701b080d54114a03e987638229a076b088d04478228c0c5e063b044e8226c1aee035d06b440e5e02f6088d01608018c111e006104508228c00ae0e9704878227c121a089104728237c00060377044e80d7419fe0385069e834c40806089b0453818ec0c260bf7044b82b8c1131037783178189c112e0ebf044d40d5e00ae0e97043f821f4014e0c3304878227c11c608df046d821ec10f20887071a8021406ae0dc9045a8010c00060cff061d822740c5e062707688225a06af0057074b8243c113e08e50009834cc1136063b03138225c05870e41044e405ee058208a300318223c01f6006104508015c1d2e087f043e8029c1866090f044f82434112208e3046b8237c11d20895043d821e4110a035701bb80e5c113a0e0701ae80e74076a008501c3803c4063e0cc101bd82e6406fa02c3020182294191a08a702a780f9c1b920c31045b8016401ca0c4f02bc83a2c02e6016900bd816541132089704cd8264413a6067b02e8817a40b4606ff0380829cc158103e7802b8243c113e08e5046f82304000a089b031d80f960322089681dac21e410f608df0471821fc10fa00a7061983a5c00c6088f0451803ec05820057003080d5c06ee0397070380e74113a035d045082434112208e9074e8336400f6088b06e482744007e08bf0444833040a96031d01c280b0c06f605950201815c4114d039d80ce8067c1ddd039781bb8015c00c20063044780b0406ae08a3007d8228410fe087d0053830cc121e089f04868224411ca08e3046f823a410f6087903178189c112e089b01cb80e741a8e07d3020182294114e054f01da8067c1d3a088b01f0c27440ae2059481dac2434112202c104518018c111e00fb003082284121e089f002b8189c11360879043d8237c11c608e5043f821f4014e0c3301ab80ddc0c5e089701cb8351c114a054f01ce8100c114e07d3031183a5c11d20895044280644032601ad00a78054411320dc906188279417ee05b300098372c17f20669004283b3c1982059500058078c1336099104cb80df4084605e901b0811fc0e020a7303d940e7610f2087b046f8238c11ca087f043e8029c1866006304478228c01f602c1002b8018406ae037704878227c0c5e089703138226c072e0623045083a5c121a08930441834fc193a037b01bc80d8406b6034f064680e74111203b500c88053c03c60dc901e1c004c1b9603bf804283302076b08e504718237c033e0327066c801ec073f0b47068640e76113e0891045281f1c114e089704508239411c608e9043f821ec10f209d302a583b1c0f2a0bf70643822640622032700d640e5e070e0391066c83b0206ef02c100318223c00c208a104518015c121e089f04868224411ca08e3046f823a4112a09d5029582a5c114a040f0198822240a960b9f054c81aac022608a706ca83274014a0edf044e40cc6114608a10207803ec121e089f047280cc206af08a3007d82284121e089f04868224411ca0895043f821ec110a088705a2827540a560a9702578229408da040f044480cc61a920d8f01cd8226c1a7a0627044e40b0600c6088f00308228411460057074b821fc10fa00a706198243c113e090d04488225410f60879044280b04056202b3044b8221c194e09e90317818ec13aa089d044d8022c111a052b0257812c408ea04770558830c412fa0303873e81742058f0891029582754112a087f043d82214173e059102a6838120117035d007d8056c1a05006380308228411460057074b821fc10fa00a706198243c113e090d0448823a400c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x34904448024c012e092700944069e121a089104468153c0032005704878227c0c260897074b821fc10fa00a706198239411ae08df0474821ec1126087906608069c116608b700b48390418620b77010f831541b4e01d901078084400be093b04b08222c03ae09f707154069e087a005704878227c0c260897043f821f4014e0c330486822441216) (ReplayFast.packedGroup 0 0x94c3a2c1186094b044c81ad417ee067f04538084c08060961045080d140dc6))))
def a8 : List (Nat × Nat) := [(38,0x3e01d00cc02c0130042019), (48,0x7c03581980c803401600ae04c01b80d4042019), (49,0x6b031816c0a604f026012408e044021c02c006), (54,0x5e41980c803401600ae04c01c0084032016), (69,0x1f009804001e40b005702a80dc06a019), (148,0x2ac12c08003f41e80ed07083701ac0cc06082f014008103e01e40ec07503601800b005702a0138098047022810006803000e0058018005), (189,0x3f81f60f2075036813a07a), (211,0x8c04001fa0fb07a03a81d20e406b03541980c803b01d40d005802b815009803801b80d0042019), (302,0x7a03701b60d506202500a8053), (353,0x2900d606603200d00580280130092007), (355,0x4001a00cc05a82a414e0a00440210098040), (385,0x7403901a80d0066032418c0c20440154090005), (408,0x3e01e00d906601f40d004c01b80b4042019), (443,0x5201c20d906b83300d00580280130010005), (462,0x15a02920a804c02280d005801c00dc06002900c8058014008), (463,0x17007802000e407103401980a004201800b40520250110048014006), (474,0x3e01c20d9066032416c0b404c01a0098019), (479,0x4a413005801c006402c014), (481,0x2a013006802c00e006e0300148064028007), (496,0x4001fe0c105e02bc140040), (498,0x14806603200d00580280130088008), (500,0x1fa0f607083781ba0cc06082c014009204501f8098040), (501,0x12e06602b80dc04c01f00c004c00e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51302298187c13e205f7058e827f413fe0591029581b62034b090f044f8015c0092089d03138226c11460027045280ccc112e08e5046f8064c10f2087b043f821f4014e0c3301bb8372402da08c9045b806b4113205b304f2830c40322014d00118188c121a089100268069c1d2e08e9044a801b4034a0cd506a381f4c06da08a1035a8229c0a260751037981edc0e3a07af05c5827d413c20a2702b58175c08a6061f051d81e0410e205f680d2c2294121e089f044c82794113a090d04488242c121208e3046b823a4112a087f043d8224c1106087d043c8221401f6010100848043406e6088f04468221c1dce075505a2811d4111604b500d281f040f9e08a7045082ccc1db602e301e380c8c0146056d02cd8073c0aa20cf90444406960d6a0593018b8145c019709f1030f401b61146090f044f82434112208e901be80e0401f6010903e980fec111e01d304434009e121e089f043c821ec112e00570024822740c4e089b043f821f4014e0c3300d68226413ca08df047280ddc186201910311824341122004d00d38228c11d207c7035a8198400da0a9706d982234111e0101019c8009c0196037c8036c243c113e06610486822440f8e00570024822740c46004d00d38228c11d2087f043d804340196006d00138223c0a3e0cab00e28148c09ce0aee8065c008c121e089f002b80124113a0627044d8188c009a0e9701c280e1c1982006100dc401b60046090f044f8015c0092089d03138226c0c46004d045183a5c1a62037d04468078c077e00608013c224410fe087b01b080d5407d10023802482274112e0057043f821f4014e0c3304878227c11ca08df043d821e40046019301bb8231c1b91002380118009c121e089f002b80124113a0627044d8188c121a089100268069c112e08a3043f821f4014e0c330472823a410f6087901c88067c034a03270036822940f8e0061044680ce41a620cf101b68229c0ea20ec7035a8264c1332099d04f6804a40626088f000d8004c01ba0dc9061783b0c019200cb04448013c0aba0a8f02668129c140600fd855f8109200db019f01c8807e40046002704878227c00ae0049044e8189c11360623048682244009a01a7044b8228c10fe087d0053830cc11d2087b043c80ccc1a8e0cd501fd822840fa608a704f681ad41ba201e900a783724002608c50447809d414e10061848682244034e090f044f823a40f8e054f054b832ac0a56088f0094827b40d6a0661076640126121a089100268069c11460057043f821f4014e0c3304878227c11ca08df00248189c1136006101c8801b4111e01d9007e808341a620b99044683444114900fd848682244009a01a704878227c00ae004903138226c11be08e5043f821f4014e0c33003080e4400da088f00ec806741d2e00fd0660407661146090f044f82434112208e9008080424021a088d044382a5c114a0d0704538075e0f820ec8807ec01b4111e08df04728243c113e087f043e8029c18660057002480184064e039103138226c121a089100268069c112e08a3046b823a410f60879000380014111a0dc9028f822dc02d20c55054b8075c114a07cf06838164c0ad608a68036c237c11ca090f044f821fc10fa00a706198015c0092006101c8806740c4e089b048682244009a01a7044b8228c1d2e08d7043d821e401f6035d000c8340c19820b99044680014114a0dc9054b822dc02d20c55029580164110d0061844b821ec10f20e4101bb837220093089704518015c1d2e08e5046f81974009200fb01ae8006400c2006d01be8079403ce0191005ec067419810049802b8243c113e0e97032e8184c121a089100268069c112e08a3043f821f4014e0c3304728238c11ae08df0474821ec110a088f0024822dc02d20015072080674072201c900cf8087c064e0c5500eb827b40f9e06b5065583994041e035301af8229c17ee0b570764815ac0ce20e31044c83694148e0887018b822940dee0109002e8223401fa07b50660801ec0a3600bd051e813e203af090d044880134034e08a304878227c11ca08e304748225410fe087b0442822840252031305a28148c091e07d303e381f04062208a5045380b2c17aa0ced044482a0411190049848682244009a01a704518015c10fe087d0053830cc121e089f04728238c11b608e9044a821ec10f208850617801240fa607c703e081aac0f9e08a5045382284025200a501a982d140a46048d067680e0417aa04b50446811b408f20d4504448222c1a9202cb017180fd406420d1a8024c225c009a08a304878227c121a08e5046f823a4009209ed0745804a4169a03128024c015c121e089f074b819740c260879043d821fc10fa00a7061983724009208e9048682244009a01a70655822d4185e089704728237c11b60895044281ad403ae08a700ec8064c02c6089904c3804540cfa03b302bb8221c168a09a280ecc228c06a6090f044f823a40d6a0e65044a821fc10f6088501c88087c06f60ced069a8009c110e020f05a28058c1d1e089880ebc23a4121e089f035a8225c121a089104728238c11be087f043d80762009308e9048682244009a01a706558225c1146090f044f8239411c608df043f821ec03ae09ed035a80124114a03fb04538076617ee0b570764819c411320b1d04438058c111a01a18584837ba0093090f044f83994116a090d044880134034e089704518239411c608d7046f8236c10fe087b04498220c19b6054f02ac8151c0aba08890446801240202000307188358c114e0899020180d4c02c6019301c88072403420c4101be806dc0126094b019780bac05de0c87064180fec05ad01d78451822441142012902018074e1d9208a680d3c275413ae0129836b827e40da90061802b8243c113e0e97032e8184c112e004d0451821fc10fa00a70619824341122090b04728238c11be08db0474821ec10f200fb01ae8006400c2088d0036834f41732037d03e982294191a054f03ca81e6c14060c8705138069c0136019d010c839040326019106e48058c0251) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xfb06608076c038a00e501098229c0af2027582ca814340b25021381fd82ccc027e03b702a881652041b0101067d4079e0fa607c103e783a44114d01e584488147c113e089904f2821fc10f606b506db80c5c0b26088b04f9815ac0ada0b8b04538074e05ee00a280e2c2274112201a704518227c112a087f043d8223c06c20355045381f0417ee) (ReplayFast.packedGroup 1 0x9e13ca05b3045b8232402da0027045280ccc034a03c901c280e24071a039b00f381ad41ba2020d044680794111e))))
def a9 : List (Nat × Nat) := [(17,0xf806603200d00580260084032017), (19,0xa403e01d20e106f035c1a80cf06603201820b005002600f206803201800b005602a814009c04c024811c08a04202000c004402100f00700320160090038014007), (36,0xf806603200d005802b8130042019), (48,0x9403f41f00e906f03301900b50340130042019), (54,0x5e01f00cc03e81d80e806802c0130042019), (94,0x52413005801c006402c014), (101,0x7b03781ba0db06b831812c056), (126,0x7c03c01d20e4064029812c08e044021c0d0006), (148,0x1f00f00748320150068), (208,0xc805401a00b0050024811806a0300148064010005), (211,0x1f00e90640304162068), (226,0x1f80f807483781a80cf066032018c0b605a828013008603b81a00c00560290130080016), (233,0x12e07782b80fe03e01800bc04c00e), (235,0x3fc1c20c105b82a4140040), (236,0xbc03e01980b705801a00ae05502600e4042019), (243,0xb804041c20d70680330182068028013008e030), (262,0x8c02600f205802a80d4032016), (314,0x4001820be05a82c0140040)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc19043c821f410f6087f061a8220c110a0a9702a5815440a9a08a504448306c05a60c1f0611822ac180a0c1506d580256010e00af004a40296054e02af04878243411ca08e3046b8237c11b60007007f802941982001506e4822d4029e0043075883104187a0b6300cb8082c040e020101ef8379c07ba01eb02108257c166a0c848052c02ac01460df1003783724116a007580a7830da00e7090f044f827b4121a0891001181f3413ae071b00368015c0c62089d03238225c0c7a0e97043f821f4014e0c3304728235c00e60887003a814b4111a0d7700e08029410be06f5037e82264114e010d80b18337a014b008504478221c01f2005704878227c00460631044e8006413da090d044881f3413ae071b03238225c10fe087d0053830cc11c608d7046f821ec10f2088b00528014c114e008107048010c11320dc900b18039e116e0c44803ac223c121e089f04f682434112209d7001181f340e32071b05128015c0c8e0897031e818c41d2e08e3046b823a4112a088502c9801d41116013d002980294114e06f7037681e84014607730055828241b9a0d768052c222c00ae090f044f8008c0c620e97017b835ca00eb00e7044e401ce111e09ed044881f3413ae071b044e8236c11d2053502c982b740b2200610039801d4014a00e782b881be40dfa08a701b381a7a014b0535043f821ec112a088505a28223c13ae0719038d8289411ae08db04748222c027a00a505a78130c141a088900698268c1382057d070481bb40f420429050081dcc12d20729053e4034e136e096b02134029611b608e9043d822141442049b04b48389c136e02168030c14d410fe087b044a82214168a088f04f681f3413ae071b038c837f4095e0a6f02618138400c2088a8036c243c113e005700118191c112e090d044881f3410fe087d0053830cc11b608e9044a821ec110a076b03b380ac4057608a105968221c13da059302c881c6c168a0b5906fe812bc14de04c302708222c009a088f0030c382c134609b7028840136121a089104878227c004607cd04748164c09c2088b002b818c4113a0647044b821fc10fa00a706198238c11ae08df043d821e41782056d02468123c114e0c2f017b800ae02d200150013c31440145002384518013400460c89015a822820047004d04518015c1d2e087f043e8029c1866090f044f824341122090b04848239411ae08e9044a821ec11260883043c8221400460ca70317818ec0b8e089d044d801b4004e088d01da80404000e03390015834c419e2035301ac80d34114e0ec9044380184010a01f300e18034c041a001501018082c04120dc900f5807b40086015906aa80324075609250452819ac17ee089905b4806f412b20939059840186110e089b04468001c10fe087d0053830cc121a089104718237c11d2087b043c8298c00f60d97061880114111209d304c0832ac1b0604228015c228c004e088d00808243c113e0e97002b8008c076a063b044d818bc113a087f043e8029c186608e3043d821e4070a0387003080834110e0a63000a83722004f08a30013800ac01f60109044780184110d002b801380e1c00da087f043e8029c1866090d0448823a410f6087900158223c0a3e00610443837841b6e088900e88222a00db002304878227c121a089103e78044a00c3039b04878227c00ae0023031782274009a08a304868239411d206cd005280c4a0057002701c380e1400ae090f044f8008c0c76089b031782274009a0e97043f821f4014e0c3304868224411c608e9043d821e400320cc1000283724005609d50366814ac014a0a9705cf82294066208888015c372c110d0027802b8243c113e0023031d8226c0c5e089d00268171c0b960895043d821fc110a0ca7045183a5c10fa00a7061982434112208e504718237c11d208930441821e4004e002b044780d7400320d3d069880df4173207d3019d80cb4066e08a502a7801b4132e09d504eb8274413a60e8504438228411160889003083a7400a605970042803c40436031f06608039c01ca0da300058001403ba092b06e4830c404220179021182a8c09f600b88036c2434112208a502a78243c113e0057031782274111e001901ae818ec113609e9046f823a410fe087b054b816540a56088700308229c1ade088b02b78158c192606b503cd839941c7e0a9d04248369c09260ab08030c221c111e057102bc8222c1d3a0049802982bf20057090f044f8015c0046062f044e818ec11360027045182434112208e9028f800ac152e08a5068383354114e07d30538400ae121e089f002b8008c0c5e089d031d8226c004e004d02e58228c121a089104748275c1d0a08a10089815ac1a8e0d9f04524009e1146090d0448803ec0212088f04438275403b1002380268228c00ae0e9704878227c121a089104858242411ca08e304748225c034e0049044e8188c0c4e089b00118009c0782019d00fc80e44033e032701068223400c208a50199801b402da00fb001580424021a037304478221c029a07c1035581f3c114e01e70450839ec14a60cc5017282264022e088a80a6c226c114a0333044f8224411260883043e821e40b220ec9018981544114e09ed01a881ad41ba201e901db805341665016d80268243c113e00570024822740c46002700cf83a5c11460627044d8008c033a020d044680184114a03910199801b4121a089100d3821fc10fa00a706198235c11be08e9043d821e419aa0d47066081f4c06da000504538372402da01a5828f829c202db08b7045382244034e088f00b68315400be005904458221c0ae2052b02c9405b610fe089f0450827b40d6a0513045b8114c113a08a703a882244034e0897044a821ec02ca016f044c807140c3e06f304f8817cc0f6e071d03d782e2c13c20a2702eb821c40f01002780118243c113e00570024822740c4e089b0311824341122004d00d38225c11460e97043f821f4014e0c3304858242411ca08e3046b8237c11d2087b04498220c10f2019300c8806b406ee014d044c8009c1b91) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6d800a83142009b090d04488275c121e089f04f6801b400ae0023031e8226c0c62089d03238225c0f9a0e97043f821f4014e0c3304858242411c608d7046d823a4112a087b04498220c10f20885038c81c6c00e6052506f1832ac0b260add05e08222c0ad2056d045380bdc015e088d00528221c168a004d0537402be11160891044982254181e) (ReplayFast.packedGroup 1 0xae121e089f0011818c4113a0647044b821fc10fa00a7061982434112208e3046b8237c10f6087906f181234091e056d0445800ac185d))))
def a10 : List (Nat × Nat) := [(17,0x1f00cc02c0130042019), (19,0x5702180dc04601f00c005e02600b0038010007), (21,0x3641980bf05b82a414e06e02c0130042019), (36,0x12905b01d807c03801b80bc052016), (38,0xf107403300e006902c0130042019), (48,0x2b403e41e20e807083301820bf05e82d81520a0038013005000c), (54,0x12f043015c08c02600c8038010007), (58,0x119042015409202400a0030010005), (74,0x12f05601b007803b01800bc05a00c), (105,0x33017a0ac052823411400c), (115,0x46408c02600b0038010007), (134,0x14e06701fc0dc057028013c09200e), (210,0x8003fc1820b705a82c0140040)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88d070e82222038b087f043d8298c00f6088d0023814b419a501bd86e4830c4116e017302cf816e40ba5016d809f8243c113e090d044882394112a0de9045340176121e089f04748008c112e064b04f4805340d66013f04868224411ca0895033a8229c1d0a005d06f48226c0d92023d045140176121e089f04748008c112e064b04f4805340d6606750453836d411320679033b81ac4027e0895043d821fc110a0ca70018800a4005e087d0053830cc121a089104728238c11ae08df043c8338c0cce09b100b6822d412d2059f06e48174c02ee061b030e8069c03860c4f06b28016400ba088b0447838ac170209d9028d4069e10f6087f04488227c1df60e9b00bcc3364111d016d84748243c113e089704f48008c0c960ce3043d821fc121a089100a683bec0d6606750453836d41132013f044a82214194e00310016800bc10fa00a706198238c11ae08df046d821e415620c3102d78174c1b8205a1044580bcc1b7e088f028f83a6c111a01598021830ea029b013f04878227c121a08910472822540f8207cf06fa8229a027f090f044f8008c112e064b04f48225410f6087f04428329c0062090d04488239411d209d5077e8228c047a0231044d82274009e0ead0366812b41b5e07c1077d400c60046090f044f82434112208e504748225410fe087b04428221c168a0031044b827a40c960efd0451808f40462089b044e8013c0da606cd06d78044e0f820a5a8027c225c13d205cf05ae801360b5e0ab08018c24341122088704ea821fc10f60895044282d14004600290018800b4005e087d0053830cc121e089f04728235c11be08e9043c80924049a023b01178228c1dfa089b044e81f340a6a099304f2827b40b2608990450802bc114a00f3002783724186208b700b28013409de06d10762812c40ede0bbf0453800ac0e92088f009f801a6189200e48026c22dc1122088704ea8227c114607cd029a8164c10f6087f077e82794113209ed0450803cc015e08a502c882254110a0b4501948315c036e004d0015819e4111a04b505bf8049c08de005784dd82fb2009f0891044382754114607cd0474814d40b2608a10079816441136087f043d82254110a0b4504718237c11b608790459822d4185e0069025a812c4140e06d1027780c84064a005704468013c024e0c4302408031c02ae0553039b8110c0ee20611030b81864084900f3817080b9c114e05710445402be0cca0dc48034c228411460887064781234090e088f0445804f405ce0b93007980c8c01ca074903b781dc40da2072f0032c13bc114900578448827540b220b9f023c82a5c0aa208890670822920057048f001540136110e08a3029a8275410fe087b044a82214168a04750570812d40e8e002b80348223a0047087f043e8029c1866090f044f824341122090b04848239411c608d7046f823a4112a087b043c822141d2e005700118191c0c62063d044b822741136002b0039806740346021f019380134168a09d5029a802bc02260dc90618822dc02d20015062a80194111e0d7700348332a00cb0891029a8275410fe087b044a82214168a089d03e68224c1106087d043c8378c1d92048f04458229c14de04b50032833741142046f00e580734168602e3044480b24058a0dab05984044e015e090d04488008c009a053504ea821fc10f60895044282d1410f208df0472821f4014e0c3304878227c00ae0647044b818c4113a063d044d800ac00e6019d074b8236c116608b500028053c185e0c410089822341aee004f06a14044e1122053503e6823a413aa0591043f821ec112a088505a28225c173e0479054b81534095e04b50452838140d96048704f283a2c1142088b044c80b9c1cf500af848682244009a09d5043c821ec11be08e5043f821f4014e0c3304878227c00ae002303238225c0c62089d031e8226c0056007303e68236c11d200af06e4822d4000a014f06208010c007e088d05cf82222015f0879043d8237c11ca087f043e8029c1866090f044f8015c00460647044b818c4113a063d044d800ac00e6090d04488235c116e0169000a8315400ab0059002a8223c1bc6088a8026c21e410f608df0472821fc10fa00a706198243c113e005700118191c112e0631044e818f41136002b003983a5c121a089104718235c110e004d04478378c111600af06e4822dc02d20015007fc015418a900af843c821ec11be08e3043f821f4014e0c33074b8015c121e089f0011818c4113a002b0443823940c8e0897031e8226c00e6004d04478067c121a089103e68236c11d208b500028053c1bde0c410446800fc1bc208888039c39041d81004d800c803e40739002b84878227c00ae002303238225c005606d1015e8221a0057005704878227c0046063d044d818c4113a0647044b82434112207cd043f821f4014e0c3304728238c11ae08df04748225410f60879044280134114202b7044382d1413aa05350257812c40b2600730350827941d16089900158223c015e0ab106188323c090e014f04458065c05ce013d0051c068c014500af84478015c121e089f0011818c4113a063d074b821fc10fa00a706198235c11be087b043c822d412d2047506e4800541aee00a58034831120057090d044882754121e089f001181f3411d2053502c9814641d96002a8039c24341122090f044f8015c00460647044b80134114202b70443827540f9a08e9029a816440b26087f043d82254110a0b450258812bc0c62089d031e83a5c10fa00a706198238c11ae08df046d821e400e600a50446822d412d2046f023e825ac1b92088904d1805a4002a0123026f8222c1ca20c450629835dc012602fb001540136121e089f002b8008c0c8e0897031e818c4121a089103e683a5c11c608db04748225410fe087b0442827b413ae004d015b80c140602088705a2814d4095e0a6f02c981644005600730446835dc013600a50237811f41112012300494029611b608e9043d82ac41a560e268039c21fc10f60895044282d1408ea02c68015c00ac00ad) (ReplayFast.packedGroup 2 0x89104718237c11b60879002e822740462022507328228c113606c9035e82a340cce08a10452805b41dc60681054f82264037a08b30617807140ba6017504bb825f4039a01c301948298c09de088d017380ba40a5a088b0511813a2039b089904728235c036e0e7101748222c039709d1027440716116a05a103048182c038a0c3b00218011c007e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x22504518226c16ba01c580e2830c200bb090f044f823a4004608970325827a4029a06b30358827bc027e0895043d821fc110a0ca70018800b4005e087d0053830cc121a) (ReplayFast.packedGroup 0 0x1cd8340822740462))))
def a11 : List (Nat × Nat) := [(17,0xcc02c0130042019), (21,0x1980a9053813004e007), (24,0xcc02600a0042019), (38,0x1ae0cc064831c10804c), (39,0xe807083601ae0d50660220098048), (42,0xf9070833018204c02000a404e007), (43,0x8003f01ba0c105e82e01680b0056028008003c), (46,0x3a41980680260120042019), (50,0x17007e03c019807103701a0098021), (52,0x5b02180ec04601f00e006e02600b0038010007), (57,0x2b4052019008a03401600ae0550280124014008), (81,0xa482b80dc03e01800bc04c00e), (82,0x119053821808c03700b0038010007), (87,0x8003f41c20d806b83541820b804902280c0040), (121,0x3301820bf03881bc09e04c), (127,0x149043011805e02900b0038010007), (137,0x7f83841b00d70680304140060), (159,0x1980a90260120042019), (166,0x4041980680260120042019), (172,0x129042011006a02900a0030010005), (182,0x7f03c01980680260120042019), (188,0x2500cc05b02a00d004c01c00c0052007), (211,0x4a02000da06c035c1a00cc05802a0140068030013008003801800a4010007), (222,0x2b403981b00d606a834019c0c906102281100570278120014004), (226,0xad00f906e83681aa0cc06483141820a804f022810806802600e006002900a0030014008), (229,0x3b81820be057829811c02e), (230,0x2b403fc1d00e106f83741b40d606803301920c506082a0114088034016409804801c00c005201900a0030014008)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41f00c58070c03cf089d011582aba03870741031a82bd40f6a0771035e81b0c14620a3505004062e114e07bd044b80a3c010a089f04cc823b4133e0023044a821fc10f60885029c8162c0a4a052d04478223416aa0b0d044e8226c0e82063503d781ed40d12026f03498278c1462028704d882de411ee04690004810dc00720ab1000d816bc09320abd051d817f4140206c305c34061e114e07bd018f80214134208ed04cf821fc10f6059302ca82b7c0a4a09db044782d54113a074103d781a240d2609b105778154c114a0ba70444401be1342099f00c34017605c202e9007980b9c1116099304d0813a409d6002904538267c1196005d045181ef400de0187829d8060602060592802ec0b8405d200f301738222c132609a10274813ac0052089f01208067c051e0387002d80b6c05be08ed04658008c10fe089304418221402120419002e801bc050a028301bd80de4090e01b104ae82aa403260199045a81714029b01df04a58029e18f2015e802dc016c092e088e8037c227c0482019f014780214114e09a104768267c004607bd00328227402c6026500c980a1400de041f05aa804fc0b25006f841f82b7a00cb08a703de8227c134208ed04cf821fc10f6074103d781a2404de069301428107c082a0e7502ca4017605c202e9007980b9c1116099304d0813a409d60029044f80904063e019f01c38229c124208ed0465810641c4602650137806c4113a019305828172413d605bf03d781eb40622062103dd81ef413c60a3104fb828ec114a037901d381e02005308a70490826841326099f0465827a40f820897015b800a411460109012480174113a067503d781ec40e9e074b03a88223c03ba0065003e80e1c160a0b99020d81064114a059302ca8153c0f120c9b02a040196146209e304f48225c11460249008480adc124209a104768267c11960023043f821ec11260883043e821e4110a04a902438164c0b3a0aa9020d820bc108e08590095822d406f604bb01c780e140722054b058d8052400660b6f044681e04025a012f0000835f200bb09e9044b8228c04920109015b824841342099304768267c1196002307458064c033a039100cf800c4111e001900ee834f4006a007d020d814cc0b250031824282f1a005309e9044b8229c0f8208ed046580794113a022f07458064c033a019f00148223c1bc6002f824282f22005b0103003e400a61342099304658008c003200f900ee800d400fa082f056f4008e10fe087b043e821e411d208db046f8235c11c608e504868243c1122089f0053830cc0046002f0016800a40062005d0124809340476022f04518226c113a07cd06da82264029a006f04d0827b4114202b7003283724116a004300c3814d400f601c3018f830ec0302018b017080ba401e608a700f2c19d4192101dd802d8014c09d2088a80c5c228411d2089f06da8226411ca08d70277806dc114a067906854061e116a08a1015b823a4113e0db5044c8224411ca08e3046b8237c11b6087f043d8164c015e00f30452813bc0652031f06218020c030201b7033c82dfc0cbe066706dc82b341b8d004384488010c007e088d0444806160a5a0a688032c2284056e08e9044f822440f9a0db5044c8238c11ae08df043f821ec116e0165002a8315c189e007d029a8164c015e00f300324015600aa08908037c23a4113e089103e6836d4113208e504718235c11be08db043f821ec10f20efd05468338c0d6606b10452819d40cf2066704538061c03160185075680adc114209d7077d83a940a4a052d00db8223c111a01d900378010c1b9201db845b8312a03b301c30040801641b92018f845a830e2030f087b043f823a41122089f077e81f341b6a089904718237c11b6087900c38060402ca0dc9045a8063c034f0c3b003d4063e1122089f03e6821fc10f60043001f822341112052d04e983bea030f089f047481acc0cea08a7043f821ec0cee09b1033c81ac41b6a089904488239411c608d7046f8061c036e0d650445827441c560db902868343c0a92088d0444800f41d5501878448821ec10f201c300e4801ec032a08c306e48069c14ba016d84e88222a029b089f04488228c0f9a0db5044c821fc10f609e900c78061c1a0a0efd067181acc0d6208a5033b819d40cf208a700b6805340d9208a101fe8073605c201c585368294a029b0895043d821fc110a0ca70451821e40baa05af030d80534185e076f062780164027d016d843d821e40b3e01c480a6c228c10f6087902d78186c185e076f066c804fe0a4a088e802ec00c40046002d0017821fc10fa00a706198243c113e090d04488238c11be08db04748225410f6087904428225c194e09e90325804fc00ba0ead02e781734029a089d0118808941146089b03e682d740b4206b3035882ac4186209ef03338182412ee097d03b6814940a5a088f04468010c1876008100298222c13a20d3707158375c1345014d84878227c112e09e900118192c112a087b043f82214194e0031002e83ab40b9a05cf009f800a4005e087d0053830cc121a089104728238c11ae08df0474821e4009e0b150757816bc113608990554830bc047a08a303e681acc0cea0679030d8229c0ede052502968223c111a005906258313c01020d65001e8222c1bb20888802ec04fc121e089f00118225c0c9609e9044a821ec10fe08850653800c4005e087d0053830cc121a089104728238c11ae08df0474821e4029a06b30358827bc00ba05cf00e68229c02da09d700ec822741ac20db50757816bc11320c2f075282ee4034d01d9843d821fc11d2090d048782244113e0023044b8192c029a09e900e6805b413ae0efb044a82214194e005d02e6804fc0062002d0017821f4014e0c3304718237c11b608790118808941146089b0292814b416ba05a104478223418620159071a40736121e089f044b827a40046064b044a821ec10fe08850653801740b9a08e900a681acc0d6209ef009f800c4005a002f043e8029c1866090d04488238c11be08db043c819d40399) (ReplayFast.packedGroup 2 0xa310399828d4140205ad024c82e1c0b3e0aa8802ec0c7c051e0387017080ba401e602e704458264c134204e90275800a4113e08a70490823b40046005d044b827ac030e0109020c809141482031101418099404de089d003282c1406f207af01d681eec11490187844b827ac051e0029044f8229c11da08cb001182254110a08a303de801bc030e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x99304d0813a409d60029044f823b40046028f002e83ab4056e02ff01598079c00cb08a7045181ef4112e089f00118225410fe08850032818d40e82023703da81dd41136) (ReplayFast.packedGroup 0 0x17605c202e9007980b9c1116))))
def a12 : List (Nat × Nat) := [(17,0x660130042019), (20,0x3b81c20d1066030417c0af055829c0fc0710278130052019), (22,0x12805401a00820300148098032008), (23,0x2500b7057829c0d004101800a4032008), (24,0x12805b82bc14e06801c00c0052008), (33,0x2000f906602c014004c02000a404a005), (42,0x7c838419804c02000a404e007), (45,0x1980af0538130052027), (46,0x2520d106603040e206f0278130052019), (50,0x5801dc0e8070035c1a20cc06082f815e0ab05381f80f00710278130090019), (55,0x8003e41a20c105f00e4052019), (83,0x3100e406a03301900a804c0228108044004), (159,0x1f20cc06082e4098036), (166,0x3100ea07203501980ba04c0228108044004), (182,0xcc06082c409802e), (192,0x10006082f81700b005000e4052019), (194,0x8003e41820b505802b4140040), (199,0x53c08802400a0030010005), (211,0x5402100d004401c00c005202400a0030010005), (225,0x10007f83e41dc0d7064830817c0b805582880fc078), (226,0xf006702000fe07103701a00bc050027811806000e), (230,0x78033810007f03881a00bc050027811806000e), (236,0xad014f054022808803801b80c005202400a0030014008), (237,0x53c08c02600b0038010007), (238,0xee06602f816008e02600dc052027), (242,0x8003fc1f20ee070835c17c07e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a1037b826840f7e02a10390805141146006f0081827b4113e09eb044b8090411da099f04658008c050a029701e280a3c053e02b30574816740256013f00a48227402c6009f0040800f4111a054f045280b4c0316074303a282fcc111d009f84d08264c013e088b002d813a20567091904d08264c0a4a052d04478223403ba0ad6809fc228c0e8207af034981a240f6a028f01e28246413420993043f821ec13ba0b1d03c38085c111a08a502ad800f405a6008100c580774027d02a783df827b4113e09eb044b80904134208ed04cf8232c0046087f043d808941b2e089d044681d040a5a07af02ce81a240d260b1c8150c0514001e08a103df8228c00de0103037b827b4113e09eb044b80904134208ed04cf8232c0046087f043d80af4044a089d03a080a8411120919015381ebc04de0689034980a14051e0d970446814b4172d02a7837b827b4113e09a104c9823b407b202f301428222c051e04e9002d82932054306bf035c827ac112e02bd03df81bdc13da089f04d08264c11da099f044a8224c1106087d043c82214050e03d9017780bcc05d60285044580a3c053204eb027482dbc032204b9002d82804149a007f04a38247c0086094f052b40a1e11da09ed04f58227c112e02bd0112822740e8207bf04d08264c133e087f043d81ebc04de02850147809fc0b2a059d048f81494149a01dd0447409fe0aa60545010b4089604ca0163010fc0a140437029900c94085e0e8207af0108c1a2415b101458007822840f7e08a300378040c0dee09ed044f827ac112e024104d0823b4133e08cb00118225410fe087b044280f44028a059302ca82b7c0a4a052d044782234042202bd03ad81ae40d7e07af03da838dc14e6026f04ee8229404c20289014680a3c006a0d970703822240d260ac88108c2684133e08a103df805140b2a099303908084412260919044582f74111102118450826840f7e072104c98228c133e014502c981494111e01dd02968223415be05950037827b4113e09eb044b8090411da08cb0011821fc10f60217044e81d04042207af03da8229404de068903498277404c209b101448154c051e02a0810bc14b4111a089f04658008c04ca0187004280a3401020289001e809840413088900f1c1b8c11490145845081efc1146006f04f68227c1342099304cf82254110a091f00a28105c114a01e303da8084c0e42078703c18167417a6053902968223c111a01dd01088082411390213835c81afc14e5021184518228411960b8d05a9822241136003d05868082e010a00808104c22840f7e006f04f68227c13d6089701208268411da099f04658058c0406072105c681e1c1112059d02968061c111a0085056b4080e057a0b0905264078e13da089f04f58225c048209a104c981d040e860745044e8223c04ca016300ee806d600320ba48081c003c114207bf037b827b4113e09eb044b80904134208ed04cf8232c0046089504498220c10fa08790442806d40206085b04178078c114605350365816740e42012b04288080c082e08a503c381b6c0dbe0207871081ed2040708a3044f8008c0406074103a18227415ee088e8101c227c0f5e018b013780f14050901e384178216c0206024104768232c05760045020e8019406f60379042a81ebc04de0a41014680a6400660b6f00c88390c03c60be304268252c02bd01b58007822840f7e06f704f68227c13d60897012082684132608ed04cf8232c0b260b6d02ca83b240a6605370256814ac1146088f039082234057601dd00da81044080a08a503c381b8c0f6207b504448189406c2003d048c822741c0e00830100c086c175101b5844b8228c0576089f01208232c00460e1f044e80194160a0a43064e81ed40f0e08a48032c0e440732005d80c9800a6036202848007c26841332099304768267c11960023043f8224c1106087d043c82214124202df017080b9c05b602e900798229c111604e90275800a4113e005b002e8003c021202b3020c8091400fa003100418129409520487044782aa4116a0045003282ba4195e08a5010080e6407360285014183524036a01b1062e809641aa60c6e8100c22d40566010904ce8266411da08930441821f410f2037b01bc833541486095d04a68226c111a0c77052b8327c00a2089705b7807e6064e0d488032c229c008a08b5044f80914083202b3008482674133208ed04658008c10fe087b04498220c10fa087904428214c109e082f0423817b41a9e089d003281eec114a01f9066a8290c11360c9f0446407e6105e0853044f80914083202b300848267411da08cb001180e140732039b00198384c1a92082700f9c226c03870d89044440196048a010904d0823b4133e08cb02ce804ac00ca0b0501c780e1407320ae5001a800cc050a02830096804bc00260263048082cda00cb09db03d781ed40d1206930518801941361004584d08267c10ae0b6c8007c017405ce088b0174803cc132609a102748016c09d602e1045382484133e08cb043f821ec110a08a303de801bc001e089d03a081ebc0f6a068903498278c146209b10022801f40a6a0b6d04238167400cb0553025d40116001e089d01708229c01e608a303de80ba40e8207af0344821fc10f6099304d080b9c111604eb03da8278c0d2609b100378017409d2005b00148227c12420999046582254110a0ead015b80bec060208970032818d40386028d03ba814e40a6a052d004082234161a0045001e8226c1112072f03998154c167d000f84518017405ce088b0174803cc132609a102748016c05c204eb00148227c114e026500f980adc001e089680f9c1ef400de005b044f824841342099f0465801f400620b6d04178223c03d7041f070f4003e113e022b04518229c0f7a006f04d08267411da099f04658008c110a0ead017f80bec050a03c501468061c0b26059d00958062c0e7e0743044782d5415da082f03288003c093a01e784bc8119a031708a3045381ed40ee6076f03c281854114a089b01a082c02030f0539029282d54111d) (ReplayFast.packedGroup 3 0x2ee05660033044782234111200eb037181b94017600bf01dc82292031707bf04d08267c15d2059d048f8061e02560148804fc003c114206f704d081efc0542072100a28228c00de010304f68227c13d608970120823b411960023044a821fc10f60885009f80a14013e029701e280a34051e0889037181b940dc206dd0710800040aae027f00c58061c113900018452801bc13da089f04f58225c048209a104c98267c1196002304498220c10fa087902ca81674123e05390292814b4006a00330447822340026001100018000403ba011d004080524018a012d01d880944166d013f8132809bc1922089c804fc2464001e))
def a13 : List (Nat × Nat) := [(0,0xbe050025011808003f01f20f107703441980c105f02f01500800360130052019), (7,0xd106603040e206f0278130052019), (20,0x2c00e004001bc0c2058028013c08e020), (34,0x7f83e41a20c105f02a40f2029), (46,0x2c0148070032010006f03401840b00500278124040008), (50,0x179070032010006f03401840b00500278124040008), (79,0x7f83441980c105f01f80f006f0278130052019), (93,0x17c09b04a02300f907883b81da0d1066030417c0b905b02d015009804001e80ec05802600f80700290130080032008), (129,0x3fc1a20cc06082f815206f0278130052019), (159,0x4001fe0f9077033017c07e030817c09e04c), (162,0x7f83441980c105f02040f006f0278130052019), (195,0x14006082f410004101f00e0060020), (197,0xa003fc1e20d106082f817008001f00e0052020), (218,0x6b02d80ec05e02c015c08c03e01c00dc04c019), (225,0xd50660324152094044021409802c), (241,0x1e20ed06602b40f804c), (243,0x6c02e014e0a004c8250110087), (245,0x380130071030815c09e04101c00dc032008), (249,0xcc06482a4128088042815009802c), (252,0xa483c010007d03881a00a002d), (256,0x12906b01d80c205802b813c092016), (257,0xf907883a4190058028012408c03801800a404c008), (259,0x4001fe0fa07c83b81d40e406102f814407e), (260,0x1e20ed06601f009802c), (261,0x8c82a00700300148098048008), (264,0x3fc1be0d705d027012408a), (265,0x7f83f41f60f907883a41840a2), (267,0x4001fe0f9077035c17c0ba04e024811407e), (269,0xb083200d0058028012408c008), (271,0x70032010006803081780b00500248118040008), (274,0x70032010006803081600ae0500278124040008), (319,0x8003fc1f20ee06b830417c0bd056824811407e), (323,0x3fc1f20f107703a41a20cc06082f815a08003f016009e04c01c00a4040008), (336,0x7f83a41a20cc06082f80f006f0278130052019), (339,0x2500ff07c83c41dc0d1066030417c0a804001f80d004f02600b4052019), (345,0x2500f907703441980c105f02e415004c01c00b4052008)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5f0453815d40ad6056504478038c00a600a90020820bc107200810047820ac010900418019800d411fa08b90008831bc1b92008706f9830ca007f000100a181614001e08a103e5827ac112e09a104c98225410fe087b044281bf40ace056302b88223c114e01bf017780bcc05d600e3001f81b2c0e42004105a7813b4097e0a2b0423812ea0083091f001180a5c13da089f04538102c029209eb044b809041196028d0417800cc11fe0827044780a64133a09990476821fc11260883043e821e4110a04a5024382aa4116a0423005982134055e0190801fc003c114209eb044b800040ace088f00718050c123e0023014b827b4113e057104538102c029202eb017980bbc037e056f02b181bf40b06058503e580a3c051a024104d08232c11260883043e821e401220ead015781c8400de04d7002d8020400820033001f820ac01660c67008d8047c00a1003f84d082664007e00470042c13541111006f848f8008c052e09ed044f8229c081601490146827ac112e024104d08264c119604ed0042801ba01c708cb045b8233c00b200130060c0594189900b3814a80fcc14ae036301f18259c125203a500748027e00220b368048c0a64051e0999047682dbc03260191003d806cc11860c5f04818024418dd0085841c8223c00460893044a8303c18320879043e821ec10fe0c35044182214145604bb025f81b8c114a011d008780484111a0c150602822ac184600850215810cc1836003b00088307a010b0509028581ca400fb083b027b401be114e088f014c80a3407e609ed044f827ac112e024104ce8264c11da08cb00118224c112a0c0f060c821fc10f60883043e821e4110a0033001a8004c0036001107038010401c603e3049483054180a08ab06118307c11520c3306178372400cb04250460816dc032d0041814780a5407e6007d004080abc117e0a5701b1803ac12ce03e28000c003c114209ed044f827ac112e024104d0826741332099304768267c11960023043f821ec110a00010453806fc05de02f3017a80bac111604eb02748016c00ca08a303e5801bc013e0ead015781c8414560085014280a5c051a028f00598247c0182059d0081804ac13b604c1044780524111204bb02428125410c20839004082aa4006608bf001e801041052088d021182a841d3d00c1848f8232c00460539029a814940a5a003300408223c111a00c10078c04c4029100b384d08267c0b260595029a8130402890085803782684133e08cb00118224c1106087d043c80f3c079a03ff0205822940b260595056f815540a6a0525029682224111e088d01598021401e20033001a803ac0006001305c14027e004608cb00078228413da089f04f58225c048200010453806fc05ea0065045181f2c00de00b301798264c1342088b0274823b403260191004f806cc117a0e43005d80214051e0ad1001980a14028e0ade8059c227c134208ed04cf80a64033e018b01424027e001e08a100328228c0f96006f00008229c05e6088b017a8264c134204e9002d813ac05d602ef00df827b4113e09eb044b8090411da099f04658008c11260883043e821e416de019300c88058c113a009f014280a24079e03cd01ff8102c114a059302ca82b7c0aaa0ae7029a814940a5a0889044782234056600850078800cc161a00eb00048226c0166062b03978295c02aa060c804fc22840f96006f002d827b4113e09a104cf8232c052e03c5014680a3c013e088f00848062e07fe040b04528164c0b2a0555029a80516056608888084c21e41126087d0441831b4114207cb0037827b4113e09eb044b809041342099f04658008c02060539029a814b40066007d003f80acc111a00c1048f8253c11120595052b813040aaa02d5071c82292020709a104cf8164c0b3a091f00988061a013f09a104cf814940062091f02c940196000208a701798222c05ea099304d0813a400b602eb0177806fc001e08a104f68227c13d608970120823b41196002304498220c10fa0879008480aec080a0065052080fcc051e029905b780644013e07cb005d8040c0706034b01aa8295c111e094f0242801fa020708a704d08267c11260883043e821e406de094b052b80cbc12be032b044680f8c114a052d0550832ba0177005b045a8230c15620487003f4027e10fe08930441821f410f20885064e80dec06f2088f01a58252c092a0a57045a82aa20003000f0450827b4113e09eb044b8090411da08cb001181bdc0206009f008480aec000200bb003280dec06f2095301ea82574004608cb0476827b413d6089f044b8090405760225044e81d44021207bf04d08264c11260883043e821e40f5e026f034481a4c1482028f014c82dbc03220145048f801f400f601dd046182f9a028b09a104cf821fc10f6059302ca8143415de088d0062c0cd4114900bb80078228413d60897004f80aec020607bf04f68227c048209a104768267c1196002304418221411260895060783064181208ad06008309410fe087b043e821e4083a041102c981654114a050d02a3815540ab2088d0444824641b2e028f00cf82dbc032601b100d980a2415a2090504668372418660c1d0611822ac180a0c150741823cc135a0ad28000c027c0206000f045081efc0dee09ed044f82684133e00bb0000810740822059302ca822940ed2075f05ca402fe0f0e07b48000c228413da089f03df804fc13d60897015d80424048209a104768267c11960023043f821ec044a0a41044e80a5c078a028d014780a9c11120287013f81c84171a05950435800020177000f0450827ac112e009f015d80424020607bf037b827b4113e024104d08264c11da099f04658008c07b202f301e880f541086086d05208222c00ca038302c980a34051e04e90296800cc108a088d0062801fa013f01030007822840f7e06f704f68227c13d60897012082684132608ed04658008c1146006f00a280a840e42009f01ec80bcc07b603d301ea80a141116029701e280a34052a028f02748016c031605390292814b40175) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa568023c232c051e0913002982934051a09ed044f827ac112e024104d082664133e08930441821f410f20b85004080aec0086008f056d831bc113a08fd0576400fe0522028f014680004001e08a104f68227c13d60897012082684133208ed04658008c1126089506078306410fe087b0441821f410f20885048f8050c0b06003f04458234c05e6) (ReplayFast.packedGroup 1 0x20c0bb405e200e300298317c149a00a90020814e4008e0837056d8227404ca0163000c82bb40326020f045c80abc06ca))))
def a14 : List (Nat × Nat) := [(0,0xd1066030417c06f0278130052019), (31,0xb083e41a20cc06081bc09e04c02080e0052019), (32,0x32605842ac14809704a023010007f83e41e20d106603201820ba057028813c09204602280de06102c014009e04c024810808003e01c00dc06002f01480880400190090038014008), (50,0x5201ae0c8053025811c08804381600a004900a802000c005), (62,0x1e40c105d02d81660a204c8248082019), (79,0x2d01080740370110070032017009002800c004), (93,0x4a01980af05381a009804501c00a4010005), (95,0x10007f83f41ec0ee07682f817a07e), (96,0x161043013c09202600b0038010007), (98,0x1f80cc03c81d4098035), (113,0x58409e04901b80a4032007), (120,0x14004001fc08203c01c00dc060020)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88304428014c008e08f10725826bc182603a28049c302c18210059846780164011f0165062b402061342099f042d82db200a7088304428224c112a0c0f060c83024115a0c0106128011c134e0e0d060e8302c18460c11070b4011e112608950607830641106088504548011c184208f50479823bc17fe0c1506018301416ca08ab060b8308c18220c1d001fc302c007b09a9060940006000201030447803e4001f000100818223c0082000f0450827b4113e09eb044b8090411da08cb0011821fc10f6005302b1815c40ade08a700df80204007e019d014680a1405120405020680ffc114608a50573800f40326019100b1806cc0212089d00a78055c117a089b062d81cbc0c560919065b8222415de0ab4801ec003c114209ed044f8000400a605710453806fc11da002304f58225c0482003f014680a14081a040b02028228c07fe08a500548223405120ae701e5806740136004100818223c010202eb0177815bc0ac606fd04d08232c10f2087d043d821fc186a0bfd044982254181e0c190441822141d5a02af039081b8c190e06db036f8222412320147001e8235411a201b300498025c184e004700cb81574124e090705ff830cc182a0c0306e48301416ca014f04558305c11360c23060881cbc183e0c0b03cd8306c181a09a9045781dfc00ff09ff0615400fe0002005302b88229c037e004100078228413da089f04f58225c048208ed04658008c00fe01b3004780a140532003f00c980aec1145008f843d821e4004608ed00078228413da089f04f58225c0002004100818223c00a6057104538020410fe087d02b1815bc00fe08d10023830cc185e096906e4806cc11b201bf012082684133a099f046581014081a03ff02058228c114a0043001f802a40512088d05738000c011e003305768006c0a72089d02c8818e40ab20467021f83254057a06cb0076c064c00f7019f003d401fe004608ed00078228413da089f04f58225c0002004100818223c00a60571045380204037e056f02b1809041342099d04cf8232c10fe087b043e821e400fe0285014481014081a03ff02058228c114a0ae700478006c00320011044e8011c18660c2f06e4825a4008600a904468000c00660539031c82d040b220467044481564087e091904668325415a202bd005cc1b2c00f500a984d08267c0a5a0a788047c22941342099f0011821fc10f608930441821f410f20035001d814e41202059102a782bbc111a08fb00018001c159d008180df80904119608b70467801640026016506248038c01ca03cd01424014e00020103044780104001e08a104f68227c13d6089701208266411da08cb00118224c1106087d043c8222c122608d3017980bb405e200530453815fc021e08b3045b8004c02ca0c5106248313c18c20c45001a8039401da0c5500cb802a40076096504988064c129208fd063c82a8c17960ead015d8023c114600810090820c4105a089d00af82bc40171010f84458234c00fe000101798229c0aca057502bf80be412260103044780104001e08a104f68227c13d6089701208268411da08cb001182254110a010f075680aec0e4208a3009580a1405120261045282e340db606df04448388402860147001982bb40242089c80a3c008c10fe087b043e821e418b608cd00a34050e11960023043f821ec10fa087900a18316c1172014786e4830cc008e014580088318a028708a304658050c0a720c95009081dcc1136089d039882bc41119014384518008c10fe087b043e821e416aa0035044e8004416a60047044d830cc0615012b84518225c04820023043f821ec10fa087901368099403620047044e830cc1b9201210095800cc118208b905f88065a0257019d062d8049e117a01968090c14e415b5010f84458014c11a60913044f8225c048208ed04658008c10fe087b043e821e4021e026d00d88011c03260c3300cf82fc41b920083845d8020a021f088b00298244c113e089701208266411da08cb00118224c1106087d043c80a1405120261045282b9c021e019100cf8068c17e20083005482414023f08bb008dc023c18dd010f84658008c021208c3045e82b44010501098011821fc10f608930441821f410f20dc90635830cc008e08f504778004418c6025b00f0800ea00ff000100818223c0082000f0450827b4113e09eb044b8090411da08cb014c800fc01c608a3015d8064c032201b1003f4040e0ace056b00ae8222a00ff08a301cc801fc111605710453803ae080a0c9c803fc010411960023043f821ec10fa0879048980bcc18be08a7045e815d40aca0dc900378011c1865004182b6815e40ae60aa50445400fe007e000f045081f2c051a000104f68227c13d608970120823b411960023043f821ec10fa087900208229c037e02f304458159c0ac6056f04478038c00de00470619830bc1b92096900438006c0032089d003f83ab40576002500198000c000a088d044d803a60a5a00d9839a802ce0c56076c8012c23b413d609ed044f8225c048207cb004380064113a001b04cf826840086099d029c818e40b2200250233401fe0532028f044b82674132608ed00c98064402ce00bb02124009613660019044e818e4004a0539014980a740482087f005982234087e007f03b6832540e6e08a500938031a00ff0025014980a3c119602bb041b820f400fe00cf806c8033a0167053902a7810c40a0e08a5044d81db40123014f055c4021e0532028d044b8232c00460035001d814e41c860003000283ab40576088d044d802160c8a0af28037c004400cb08d10632401460532028d04f68227c13d60897012082674132608ed0011821fc10f6087d043c800cc006a0e07000d80044008e0c33061783724090e00648023c224c112a0c0f060c8220c110a08a906d68307c13520eb68020c00fc001e08a103e580a7c05320291014780a34000209ed044f827ac112e024104cc823b411960023044982254181e0c19043f821ec1106087d043c822140ae2057502b5815941116088f04898234c0081) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x895044282d14123208eb02588121412360891048e8228411ce08e304e58050c08be0465022a8112c16e6056f04f38164c02930097044c4050e1236089104e5824441116087f043d82254110a0b45048c823ac09620485044782474114208e30470803e400760007044d8050c0f96064502c9801040ae200e5045380da4028f037503b74050e111e08910451804ac00820571007280d54114d012b845182244195e05930574822940fa208a7019a8043e06aa037e8084c239c11c20c890366839820207087f043d82254110a0b450473823ac095e0e4706448398201f3087f043d82254110a0b45007a80404111e08a3004dc121414dd009783df81f3c0fa208a7044f8014e04d602848023c22541126) (ReplayFast.packedGroup 0 0x287))))
def a15 : List (Nat × Nat) := [(0,0x68833018206f0278130052019), (7,0xd106603040de04f02600e0052019), (18,0xb083e41e20e80688330182099042013008003801b80a4032005), (30,0x1b1c13a05a), (31,0x1a7c13a05a), (32,0xcc06082fc09803f), (35,0x2c9833013c04c), (40,0x5841e20d106602e815e0a904f026009803801b8064010006), (41,0x16007002000fe06102c014009e020), (44,0x171043013c0920370148058010007), (50,0xb082780bc04f01f008003e016), (55,0x16104f017809e03e01b808003e019), (61,0xa482a00d003801800a4048008), (63,0x1c0c1e60ea07201a80cc064), (64,0x7f83e41a20c105f02a40fe029), (65,0x12803400e00600290130034010005), (66,0x8003e41d00d505c02d4132078), (67,0x2c210007c83301900c102c0140098038014806402c005), (71,0x171043013c09202600b0038010007), (72,0x2a80d403e81e40c205802a8124028005), (73,0x36319d419804c), (75,0x2c01010788330182058028013c098020), (77,0x7c83c41700b705782a4110028), (84,0x4001fa0f9068830416a040), (89,0x8003e41e80e806b8354170078), (92,0x2500f907883a40d003801800a4048008), (103,0x2680b401e00e006e035013809002e014), (108,0x8003e41d00d706a82e016a078), (116,0x8003e41d00d706a830416a078), (117,0x17807c01fc0f2068030816006e019), (118,0x6402a00d0058028012408c03801800a4048008), (124,0x1e20cc05c02bc15204c01c80d4050019), (129,0xa403c41980b805482900b004c02300c4050008), (132,0x14807883a41980a902c013008c031), (135,0x17807c02000fe07903a0160070037), (141,0x46013008402b0128088038012006802800c004), (143,0x230098042015809404401c0090034014006), (144,0x8003fc1f20e806b8304132078), (147,0x14806401600a00490230034010005), (149,0x2f00f8078833017c0b805802800b004c02000e006e035), (161,0x5e02c013608c03a01980b805782a41320940490230114086034816009803501880b404c016), (162,0x11904f017807c037010007c03200e), (163,0x8003e41ec0e806c02e00ee069), (164,0x2c010107883381980c102c0140098020)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b704c28121c1b920a6f05f0812d414ee001704518225c04c2004102b78159c0ae2089f04478229c06aa0405014f80fcc07320299064e80dec03260191007b8053c111a089b0535810c40c5a0465044e825ec02c60a450133822640dfa09e70153c38f40543069b02f440a7e113e040504888222c123a08a104738238c050a0bfb0135809c4113a089900d9c279c028706f907124007e1236089100088272c1222088b048e822841232087f043d82254110a0b45046c823ac11c2087d0023830cc10f20aa90617806cc003e01430446811d4096a010300afc122c18a9001f84758246412360911048e822841122001104e5821ec10f2087f043e8011c18660c2f00d9822141552088b044a82d1411c2015f02b3815c4111e08a700098007c00420465023082274085a096f0319818e4111a04af00818227c114600f7064480e44053b0355014ac101406f50047844a8224c110608850023826ac134a09ad06d483a0c182e0c050608822ac05270c0b0148c308c1baa0c1280afc24441116001702428223c12360891048e8228411d6001104e58164c0f9e089f03e58228c0fa20caf04528246410fe087b044a82214168a08e704718238403660013001081194085e096f044d8040c02ab029907094005e1236089100088272c123a08a1048c821fc10f60895044282d1411d60be1025a829dc02be04b08008c24441116091b044882474114208e704758238c11c2087f043d821f410f20881000b80554090a048704478004409be098d04c48164c1132004703e58025c186608a30146830bc051f00fb007cc004c0069001184888222c02aa048504478121c002e0881048d82244123a08a1048c821fc10f60895044282d1411d608e30470821f410f200f9025781b2c191208a3007d80044006a019d01c28040c03660c2f06198011c0ade0593057481f44193a08a68008c228c1102091104458246c1122091d04508239c11d608e3043f821ec10fa087900098004400360e070617830cc008e056f023581a5c0b260ae9033b81f44114e089f0143c0a1404b70399064e403e6110a087f04888222c02aa0487055481214111e001704408246c1122091d0450821ec112a0b450475821f410f2096b0237811d41346088d04f38226401f200130617830cc008e09ab04d2815bc195e059b0128c048c0ac100f9848c824741142091104458220401f2015502438005c123608910473823ac11c608e1043f821ec10fa0879001a80a34012e059302b78011c18660c2f00d98050a02ab001704888222c12360891048e822841232087f043d82254110a0b450475829bc17c204b5053b812c4112e015f012d8261404c2089f00aa8094204c3091b04758237413da07cf04d181644099200d2812dc21fc10fa091b0448824441116087b044a82214168a0017048c8247411420be10475812d414ee04b100af815bc008e0c3302b38223c110208790554830bc08ea01b300098050c1119015f844b824441116091b044882474114208e704758237410fe087b043e821e4110a059302cd81c34098a04e9006982614131a098900af82aa411320047014c822d418660b6f06e44005e1102091104458246c1122091d04508246410fe087b044a82214168a08e704758238c11c2087d043c8263c139e09c7000b8227c008e0ab106198121c18620a6f05f0829dc096208a3044b8055404a204e9037a81be4114e08990202809ac1482028d014c8390c006d02518451822041222088b048d8224411c608e102b3815c4111e08a7007d81014006a01bf81c28327202ab08a304888222c090e08b7044f8220412360891048e8228410fe087b044a82214168a08eb05b38109402aa0cb502748223c0ae20e070453816dc080a010900b4c0e4419390155844f824441116091d04508239c11b206f5037c81bf4114e089901358101402ce01b7014d82902002f087f043e8246c112209c70023830cc131e088104888222c123a08a1048c821ec112a088505a2823ac10f208b506e480554002a0017000982274111e0567024282fa4196a0bd7025a829d4147206eb023d8280202ab0879043d821fc10fa091b04488271c008e0c33045a8372412d2091d045082464112a088505a28236411d608e100aa8050c111a0475025a8040c00560c5480aac21e410f6087f043e8246c112209c70023830cc116a0dc904e48267c131e088104888222c123a08a1048c82254110a0b4504758238c11c201bf044c805a40df202510146832d402de0155001a800dc111e0e3d0446810ec01f60b81023a82c740a1208a3025781d840b3101bf843f821ec112a088505a28059402ee0897072381b34037d0169843c821ec10fe087d048d82244138e00470619822d41b9209cf044f82724133e098f04888222c123a08a1048c8239c11d608e3044c81be404a2016900b7822741c7a05e9058882e040d1a069102758229c050a09db02068166204a3087f043d82254110a0b45044b8391c0d9a05ab00dfc25cc0ba101b38442821fc116e0aa90445821ec112a0b4500d18225c13d60e470366825ac12e605d106fb806c602ee089880d1c221410fe08b705548222c1122087b00b48059402de089d044c8279c131a06f902f48268c1c7a068f04bf82e041362019f86ed8166a02870885043f822dc1552091104458246c1122091d04508246410f6089505a2823ac0286002b0537812d414ee04b10451825ac0212019d01c880a6402aa09cb00af8164c1b6e057104478229c01ee035505cc80dec06fa08a5020280ce4113e089b00c5c18fc1559015f84888222c12360891048e8228411ce08eb04718025c0e2e015d86a58226202870885043f822dc1552091b04488247411420919043d82254168a08e7046c823ac11c20c45062a8311c18920c4d0081825ac12de0109025880554139601430730824441116091b044882474114208e704758238c10f609eb06fb8268c11320cf3004b8164a02ab091104458247411420919047182384110200f9001a4050e1222088b043f821ec0285) (ReplayFast.packedGroup 2 0x405002940986111a004b0440824441116091b044882474114208eb04718238410fe087d0023830cc10f608790442822dc12d20dc9053e8000c0066028d000b8229c053e00f784f68007e0f9e0718800bc1efc0dea07208008c24441116091b04488247411420919043f821ec112a088505a28239c11d608e1043e8011c1866087900088272c003e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3fb044d822940e5602bc8160c21fc10f60339019a80cf4113608a5015ec2bbc0cc202b782f78183a056708e704718099c113d02af84738238c13da09e7044f8226404cf) (ReplayFast.packedGroup 0 0x24706f10272828040b2a0123016080dfc1aaa))))
def a16 : List (Nat × Nat) := [(8,0x3301700a902c013006202d), (11,0x7f83c41d80e806082c015e070), (15,0x7883b01d00e10680304160070), (35,0x164c19804c), (123,0x3c41d80e80708304160070), (124,0x11804c01600700370100064010007), (145,0x2f013408003e01e20ef07503901c20cc06203081820b405802bc1440a004f025012408f04501fc0f207602c013008003801a80b4048019), (161,0x7883781ae0d006782bc10e04e), (170,0x14907002000fa07903081540a0020), (174,0xd006602c015e0a0046022009c04c), (175,0x2920af054829c10c04600b0038010007), (180,0x14907c02000fe079034016006e019), (197,0x3f41e20e106a8280132060), (207,0x3b81820be05d82e01600af050023808002e), (209,0x7883301700b00500220098049023810005c007), (216,0x19c0cc063813008e007), (217,0x3c41bc0d706782bc10e04e), (223,0x11907c02000fe079034016006e019), (296,0x7e02f41740b4056027006a02d), (301,0x16107c02000fe079034016006e019), (304,0x7403301680a504c021c0f205802600e006202d), (307,0x16007001fc0f206102c014009e020), (323,0xf807002000fe07903401840bc05802800dc040019), (327,0x11804c01e40b00370100064010007), (328,0x1b1cbcc59306d0288138022), (329,0x1a7cbcc59306d0288138022), (330,0x17807c01fc0f207603401840b0038), (334,0x17807c01fc0f20680308160070037), (335,0x2c00e0066021c0fe07902c013006202d), (336,0x7f03b81c00da06b034019e0c604f02380bc04e), (339,0x3f81dc0e006b034019e0c604f02380bc04e), (343,0x160078834419807f03c8160098031), (345,0x16007003300fe07902c013c098031), (347,0x7a03cc1b80db06a8310128054)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e1050080bee0e7602f7839381dd205e3011304488248c1142091504458008400220889043f821ec112a088505a28041c05a608810293814bc05e2023901168226c113a0ccd055480bd61302059f0217835fa05e3088d00108248c114202d30440819540d9a091504458247c00220889043f821ec112a088505a2823ac11c208dd043e8011c1866087902e68173c05e2089d01148088c113e089b04e682ab416ba05a1045282ac41862011d019a8121c12f604b30231811cc086a02f3861f8031a05e3002104918228405a60881032a821fc10f60895044282d140d9a05cd0447824541116091f00088222411b208e1043e8011c1866087907578333415520c2f0237825c40b3e0a5f044d8122c046a089f04e682a2c162e0447045380bbe189202eb809880b9e06aa00e48169c1b3410fe087b044a82214168a024f016980924046205cf0558809860b5e089c8089c008410fe087b044a82214168a08e70130814cc0a6a08a104408228c1246024f0122809240462023d044f82274113609cf002780ad402260d988010c0b9c114209230448800840a66053504408228c048a0249044f827a4112d002181738228412460891048b8222c1242099f00088222411d6087f043d80084057202eb044b809040492024d011d808bc113e08a3044d822740f9a0add02c9816440ade0cd102a9834ec136102eb84f481b3c113e0245045140ae610fe087b044a82214168a04b107248012e090e046f05544008605ce08a1049182244122e088b04908267c10fe087b044a82214168a08eb0440800840caa09e9022f81184113e024303678228c046a0229044d8012c11390243843f821ec112a088505a2812c41c92017d8243825bc15510021844080b9c1142092304488245c1116099f00088222410fe087b044a82214168a08e7046c823ac112e0161023080084195a0445044782274045a022700be8228c113e0b4103e682794114a0593044c801040ae200f3045380ff406ce0a888010c2204112e0161017382284122e088b0490800441112087f043d82254110a0b45047582aa408de04af025a80ae4090a048b00108223a02c3064f01218227a0043087b043c821fc10fa00470619830bc110a0aa9044b82204133e08e7046c8238408c20b3d00108226c04660161044f82794113202e980b28065618aa01948173c267c10fe087b044a82214168a09ed04f58227c112e02270120808cc0486023f044e82204113608a3029e80b8e08c2004b859e8111415610011843f821ec112a088505a2823ac1232091d048d824441142089104458004404c2004b04cf827b413d6089f044b8089c04820233012182274110204610170c226c088a0247859e82aa2009708a104488098410fe088500258091c090e0aa9016f8228c05a6088101708092c0caa08968170c220410fe087b044a82214168a045f059e825bc11360e47011c8225a05bf06cb03e58164c05ab04e1038d40b4e10fe087b044a82214168a0249011e80914112e089b044f81b3416b90261843f821ec112a088505a2814cc0a6a08810451809240462023d012780914112e089d044d8227c0d9a004e8123c22440096087f043d82254110a0b45053782f84114608970125808fc113e07cf077d4012e10fe087b044a82214168a09cf04e58227c1102024101228091c112e08a30366814d40bb60e488008c24441116091b044882474114208eb043f821f4008e0c33043d821e400220533029b814d40a56052304408228c111a088f01308229c02ee028d01c280abc009609cf02c68227c05660405044c832740df2029f864481c6a02ef08e30470800d40066001307534012e0096091b0448800440a46088f029a8228c04c208a701aa814ac111a053704888222c123a08a10475821fc10fa00470619821ec10f200ef00ce80a34070a02d300bb822640df2029f061780b540e360a6503e880b6e114a02d7819a80dfa05ab091b0448800440a46088f02998220400260535045180984114e0355029b824441116091d0450823ac094e0109027482324008200e4814fc2474114209110445822640df2026104538246c1122001102918223c0a6a08a30299822041232087f043d82254110a0b450475822dc090e029f0259813a40212056f02da810941a4e001b800d8113a02ef087f043d82254110a0b4504758012c05a609a301c280a34033a091b0448800440a46088f029a8228c04c208a701aa814ac111a05330440814dc1222088b048e82284123202b300bb8121c09660a5f064480424112e0c9d05cc834c402c6040504528226c113a06270546405de033a091b0448800440a46088f0299822041222088b048e822841232087f043d82254110a0b4504738236411d608e1043e8011c186608790554830bc12da00130164812cc09160c4500b2805dc0ba208968169c0a34033a091104458246c1122091d04508246410fe087b044a82214168a08e704758238c10fa00470619821e4130a098d061782264012e02c9025980b2e09c6071a8164c32240d9a02c785b78225a04c3091b0448800440a46088f0299822040a6e0911044582474114208e704758238c11c2087f043e8011c1866087b043c81efc0ae206f5013081c6c094e0c890366813a4112e098504c6830bc1132001305b780b16033a00348130c24441116091d045081bd41236089102b8800440a46088f0299822040a6e08d904758238c11c2087f043e8011c1866087b043c8264c13d609e702748225c113204870245830bc002601650091c31140069004b848d82244002205230447814ac111a05350451814cc1102053704888222c123a08a1043f821ec112a088505a2823ac11c608e1043e8011c18660879025581284009602610554830bc12d6047b04b7825cc00260035006880a34070a0123045381efc0ae202c1837a813a4057b0993038d4048e1146091104458246c1122091d04508239c11d608e301aa80abc13460b7304c6822640566009704468228c112208a1044a821fc10f60885038d81bac0245) (ReplayFast.packedGroup 2 0x8990452804c406ce023b813b800e608020a868006c21fc10f60895044282d140ca60923045081b34004205cf02e682204122a088b048f80044111208d904718238410fa00470619821e41d6605af0554830bc08de059f00098297c1136048b0006831140071022f845182284112a08850120808ec045e089f044d822740f920a5905ac81bac0de2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x889043f821ec112a088505a28239c11b208eb036680bc41146053d0329814fc0a5208810447808bc0b9e000d044e808ac1d12089f052c82d640dea06f9037e81b8c114e) (ReplayFast.packedGroup 0 0x2f18365822040492022f8126808ba001b011304488248c114209150445800840022))))
def a17 : List (Nat × Nat) := [(6,0x3301920b90548164098031), (8,0xcc054813006202d), (13,0x6b02d813c09804b824806e019), (16,0x1a20cc0548164098031), (28,0xfe06701fc0fa07603701780a004f023010407c00e), (37,0xcc05782b41520a7052828812404c), (137,0x3301820b90548164098031), (145,0x4c02180b004601c009804001900b0038010007), (176,0x1b20cc04c8164098049), (187,0x15a0230098045016007003701a80c403200a), (190,0xcc05782a414e0a5051025412404c), (202,0x6402180d0050024811808802600b0038010007), (279,0xe806803301600af05682a40f007002c8130092019), (285,0xfe06701fc0fa076037015c0a004f023010407c00e), (289,0x1d00cc06082e01600af0548254098028), (291,0x6c03541980b805102801320920440218098018), (304,0x1980c9063821c0ac04c), (335,0x4001e20ee06802c00e0069), (348,0x1d00cc06082e01600af05682a4098028), (350,0x4001e20ee07402c011e070), (352,0x2000ff07883a017c0b005782980e002e), (354,0xa482600b0038010006402c008), (355,0x14806603200d0058028013c098007), (356,0x2900f10748330152058028013c098007), (357,0x10007883a01a00b0057829c11e070), (361,0xf106803301920a903c8164098019), (362,0x10007883a01a00bf05802bc14e070), (363,0x17807c02000fa07903b0160070035), (365,0x5e01f80f806602000f207602c0130070035), (367,0x7c83c41a00c105c02c015e0a905382800e0040), (368,0xd806b83301700a2050026412e0920440150098018), (369,0x1b00d706a83301700a004c8220098018), (371,0x13605b01fc0f203e01c00dc04c016), (372,0x6402180d0050027812408802600b0038010007), (373,0x13605b01fc0f204101c00dc04c016), (375,0xb604301fc0f204602080e006e02600b0038010007), (376,0xf907883401980b005782b41520980380164098049), (377,0x5a02100e804401e00e006a02400a0030010005), (378,0x3541920ad0548264110085), (379,0x8003e41ec0f307403601aa078), (381,0x8003e41e60e806c035c1aa078)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57105d540076116e08e7047182384051a0299001b8064c003a016b80b581092045702290475821fc10f60895044282d14002208890448814d400a2076303658228412420917044583294111a0879043e8011c186602230237830c400060ab104c2811cc094606d100068239c11c608e102c9816441b6e057102ab812f4111e08a70276803d405ca03fd00bb82b2c051a031d019f80c64113603ad031e80a0c113d02298475821fc10f60895044282d14002208890448814d400a2076303658228412420917044583294111a0879043e8011c186602230237830c40006004d00068239c11c6045b0322819341682089b044f8229404aa033f00a781054155502238475821fc10f60895044282d14002208890448814d400a2076303658228412420917044583294111a06c5036881b3c009a000d04718238410fa00470619821e4096a048702458121415520c2f04478260401ea00130651815540aa608a501118164c09be04e1026b82e0409a202cd06ac8089c006a003b03228001c11350227843d821e410fe087d0023830cc185e08e7046c82384033a0c45072082dbc02de089d044c81a1c0bcd0223807a8239c11c6087f043e8011c1866087b043c8272c139e0177044f80674051a0415072080a0c113a025503158226a03c3014f00a8830c41302046f06bf812d400160d85065140726001a001104448238c11c2003305868002c02c70bd104464014611220535002680034002208890473823ac11c608e10038822840f960223003b8244c111601c904cf827b413ce0b41056e8164c1b6e089f044c822940ade0571044780004114e0163013580ffc113a0285031c8038c00a101c984898222c00f20077045080134001a001104448239c11d608e30470821fc10fa00470619821ec10f2071b038c81bd40df206fd03718229c113208a500b1822740c72062b031a818c41136089f012a809ac0512028d014c800cc16de019987218372202c70899003c801dc009a000d04738236411c608e1013b8058c036e01c100e480a6c03320193041a8191c0c820033044f80a2403c2089a8111c22440a6a0071045081f2c009a000d00088222410fe087b044a82214168a08eb04708237410fa00470619821e4096204af0237811b408e604710558830c4191e088d04ba81234092200030447803d40446071b038c82894098e04c305008268c0b3209cb0020805dc01de0c3700a78226c0c2a062b044e8381c01ca073d01ae81dca044700110444821fc10f60895044282d1411d60891029a812bc08da088d0258811bc1562048d0447803d410f2087d0023830cc1862000300258222c08e60071045081f2c009a000d047182384133e09ed04f382d040b22089f044c822940aae04c3039080be40336089d031c818ac1596033f044d4066e11ce08d9047182384003201630132800ec02fb01c100db401360022088904758225c0d9e004d04f5822841242091704918222c11220535002540136112e0635044e8191c113e0651032081b3c001a00110444823ac11c608e1002682244123e091504918222c1142004b029f814a40eca088f038d81c640dea06f903718229c113208a501ff82bda0097087f043d82254110a0b4502588012c095d004d844b81b3c11d605350038822840f96004d038c401c600220889047582484122e02b904454013611360879043d821fc10fa004706198225c0d9e0015045b83724000a0535044f8003400220889044a82214168a08e70471823840dc206e3073e822940ba2025504be816a414de0899003b8099415a90015829a8003400220889043f821ec112a088505a28236411d608e30470821f4008e0c33043c82aa4185e046f000a812bc124200770489801c411420035044581f2c188a071b00b9800860df208988006c05f4001a024f01268228c0ca608968006c05f40042087f043d82254110a0b4500cd82244001a09cf044f80914048202370115801341145019b80be80084002208890475824541246019b044582284049208a30365808ba001b017d00068008410fe087b044a82214168a08e7047582244044608a30124809140462023d044b8227c113a089b016983bec009e0c8b03e081b4c1b8608a68111c21fc10f60895044282d14046a0241011b808ac009b0897044d822740d9e0e0f02cf801340b9d017d80068008410fe087b044a82214168a088101118228c0cae022900be81b2c1142092304488272c08c202350113808cc05c2089c811ac224410fe087b077e8227a02fb088101118228c0cae000d00088222410fe087b044a82214168a08eb00be8117c13960891048f82454096204af00258222a02fb000d043f821ec112a088505a2823ac046a0891048f82454096204af00be8222a046b088101118228c0cae000d001080044111208eb044a82214046a08a103e581dbc0e36071903b6828cc143a0a25037082802046b08eb04908245c0486088a8114c2204044608a3032b800340042087f043d82254110a0b45044b8066c0d9e089104e58117c047204608111c2204001a002100088222410fe087b044a82214168a08e704758041c112e065500cd822441396045f0230808e40d9a06cf036982284122e088b011182ac4130a048706678268c113a0d210114815c41b290223843f821ec112a088505a280034020e08970010822040caa019b04488272c08be0461011c81b34114209170445824840da606cf00088222411ce08eb023782cf41ae204b5044d8137c046a022302c98227c0f820d98811cc225c0b9a05cf04b8808b612f60ab080cdc225c001a0021043f821ec112a088505a2823ac123e0923045081b340bb60e468089c220410fe088506678091a020f088100b0808fc0472022d044f8226c113a09cd017140036004200110444823ac02260891048a8248c111608a100068225c05e208a3008380924047e019b011c808b404960881044f8226c113a0527029782734111e088d058b82ab4114e08a5009880fec023a0d4d017fc0e3c163d02f18450814f405e1) (ReplayFast.packedGroup 2 0x87b044a82214168a00110444822440a6a005103b181b2c11420921048b8222c194a088d043c821f4008e0c330111811bc1862000305588128c0da206cf00268003411ce08e301158273c113e0415000e822740c56089b00f082aea003b089f048b8222c130a000d043f821ec112a088505a28239c11d608e30470808941132001d05b08229c006f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xca504468088c0946046f023982ac418620003011480784114a0a8f02aa8227c0b32057102b38229c111e0409007a8007402ee089d061b818ac1da101e18114823ac10fe) (ReplayFast.packedGroup 0 0x1eb))))
def a18 : List (Nat × Nat) := [(6,0xcc0548164098031), (10,0x7c83a01a00cc06082a413008602b8130062019), (14,0xe006603201820a9053026010e08003881a00ae04c02480c4032014), (16,0x1e20ef06602bc09c04c), (27,0x7f833c1820b0057829811c02e), (37,0xe806602e01600af05682a4098028), (38,0x7c83641980a90260120062019), (40,0xf907403641980a90260100062019), (56,0x7403301820b805481c4098031), (122,0x2b404001f20e906c83301900c105c02c015e0ad0548228110071034016009804902000c405802800c8030014008), (131,0x6602e011007902c8130092018), (137,0x1b00d706a83301920b80500220098018), (177,0xf406603041700ad0548250098034), (181,0xa604b023811008702b812408e006), (190,0x8c83380dc05e028013c08c00e), (204,0x15a02900c804501a00b00500248054014006), (205,0x6701b80c205802b813c09203801b80c4032014), (228,0x11807a03301820b805482600c205502600e0062019), (275,0x4641dc0db066032819008e04301a00b004c02480c404c016), (278,0xcc063825c10804c), (282,0xf906c03401980a90500180098040), (284,0xe806c034019809704a8220098048), (383,0x5e418008002080f8078038)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a7025f80abc0e3d00c3848a8222c01be088f02428013411460105048f8003400220889043f821ec112a088505a2823ac11c608e1043e8011c1866087900618012c0966045d0290811bc00660aff04464030e122a088b006f8223c090a004d045181074124608a10006821fc10f60895044282d1411ce08eb0471803840186039101cc804240536098500b382f0c113a0bfb04534030e009a08a3020e8037c111e00e10491822840d9a08970644824541116048500828247c001a00110444821fc10f60895044282d1411ce08eb04718238406f2037b01668042405320a41017082aa408de04b5022e8148c0a420033044682f54018608a5058f815ec07ae04e9045380b8e13260b208170c239c1146041d052080384124608a1064482454111601050006823ac130a0bc30453832fc05a702af0159809c604e2089d071282262059b0915044581214009a08a30082821fc10f60895044282d1411d6029b04c28059c1786089d05ba8229a0537004d045180414123e000d00088222410fe087b044a82214168a08eb04718238410fa00470619821e415520c2f02378231c096a045d001a4059e116e098502db832f201c30923045081b34112e0c89048a8222c090a08a300828003410fe087b044a82214168a08e7043e8011c18660879037a81be4046608a7044c80e6405320cbf016480424113a0c2f00b38112414fd00df80268228c083a09230450824541116000d0070809f4191200df037a808cc04b608a6813ec24541116004d045180414123e000d00088222410fe087b044a82214168a08eb04718238410fa00470619821e40096045d013bc05dc006a088d0009811b4156e0c2e806fc0384124608a1048a8222c009a08a300828247c001a00110444821fc10f60895044282d1411ce08e1043e8011c18660879036683224112e00df00c8804bc0076089d0446804b408ba0459031682a0c1136048700a8808a61552013384c0835fa025b08e7047182384006600350721804ca01bf00e100968248c11420c890366801341146041d0082800340022088904738238c11c20391014c834f406f2037b011e80a0c113a022904468323404ee0659001a82de401be026901d782c7a04ef088d00268228c0022088904738238c08ba0459031682f3c1136024b870982292045308a3069e82274020a087f043e8011c1866087b043c805dc192e019983168226a025b09230450832240d9a004d045181074020a000d0473804b4111a003b01c880a6404520a40801dc21e410f6087f043e8011c18660177044b8239c11c608e100c8804bc113a062d044d8001c029e003b0099c004c1b91012f84738390403320d8a8096c248c1142091504458013411460105048f8003400220889043f821ec112a088505a2823ac11c608e1043e8011c186608790236814ac1942054b024382aa4185e0981000982fd409aa003503898135c08b6059c8070c01341146041d049182284122a088b0082800340022088904738238c11c2019d014680e1414820283011980384111a024b036683224112e0191069e80de406f60c9d044e8077c191a0361045381a5411360b790134804b40f7e0e948096c0ebc04b208a7044e81a54126a09230450824541116000d0473821fc10fa00470619821ec10f20133058f8121c025a012f0617831cc0592027c8134c2294049f06e303dc809360abe07948099c229c113a0695049a8248c1142091504458003411ce08eb043f821f4008e0c33043d821e404b203af058f804b4025e01330639813a404fa09850164830ba049700110444811b4001a004d045180a34046608e304738107405060a4101c28248c1142091504458247c10fe087b044a82214168a08d904758238410fa00470619821e4009604b3022e814ac090e048b011e82aa4185e0b8d04c08004c114a0c45012a8226c193e0897032d805bc02ca0695044c8092613ce0ed88070c0034009a08a30146808cc11ce041d052080e14124608a1048a8222c020a091f00088222411d608950442803840452004b022e8163c0b0a01e1038d81b840dba099304f580abc09d2065b0453812240d2a024783d88280404830a3703d7408a6114608950442832240d8206bb069e80dec193a0bd5044e80d84114e08a5034a81efc045100e18006801341146028d01198238c11ce041d014182904070a03bd049182284122a088b00828247c002208eb044a82214047a02410070832240d8206bb069e80dec17aa089d01b0822940d2a024583dc808a614e607b68070c228c083a08a100828222400960b8d022e808a4114a0543008e80cd4163e00e101bf40906124608a104518041411d60131064e80abc163e0c890532808fe023a08a4811ec2284114608eb045383274055e0c89011bc1c6c14ca07d48119c248c11420915044581bd40df208a70159822620453045d045181074020a0889043f821ec112a088505a2813fc090604fd02808140c045204b3052f832240d8206bb032c8327417aa0b7904538229414e606e303cb408a61146041d0444821fc10f60895044282d14090e04890554826041afe04d50266828ac0dc206e3037282804114a0947008e80954066a0b1f044d80ee406fe013102fd80d84114e077d039240136001a00110444823ac10fe087d0023830cc10f6087900268247c122a09230445822840d96004b022e814d40a7e052902988223c111a017700a580a340462089f0115808a2046308a104f68296416b206f503718229c114a01310200808be023a0b1e8115c228408160417045382ed4114902298475800441112091f048a8222c124608a103658012c0a62088d02948223c0eca053f029a81d74001a08e7047180a14050601e1037182294023a0255058f8226c0266013103158229c113a06f50111c09a40f5d01e1845081c640e4209e7037a803d61132005181358229a009b004d0006800441112087f043d82254110a0b4504758238411ba087d0023830cc10f20891029a801440d9e06cb036881d8c11420921048b803d41115) (ReplayFast.packedGroup 2 0xc380268228c083a09230450824541116010500068239c10fe087d0023830cc10f60879006f8223c0186019d014680e1414820233007081b341912010901708225c06f60c2f010280b2402de089d014dc226413ce098d052440386122a088b02428248c1142091f0006800441112087f043d82254110a0b450475812cc08de0ab104c282f0c09da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe104474037e124608a100268228c020a000d04738238410fe087d0023830cc10f608790366832240212089700c880de406f602cd00ef80814111e089b044e818b40259) (ReplayFast.packedGroup 0 0x18708e704718030c029601a9014b80e3c1482028301198037c04fa))))
def a19 : List (Nat × Nat) := [(29,0x29011806c8330190079034016009803801b80d4062019), (38,0x3e41b20cc0548130062019), (40,0x1fc0cc030817c09e04c), (97,0x7003641980a904001e40c20580260104062019), (112,0x2c00ee074033016e0a903c8130082031), (122,0x1fc0ce06601840be04c), (150,0xad014808c032013008a034016009203801b80c403200a), (151,0xad014808c032011407903401600ae04901b80c403200a), (153,0x1880ad0548250110085), (179,0x35c16e0af053022010e047), (204,0x1b20d706602640a804c), (240,0x2000ec07403301600af03801840be04c), (273,0x10007f83d81dc0be03f01840be057), (276,0x1980c405682a4144094049022010c04c), (277,0x1d00cc05802bc15a0810380184098041), (279,0xa0030010007d02080f8070035), (280,0x5001f20e106603001600af05682a40e004c02080e006e035), (281,0x160077838019807902c0130082031), (283,0x3f81f00f107703a01c00d006002c0100070), (286,0x5e02c00fe07c03b81c00cc06002000e005802600dc062019), (287,0x1f80cc026010407a035), (288,0x8003fc1f60f3077037817c07e), (290,0x3fc1fa0f607883b81cc0e406f030814407e), (291,0x4001fe0ee07503981c80de06102f814407e), (292,0x3c41dc0de067831815e04e), (293,0x5801f80e006602000f206102a8140098020), (294,0x8003f41e80ec06e02d415a07c), (295,0x7f83f41e80f106e02d415a07c), (308,0xff07a03c41b80cc05a82b40f804c), (312,0x1dc0d0066021c0fe06102f815809c04c), (315,0x56808c03a01980b005782b415209804502200b004c01c00dc0620280100064014008), (318,0x2300e806c833015204c02080dc062019), (333,0xf1077035c1980c6057817c09c04c), (361,0x2c00f1077038019808703f81e40c205f02c0158098031), (369,0x7f83f41e20ee05802b411e070)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc2f02e8825f412ee018d85d9812ca02eb089d044c8226c001a087f043d82254110a0b4504738236410fa00470619821e41b0201b706e4805d4060501898473823640312018d00db807a40d060dd1035a40c66114a089b006182244139e000d00088222410fe087b044a82214168a08d90475821f4008e0c33043c818bc0c460897035a8144c1ba20dd300a7830c412d20dbc8189c10a41345015180618224401be089b00268228c061602bb01c280aac114207cf04f680c44111a000700ce8273c001a00110444821fc10f60895044282d1411ce08eb0470821f4008e0c33043c833c41a62036d00828229c113a062f031180ddc112e019106188372402a20981023782dbc08460899022081bcc136a0b21035a80c26082208a48155c0134114600c30188822340672030b04488273c001a00110444823ac122e088b015580c2419e20d47020182294177608a68184c0134114600c3018582244139e000d015880c24112e037f031780414113902ab845180ce4191607c1067880dfc055608a68188c228c0616089104e780044111208eb029582e7c151e07cf06458229411420cd5015a801c20617089104e7800441112087f043d82254110a0b450475801dc020200fb04468223c173e026b03e78222c122e08a0815dc037c113600c30448801341146000d00088222410fe087b044a82214168a08eb04718238410fa00470619821e4006600350180800140016088d06188372408da052b02a58260400260a8f05e88108c111e0a0f06724037e0186089104e7801341146000d00088222410fe087b044a82214168a08e704718238410fa00470619821e40c760627044b82274060a00df01c280e4400660035072c80c0400320c2f06e482234111e048d072180aec035103058448800441112087f043d82254110a0b45029b801dc020200fb04468223c08da01cf00d48152c03bf051505ad4037e0c4e089d031d8225c0186089104e7801341146000d00088222411d600df04508245c0562031504458229c0f8205710082816541732055504524037e0c4e089d031d8225c0c2600c304488273c009a08a3000680044111208e7046c823ac13da07cf05cf82234060201c100828037c061e01df01be83224025e0b2b04528104407f606b5045381a0c0de606f705858226203bf0347019e80476171e08a4806fc228c112209cf03e78041411d60011044482e7c111a000d006f80dfc191202b1019a804bc11490105844880d4c06ba08a707648223a01bf08910451800340022088904758238c11c20b6b05ea839cc111d00c380268228c001a00110444821fc10f60895044282d1411d608e1048f82454124601050445822840186089f04f6805bc01be088f013582234023a08a503e181b8c025e071d0366832240dea0897045380bc4193201df018040bc6112e08a304738238410fe087d0023830cc10f608790319818fc113a089b003980b8607220b74808ec21fc10f60895044282d1400220889048f82454111600df0447809ac111a04850475801341146092304508030c113e09ed00b780414001a08e70470821f4008e0c33043c80cd405e2089701828226c023a045d0319829dc113a02e1064b40c16114208a30475818fc0c4e089d018080e1406f2037f064480d4c173a08a68180c238c11c2087f043e8011c1866087b043c800cc1cba0ea6808ec001c023a033500828247c11d608e304708326415960c89017cc11cc096502f1843f821ec112a088505a2800441112091f048a8222c01be088f013582234023a004d045180cd4090a00c3044f8248c1142010500068238c11c20649031d8297c11360473013ec001c159500df8475800441112004d04518248c122a088b04508030c113e09ed00b780414001a00df0366818bc0c76027d00978227411360385045280b9606ba02cd819980dfa02df08a102098101c114a08a70098c1bd4164100df80618227c124608a1048a8222c009a08a300828247c001a00110444821fc10f60895044282d1411d600df06448012c04fa045d007780e14173a08a701aa804c406fe012f045280ccc066a089b04468189c08da026b0703812cc091600e48097c27b40f860a94806fc248c114200c3044f827b4122a088b00268228c020a000d00088222411d600df064e834f4114e089d037a82c840c4e08a5069f8226a01bf0897043f821f4008e0c33043d821e4070a0391014b804bc1cb500c3849182284122a088b00268228c020a091f0006800441112087f043d82254110a0b4504738238410fa00470619821e4083a00c3006f81b341912089700b7809ac111e02cd0319818fc113a089b057580b86072200728166c21fc10f60895044282d1400220889048f824541116016f01358223c124608a1006f81b34112e0c89006181aa4009a08a3020e80414001a08e30470821f4008e0c33043c82dac113a0627044d80a5c193a0379069f8229c191a0268814bc0e140722012c8135c12140351016f84918228401be06cd044b83224018606ad04f6801341146041d008280034002208890473823ac11c608e1043f821f4008e0c33043d821e4111a016f038e81b8c114a0335008e82f54070a038b01c88397403220dc90102c230c118200c680b7c037c018609230450824541116004d045180414001a08e70471821fc10fa00470619821ec10f206f9044c805bc185e02c900ce8397202df091504458248c114206f5045381be401be06cd044b81aec191200c30357827b4009a08a3020e80414001a087f043d82254110a0b4504758238c11c2087d0023830cc10f208b704c2837241346016f000183264006601df844d80e140c4e0b75044e406a60a420a8280b7c22dc08ae06330589821040b7500df806181ab40d5e09230450827b4009a08a3020e824541116091f00088222410fe087b044a82214168a08eb038d81c640dea06f9037e8229c1132026b006f8223c090a04b302378131c02970d1505584037e114e004d0451809f406aa013106bc4030e009a08a3020e800340185) (ReplayFast.packedGroup 2 0x9ed00a8832240e3206e100978229416560079018882234000e0339010c807c4038209cf00068236411c2087f043e8011c1866087b043c80dc4082203fb045383b24173a0e09037b8223c11160899018c822740cba0e0700c4805d402fe01b706188372412d2005f802f83112036f089b043f821ec112a088505a2821f4008e0c33043c822cc1cfa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x88f044c80c641402034f012a80eec0762028b00f682504125201250136817cc1aa10175806f8226c009a08a3006180c2c0576038501558228400220889044881f3c11d6) (ReplayFast.packedGroup 0 0x24b000d04738238c112a0893043e821e4110a0ec905ce838240dda))))
def a20 : List (Nat × Nat) := [(47,0x119043011806e02f00b0038010007), (97,0x3641980a90260104062019), (111,0xe106c83541980a904c0130062019), (130,0x10006602a414007903b815c098040), (142,0x10007a03c41b80cc06082b40f804c), (146,0xbe05802a810007f83f01e20ef07503a01c80e106c835c1a80d006603041600a905002000fa07903b81d00e006c02b015409804001a80c4032014), (151,0x3f41e20e807082c015a070), (152,0x7f83f41e20d005802bc15a070), (165,0xd006602c015e0a0046022010804c), (168,0xe106c83301520980340130062019), (183,0x1a00cc05802bc15a08103c81c0098041), (186,0xe106c83301520980408130062019), (198,0x3b41d00d005802b41520a60500238110028), (212,0x2dc16a0ad0548298110028), (239,0xd505f82f01700b705a829c148034), (258,0x9a02d00e804501e00e006a005), (309,0x2dc16a0af05682a4110028), (318,0x5a02600e805802a80f00700350120080032008), (331,0x5680bc832013008a034016009203801b80c403200a), (341,0x2f00e106c833015207102a8130062019), (349,0x2300e106c833015209802600e0062019), (358,0x17807c02000fa07903b01600aa038), (368,0x14907c02000fe079034015c092038), (370,0x2f00f804001f40f205802b8154070037), (376,0xf807083641980c804c82000fe06802c0130070031), (380,0x7402c015a0a90530220050025), (384,0x4601c20d906602600b004c01c00d4062019), (386,0x1aa0cc05482800f204c02000e4062019), (388,0x1f80cc04081e40c204c), (389,0xe106602a40f204c02000e4062019), (392,0x5e01f00e106602d41520550260100062019), (393,0x34019c0b0057028013c08c045022010c00e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54b05cf8265400160b4f02578328c0157091304454002e0022088900048223408da00c304488152c11d60b9f04ca813340dba06e1043f821ec0a56059900058226c16b609df05888001c113e004d04518003402fe041100ba82254110a0b4500e4821f4008e0c33043c81b340d760709044b8196c140204f3044780a5c193a0b25045340026000e089f006182244009a08a3000680044111208eb04718238410fe087d0023830cc10f6087900808002408de0c310001800cc070a00ab0644812ac023900ab8471801341146010104708003410f60879043f821f4008e0c330008822240012046f06188000c006603850558822dc036e000b044d8001c113e0895044282d1411ce025500558229c17f602b300f1822741132088f04c3802c60b620cbc8055c238c009a08a3008082384001a087b043c821fc10fa0047061980044111200090237830c400060033010c8237408e60c3700058226c000e00c3044882254110a0b45070482264019207ed0447802ac016100c980038002c113601b700048238c009a08a3008082384001a087b043c821fc10fa00470619800441112046f06188000c00660385012a8227c01860891044a82214168a08eb029183b240962017f003c807a20163089f0451822740cb60e0701ae8099413d605a1010782ea41d1205d08055c001c0016089b00db8002411c6004d04518040411c2000d043d821e410fe087d0023830cc002208890237830c40006003301c2809540fc201c10068802ac11ba0473061b82ac408e2080503ee8030c1122062902fc81fec112e0803005a802c4032d00b584a281d340dda0b288058c227c11220e09044c8098c04da087b043c821fc10fa00470619800441112046f06188054c102200030238811cc08da082504518003411d6089504498220c110a00b1038c807840e420999044581bdc0dd20a0104a380284114a0555053981cac0f3900a180808236411d60411019a807a4019200c701bf80a8c01ae00db02ab8335c172200a08058c2264113e02650403809bc101a02630136821ec10f2087f043e8011c186600110444811bc1862015703fb8054c001a08a301598208c1002000303ec811cc0fbe046d03f5811c4020207ef040b8203c0fea081d040481f9c11ce08d904758238c112a08930441822140ffe06e3037281b74098604bf04108229410260a0103f881f940822033500f48251c0e960283040c80324018e037f003c8060c0546081b05bc8096401ae00b1005a8037407520cd703f181fe4101607f3063a81fa40fb6081f017682054037607d700d581ff204ab00110444811bc1562047100268228c0202089f006182244091a049104478078c114e0e0900cb8226404ca089d02fc807b203c708a3000680044111208eb020280abc06aa037f038c80cd403c501ed80088222408de0ab10248811c4113e08eb044a822141c12089900cb81a5404ca01f103a5828040dd206dd03904065e113e000d00088222411ce08e3044a82214050a0289020882de4114a06e302aa8059614e607988004c01341146010100db8002c11360007044f8030c1122000d043f821ec112a088505a28239c11b208eb0470821f4008e0c33043c80024033a038500cb8148c111e01ed020880cd403d20a4101bf8322400f2035d01aa80d840966089d0453818a40bf2069507048225c113201f106178004c02ca00a480f8c25e412fa061e80f6c002c11360007006182244009a000d00088222410fe087b044a82214168a08eb045281b8c0aaa04d302668266413020983038c82ac40d9a06c100848129c116e065b06fd816dc0c020cb905534065e0016089b000480e14000e089f006182244009a08a30006800441112087f043d82254110a0b45047580724023b01e90452805fc1671000980268228c02020007044f8030c1122000d00088222410fe087b044a82214168a08e704718238410fa00470619821e402ee0033001a8223c000600090291830c41b92098106bf82d2c118e060502d2817fc112e019701c880724023a01e9820882f52039308eb0644801e4095d01b780058226c009a08a30006800441112087f043d82254110a0b4504738238c11c2087d0023830cc10f2028d014c806dc02020033001a8000c00120c3106e48260408de0d7f05a58231c0b4a0197044b406de0732028d00058226c000e089f006182244009a08a30006800441112087f043d82254110a0b4504758238c11c2088d0236814ac0a960b9f05ad81664132a017f05fa810440dc206dd00ba800cc087a0bd10646818140e5a037906bf8280400f20a77024882ac202eb00110444821fc10f60895044282d1400ee00fb065081454111d000b80038227c0186089100268228c001a00110444821fc10f60895044282d1411d608e100ba8265402fe0333009280a340312088d0236814ac0a960bf502cc81b840dc6000b003b803ec19420e4704478145416b606588005c030c11220011044482384009a08a300038227c0312088d02a5814ac08da000d0471800cc0392000b0303833d2031301010586405fe138e09c904cf8265411120895043f821ec110a08a50371815540e3204cf036681b04154e06590300837ea02eb0007044f8030c1122004d04518003400220889047582384112a088505cf8223402020b0d014680e14024a08a5037181554195605950447805d4080a08a700c481b340d8206bb032c829cc02fd0189838c81c8413d6079f032c805fe0c06079880bac228c113e0125045280ce4020208e704758238c19e2037f01418322406aa025703908229c02a3079f03cc4049611ce08e3006fc10441c250007806182244009a08a30006800441112087f043d82254110a0b4504758273c01be089b018580aec077a01f1014680e140622088d019c80aac114209ed03e78054419120079038c805d406fe0007045380d54111e052305d8832aa000f004d04518030c112209cf045081f3c020a089d00088222411d609ed038c81b940dc20b2b0512804bc114a089b000380ce40249) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdb844b8228c10fe087d0023830cc10f6087902b88159c114e00d7844780346052e0c9c8064c227c1146000d00088222411ce08e3043f821f4008e0c33043d821e40a6e052302958223c111a0177014680e14050601e901bc82294067a06e302aa8002e15ce07948004c030c112200110444821fc10f60895044282d1411d600090446811b40a56) (ReplayFast.packedGroup 1 0x6ec245c061a030f04458032400e20ca5036681c3c111a089700808036c0b26059904c781554196a08a5044780a5c03d1))))
def a21 : List (Nat × Nat) := [(3,0x7083641980a904c0130062019), (4,0x2000f106c83301520980380130062019), (5,0x8003f41e80ec05e01f00c205d), (80,0xbc04d025c0f807603041680ae05682300fa07903901b80c806102d016009204201b80d406202f016009004401e00c805002400a), (85,0xcc0570130062029), (88,0x6b833c16e0a6047022010e006), (90,0x3fc1e20e8073835c152087), (100,0x2000f807883801980c105c82a41300800340130062019), (104,0x2b403e019009804502000fe079034016009203801b80c403200a), (107,0xad00f8066032016c09804502000fe079034016009804901c00c403200a), (109,0x1f00cc064030417e0af04c02000d005802600e0062019), (110,0x2b404001f00f107003301820b005682a413008a04401e40e206102c013008003101600a003200a), (111,0xb003800fa07903081540a0020), (146,0x5801c007d03c81840aa031), (168,0x10007f83f41de0ec06e02fc17807c), (178,0x4001fe0fd07603981c80dc06102f014407c), (196,0x8c02600f206102a80d4032008), (228,0x3c41700a905202200d2031), (241,0xbc05802000f807883a01980a903f81c00c204c01c00dc06a031), (244,0x17807c01f40f2068030816006a019), (246,0x2c010007f83c41d00e006b83541a40cc06082a414e0a503c81c0098031), (248,0x3d81bc0d7069029c10e056)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9130001822d412d209810237837241afe01c9025a812bc00560a1b024d82f6c114e0101044682fd40e260b9e8080c228c07f6089704738238c11c2010105ea80bc407220399044f806441c26001982d28226a0007001104448030c11220007022e8116c01ca08a500048225c009a08a30006821fc10fa00470619821ec10f20c31000c83224027a054b02ab8223402020003019a8031c173201e9072f8396c113d00c78473823840716039100638053e11860190809ec0044111200c304488001c08ba045b0072822940012089700268228c001a08e704758238c0b220a9903e781f44114e089f0002818b4060a089d007dc32fc01df039905fd40016113e08e704718226c029e000505af403960aaa0a7a800cc21ec10f2087f043e8011c18660c3105588244c0012089700038116c08ba00c30448801341146000d000882224112a088505a28239c11d608e3047082374095e04b10236811cc191e048d04468000c0026089d0319818b4113e089b00a780ce416be0c3f06aa822940aae0a7a8009c228c0202088f04758397c00320d8b007780e1401ca013d009540026000e0457022d811740186004d04518003400220889043f821ec112a088505a28238411ba087d0023830cc10f20649031b8190c113e089d044d8002411420e5f0366827ac0026088b04898391c17c2046f0239811c415620c31073e825f4091a000502e88223c029e0c3706c54004e114209eb03668224400220889043f821ec112a088505a28239c11b208eb00258244c00260ab1045b8121c130a0ab30654829541346089904198131c1a420265038f8299c0e320041037e8229c0fa20a868009c23ac0022088903668012c13d608910006821fc10f60895044282d1411ce08d90471821f4008e0c33043c822d412d209810237835c41b920df7052a833cc1132048502c9805cc111e0e4d004b40026000e0457022c811740186089100268228c00220889043f821ec112a088505a28245c00e2088b036680ad40b8205c70363834bc04510007806182244009a08a3000680044111208e704758238c10fe087d0023830cc10f6087904428001c113e0009045082484122e04190445800cc051a03850141800d4111e0175024382aa4185e098102378004c03260e5300bf803ec09aa08a7026c8136c096e0b610159835c4113a08990588816f41c790193800882224110a087f000482284122e088b00ba8121c1552098100268030c000e089f0451822441242003301c28003411c608e7020c80a3405060035044782904033a087b044a82d1411c20897032c80ac402a6019104468169402cb043906bf403ee002208890442821fc001208a1048b8222c02ea04870554811bc1302004d04518030c000e089f0448824840066038500068238c11ce0419014680a0c006a088f007d821ec112a0b45047580594111a052b06528327c00e207bb044d80ad403070d4704524059611ce0007044f80134114600090450810640186089104908245c1116003301468290410fe00110444823ac110a0175024382aa41302046f00bf81354096e087b01c28003411c60283001a8223c10f2087d0023830cc185e00130729813641ae20b1103458136c0ae200fb009b805940b1a07af03d880d840ef202da80bfc0134114600c300038227c001208a1044882484122e088b001980e14001a08e3047381064051a0283001a8223c01f6001104448152c0aaa088d0452804dc024a033502c3816241136037f0082818a41139017580268030c000e089f0004822841146089104908245c1116003301c28003411c608e7020c80a340506003504478290400220889043f821ec112a088505a2823ac1942088d00a980ac4056a08970259811bc1562098500b28229c0ae204f1025e80034009a0007000482284114600c3044882484122e088b001980a34113e038504718239c08320283001a8223c00220889043f821ec112a088505a283284111a0a4100a980ac4112e01650453823ac056a04b3023782ac4130a0a93007d82384164604e90382822641c3e089d03148226c1c26025700ab8229202cb08a3044f8106411ce08e3043f821f4008e0c33043d821e416c200dd044e80ce40c52089a80abc1eec0e06016480a9c228c01f608950442807a406f60379064e834f4114a0361019e8229c113a05550573815c40d2a07bb03d981e540f5e0a2703bb81b9c0e060a00809bc245c111608a3020c82244001a00110444823ac00e202b500f483274114a08a702aa815c40f760598801ac245c111608a3020c824841122000d00088222410fe087b044a82214168a08eb0291809ac090a0567003882234096a02b50080811bc08e201e901bc82ac4114a033d04c281554195e0ae70274813c4139209c7050a812fc145a04b70664826c20067000d00088222410fe087b044a82214168a08eb04718238410fa00470619821e4006a088f0291809ac090a088d025a8040408de0aff0019400d6001a00110444821fc10f60895044282d1411c608e1043e8011c18660879007d805dc006a088d000983284090e0c2e8004c001c0186089100268228c001a00110444821fc10f60895044282d1411d6087d0023830cc10f2000903df81f44114e01370446811b40a56054b00e4801dc0d9a0713044b8196417ea0b5b04ca80c140b3600db04458244c19420515006b401de1146000d043f821ec112a088505a2823ac11c608e1043e8011c18660879025782d3c00ee0913044581214090e088f06178327400260b02809bc030c1122000903e2822940f7e08a703e88001c113e004d04518003411ce08e30470821fc10fa00470619821ec10f20101019a80374111e0523003c807a4070a039101cc806240066003505fd8226c0006089d031483724112e011d84638064a00f300110444821fc10f60895044282d1400f201c9053b811bc026d00dd8080805dc06aa02a48004c001c113e00c30448801341146000d00088222410fe087b044a82214168a08eb043e8011c1866087900048248401b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x89100038117408b6017300bf8229c002208890072822940012045900268003410fe087b044a82214168a09810237835fc0392010080bfc15c415d101758237826040a960bf505cf8166c09aa0715026e8268a02e7001104448030c11220007022e8116c01ca08a5000481164009a000d043f821ec112a088505a2823ac10fa00470619821e41116) (ReplayFast.packedGroup 0 0x1c166c0a96088d008082ac40006048704c28348409d2071104d1404060186))))
def a22 : List (Nat × Nat) := [(1,0x10107883641980c105f02e01600af05682a41400880260100062019), (2,0x3801a80cc03e81e40b004c02480c4032005), (3,0x3641980a904c0130062019), (4,0x3641980c90548130062019), (9,0xf807883301700b605002640b0057026010006a0310178098032014), (12,0x1980c50428150098045), (25,0x4601980c105782a413007902600c4050019), (26,0xbc03e01980b705481c40c205d0260100062019), (59,0xf807403301700a9052026010007f0340130062019), (60,0x7883301700b705481a4098031), (99,0x17906402d00e806802c012407803801a80c4028005), (110,0xad00f804c022810007f03c81d00b003701a80c403200a), (114,0x3f41e20c105c02b4140040), (119,0xbc83800fe079030815c0a0020), (125,0x7c038010007f03c81a00c205702800e0040019), (128,0xf106c833015208502600d4062019), (142,0x14806401a00b0050024805c010007), (155,0x17807c03301700a9038818409804001b80d4062019), (158,0x1e20d906602f015206802600c4032005), (167,0x14806401a00b00500248094010005), (169,0xbc03e01980c105782b4100068030817c0ba05802600dc06a019), (171,0x7f83f41de0ec07203701840c105e02bc14407c), (178,0x6a831016a0ad0548230110085), (185,0x7883641980ae0548130062019), (186,0xf106082e016a0b005782b41520a0044021408002c), (191,0x3fc1e20c105c02bc140040), (193,0x5e01f80f806601e40e206802a8130070019)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x7017300038116c08ba00c30448800441112087f043d82254110a0b4504758000c0b25
def a23 : List (Nat × Nat) := [(1,0x7883641980be0548130062019)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1931 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1931 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1931 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1931 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1931 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1931 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1931 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1931 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1931 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1931 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1931 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1931 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1931 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1931 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1931 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1931 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1931 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1931 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1931 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1931 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1931 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1931 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1931 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1931 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1931 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1931 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1931 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1931 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1931 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1931 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1931 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1931 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1931 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1931 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1931 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1931 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1931 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1931 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1931 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1931 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1931 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1931 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1931 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1931 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1931 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1931 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1931 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1931 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1931 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1931 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1931 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1931 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1931 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1931 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1931 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1931 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1931 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1931 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1931 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1931 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1931 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1931 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1931 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1931 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1931 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1931 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1931 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1931 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1931 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1931 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1931 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1931 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1931 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1931 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1931 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1931 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1931 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1931 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1931 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1931 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1931 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1931 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1931 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1931 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1931 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1931 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1931 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1931 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1931 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1931 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1931 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1931 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1931 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1931 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1931 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1931 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1931 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1931 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1931 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1931 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1931 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1931 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1931 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1931 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1931 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1931 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1931 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1931 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1931 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1931 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1931 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1931 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1931 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1931 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1931 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1931 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1931 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1931 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1931 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1931 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1931 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1931 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1931 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1931 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1931 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1931 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1931 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1931 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1931 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1931 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1931 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1931 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1931 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1931 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1931 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1931 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1931 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1931 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1931 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1931 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1931 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1931 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1931 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1931 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1931 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1931 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1931 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1931 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1931 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1931 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1931 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1931 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1931 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1931 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1931 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1931 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1931 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1931 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1931 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1931 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1931 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1931 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1931 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1931 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1931 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1931 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1931 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1931 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1931 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1931 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1931 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1931 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 33, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1931 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11041) : outRef i%2≠0 → outRef i/2<1931 ∧ newAt (outRef i/2)=i := by
  by_cases he0_86 : i<5504
  · by_cases he0_43 : i<2752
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
      · by_cases he21_32 : i<2048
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
        · by_cases he32_37 : i<2368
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
              · by_cases he35_36 : i<2304
                · have h := routePg35 ⟨i-2240,by omega⟩
                  rw [show 2240+(i-2240)=i by omega] at h
                  exact h
                · have h := routePg36 ⟨i-2304,by omega⟩
                  rw [show 2304+(i-2304)=i by omega] at h
                  exact h
          · by_cases he37_40 : i<2560
            · by_cases he37_38 : i<2432
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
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
              · by_cases he41_42 : i<2688
                · have h := routePg41 ⟨i-2624,by omega⟩
                  rw [show 2624+(i-2624)=i by omega] at h
                  exact h
                · have h := routePg42 ⟨i-2688,by omega⟩
                  rw [show 2688+(i-2688)=i by omega] at h
                  exact h
    · by_cases he43_64 : i<4096
      · by_cases he43_53 : i<3392
        · by_cases he43_48 : i<3072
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
              · by_cases he51_52 : i<3328
                · have h := routePg51 ⟨i-3264,by omega⟩
                  rw [show 3264+(i-3264)=i by omega] at h
                  exact h
                · have h := routePg52 ⟨i-3328,by omega⟩
                  rw [show 3328+(i-3328)=i by omega] at h
                  exact h
        · by_cases he53_58 : i<3712
          · by_cases he53_55 : i<3520
            · by_cases he53_54 : i<3456
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
            · by_cases he55_56 : i<3584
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
          · by_cases he58_61 : i<3904
            · by_cases he58_59 : i<3776
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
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
      · by_cases he64_75 : i<4800
        · by_cases he64_69 : i<4416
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
          · by_cases he69_72 : i<4608
            · by_cases he69_70 : i<4480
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
            · by_cases he72_73 : i<4672
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · by_cases he73_74 : i<4736
                · have h := routePg73 ⟨i-4672,by omega⟩
                  rw [show 4672+(i-4672)=i by omega] at h
                  exact h
                · have h := routePg74 ⟨i-4736,by omega⟩
                  rw [show 4736+(i-4736)=i by omega] at h
                  exact h
        · by_cases he75_80 : i<5120
          · by_cases he75_77 : i<4928
            · by_cases he75_76 : i<4864
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
            · by_cases he77_78 : i<4992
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
          · by_cases he80_83 : i<5312
            · by_cases he80_81 : i<5184
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · by_cases he81_82 : i<5248
                · have h := routePg81 ⟨i-5184,by omega⟩
                  rw [show 5184+(i-5184)=i by omega] at h
                  exact h
                · have h := routePg82 ⟨i-5248,by omega⟩
                  rw [show 5248+(i-5248)=i by omega] at h
                  exact h
            · by_cases he83_84 : i<5376
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
              · by_cases he84_85 : i<5440
                · have h := routePg84 ⟨i-5376,by omega⟩
                  rw [show 5376+(i-5376)=i by omega] at h
                  exact h
                · have h := routePg85 ⟨i-5440,by omega⟩
                  rw [show 5440+(i-5440)=i by omega] at h
                  exact h
  · by_cases he86_129 : i<8256
    · by_cases he86_107 : i<6848
      · by_cases he86_96 : i<6144
        · by_cases he86_91 : i<5824
          · by_cases he86_88 : i<5632
            · by_cases he86_87 : i<5568
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
            · by_cases he88_89 : i<5696
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · by_cases he89_90 : i<5760
                · have h := routePg89 ⟨i-5696,by omega⟩
                  rw [show 5696+(i-5696)=i by omega] at h
                  exact h
                · have h := routePg90 ⟨i-5760,by omega⟩
                  rw [show 5760+(i-5760)=i by omega] at h
                  exact h
          · by_cases he91_93 : i<5952
            · by_cases he91_92 : i<5888
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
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
        · by_cases he96_101 : i<6464
          · by_cases he96_98 : i<6272
            · by_cases he96_97 : i<6208
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
            · by_cases he98_99 : i<6336
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · by_cases he99_100 : i<6400
                · have h := routePg99 ⟨i-6336,by omega⟩
                  rw [show 6336+(i-6336)=i by omega] at h
                  exact h
                · have h := routePg100 ⟨i-6400,by omega⟩
                  rw [show 6400+(i-6400)=i by omega] at h
                  exact h
          · by_cases he101_104 : i<6656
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
      · by_cases he107_118 : i<7552
        · by_cases he107_112 : i<7168
          · by_cases he107_109 : i<6976
            · by_cases he107_108 : i<6912
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
            · by_cases he109_110 : i<7040
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · by_cases he110_111 : i<7104
                · have h := routePg110 ⟨i-7040,by omega⟩
                  rw [show 7040+(i-7040)=i by omega] at h
                  exact h
                · have h := routePg111 ⟨i-7104,by omega⟩
                  rw [show 7104+(i-7104)=i by omega] at h
                  exact h
          · by_cases he112_115 : i<7360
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
        · by_cases he118_123 : i<7872
          · by_cases he118_120 : i<7680
            · by_cases he118_119 : i<7616
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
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
          · by_cases he123_126 : i<8064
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
    · by_cases he129_151 : i<9664
      · by_cases he129_140 : i<8960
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
          · by_cases he134_137 : i<8768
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
        · by_cases he140_145 : i<9280
          · by_cases he140_142 : i<9088
            · by_cases he140_141 : i<9024
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
            · by_cases he142_143 : i<9152
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
              · by_cases he143_144 : i<9216
                · have h := routePg143 ⟨i-9152,by omega⟩
                  rw [show 9152+(i-9152)=i by omega] at h
                  exact h
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h
          · by_cases he145_148 : i<9472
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
      · by_cases he151_162 : i<10368
        · by_cases he151_156 : i<9984
          · by_cases he151_153 : i<9792
            · by_cases he151_152 : i<9728
              · have h := routePg151 ⟨i-9664,by omega⟩
                rw [show 9664+(i-9664)=i by omega] at h
                exact h
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
            · by_cases he153_154 : i<9856
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
              · by_cases he154_155 : i<9920
                · have h := routePg154 ⟨i-9856,by omega⟩
                  rw [show 9856+(i-9856)=i by omega] at h
                  exact h
                · have h := routePg155 ⟨i-9920,by omega⟩
                  rw [show 9920+(i-9920)=i by omega] at h
                  exact h
          · by_cases he156_159 : i<10176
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
        · by_cases he162_167 : i<10688
          · by_cases he162_164 : i<10496
            · by_cases he162_163 : i<10432
              · have h := routePg162 ⟨i-10368,by omega⟩
                rw [show 10368+(i-10368)=i by omega] at h
                exact h
              · have h := routePg163 ⟨i-10432,by omega⟩
                rw [show 10432+(i-10432)=i by omega] at h
                exact h
            · by_cases he164_165 : i<10560
              · have h := routePg164 ⟨i-10496,by omega⟩
                rw [show 10496+(i-10496)=i by omega] at h
                exact h
              · by_cases he165_166 : i<10624
                · have h := routePg165 ⟨i-10560,by omega⟩
                  rw [show 10560+(i-10560)=i by omega] at h
                  exact h
                · have h := routePg166 ⟨i-10624,by omega⟩
                  rw [show 10624+(i-10624)=i by omega] at h
                  exact h
          · by_cases he167_170 : i<10880
            · by_cases he167_168 : i<10752
              · have h := routePg167 ⟨i-10688,by omega⟩
                rw [show 10688+(i-10688)=i by omega] at h
                exact h
              · by_cases he168_169 : i<10816
                · have h := routePg168 ⟨i-10752,by omega⟩
                  rw [show 10752+(i-10752)=i by omega] at h
                  exact h
                · have h := routePg169 ⟨i-10816,by omega⟩
                  rw [show 10816+(i-10816)=i by omega] at h
                  exact h
            · by_cases he170_171 : i<10944
              · have h := routePg170 ⟨i-10880,by omega⟩
                rw [show 10880+(i-10880)=i by omega] at h
                exact h
              · by_cases he171_172 : i<11008
                · have h := routePg171 ⟨i-10944,by omega⟩
                  rw [show 10944+(i-10944)=i by omega] at h
                  exact h
                · have h := routePg172 ⟨i-11008,by omega⟩
                  rw [show 11008+(i-11008)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11041 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11041 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11041 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11041 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11041 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11041 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11041 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11041 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11041 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11041 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11041 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11041 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11041 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11041 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11041 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11041 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11041 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11041 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11041 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11041 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11041 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11041 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11041 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11041 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<11041 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<11041 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<11041 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<11041 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<11041 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<11041 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 11, newAt (1920+i.val)<11041 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1931) : newAt i<11041 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_15 : i<960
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
  · by_cases he15_23 : i<1472
    · by_cases he15_19 : i<1216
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
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
      · by_cases he19_21 : i<1344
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
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
    · by_cases he23_27 : i<1728
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
