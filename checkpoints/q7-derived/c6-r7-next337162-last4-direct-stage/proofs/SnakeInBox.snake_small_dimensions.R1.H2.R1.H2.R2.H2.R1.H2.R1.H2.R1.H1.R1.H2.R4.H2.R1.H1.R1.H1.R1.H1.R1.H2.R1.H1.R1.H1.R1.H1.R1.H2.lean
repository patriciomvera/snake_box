import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x2f9cbe606ac1a92f44bd006a0bcb2f281a72f24b3f023809103bc0ed03b0b3d03ac0ea2ce4b3803a40e72c74b1c0398b172c540e52c5020408182080884210163058b195066204e868f067c65f196865906641981944650165c08717400de16640d71654590163c0d50350588161c0d3 else (if page < 2 then 0x1870bef19ba59d150caed156c547154c5a12d1459f2d1258d13a44ed13c11ea47991e596710dc1170b8d1174480119cbeb2f70bda429ce6d966cf9a0e6c39c0e7c3ca0ec0b3e1050b3b39a0e652cb0b2b39ac3460d1ce6f397656a0968ae009c02640b50b0f050414305141af06b81ac else 0x5dd577498ae6200d2c34d64c192d64a9929649e5af96497da053815006fc1be5f701bc5f6c09502580fe03f40fc5de80fa5de49a043789bc4fad0bb42e90cf4f750b725749603e709784b7897c3df89763e3d2d021d8d721efd2ce20c0d3634d47b84f6c84c4aca59e95b93e92e84628)) else (if page < 5 then (if page < 4 then 0x1c3491e23e1c2f24248f56e16574190463318e06361ab17e41a786aa99425736e5174c15bc565159856a5e2c5f66e545ef17785ee6c5262c13d84f86c41b0f6c3a64897aa5ce97065a26a9449112484ae12817df13404d464e84d35f504ce5f4e5cd96859e70f603d90fd43e210a192f else 0x98c9eb440b91466af111944d9ab144e5ab4450daba4461ebd44f9ab76ac1dfe794d1386acde523ffda063f60fd577a8ff667d8ffe6804fd779fcffb67f4ff567d5de83f58ff967e4ff867e1e4e2745aa727209cc70f49cb6a51a936a71c3198ba60825959ea262dba326399da6789b9a) else (if page < 6 then 0x995264d97ea5ef974e5c6969e57771d149c521149452354d05335f607e2544d50b543e5119c4e5131c5450b143d7119f8b5125c5078094457135f45494d31b4c5531a4cfdbbc4c6532e7d9933e6ee5dec4c613397d0a666998665399325f997ba5d297165a695d9add4611192462d1c2 else 0x837a0dd880e0dc12cc3fd055c09a7c9df227c91f287f9e68e9a2264f97f25d5972257974255b256b95ac56ad5a3576d5dc57755e457a9d3074aa68d9a1e655993a5c796a1cca54d153054b152a558d57673c956473d15667a2956e73a9f6a73c1e8680315057311e577d26686999e662))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x38ece358bd4e388c422ed2ee8c223084c278464c203096117309230b845a30a2c00b022dfe0e92e1a0e82dfa0e72e122f48398b8383962ef26b896784dc75e1d4c64819186c51afc6be844a110843c6c188d210e843623015e85761828604180e0e2883460283820df181c606881c601 else 0x88ee240516a31a8ea92804a852904a092844a1d34f4d1d3558c062138bfe21287b11dc47792328e5506e423106f41dd15f4555153877d1598c661de878515b87821dd8c4a1b93cb4f503cb8f423ce1018403900c8711015870ce553958ee13b80edf3b78edd8d163443234c8f327cc95) else (if page < 10 then 0x5e5e0ef5e720ee909579b83b6421908166159b966859923d18f4a3ed8f415bb56e95b857de37157e629e57f22a08dc95fe8dd23c154ed5865626287560a3618a095858ec22848d763af561e35f527d4d9537625e53822618cb14e2898e32e8ea23bd88a13a24f093a34ea13a5516223d else 0x6c264a79299a5d697da6d699dac76b49ac56b321e76b2e1e69119ac687a21e591021ba670599a66719ab669da1f684e1cc90b61cb90a6428647d9206589961658195f919e466614585261658568566426856e43e907e41e5edd80084921225ffa121600e12090f5802847e4385d460f2)) else (if page < 13 then (if page < 12 then 0x765e4d592724d693a64d47449d3f8a99d428aa248c751248e932a4ea741e28f740228a9201d038a324be91f24df91fa4bc71ddca489b645791664b69319c1e6ff1c036ff5c017175c6071b1c658926247893244887f1b786d71b686d79b616f0a2216f2622090ce226887a22392ae42f else 0x396ccca8c1cbc28ba8b0a894877e88a864b87f457d9a5a6a49ac66b29ad26b782aa0af902a0598152053814a0518186067819606c81ba5248005f847e09f978f163c67d6df567d663b27dd23b58ede3b37ab1eaa7b3237979a5e667991e928d9a3638d91e4a78623368cddd947671d98) else (if page < 14 then 0x3380c052cb88cf23287e41f207b0950a0ad9506540816e53e94f25397e1e5357d7e52b9499eaf9481e6f7885dae93c5d1b93a1cd7934e4c570964b56e0e4a4921da8791d99c7919587e90dd7bd907175a5a0e3fa570a3ec55123cf52a63bb4f2a3a74ab6393478636d42763553d82343 else 0x1bf86ed1b746da1b56074145e02b7eb05157ba45136fc451069c59b21431864142d74458fc509420c5043d2050332c45022b7077013fa0730dae02a7eac3697b983680d94362618436058ec35d417c3593c9435832c03560d492243e2cf663744dcf3694da43430cf833c8ced33b0cea)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x413104740e903840d102b40a5028409d01d4064f1c3c6cf193c5cf053c0cf023bfcef93be0eed3ba4ee631ccc7231b8c68316cc593154c533148c493120c3d30d4c3030b60782b69fb62b61eec2b58ad12b3986d2b356752b2cac72b18ac31cd87331cbc72b1c7c71b1c587151c4c70a else 0x6f8db4f6d39b4c6d21b3d690da416901a3d6895a21660d98165f997a65b196a659d83760d583360c5817605980f60317425d0173e5cd573358a962658916205849610583960d58296044e2d38a4e2137e4ddd3704db936c4da936849a126749952614975250493d24e492d23e413d04d) else (if page < 18 then 0x42a0cfe3d8477f1e0466a12d89b6260c59c731d509274899525fca8d29b82e10b3c42310402c113304bc0b08409138800112e44b7065019210e441e103440b03440cf0be42c703080c0061c18506c419e03681c404027109c3e7009bea6f29baa01d7e99fa57b89edf7b75bea6fa5be8 else 0x855a0d28342102840211c844e1118422106841210183fe0fd83ae0e383860d9835e0d583460cf82fa115842a10383920db83520c548bdb3448b5f443add95565519537934c065fdcc185fd9e002d78b792de17927d35e5b7815dee652993e651d73247f4e773a28e8947ecd223dd4ce4)) else (if page < 21 then (if page < 20 then 0x938a47192c247092be4de915247992263e48d3a3a08d3639f8f822ca895e2808a722a4876e1d988ea239875e1c086fa20f86f21778f962aa8a8a28e8a1a27c14661f387be1ee84ae15e87461c185121eb877214586ee1e3876a1d8842610784161c986fe1bd836a0d8835a1af86aa1a9 else 0x59fd84131d87384e45838582c76a8d004b2052d9df03c4f2906cdbf467fcf6e00e0f0b3c3117c7ae027741a49188664d436b8a3a28e924b394ce3a394c63508d4e35291d251d8d46473946e321913e50e8c8a44d942e5098c0e4368c164358c12434940e5018b5a51e943e50c941e504) else (if page < 22 then 0x11c3cb43dc26d867109e2e25e77525529c31841eb5981a99255c1d1861c2166fb02d74145ee4691136044f63547a447143d4c56831fc1626d459872ab926b84ce173688de11319e13558ad0df3c74aa7314219168d8706849df8f60d167d40c51727378c9b59e9d7c1d2cbfa3265f26 else 0x85a10f518e964f379965252390ca2e69a820124f7058c4281047403d860c24076ac86585ad9e984b416784c14c4454823e114866153d17b25d4d83b66312a03ccd9ad87ea044107453f8318d3f832d180850918556d4f111cf496a00403190c3c09b865d85e1cdd36b059823972c1e78))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x9c2a7099c227069c166ff9bfa6fd9bee6f99be26f79bd26f19bc26e99b9a6e39b3a6bb9aea6b99ae04027f941ef4c78f3e2144c8452b4b97742d50c435004638f4cfa01143cf49e897a0c6112e547cd4f01f021256795aa4eb483d423d28d09f01fe8174ef33d119c235ada887831adf else 0x112838d07741de05f017d02a40b30295ae86b9992464895c052994a546a91a971fdc7d2ef8bbd7461eae7d780540d084fa020c12f7b6df3f7c71df277c5ddf77e1de2778499d2afcabc2ae89b326d1602580d72f5cb572c5cc14f553ccf5b72d5cb472d987d82567119c3a70d9c3270b) else (if page < 26 then 0x5d62d1db9855842d9c83249857850cc81326823b831c859216197442041030fb8be1866c2383ed836c193602081c0bc7307df687fb585f7a88aad2ab0aab2a94aa430a832f0cb432c0cac32a0ca43280c943240c8c050012c04a0120042010404000fc03e4758e502ecc37a2bf0afd else 0x7ea967914bdc5a7c821a26d10bd7514db8e1cec1b426686eb1bcc64f73246f42b1181421a161c0545cb38681f2d6f79608783da451d0a0c284520fc23a57fd31e1f7c04f9032448051e3c7cf1e21a58608475b5605907802672171265907c68c46263ce98547a91667054c74060a565f)) else (if page < 29 then (if page < 28 then 0x5ea0f0d1cb9b4301e547951ec8fc498a0f7491d2ba3e0883a7d5135f2e7cc364ab9bd901e093230e86d2053cd8636207cd351cd8538407281f2c72a3c1020915c9df65155b8848e855958cd839020126621a8dae5458dad76341f383d5d5e0c1582679cc00b546000f732d82b609582a else 0x6f7174a6f6dbe06d0160723d0ab94d847b23c19327588563812a14801b3d63058d96191cd05577571fa84080b2586d927704a94816085820582428910e92fd347162c20b93306e2cc4c1ca48fb20b1d8814b8c79586d332310cc60760dd8504b8c5f78212401cfc0886d2933131ed25a) else (if page < 30 then 0x20e4f960415ae3506c11c0f093796b6542878254217ea5245417104a41d9bdf037d05304b1362743136d698d37140890241004a9a808501b4d8c4b04d7912b43cc3064d9c3010becae90ee90498619bd54f3086786dd41705113727fa961349190d76cfde0b5845bd76f99f7d49220fb else 0x271201dd6054abd4234c5871a756086b6cf084a494536f48e06e61b5c6f27a8d01f30ec3c10fa86db4de06e52438c5a30f012b3c0160658b860b1830887)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x642867e46681bc0f291d270cdc5c0a901ac765a26520607f216e45de20650d10ab41033fbd0c50371b1b40d0ff26d8dc3240ccffe42e08a543219131a7457643558ff0f406bf42e4cbc064932608991ae217c74734c485d312c7e52d98f9e1324f5f10c8816421182b217825269ed6ca else (if page < 2 then 0xa0750f1a074fcfa0744292275902a07529009718e00ce9124691812c00040364e0ddef0a945c717196d003b09ed8710b8a6d10c56205db9909b0197466d6640f8c66846647dd32a80dd3ea8cf543e919150889ec0df81bb0a9c22c0f8415c07f485c0f58c671398f83872d10e87711e1 else 0x6b7cca8a074386a07681d0054f96a07681da07681d731cf953dc281d03c65afa07403d00ad32441e49eb642408376402b9508d16948516791b1d1b80a81188002049f69250bc474e81d40550e789f681d1f8469b0f4465ea0742683f70df51a988a26b21510136e1e703c21dd3065678)) else (if page < 5 then (if page < 4 then 0xa0745cfa074339a074017a0751f0a076273a07681d0cd9f9719f281da07681d5bf026ba0750ec33ee81d40598f4808a233a07681d872227b08a48a8a07681da0758eda07614f337c26d229d8a9135a81da075e1d45e107872de81d5b5d17314f1fdb05ae81da07681da07681d42c85c8 else 0xa07681d5bf681da07681da07681da07681da07681da07681da07681da074661a0742bba07523fa0741bea074217a07681da0756f3730e81da07681da07681da07681da0741964a2e81da075a81a07681da0748e1a07681da07681da07681da07681da075557a07681da07681d43655d7) else (if page < 6 then 0xa07681da07681da07681da07681d053a81da074f8aa07681d233e81d45ec1560a518d800c4689698cfffa07681da07681da07681da07681da07681da074092440681d0fd281da07681da07681da07681d21de81d3e8281d0ae281da07681da07681da07681da07681da07681da075677 else 0x46d424ba07681d003e81da074013a07681da07681da07681da074fad7f5c345179c36fa07681da07681da07681d19d281d56f9f5aa07681d04d681da0751743dec2ae71b281da07681d0d4a81d49b681da074413a07432d005281d7a3281d79ad530a07681da07681da07681da07681d))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x227e81d227281da07681da074cf6a07681da074cf3a07681da0748afa07681d86f8f74a0758f0a07681d003a81da07681da07681da07681d6caa81da07681da07681da0758f5a0762aca07681da0745e13f7e294537a81da075712a0748055bde81da07681da07681d2d650647c18734 else 0x3e2681d8490089a07681da0740ea49a281da075b0ea074fbba075e957a5a81da07456ea07481fa07681d207a81da0747e4a07681d1fc681da07681d09b881ca074579a0748d7a07681da07681da07681da0756d8a074256a0756f6a0755e353fa81da0750ed51aa81da07681da07681d) else (if page < 10 then 0x95c253a07681da0758e3a075b66a07681da07681da075e4042f90e5a07681da07681da07681da07681da07681da0744ada07681d1fce81da07681da07681da07457aa07681da07681d063e81da07681d08e281d563a81da075b4ca07681da07681d35f50bd790681da074ce17f70f87 else 0x97e81da07681da075a38a0750c90e010c71e11125a07681d0fce81da07681da075f57a07681da07681da074cde5b24ccb79910147f6281d0cdcce7a07681da07681da07681da07681da07681da07681da07681da075135a075d1843bdb23a07681da07681da07681da07681d6365917)) else (if page < 13 then (if page < 12 then 0xa07681da07681da07681da07681da07681da07681da07681d6a3681da07681da07681da07681da07681da07681da07681da07681da07681da076123a0753102534f9882098f323290fca07681da0746a8a07681d5ba281da07681da07681d4dfa81da07681d7c1e81d6920fae4c71f52 else 0xa07681da07681da07681da07681da07681da07681da07681da07681da074112a07681da07681da07681da07681da07681da07681da07681da07681da075c6f87356cca07681d4305a60a07681da07681da07681da07681da07681d127281da07681da0747a1a07681da07681da07681d) else (if page < 14 then 0xa074f7aa07681da07681d95bdc2aa07681da07681da07681da074f6fa07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681d1e1a81da07681da07681da07681da07681d else 0xa07681da07681da07681da07681da07681da07681d5c71065a07681d247681da07681da07681da07681da07681da07681da07681da07681da075c29a07681da07681d846a81da0740c4a07681da07681da07681da07681da07681da07681d3dc681d6a50fbca07681d02f681da07681d)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0xa07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681d else 0xa07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681d7d9e81da07681da07681da07681da07681da07681da07681da07681da07681d) else (if page < 18 then 0xa07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07623ca07681da07681da07681da07681da07681da07681da07681da07681da07681da07681d4dee81da07681da07681da07681da07681da07681da07681da07681da07681d else 0xa07681da07681da07681da07681da07681da07681da074d63a07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681d1dba81da07681da07681da07681da07681da07681da07681da075a65a07681da07681da07681da07681d)) else (if page < 21 then (if page < 20 then 0xa07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681d else 0xa07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da074264a07681da07681da07681da07681da07681da07681da07681da0750f4a07681da07681da07681da07681da07681da07681da07681da07681da07681d) else (if page < 22 then 0xa07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681d5bc281da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da075436a07681da07681da07681da07681da07681da07681d else 0xa07681da07681da07681d33be81da07681da074190a07681d233681da07681da07681da075a3da07681da0744a6a07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681d0d4e81da07681da07681da07681da07681da07681da07681da07681d))) else (if page < 27 then (if page < 25 then (if page < 24 then 0xa07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681d else 0xa07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da075434a07681da07681da07681d) else (if page < 26 then 0xa07681da07681da07681da07681da07681da07681da07681d25d281da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681d0f8a81da07681da07681da07681da07681da07681da07681da07681da0754e0a07681da07681d else 0xa07681da07681da07681da07681da074cfda07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681d)) else (if page < 29 then (if page < 28 then 0xa07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681d else 0xa07681da07681d7a5281da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681d6bfa81da07681da07681da07681da07681da07681d440281da07681da07681da07681da07681da07681da07681da07681da07681da075ef4a07681da07681da07681d) else (if page < 30 then 0xa07681da07681da07681da07681da07681da07681da07681da07681d2ef681da07681da07681da075fa3a07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da0750f0a07681da07681da07681da07681da07681da07681da07681da07681d else 0x281da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da07681da075f05a07681da07681da07681d)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0xa701b80bc04f9c06e02f013ee02f013801f380a404e007a701b80a404f9c06e029013ee029013801e9c05e029013e701780a404f780a404e007dc05e029013d6829405a0259202900c802c01400940440049202900c80340160094044004a5032809400b4a0350128017280d404a005a503280b404b4a02d0128017280b404a005a501a80b404b9406a02d012ea02d0128017280a404a005a501a80a404b9406a029012ea02901280169405a029012e501680a404b680a404a005d405a029012c600b0038010006402c014004460130038010006402c014004460130058010006402c01400446013005801c008003201600446013005801c00800320140044c8084032015b202100c8056c80840320179904b806402f1604b015806c01e00b804800d2e05701b805eb80dc02e0079702b806402f2e03700c805eb80dc032017ae01900b801f700c805c00f5c03e01900bee01f00c805e6412a01900ac5012805401a007002a0120024a815406a0159502a805400b5406a01d00aea01d00a8016540aa01900aca80d4032015aa03500c8056a806402a005d4032015002d500e806402ba8074032015e806402a005,0xd6c0d3d0d0f0ce20cb40c850c570c2a0bfb0bcd0ba00b730b440ae00a7c0a4d0a1e09f009c1099209640935090708da08ac087d084f082207f307c50798076b070706a3063f05db05770548051a04ec04bd0459042a03fc03cd039e03700342031502e702ba028b022701f801c9019b016e013f011000e200b400870059002c0000) else (if page < 2 then (0x9b02d80ec03e01c00dc04c016ee037019809f7019809c02f35094cd016803c01c00d406402400a4d016807401e00e006a0320124d016807401e00e006a03200a4d016807401c00d406402400a4d016807401e00e006a02400a7a0350128057a80d4066025d406602500afa0350198096661279902c807403601a00cc0440129902c80e403a01a00cc0440129902c80e403a01b00cc044012e603b01a80cecc06e035019f301b80d40672f094ff03780fc05f2e05700f806002f015009801d2e05701b807c03001780a804d2e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801d5e06f017809ebc05e02b013fe02f015809ebc0de031017ef01880bc0572d094fd03680f405b2c03600f006002d01500900192c05600f006002d01500900192c05601b006002d01500900192c05601b007803001680a80192c05601b007803001680900195a06d0168097680b404a00dad01e80b404b5a06d01680aeb407a02d015d680b4056025da02d0158096b415602d015ca815406a01d00b00560220054a815406a01d00b80560220055580ec05e02bec05e02d015ca42332803400e006002901300900112805401a007003001480980492805401a007003001480980112805401a00700300148090011520290128026a4052027012c9814c06601700a004e02200349814c06601b00a004e02200349814c06601b00b804e0220036701b809c00f4e02f013801f380bc04e007,0x10f810941066103910230fbf0f5b0ef70e930e2f0e020dd40da70d7a0d640d000c9c0c380c0a0bdb0bad0b970b690b050aa10a3d09d909750946091708ea08bb088d0877084907e50781071d06b90655062605f805c9059a056b053c050e04df047b041703e803bb03a5034102dd0279021501e601b7015300ef008b005d002e0000) else (0x33409a04b022ed026812c08b4b0a3d2c28b4a06501a80b404c02581080154a06501a80b404e02581080159606b026812f2c0b604d025e5813c09a04bd604f026812ed813c09a04ba384ae8e127be057027811e8c0c60330138090047021001a8c0c60330158090047021001b3815c08e007c7027811c00f8e057027811eb813c08e007ce057027811e880c403201300900450210012880c403201500900450210013140aa045002e502a811400b8a04d0228017140aa04d022d5026811400b940aa04d022cf817c04001f80e806c02e00f5f81fc07e02ffe03f017807efc0fe03f01bdf80fc06e02ffe03f01b80bff80fc07602ffe03f01d80dff01d80dc05f3c05e010007a03a01a00b00393c05e01f008003d01d00d00397a07d01e80b7e80f405a01dbd03e80f406bf407a03500efd01e80d405be80d405a01dfa03d01d80b7e80f4076035b903c80e40337207901c80a7c80e4052019b903c80e406be407203500cdc80e406a029f203901a80a7901a80a40337207901c80dfc80e406e019f203901b80d66e1299b8467f81dc07e0379b02d80ec03e01c00dc0640269b02d80ec03e01c00dc064016,0xd520d230cf50cdf0cc90c650c010bd20ba30b740b460b180b020aec0abe0a5a09f609c80999096a093c090e08aa0846081707e907ba078b075d072f06cb069c066e063f061005e205b40586055904f5049104620434040503d703a9037c034e032002f102c2029402650237020801da01ad017e01500122010c00f600c800640000))) else (if page < 5 then (if page < 4 then (0x15806c01800b205602a0120031b207902c8067c81640aa019d903c81640afe40b205700cd902b8154033e40b205702ad5c2335606b01d80bc05802b814802d5606b01d80b0057029011802d5606b01d80bc05802b811802d5606b01d80bc057029011802dae057029805f5c0ae053023d7029811c02f7c0ae05300bd5429f5508cf903a81640ab5406a01d00b805802a81480895406a01d00b805802a81480295406a01d00b005502901100295406a01d00b805502901100295406a01d00b805802a8110029aa07502a8117540ba05500aea81d40b2055ea0550298056a814c08a015ba0550298057540b2055029d4c28f5206901c80b405402981080255206901c80b40560298108025a605702a814f9815c0aa053b605702a814e9e14da784d69e12fa784b69e129fe06f02f813e9c0ce02f014009e04a023003a9c0ce037014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003b3c0de04f023ef027811c01fbc09e04b007e7817c09e04bbe04f025803f3c09e04b023cf025811c01fbc09e04b023d3425f4d094fd036817409b4c06601700a004d02501100194c06601b00a004d02501100194c06601b00b805002681280194c06601b00b80500268110019b409a045006e6817409a04b,0xebd0e590e2a0dfc0dcd0d9f0d710d430d2d0cc90c650c010b9d0b6e0b3f0b110ae30acd0ab70a890a2509c1095d08f9089508660837080807da07ac077e074f073906d506710642061405e605d005ba05a4058e0578054a04e60482041e03ba038b035d032f030002d202a3027502470231021b01ed0189012500c1005d002f0000) else (0xb7851e040fe071037db81dc07003781a80cc04e0177781fc0de02fef03f81bc09ffc0de04f017ff037819c05ffc0de067027ff03781ac05ffc0de06b027f781c40de02fef03881bc09fc40de04f017f781fc0e206ffe07103780bff81c40de04fe206f033813ff81c40de067ef03881bc0d7c40de06b017f103781ac09ffc0e206f035f681f40da02ded03e81b409bf40da04d016ed032813405bda07d0368197e81b40ca02dfa06d0328137b40e206d016f681c40da04de206d02680b7b40fa071036fd03881b405bf40e206d026f1036819405bc40da065026fd03881b40cbb40d604d016fd03681ac05bf40da06b026f103681ac05bc40da06b026fd03881b40d7be07f02f807f7c0fe05f027ff02f813c03fbe05f02b807f7c0fe05f02bff02f815c03fbe05f02b813ff817c0ae04ffe05f02d813ff817c0b6057ae851eba13dae03700f806002e81680a801cdd03e817409bf40ba04d00eee81f40ba055fa05d02a8077e81740aa04dfa05d02d8137e81740b6055,0xbb80ba20b730b0f0ae00ab10a830a550a2709f909cb099c096d093f091008e208b408860858082907fb07cd079f07700741071306e506b60688065a062b05fc05ce059f05710543051504e704b9048b045d042f040103d303a503760347031902ea02bb028d025e0230020201d401be01a80144011500e700b8008a005c002e0000)) else (if page < 6 then (0x5e429f790a6de426f7909ade425f79096de42537908cde01f008003c81d80e806802c5e01f008003c81d80e806801c5e01f007903b01d00d005801c5e01f008003c81d80d005801c5e01f008003c81d00d005801c4081e40ee039f207703a80e6040f207703ac081fc0f2077f703f81dc06ffc0ee05701bff03b819c06ffc0ee07301bff03b81cc0afee07903b80dfdc0f207702bf903b815c06fe40ee06701bf903b819c0afee07f03c81dff81e40ee037fe07903b815ff81e40ee067f207703980dfc81dc0e6057fe07903b81cee80f403e01d40e406402a00d3d40ea05501af5032815406bf40ea05501afa81e40ea035f503c81d40abe40ea05501af903a819406bea07d03c81d7e81e40ea035fa07903a8157e81e40ea065ea07302a80d7c81d40e6035fa07903a81cee2157b88556e214fb88536e2137b884d6e212fb884b6e2129b88466e00f004001c40dc06c0340142e00f003881b80d806802800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3881bc0da031,0xbf70be10bcb0bb50b9f0b890b730b5d0b470ae30a7f0a1b09b70953092408f608c708980869083b080d07df07b107820753072506f706c9069a066c063e061005e205b40586052204f304c5049704680439040b03dd03ae03800352032402f602c8029a0284026e02580242022c0216020001ea01d401be015a00f60092002e0000) else (0x6a826412a085b504c825410baa09d04c825674132095042e702b813c08f045021801d980ac04e023411408400663029812c08e044021c00d880a404a0230110085002404102079038c081f40f20718103f81e40e30207f03e81c6040fe07d03cdfc2f37f0b8dfc29b7f09bdfc25f7f096dfc2337e07f02000fe07a03b01b80bd7e07f02000fe07a03b01b807d7e07f02000fe07a03b017807d7e07f02000fe07a037017807d7e07f02000fe076037017807d7e07f01fc0f4076037017807dfc0de05f01fff03b817c07ffc0f605f01fff03d81bc07ffc0f607701fff03d81dc0bf0207f037817efa179be85c6fa14fbe8536fa12dbe84a6f80fc04001f40f40740360172f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3e81b40ba03dfd03e81d407bfa07d03a8177e81d40ba03dfd03e81ec0bbf40f605d01efe81f40f606dfa07b03680f7e81ec0da05dfd03e81ec0ebf40f607502efd03d81d40dbf607f03e81eff81f40f603bfe07d03d816ff81f40f606bfe07d03d81cef2171bc855ef2155,0xd030cd40ca50c760c470bf10b9b0b450aef0abf0a900a610a320a0309ed09d709c109ab0995097f0969090508a1083d07d90775071106e306b506870659062b05fd05ce05b805a2058c05760560054a04e60482041e03ba0356032802f902ca029c026d023f021001e201b401850157012900fa00cc009e00700042002c00160000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0xe905c82a4053d20a905280a7a41720a9052f482a414e029e905c82a414fd20a905382979816c0ae053828810c026b7053821c04f5e0a7043809edc15e0a7013db82bc14e087a9053821c04f6e0a9053809edc1520a7043d782a414e027e705782a414f5e0a9053821edc15e0a9053f202b01500a50510210049c80b4056029414408401256829410a025e5056829410b6a0ad0528096d415a0a5042d4829410a025e5054829410b6a0a905280979416a0a9052da82a414a085ad054829404b5a0a90528216d415a0a9052ef02f814009f04b023803db80bc050027412808c00e6c02e014009904b0250111b00b8050026412c08800c6c02e014009904a0220031ac0b604f026012e09200b6b02d813c097049021802dae0b704b805f5c12e08700bdb825c10e017d705b825c10fae09f04b821edc13e097043db826412e017d705b826412fae09904b821edc132097043eb827c132097d405a027013009504900535016809c04a8248108014d505a825402baa0950428056d412a08500aea82d412a085d505a827412b3a09504280575413a095042da827412a085d504c825402b6a09904a80575416a09904acc825410a015,0xd940d650d360d070cd80ca90c7a0c240bf50bc60b970b680b390b0a0adb0aac0a7d0a4e0a1f09c909730944091508e608b708880859082a07fb07cc079d076e073f06e90693063d05e70591053b04e504b604870458042903fa03cb039c036d033e030f02e0028a0234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x5b82cc14e097bf05b82cc12f720b704b80dee416e0b3053e082f41720b5bc05c02d41640a404a00d3d01780b805a82c8148034f405e02e016a0b204a00d3d01700b50590290128034f405e02d41640a404a00d3d01780b805a8290128034f505a829406b6a0a504a80d7d417a0b501afa82e416a0a5b905a829412bea0b50598296d41660a504af902e816c0b40598288125e40ba05a02cc1440920197902e816c0b305102480656e0b505980ceec16e0b5059df02c015e0aa053023805ddc0be05802bc1540a60177702c015e0aa053023805ddc0be05802bc14c08e0177782fc15e02fbf057823c05f5e0a704780bfbc15e0a7047df82bc14e02fef05f82bc14f7e0af053823fbc15e0ab047df82bc15602fbf05782ac11f5e0ab053823efc15e0ab053f602f01600ad0550290119780b005682a814808c0167602f01600ad0550290059d80b005682a814808c0167602f01600ad0550230059d80bc05802b414808c0167682f415a02dbd056823405b5a0a504680b6f415a0a5046f682b415602dad055829411bd40ba05602ac14408a0157502e815c0ab0510228055d60af05580aeec15e0ab015f582b415602bbb05682ac0575e0ad05580afac15e0ad055dd82bc15a0abb805802a414c0a404400a3a01600a90530290110028e805c02c01520a604400a3a01700b00548290110028,0xf8f0f600f310f020ed30ea40e4e0df80da20d4c0cf60ca00c710c420c130be40bb50b860b570b010aab0a550a2609f709a1094b08f5089f08700841081207e307b407850756072706f806c9069a066b061505bf0569051304bd04670438040903da03ab037c034d02f702a102720243021401e501b601870158010200ac00560000)) else (if page < 10 then (0x64831410a045e5064831410baa0c90628117541920c5042f283541920c5cd064831408b9a0c906282179419a0c9062ea83341920c5c105f02f01700b00500102000c105f02f01600a00204001820be05c02c01400408003041780b805802800810106082f41730106082fc1730106082fc17b820bf05e82e7f81800bf05d02d813c03efe06002fc1740ae04f00fbf817e0ba05b02b813c03ebf05b82bc07f7e0bb05b82bf0417e0af01fe082fc15e09fc105f82dc07f820bf05b827f0417e0b7057e082fc17603fc105f82ec15f820bf05d82dff017a0ba05a02b013803cfd05e82d407bfa0c105e80f7f41820bd04ee082f415a03dfd06082f415b820bd05682770417a0b501efe830417a0b5c105e82d413b820bd05a82b7f417a0bb05ae082f417603dc105e82ec15bf00b905b02d015009801c6082e4132039c105c82a4073820b90548267041720b501ce082e416a099c105c82d4153820b905b80e7041720b704ce082e416e0a9c105c82dc16b820bf05c82dfd817c0b805b82c814c096be05c02dc1640a604b00dbd817c0b805b82c814c036f605c02dc1640a604b00dbd817c0b805b829812c036f605f02dc1640a604b00dadc14e09701bdf82dc14e097,0xe0f0de00db10d820d530d240cf50cc60c970c680c120bbb0b640b0d0add0aad0a7d0a4e09f809a2094c091d08ee08bf089008610832080307d407a50776072006f106c2069306640635060605d705a80579054a051b04ec04bd04670438040903da03ab037c034d031e02ef02c002910262020c01b60160010a00b4005e002f0000) else (0x1e40da06b034c18409202979835c1aa0d3db06b83541a7bc0d0067832818c08e02777034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809dbe0cf047813fbc1be0cf027e7831c11e04fef067831c09fde0cf063823f7c19e0c7027ef833c18e08fef06f833c18f9e0cb047813f7c19e0cb047e7832c18e08fdf067832c18fd80dc06803341940c40467603701a00cd0650310099b80d0066832818808c02676034019a0ca0620230099d80dc068033419408c0267603701a00cd0620230099da0dd06681373418a08d026ee833418a08ded06e833418b9a0cb0628237b419a0cb062ee83341960c5ea06d03301960c2045012ba81b40ce065830811404aeb067832c097b60cf065812fac19a0cb025ed833419604beb0678334197b60cf066832f601a00c90630310110048e8068032418c0c40440123a01b00d00648318110048e806c03401920c40440123641920c5044f483641920c5d9064831c113d20d9064831fa41920c7062ec832418e0c5e606b033818e0c2043011b5c18e087023f3835c18e087d7067831c10f920c7043811f9c1920c7043eb832418e047d7064831c10fce0d7064831f3c1920c7023e7832418e087d7067832418fc80d4066031418408402272835418a085,0xea50e4f0e200df10d9b0d450cef0c990c6a0c3b0c0c0bdd0bae0b7f0b500b210af20ac30a940a650a0f09b90963090d08b708610832080307d407a507760747071806c2066c063d060e05df05b00581055204fc04a6045003fa03cb039c036d033e030f02e0028a025b022c01fd01ce019f01700141011200e300b40085002f0000))) else (if page < 13 then (if page < 12 then (0x8003841b80d806802800c10107083741b301070837c1a301070837c1b301070837c1bbc20df06e8367f81be0da06b033813c05ee106f833c0bfc20df067827f841be0d702ff0837c1ae09fe106f835c19fc20df06d817f841be0db067f0837c1b60d78083f41c20ddfd07083740bbfa0e106e8277841ba0cd02ef0837419a09dfd070837419bc20dd06a8177841ba0d504efe83841ba0d5e106e835419bfa0e106e836f841ba0db066f083741b60d5f806c83581a80c804c0163841b20c902cf08364192099e106c8354193c20d906b8327841b20d706af0837c1b20d7f606f03601ae0d2063015b781b00d7069031812c056f606f03601ae0d204b015bd81b00d7069031812c056f606f03601ae0c604b015b5c18e09702bef835c12e057f706f835c0afbe0d7063815f7c1ae0c704beb834c18e097df06b834c12fbe0d7069831fd01b80d806a8348188094f406e03601aa0d20620153701b00d50690310128054f406e03601aa0d204a0153d01b00d50690310128054f406e03601aa0c404a01535418a09502afa835418a095dd06a83140abba0d50628257d41ba0d5062fa83641aa095d5069831412bba0d50698257d41ba0d5069ee83541a60c5,0xde80d910d610d310d010cd10ca20c4c0c1d0bee0bbf0b900b610b320b030ad40aa40a750a460a1709e809b9098a095b092c08fd08ce089f0870081a07eb07bc078d075e072f070006aa065405fe05a80552052304f404c5049604670438040903da0384032e02d80282022c01d601a701780149011a00eb00bc008d005e002f0000) else (0x35602ad480a34e0a6d3809b4a0a4d2809332098cc80632e096cb805b2a094ca8052000ff07f03f41f80fb07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d906b83581aa0d406983481980cb0652000ff07f03f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e907383981c80e307103801be0de06e036c1b40d906b83581aa0d406983481980cb0652000ff07f03f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e907383981ca0e407183881c00df06f03701b60da06c835c1ac0d406983481980cb0652000ff07f03f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e907383981ca0e407183881c00df06f03701b60da06c835c1ac0d506983481980cb0652000ff07f03f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e907383981ca0e407183881c00df06f03701b60da06c835c1ac0d506a034c1980cb0652000ff07f03f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e907383981ca0e407183881c00df06f03701b60da06c835c1ac0d506a034c1a40cc065a020fe07e03e01e00c00404041c20c1040c041fa0e1060c001fa0fa07a03b01b807c8003f41f40f407602f00f90007e83e81e80dc05e01f2000fd07d03b01b80bc03e4001fa0f4076037017807cfd06e82f40fbfa0f506e81f6020fd05e81f6020fd07681f6020fd07a81f6020fd07a83b7f81f60f2075036817407afe07c03dc1e40e606b01dbf81f00f7079039816c076f706b82dc0efee0e706b82dfdc1e60d705bfe03e01ea0f207202d00e9f00f507903901a80b403a7e03e01ea0e406a02d00e9ea0e506a82d7f41ea0d503afe83d41aa0b5fd07a839416bea0f306a82d7f81e00ef075039819c06efe07803bc1d40e605701bbbc19e0af037f783ac19e0affc07803b41d40e406601b3f01e00ed075039015806cfc07803b41c80cc05601b3b419a0ad036fe83b419a0aded072833415bda0eb06682b7e81dc0ec075832815406af807803a41cc0e405401a3a41ca0c9054f4839c1920a9e106f03701b00d00500182000e106f03701a00a00304001c20de06c0340140060,0x18b2189c18861870185a1844182e1818180217ec17d617c017aa15b213ba11c20fca0dd20bda0b830b530b230acc0a750a1e09c709700941091208e208b20882085207fc07a60750072106f206c3066d061705c1059205630534050504d60480042a03fb03cc0376032002ca029b026c023d020e01b801620133010400ae00570000)) else (if page < 14 then (0x2bc15a0a901780b4053aa0c7053815408e027cf055829409e02b012f7832c13206f02580674c196099029812c033960ab04c812c056019cd054826409a02900cd582a413202b014806601080402080ff83fbfa0fcfe81f3f60fafc83e3ee0f6fb81dbea0f4fa81d3e20f0f783bbde06ef683b3da06cf481a3c2060ef837bbe05eee8373ba05cec8363ae0d6eb815baa0d4ea8153a60d2e7833b9e04ee683339a04ce5832b92048e3831b8e046e283138a044e081037e0bedf80fb7a0bcde80f3720b8dc80e36e0b6db80db6a0b4da80d3660b2d980cb5e0aed780bb5a0acd680b3560aa,0x71a06d10688063f05f605ad0564051b04d204bb04a4048e04780462044c04360420040a03f403de03c803b2039c03860370035a0344032e0318030202ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x2d813003600c5a0260068018ae04c00b8031580980160062a013002800c7f024c0fdfc07e009fe024c0f9f009303c7c01e0027e00930387801c0027ac09302b6b01580279c09302766024c0999804c009e4024c09190048009c9810f00126040c0020004eb812602eae017004eb012602cac016004ea0126028a8014004e4c0473009300c4c0060027fc08b03f7f01f8017f808b03e7c022c0f1f0078005f8022c0e1e0070005eb01580179804c005e4022c09190048005e0022c08180040005d7022c05d5c02e005d6022c0595802c005d4022c05150028005cc0060017f60df05981ec0be033cd05c82b409a039016e582bc15a04b01780b74c19a0a90298134053fa0cb05481f4096029d506382a40aa047014e6831c15204d02380a72c15e0a902580bc053fa0ad05481f405a029df05682a40be02d014e682b415204d01680a72c15a0a902580b40538e0ad054811c05a029,0xaa20a730a440a1509e609b7099509730951092f090d08eb08c908a7088508630841081f07fd07db07c607a407820760073e071c06fa06d806b606a1067f065d063b061905f705d505b30591056f054d052b050904e704c504a30481045f043d041b03f903d703b5036c032302da0291024801ff01b6016d012400db009200490000))))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then (0x1f00ae03c00bbc015c0700176b02b80ac02ed4057015005d9c0ae02700bb3015c04c0176402b809002eae02180bb0015c0400175b02b806c02eb405700d005dfc0ac03f00b3f015807c0167c02b00f002cf005601c0059ac0ac02b00b3501580540166702b009c02ccc0560130059900ac02400b2b008602cb605600d8059680ac01a00b2b815802e0167f02a00fc028fc05401f0051f00a803c00a3c01500700146b02a00ac028d405401500519c0a802700a33015004c0146402a0090028a802180a3001500400145b02a006c028b405400d00515c0a801700a2b015002c0147f028c0fdfc07e011fc028c0f1f0078011f8028c0e1e0070011eb01580479804c011e4028c09190048011e0028c08180040011d700b80475802c011d400a0047fc09803f0063f013007c00c7c02600f0018f004c01c0031ac09802b00635013005400c67026009c018cc04c013003190098024006260086018,0xac90a9a0a6b0a3c0a0d09de09af0980095e092f090008d108a208730844081507e607b707880759072a070806d906aa067b064c061d05ee05bf059005610532050304d404b204830454042503f603c703a503830361033f031d02fb02d902b7029502730251022f020d01eb01c9019a016b013c010d00de00af0080005100220000) else (0x3c01ac07002b7f03500fc054fc06a01f00a9f00d403c0153c01a807002a6b03500ac054fe06701f809df80ce03e013be019c0780277803380e004ed6067015809da80ce02a013bf819807e0267e03300f804cf806601e0099e00cc0380133581980560266a03300a804cce0660138099fc0c803f0123f019007c0247c03200f0048f006401c0091ac0c802b01235019005402467032009c048cc0640130091fc07e021fc01e0087e0070021e6013008790048021ff03000fc040fc06001f0081f00c003c0103c01800700206b03000ac040d406001500819c0c002701033018004c020640300090040c00218103f816c07e01b7e02d80f8036f805b01e006de00b603800db5816c05601b6a02d80a8036ce05b013806d980b602600db2016c04801b6002d8080036fe05a01f8069f80b403e00d3e016807801a7802d00e0034d605a01580699c0b402700d33016804c01a6402d0090034c005a01000696c0b401b00d3f815c07e0177e02b80f802e,0xb720b430b140ae50ab60a870a580a2909fa09cb099c096d093e090f08e008b108820853082407f507c6079707680739070a06db06ac067d065b0639061705f505d305a405750546051704e804b9048a045b042c040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 18 then (0xe2031017e202f014e202f016c201d00cc201f00cdf00f805fe017007fe02100fdd01e8076e807402bb605bbb01dcf807e7403bd807684043880871004c2009c401b0803740138803e1007f8027c01b1e00f9e02f007cf00f803ef00f803e7803c00f7803c00f1a00d9a02d006cd00e8036d00e80366803400b6803400b12009a4032009a4012005c802400b4802400f9004801e3809c00f3805c00f2805400b0e00785002f16381f02377e4e31de24308dfa2f3da62c9ff03f00fc07cfe07c01f80f1f80f803e01e3f81e007e0387e03c00f8070f807801e00e1fc0d603f015bf01ac07c02b7c03580f0056,0x75c073b071b06fb06db06bb069a067b065b063a0619060405ef05da05c505b2059d058a057705640551053e052d051a050704f604e504d004af048e046e044d042d041803f703d603b603950375036003400320030102e102c202a102810261024c0237021f020701ef01d701bf01a701780149011a00eb00bc008d005e002f0000) else (0xc9054822724112085a9044821724112087a9044821f1c14e087c704b821e9c12e087c7047821e9c11e08797047821f1c112087a7044821e5c112087c505282171412a085a504a82171411a085a504682165411a085c5044821694112085c2051024811408604251821e4c10f16087a3042c982162c10b0e085f6073019fb039814fa81cc067ec0ea073d604b015fb035812f781ac097b40d604bde06d035e7023809fb819c08fbc0ce027de067023f7037819f2811404bd40ca025da065012ed0328117cc0e7d606be7033f28197d816c0976c0a604bba05b025c7021fb01d80cfb01980aff01d80afd01d80afd01d80cf880c4053c406202dc405a029,0x7e807c607a407820760073e071c06fa06d806b6069406720650062e060c05ea05c805a6058405620540051e04fc04b3049e04890474045f044a0435042003ff03de03bd039c037b035a0339031802f702d602b50294027302520231021001ef01ce01b901a4018f017a015901380117010300e200c200a200820062004100200000))) else (if page < 21 then (if page < 20 then (0x1f60df06def836c197be0db069ee836c197ba0db069ef83741b7c20d1064f0834419bc20d1067fd82fc1777e0bb055df82ec1677a0bb055de82ec1677e0bd05df08304143c20a104cf0828413bc20a104fef82fc13fbe09f047df827c11fbe09f04bdf827c12f3e097047ee827411b7a09d046ee827412b3a095046ed02e813c09c049022b6c177b609fbb04fed8276ec13b3e09d93009d9824e5c1272a093d0058028011c08c0446882274411b4208d8d044e8823e8411f1e0898f046e782bc11f9e09f047d7827c11f9e08f043d7823c10f3e08f043e682b411b9a09d046d6827411b9a08d042d6823410b3a08d042d5822e3c1171a08b,0x7bd079b077907570735071306f106cf06ad068b066906470625060305e105bf059d057b05590537051504f304d104af048d046b04490427040503e3039a03850370035b03460331031c030702f202dd02c8027f026a02550240022b0216020101ec01d701b501930171014f012d010b00e900c700a500830061003f002a00150000) else (0xfd07083041780b80580103601ae0d006483101100870245402181080289804302100316c08604200db2010c0840247603701a00c40600230098040d806a830416a0a004c8220031f40be05e02ec1640aaa7035c19c0c906381b80bc050027803a8c0c602b012008e042013801b901a80cc0628308108055026ca015006801c00d4060029002de02c014608c0164a015006801c00c005e029003fb03781ba0d806b835412c09502b58028c1180710368136e00f004001c40d005002680c005bc80d40660320108044012005001800970060828c10007c03881a00597007e830414608003881a00597007802000fe071034013c061520a303f81c40df2803400e006e03501800bc05a0290047702c014608e0176b027813009704902180ae019e106e83681aa0ba04f02481157807c02000fa079034016006a029b803c014608003e81e40dc050f306982cfdc1e60b3f7079834fec1ee0f3f507982cfec1ea0f3eb06582afec1d60abef07582afbc1d60cbfb07783afb41d60abed075832fec1da0ebe7063829fdc1ce0c7f7077839fa41ce0a7e9073831fdc1d20e7ef074839f9418a0a5f50728317b41ca0a5ed0728317a41ca0a5e90728317d41d20e5ed0748397c81d40e60720308145e60ebf3073f5839fcc1cbd60e5,0xebc0e660e030dd40da50d760d470ce40c810c380bba0b560af30a8f0a5309ef097f093608c5084907e50781071d06e10663062705c4056104f0048c046a04480426040403e203c0039e037c035a0338031602f402d202b0028e026c024a0228020601e401c201a0017e015c013a011800f600d400b200690054003f002a00150000)) else (if page < 22 then (0xa3810804401200500180097905601b007803001680a80194e06701c40bc050027811805ff00a804001e40e806802c00e00600290130023f41b40c105e827812408ab803c00e206c034014009e030017ca015006801b80d406002d014809ac014607d03881b6f00fd07a82d41000790340160071e80bc05c028c069f00f005c02c01460680145602a00d806801e00e006002d01480900180088003041760b80580280081cc0d6067031c18408602b813edf164c13c09c00f007252050018008001c00c0046d030417e0b704e0248115680a803a01a007803801a80c005202400a00235810c08402b7802b810007103701a007c02f0130026b810c084017780218108070ce043021009d800a90538210080036fe06701f80e206f017f803b41d40e406602b3c01da0cc05601b7241600ad050026011c0880260063f419a0bc05802b414802cf806a02000f207603a01a00b805802a8110029ce0c905c02c015208804380a33c1920a604b022010e006d404302100a9980860420132a607203501980c80420115a0218108034d006682b41520a00470223841be0cf05d027813809204564831c10e0560277c03c01d20e606a832418a0a80346702a00fe07103780a3341920b0056828011c088c00430210081fc0bf05b00fc05f5808604200b26607203501980c80420117403601a00c905c02c01520880438120051f60df05f827012408ad0067833418c0c504702340fe071037813b501920b804c825811007902c8100031a00b0050022c111fc0f706b01e40eff00f007483981c80c803c8123f41c20c105c02d41600408f043813805d70078032010006e0340140090030fd07083601a00c10300177941920ad0548298110028fd07083041700b00568103f41c20d806a83401820a003070832413209604a0220031520a704200dc04f700b505682a414c0880147083701b00d005002040f2071,0x15a8155114ed148913f2139c132b12ba127e120d11d1117b10e4108d102a0fde0f870f310e9a0e6b0dee0dbf0d900d610d180ccf0c860c4a0bda0b840aed0a8a0a340a0509d6097f095008fa0897085b07eb07a2074c071d06e106b2065b05d1058804fe04810445040903a60350032102b0025a020401ae014b00f500b900630000) else (0xda05782b415609e04e02481154e06701b80bc050027811805f7906b01d80bc05802b811802d0006082d41600ad05482800817007802000e206c0340140053820be05c02d41600ad0500102f00f803e81e40ec06802c00e39816c0ae053828810c037017cb815c07102780f805e026ee06f033c1940c602754c084022009002800c004b803c010007d03881a00a0030016c001b40c105c02c014009e04e02481140409402a00d003801b80bc0520089402a0108068025011007002a012005001a2a04201100480140060026d030417e0af04e0248115f009804001e40d005701c00dc0400190044001c20de06e03600c16c09e04c025c12408601b80676817e0ab04f027012408af406c035418809403e817409ba00c1057827c118088c906302bc14c096043801b3c19a0b0050027411c088d806082e01320960440164073d80ea05e02e81600ae056829014408c04500bfe013008003c81a00b005701c00dc04001900453819c077037015c0a004f00b803a5c10e01900be4a31082e80755606b01fc0e605e02c015c0aa046d406603141840ad0548294089d00e106a83401920880428123b01c20d506803341180850266a82f01700b50590290069d80bb05802b414808c0167603841b60d0067833411804cdc06682f014009d04a4001fa0fa076037016a07ceb07083701880c002000b401b3405a01f40f203c01a80a4048014d5064829012808c0440216f00f804001e40d005802a80d40539a0c90520250110085b803c010007103581a00a0030c2054828812408a044dc01e007f03881b00d00500187f02fc16c0ab053827807df80f007203301780b0056829011806c0166c03541700a004c822010a018dc06082b414009d04a0072d010807402200f007002400a0030013f81f40f6066032010804401e00e0048015c80d4066032016808403a01100780380120056202b4152094046022010a004da06082f416a09e049022ba01b00d70678324110048b804b025011a0860420062d811a08602600db1815e0a904b023410e0068c02600b005501c00d40400190047d03781b80db069033c19a05ac105181f40e206d,0x186c180917a5174116dd1679161615b2154f14f814af145813e7135c12f8126e121711c1113710ed108a10340fd10f880f320edc0e790de20d4b0cda0cab0c790c080ba50b420adf0a890a3309d00987093008cd085c08060795074c06e8069f063b05e5055b04f804a20426039d030702a4024e01f801a201660110009f003c0000)))) else (if page < 27 then (if page < 25 then (if page < 24 then (0x6c434eec234de9e33be9c33ae9a339e4c312e4a311e48310e3a309e222fde202fce1e2fbe102f4df82e8df62e7da42becc224dc9a22ffb83b5ce06239b0c3f1016ae1c2d3b4811800ced60f803c5a808c0440030011a80b404e025410805501af6030416a0b005682a411802cab03580ec05e02c015c08c03700cdf82e016e0b505982c015209504400a2fc0fe07e82000fe07d03c81d40bc03e01ccb815c07f02780f806002f0135f81fc0c105f82dc10007f03b01b80bd0007e03041700b405802b014009c02000f3f819c08003f81d80bc050027811807c02fa281080440120050018009d40be05d02c015e0ac053028811c08a01700ab901580a8052828810802d014cfc084022009002800c0049602d41580a905281b00780300168033d017e0bc05c02dc16a09704a00d2f80fc04001f40e806c02e00b403b7e07f02000fe07d03b01b80cc06402f010804401e00e00480157e07f02000fe07a03b017805f7c07e02000fe07d03a01700b603ce405a02a014a0a204200d40539c0b404201d00a404e02200f007002400a0025e413005801c00800320140045f82000fe07083701a00a004001fc0f2076037015c07d7907f02000fe076037017807dec0c105c02dc15e0a904b00daf00f804001f40f206802c00d4033dc0cf05f02c015e0a60177a03041700b505682a41280349402a00d003801a80b4052008ae05401b80d003e01c00dc06002f0148038011fb03f81f7b01820bb05c02c015a0a00460100059d80bf05e02ec1600ad04600b3b01b80cd0650310099cc0b6054029c14408601b80a6e00f004001fc0e206c034014009ff00f007483981c80c105c82640d17007803bc10007f03881b00d0050,0x1377135f1347132f131712ff12e712cf12b7129f1287126f1257123f1227120f11f711df11c711b011991182116b11541130110b10cd107710140fa30f260e9b0e370db90d2e0ca40c4d0bb60b530afc0a7e0a0e099d08d1086d07fc07990703069f05ed0589052604b5045f03fc0398030102de026101fe01b5015200e100710000) else (0x17904f017807c02000f805801d7904e017007802000e80500197102800c004000e0060022f2050018008001c00c0045e410c046013005801c008003df410c046013005801c008003cd41080440120050018008002de41080440120050018008002c641080440120050018008002c3420583400a10c080e0d002840a1f083280950187ba0ca0257c03b705f00fbb61c682e0071da0e2c170038e306c60b001871436105800c22f10d41b00588b443106c01636219c829804db00cdc14c02693045b06f017a6112641dc06e9860f403a594049022810c084009002800c004af80920450048015648ad20920095680450210014004ad008a043002800dd041e40f003901c3b51d041e4072e860f003874238b83a81cc06a03374038a83a81cc06a03374238183a81c806a03274038b83980cdd00e060e403271637683900c9740b4a0a204f008803d7a0b7e0a20115e62de8288045738b4a0a20115be2ca827803d6f0b4e09e00f676325830818004202064d0610300084040cec64d061010b3a192c184042ce4649061010b278308085930c460ba01d64830f82e8075848bd20ac0166ee36283680b5bb0d860da02d6c706d016b3b8320091dac1fc07eed4743e286edddc6c7dd86c5d8c69f,0xe550df10d8d0d360cdf0c7b0c170bb30b4f0aeb0ab90a870a550a2309f209c10990095f092e08fc08ca089908680836080407df076c072d06fb06bc067d063e060c05e7059b054f050304d1049f046d042103ef03bd038b0359032702db029c026a0238020601e101af017d014b011900e700c2009d007800600048003000180000)) else (if page < 26 then (0x520190084034016009404401200500180090006d03041780b005782b413c0920468228081b00d706082dc13208800c7683941b00d00648310110048c906302bc152096043dc01e008003f81f40e2068028013c09b700b705802bc1520a404400a3601aa0cd0648318110048c9061028812408a044df82e01600af054829011e0880146082d415a0a905302200511804c01e40b005501a8080032008d506482d414808c0440216f00f804001fc0f206802c00dc0337807c02000f2076034016006e019fc07803901b80d0066831015808c0360133b81820bb05802bc15a08e0175a026810807402200f004801a00a0035301fa0e106e81b00a004d0220033b817c0b705802bc11c02e013fe83841ba0ba04f0248115f009804001e40d005802a80e006a02000c8022980cc03601700a004d02200b62810c084005cb8210030017fc04302100f9fc08604201fa9c108028013d4829c108027f505a81e40eb0106082040f3320890247e83b40db4b03901a80cc064021008a8e07203501980c80420115140e406a03301900840229381c80d406603201080452503901a80cc064021008aa60b0038010006202e01600a2ba05a01d007803801200554c0b403a00f007002400aa5816807401e00e00480154702d00e803c01c009002a8a05a01d00780380120054fc0b403a00f007002400a9e816807401e00e00480152b02d00e803c01c009002a4e05a01d00780380120054940b403a00f007002400aba810804401200500180095d021008802400a0030012b2042011004801400600252c084022009002800c00499810804401200500180092b021008802400a00300124e0420110048014006002494084022009002800c0048b810804401200500180097907901e80ec07403981480657107501e80dc06c03581280557907301d80dc068033811804dc809c03a01b00d006502e0110078024010007402800cb883900e806c0340194088024bc83900e806c0340194088024,0x168f1605156d151714b4146b13ed138a133412eb127b122511b4115e10ed107c0ff20f8f0f130ea20e3f0de90d520cee0cbf0c900c610c320c030bd40ba50b750b530b310ada0a830a2c09d5097e091a08c3086c081507be0767071006b90662060b05b4055d050604af0458040103aa035302fc02a5024101dd017900c800640000) else (0x3e01cc0d6067031c18408603c7e83841820b705802b40811807b03841b00d5068030417a0b805b829812a085030015c0aa03801b0064029fc0f807b83c81cc0d603f815ff01f008103f81e00e3c20df06b830417a0b5049022bd01c20db06c03541a00c405001800a9f00b705381e0052027fe06d030417e0ba05b027813809204501fc06f7807c02000fa07903b01a00b0055d806082d414009904402140312805401a007003701800a400fbb8b260c205102700b4042011007b541920a4046022010a03400c6c035c1980c1044013006c018e106b8324170099044006002f7c07e02000fe07d03a01c40d605ce106b83381920c1044013806c0189402a00d003801800a4047f00f006c035c1aa0d206803241880a804a02200d00540245e01f008003e81e40d005501c0067f41c20d806b83401820be05802481140600205181ae0c90330158090047021001b4f83680b5c20dd06a830417e0af049022bf81e00ef075039819c07f038fb03841b60d806b8340140096030015bf81f00f007003080d00600280120081f00f007483981500a503477034019e0c606082fc15e0ac04e024811c08d045021009dae0c905c028013208804380633c1960c105f82bc15809c0490234114084d706482bc152099043eb832416e0a6047022010f5606b032415e0a904381d80bc05802b8148033920af054825810e047b805a82c01520a60440214051fc0f807b83981ac0b303b6b033c1920b60530278130092044021c02c006eb068033c18c0b0057829811c04e0175c01e008003f81c40d0050017c6013005801c006402c014fd07603041600ad054823010a02cec05e02c015a0a904602140597807c02000fe079034015c070019d706a833c1920c205b82a414409204501235c1920b705782a410fe80dc06c03541a409d04681535c18c0a604f822010e006b882780fe04f01b808003e019ddc593061028813c09c021008803dbe0cb05d02781380920455bc2d3827803bdc0c105b82c015e0a904700bbf81e00e906f034019e0c906302b815208e037013a6c0b603f81d807003701780a402dfa0ec06082c015a0a404600b3601ae0cf0648310110048fe07803bc1cc0ce05581bbf41820be05c02c0140040ab05181ac0c603f81cc0cc05e02c015c0aa04e024010800db00b805b82801320880438063e01e00e406c035c1a00c906202a01100680244001820bc05b82c0140040,0x1b721b0f1ab919b91956190d18aa182d17e4174d16dc1679161515a2153f14dc147914081398134112831212117b110a10e51082101f0fa20f250ecf0e110dae0d240cdb0c850bed0ba40b410aeb0a5409d70973091c08ac084907d8074e070506a2064c05e80575051f04ed048a03e60375031202bc02660210015100ee00570000))) else (if page < 29 then (if page < 28 then (0xa703841b80d806b83541a00ce06383101600a004402140dc06002a014009e046fc07803901980bc05802b415208c04281b0059f00d806a82e014008804281e0031e80e106e03601ae0d5068031c1880a00300152e20e605382180ec07203701a80d0064027811808403701300880320120050012f00f805b026010007f03c81d00d005501c5e01f00d405b02d013008003f81f40f206802a80e2f00fc07c03901c20d806b83501a00cc06303041700b5052025012408a04001fc0fa07903401800aa019fc07c03901a80bc05c02d414809403a00d33817e0a7047822810de80e106d03601ae0d5068032418e0c406082e016a0b0052028012408a04402140c005402000d2f00f804001fc0f207403400dc06b7c07e02000fa074036017006a02dbc03e0100079034015406a019fc07c03d41c80b405981d3d81c20d806b83541a00ce06082dc1600a904a822010c08503001580800369702b80fe077038817c09e02f0134001fe0fe07e83f01f40f707a03901c60dc06d01ec0f007503a41c80e106b83541a40ce06483081820b805b82c81600a9044021810a07d03001580a804001b00d4051f80f607a03841ae0d5067032418e0c105c02dc1680b0054829c14808804302140fa06002b015008003601afb03841b00d706a834019c0b705802b8140095044021810a06002b4d816c07603901a80cc06402100f807003701300880320120050012f00f804001e40ec0740340067d01b00d706a83401920c105b82c01520a6050022010c08502a012006c028d806b830415008801b00a00314606783240cc04e024011c084006bc03f81fa0f807803841b00d6064830416008804301fc0e006803001200800299703f41e00e106b83241820b004501fc0e006002000a6f00f804001fc0f206802b80a40337807c02000fa07903b01a006a029bc03f01f00f0070835c1920c105a02c015208804281fc0e00680300120080029bc03f01f00e106c832410007f03c81a0053e00d806082d414008804281c00317807c02000fa0790340154052019f006c035c1820b704401c0031ec0f007603841b00d5064830416e0b0052022010a07003001580591804c01600ae01f00c80500115406a01f40e805b02c015c0aa014ed470307303900cdfc0f807b83c81cc0b603f80def00f804001e40ec074034015c0abf80f806d035c1840c105c02d412408a043021006c0349a02d00fa07901e00d405a02900a4001fa0df06d03041700b0050027012408a0207283601a00c9054822010a048b8839818807f03e81e40ea06e03501a00a804802301140840290110048014004fc07c03901a80bc05c02dc16a0a404a01e40697807c035016c0b404001fc0fa07903400e0033b00d006683241520940440214090029be03f01ba08003e81d00e204d01e6c03401920c405482501180880428120053c20db06c035c1aa0d00500182700b805001e00c005a01d00c805001c008da067030417e09c049023c114086e106e03601a00cf063828011e060a2816807402100f006402400af807803601ae0d006482a014a08804281a0091f00cc03e81e00e206d9602b00d805a02100f006002f0168088042019009002800c004be03f010007f03e81b00b605501e7d02e815408403a011007803801200500180097c07e030417a0ad04001f40e806c02e7c03d41e00d806803241880a804401a0091f00f006c03401920b505402941100850340123e01e00e406c03401920c405402200d0048,0x275c265c25c5255524be23be2333228e214020b6206d1f3a1ec91e581df41d9e1cac1c3b1a2918cf17f7171e16ba15c8156514f413f4134212d11260116010d510650ff40f910eb90e550de40da50d420cd10c200baf0b170ab409b4091d088508080797070d06aa062005b0054004dc044503fc033002bf022901ab0121008a0000) else (0x3841b60d806b834018c0a004b01800ad4c07083781b00d706a83401980c606282c014008804381b00c00560280134089c20de06c035c1aa0d00630314140096030015bd81c20db06c035c1a00c605001800ade80e106e03601ae0d5068028013a09704681800a97107f03e01e00c206082c010c0680300140090040bc03f81f00c105c82000fc06802c015c0aa019ddc59306102e814409e04e0108045ec0ce06082e016e0b505802b814e0a004a823c11408602000da500a803400e006a02d0148067f81e00e407083601ae0d506803381820b9058029013808f04602180fc0600167f03841b00d006081f80f207503000d7f81c20d806803041780b005782040fc0790388102000fd07083741820bc05802bc14009204501029c0e106f835c19c06e028013c08c00ebc03e010007903a01a00ae038be03f81c20d806b83041700b0044021810007e03a01c40c004802000d4050018da06082e016e0b5058028013c09c0490228081b40c105f02e016a0b0050027812408a0207083601ae0d5064830416e0b5058029012408a04402140c0040fe06c030416a0a004402140fc0189a02d00e803c01c00d405a02900a7083681b00d7068030417a0b90568248114060f80610218108078bf03f81c20d806b83401820b905802bc1540a604702000fe076038818006e02eb50528218108029012f083541780b50500274119e80bc05c02d4126034e406a033010805a029012808802400a0035e01f00d904001e40ec06802b80e2f00f806c83201820b905a82000fe0680245e01f00e106c83201820b904001fc0fa0680245f81fc0fd07083601ae0d5064030416007f03c81c40c00480204a01fa0e106403041720b705801a009004001c00d4052008b882780bc03e00f806402c00ebc03e01c20d906b832010006802400d6580c805601b009a04801e00d4060029e106d035c1820b705a82c012408d04502140817807c01e40ec06802a80e006a019bc03e017207f03e81e40ec06801ade01f007f03e81e40d005702ade01f00f007083601ac0d506483081820b8058022010c08003e81d80e00680300120051e00d806a82e014008804281c00317807e03e01d20e407083601ae0d406803301920c506082e016a0a404a024811408003f81f40f206803001540331804c015c0aa03701a8066000e106e036c1a00cf05001823009802c015c06e03500c8053641920c505c02c015208804280a3f41c20d806803041700b004902280c0040bc03e01ac0d404c02000fe07903400d6f00fd07c03841b00d6068030416008804302000fe0790340180080028bc03e01ac0d406082e410007f03c81a0051c20db06c03541a00cf0500183841b80db06c034019e0a0030592049022810c012005001af00f806b035015008003f81f40f20680145e01f80f806b03041720a904001fc0f2068bc03e01ac0b404c02000fe07903400e0069cc0d6067031c1840980430063981ac0ce063830810c07203501900ae0420090013f01f00e406e03601aa0c405a02500e8054bc03e017208003e81e40ec06801af3035819c0c706102a010c0288083d01bc0da06c035c1aa0c706203041700b5052028012809204682280a8034,0x243a23bd22bd222621a9210520601fc81f551e8a1e261d271caa1c061b6e1af01a8c198c18f5186b17a0173016bf162815ec14ec14a3144d1404137b130a127f11e7111b105c0ff80f7a0efc0e650df40d830d1f0c050b950a2d09d60972090e089e0814079606b0062505c2055f0506047b03f003650302025e01d4016301000000)) else (if page < 30 then (0xbc03e00f2076034015406a019fe07803981c20d9068033c18c0c105c02c015c0a004701f40dc04e02000f405b7107202b814c07403901b80d8068033015408403e01b00c005e02d0140090044012007002800d4c07c03901ba0c9062830811a08403e81e00e2050bf05381fc0f8078032418e0b004382000fe078037015c0a0037e406a03301900aa042011006402a012005001a580f807803a41cc0e405c02c01580a604401c40d806801e00d405a0250067f03e01d20d605f02e016e0a604b01fc0ae036a703f81f00f0064831c1820b7058021c0fe07802b8142fc0fe07c023c10e08003f81e00dc05701bfc03c01d20e4064831815e09604381a2fc17c09703f81f80f807803a41c20de06c034019a0c606283081600a0044021c0fe07803a01800ac05501bfc03901a80cc0628308108078fe07b03601ae0d5064831417e0bc05c02d816a0a604f025810e05601f00d3b81c20df06783041600af053027012408e04500bbf81e00e906702f81600af05302380fe07101774839c17c0b0057829811c02ef607083781b00d706a834018c0c505001800ad7105c02c01520a6044021009a04401a806400bdc0be05b82c015e08e04380bae214707201d00e406c03501a00cc04402100d4044012005001bd81b40c105f02e016e0b0053028013c08d043810006dfc0df06d035811e08702f7703841ae0d006302d811c04e01b7703841ae0d0067831811c04ef807b03c01d20e106c035c1aa0c906283041700b704381a00c005601b7f03c01b00d5064830417c0b805a82c015e0a60500234110087037012008002ec105f02e01600af056829814008e046810005d980c105e82d411a08a0420033e80f807b03901a80cc06402d0108074022fc07203501980c506102100f9e80e907083601aa0c906383041700b505802b014c0a5044021c0c005402000d805db40c105c02dc16a0b0053029414009c04b021c080036a703380dc06702f015c0a004f0075f81fc0f407083601aa0d006082e016e0b5058029811e08704001fc0ec06e030015c0a804001b5f81fc0df04001fc0f407602b80be9c0ce03f81b80ae050027811805f93025c12c08c03c01c80d8068032418c0c105c02dc16a0b0056029814008804382000fa07403901c40dc06803301600aa048021010007c03601780b4050024011006402400af606082f81700b705a82c014c0a5050010006d64812408a0420154032015009002a4e0e4062821c0e807203601a80d006602a810804802200c804801800aa604b01980ac03e81d40d8050026811006002d0125302580cc05601f40ea06c02801340880300168090019fc0f0073033817c0b0057829811c07f03880bb841ba0d506082fc16e09c049022b841be0d603f817c0ad28078032015c0a804001fc0d004801c00de500c805b829c10e0710340120070019e106a830416a09d0465f81fc0bf04001fc0ec07102f013c06f47053019806c028013808800dc20d806b83541920c506082e016e0a6044021c0fe07903b81800ac036fc07802040fe079f807803a41c80e106c035c1aa0c906082e016e0b5058022010e0680300102fc0fe07a03c01c20d806b832418a0c105c02d81600a6044021c10007f03b01c00c005402000d2fc0fe04001fc0ec05e02780f805fe80e106c035c1aa0c906082fc16a0af053021c0c0054f807803a41c80b7053821c0d1c20d806b83241820b805b82d416009e04e021c0c00560207f03e01cc0e106f03601ae0d0066831818a0b6058028011008703b01800adfc0f807303781b00d706302d812c07602b7f03e01ee0e606982d80edc20d806b83541a00c506082e016a0b0052025410e06002000d3401600af0500230110087,0x29ec29882889275526b025e4254e245b23c423122287220a20af204c1f5a1eb61e1f1dbc1d251c8d1c2a1b5e1aad1a5719e71984189f17a0170916a6161c15b914ad13fc138b125711e611750f480eb10e3e0d580cb30c010b6a0afa0ab10a2609a8095f08e1087d0798075c066a053604c5041403b102f302010177012100560000) else (0x2e20fc06702000fe07d03b81d00e406e03601a00cc050027813408c04201a80bc044012005001adf164c2e20fe07e03841b00d706a83401780b005682a01480a004001fc0fa07403901c40dc06b03401980c8060028010807403801780b005202200e006402400a0025c41fc0f807803601920c206082c00fe07903881b80d006002801200814c09704a01f80ee06c03401920c605802a014008703f81f00e407103401980c8054028012007003701ade01f00b904001e40ec06802a80def00f805c82000f2076034015406bc20d8068030413007c0300150031c20d806a83401820bf05c82bc10e060f807803a41c80d706482e41680a8047021c0d003800cf083601ac0d006081f00c005602a4b82500f807803841b00c906082e416008e04381f00e206803001580a804802000e006c019e106c03401820b403e01800a8034e106c03401820b603e01800a8036e106c03401820b4058021c0f806002b010006c034bf053829813607f03e01e00e106c03581920c606082e416008e04382000fe07d03b01d40e407103401900c005702a014009003801a00626c0b604b82100fe07601c00dc05e02900c7c03c01b00d0064830417208e04381a00ac04801b0062fc0fe070837c1ae08003f81e80ec06eb883f81ec0ee07083601ae0d506483181600a6050023811008003f81f40ec07503701800ac05002400dc05df00f006c03401920a8047021c0d005602400d80514c09403e01dc0d8068032418c0b905a02a014c098047021c0fa07203881a00cc05602a014009003801b00a404a00ca603300fa07b03a81b00a004d0220033041720ae01a00b80317807c030417208003f81f40f206802b80db0417203601a0062f00f805c82000fe079034015c0337807e03e01ac0c105c82000fe0790340158051a80c105c815006c02894035c1920a803401980ac048023810807003501800a4044012005001bf01e00e406602f01600ad05202300fa07102680b2e20fe07c03c01840c105c02c00fe06803001400900408003841be0da06783041700b0050024811a08a0205c413c05e01f00bc03e01900b46013005802a80d405201900b5e01f00f007083501820b805801f00f207603801a0080019,0x1942180e15fb151513c7135612e5127511f8114710d70fb00f400ed00e2c0c760beb0b3a0abc096108bd074806ca068105f605ba054904b10468038202de022c0187012300bf0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1955 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10002 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x2000000000000000000000000000010000000000040000000000000000001a09451400001a0440020800400040440
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10003 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10003 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10003 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10003 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10003 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10003 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10003 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10003 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10003 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10003 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10003 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10003 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10003 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10003 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10003 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10003 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10003 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10003 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10003 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10003 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10003 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10003 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10003 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10003 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10003 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10003 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10003 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10003 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10003 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10003 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 35, refAt (1920+i.val)<10003 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1955) : refAt i<10003 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<10003, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1955) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10003, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1955
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x485077b83bb40276052f04d780d3c09ee0ef9028cc087c0c0904858443823fc1c7a085504f9827841512088d04bc8251411420827024a8124c092e0eef03e58204c0f1e052f0295833c4116204f7027d8218c1726009107468182c047607e500278281c140a0a1f030d81164135e08bf077c806140c0a0203010f80d3c02720518822cc08ec0922049304a78254413c2099f04b582c74166e04850272804ac08b205ff076fc03ac1b3d0e3d842a827cc13c20a890446825e4110e08a10440814340a5e052b0678813dc09f60863011d839f40bd205ed01a780d5c0616030d028c81ffc132a0f37066ec3bac12e20ee08512c28741d5105198431808ec108e076d03d581ce411fe013b00a08209c19ba04950249806140f960813010580cfe14ce0b1680edc3c241cea094504a7825340522028d014c80a54052e030501b18352413c20a25028c8076c10a609f304bc83b7c198602df074b80cfc0c0205ff071b838f4151209f502eb81774104a087f043b83b4c021e01f304d780bac117e02af01ba8204409720b79024e813ac0f92078d05af822c416ca07fc876fc214c12f20119043b82084058a02c7043f820941c7a049906de8355c11110821879d82044093a049f041081e320233085304bc827cc13c20a890444817ec102201190154838141cc20de90164821fc104a050d01d5814bc0a560edd027b817a41dd60ed184368390e04ea07fc82fdc214c12f209f3024e8126c0926049f03c681f24104a0d270458821fc16ca050d03fe814bc0a560995079b813dc0c160a23076f4076e06d6026301308097404ca0a9300ed8213413de05fb04278390c058a0851028ac14541d9d0e43879d82024093a049f03c18208603f602e882fdc213413de07f305498278415120f37042b8112c0bf6097507678214203b70a9301b58253c129a09e104f982084058e010f017680ba403b60e4507898390c1e7204a1024e83cbc055a02a107258141c0ae605e502f783cfc0cae0a89057b817fc09d607f90751c177416bd0e4b84f0821c4151208688721c0dac05da02e900ed8390c1c8a0f1304f982a4c1c62029f015283c641e52050704ba838e410d10e4384bc827cc1526050d0767814bc0a560a1107214391612f209f3054982acc0a5e052b05088390c1d9e0875071f81fea1c8709f30549821a40fee0e3f879b83bac1c67097102254208613e60a9301b5820841c6602c5078983c541e760f2d024b83ce21c6709f3079282acc023e0f3106f283cac09260ed104114208606d60f1704f982a4c13c2097904d7822fc06d60f2505598047c0a5e052b06ab828441c7e0e33070280af410420f1f030583cd4120a08b105118208c01220497078e42086092a03f70410838e40fd90e3387198203a1c7f049b02498182c104207ed0511838e61e6e044a8719c2014092a0f348512c2284053a028d014a80c14051609e1051280dac198602df074b81da4108a0853039a81e9c1c6e05c502e1816fc0b82082503c6821fc10ee010f07198009405d6081106968126c08ee000900e481f2409d60aff00f6807bc027e0513010c803fc00ea01628512c0a34060a0e0d07208390c10ae08090512804641c72081b042880b1c1c890e0d82e28170c0b7e05c1070e83864023a02e9070680b14058e0c0d82498208a0a330f09073a8253c129a0291014680a54060a0d4904f08146410a609f30606822240cae0a890300817fc10ee09f502ee838dc104a02c70087838f410fe01f3017580abc1022049d024d811dc0f1a07c902758009416be0d1103fe438f610a609f304f08195c0bfe05d7043082a2410ee097904a2825340a1a0dcb0297814ac0f92014b03048140a1c6f0495024981264092e0d7d03e4820440f1a0e6d03f14303610a6097904f980a340532030504f080d9c135a082501638043c1c6202ed017482044054e049d024d821dc0f1a07c900fb822c410fe0b65028681ff40a5e052b04ca813dc0c160a1f0511828741e4109ad81b38214c12f209f303d381cd4108a076904508125409260499024b81f241022078d05248381403ee0d57016480b0c10fe0877028680eac0a5e052b02d8813dc0bd205ed077583cd410da07fd0465823f41e1a01a2828cc3c241cea0951014680c141a92036b07a081e7c181a0841061082fd4112e0be706178146410ae09ad04278289410360c89816383cf2144b0495024981264092e07bf040481e0c11620e3c84d6c195c06d6028f018280d8c13c20e3f05448174410a209f105ad80b141e26084b010f81e0c069e04a1024b812740f7e081b040482414027e04eb025c812fc0fb209658120838da0a33036b0182817ec0a3202a704b28206c058e010f0176425960932049706ab81e0a0bf702c50789838c40f0605b9824e820220a33084f042081d6c0f3e072d01b582284129e094d014680c1406c609e10428838fc0a3202c70087838c405da0809015580a7c093a049b023b81e0c0f7e0ea30482822c4132a0b6500488024c00ea007704b2826ac135a09f104f78392c1096084d011d83c8c09d6044b022883a841d5205fb051a8347c144a05b902bd827140812041303ec8391c0612016d064443c8e129e094d02718353c16be0e7782f182d6a12cb0995024d81efc08ee049304288213c1082075b03cf81cb41142094f04a6827841b360e4f079b8112c146a0ea1073b8269c12ca0e4b0791828940b6205ed02f580d5c138a030902048391c0fb10f238311817a40b6205b702be836ca1cef09950427825141142094f04a680dcc135e0d1f07918174c1ced0f23845f8366c1082075b03cf81cb4138a040903ec80dd41c8e05cf018483c8c0c090ea184ca814540a2f05170754414661082075b03cf81cb406d6094504508253c129a028d018280cec13c2081b024a8124c0932049701d581efc101207830482822c405520e0507508299c17260091004980af405860c91062381f64009a004f00438312414b60229018480cbc02520121009583d0c134a09ad04f8827bc06e6084b0426814641e89) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x887047f8215413e609e105448223406d2049f04bc8211c0eda07ab039c82284104e049502498125c0f96081303c7822c414ce0b9300488024c0fca004d0027835c400de0b830297814ac19e204f7027d8218c0c16023b050382814143e0a1d030d81164135e0d3d045f82204031202d5052d805b402e60577043742e0e0a1a0eef04404127e0946049f03e580456022a08128242c215413e609e105448223412f2088704a28253c1c7a048503ff826541e6e09af07898209c1dee052f0295813dc1dd60ef904b8800b40c0a05ad8225816b413a60a1d05c180ed21e2707ff04ca8215412f20495077780fac0a5e052b0225813dc1e1b0a1d0305412161c7a085504f9827841512088d04bc8221c128a) (ReplayFast.packedGroup 0 0x2e7))))
def a0 : List (Nat × Nat) := [(138,0x1f00b905a01e0072029), (140,0x5e02500f807803841b00d506082e416008704001fc0f207003781a00c0048), (185,0x5f029c14c09403f81f00f007083601aa0c105c82c010e07f03c01dc0d0060028012006c02f), (237,0x2e20fe07c03c01840c105801fc0f20680300140090040), (415,0x9402a00d005a02100e807003501800a404401e00e0048014006), (578,0x2fc17c0a705302500fe07c03c01c20d806a83081820b9058021c10007f03c01d80dc0680300140090038), (591,0xf806082e40f0039), (650,0x7703841ae0d0067823810e04e), (651,0x1fc0f006b833818e0be05802bc14c08e04381fc0e202e), (652,0xe106e03601a00a003f81800be057), (726,0x3e01e00e9072037c1820be05c82d81600af053025c12408e034015c05c016), (732,0x1900c105c8264090034), (765,0x5e02500f807803841b00d506082e416a0b004382000fe07903801a00c0048), (1040,0x5e01f00f006082e410007903b01c00d0055), (1202,0x4b01900ac038813409003c01a80c005a029), (1238,0x5e029c12807c03c01c20d806082e416e08703f81f40f207003701a00a0048), (1298,0xfe07803bc1d20ce05f02c015e0a604701fc0e202e), (1473,0x14e07f03e01e00c9063830416e0b004381fc0f0050), (1542,0x1ac0c105c82d40ac036), (1604,0x17807c02e410007f03c81a00aa037), (1646,0xfe07c03c01d20e4067032418c0be05802bc11c08703f81c40d002e), (1798,0x5e01f00e106c83241820b904001fc0f2068), (1817,0x7702f81600af04b823810e02e), (1819,0x4a01fa0f007083041720b705801c00d0040), (1820,0x1dc0e106c03541a00c105c82c015e0a6047021c0c002e), (1823,0x7c03c01dc0e907203841b00d5068032418c0c105c82c015e08e04381a00c002e), (1825,0x1e00ae03f81c00de04f), (1826,0xf807803b81c20d806483041720b004381a00c005602a013809002e), (1829,0xe106c034019c0c103e01800a804e), (1851,0x4001c20dc06d83601ae060), (1872,0x7f03c01ae0c705f02c015e0a604381fc0e202e), (1873,0xfd07083741b40c105f82bc12408a), (1896,0x1e00ce05701fc0e006f), (1903,0x5f01f80dd04001f40e204d01e00d4066025), (1926,0x3e01e00ef0748390150068), (1929,0xa703f81f00f006c03541a00c105f02e416e0b004381fc0f006802b814009002e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e9048182eac1aa601a3046782344118e003f045182d8c190508a3852d82c4c11460cab8091802ca17570aff065d8016419050a8584398221410b2084903b981ebc0e7e0299014580aa41dae0d5300d18233c11a208c7001f8001c188e0a5b06248320c15c6005504c681fa2116f0873011d8221410b20979042481dcc0f5e073f04a28228405220299047f82324034601a506a9805ac02da0aff065d822b4116e02a50641831ec00a20063047b823e40f9e0cab020382a14026b013505a6c0f7c019502e384478278410b2088504978043413e6094d04a78387c1122088b01b68355c12f2050d0297813dc0a560d9b06ea839a4055608170587813b405c60803074782d1e12e20eea8171c223c13c208590442824bc021a087304bc8143419e2086704f982534129e0e1f044880db411fe08c900d18069402da02e28497c25e41a8607928171c278410b209f304428366c0a1a094d04a78387c1122084903d78223c11420b7301768072c1cd202ab014f80a94102e0b0f027682aa405ba00cb022083a3a05bb007d065d829aa05b3088504f080a5c10b209f304bc8143419e208670297813ec1116094d04a78387c1122023b073e817a410e605ed027b814ac0442088f01b6821240ee607af039f8228405320305024280eac1d1a0e95008680dcc102e08cb01548068c034a02ed04978354c02da02c1076b40886111e088b042c827cc129a094f070f8224406da0979014c80c1413c2082b008280b640a5e052b0678813dc09f60e8d016e8121403ee0b99040b8088410060995026583b2c135d0221844782534129e0e1f044880db413c2082b024280c1403ee0b99040b8219c0476084903b981ebc0e7e028f014c80a5c051608ff02d682a64059602bf05a380b8c023607cf0203833ac07960eb303f48320c099e04cd045e802cc030a0189005b8048c025a05d50101824ec0c0a0b13000f808841e090b4784f0820ac090a094d04a78387c1122088f00fb82e64102e08670450839841aae02ab05a3826bc06e608bf01d382d14073e0185069681754072e060502cc827ec161e0baf076a42d1e129e094d04f08232c133e099304cb83a7c10e60b47072e817240c0a09fb02cc80e5c07060d2c82d6c223c1732081704338375416e6011b03e78101c19d603cb075681fa2090b0d0503c940b76111e088b04f982534129e0e1f044880db412f209e101d583a54102e02a907308045c07720792816cc20ac12f209f304478253c129a09e10286814440a26050704b9825bc12ea087304d78076c0996080304648068c0436060504e683a9a03b70487024680b441a69010584158223c1116085904f982534129e0e1f044880db412f20885028680eac0a5e052b027b83b341d2a0639040b80aa405da02ef06ea82d340f25005f873a82284053a028b06a483c2403b60887039c81eac0eda0847042a827cc093e005f01318098404ba026503ff821bc152605070767815dc0ae60881010f804140b8a05c302e081e3c10f202b704138009405b60d2d00f58002405af0aff00b140ade09220ed88082c215413e6097904f0826bc0ffe09450297814ac0a8a0a11071f803c200bf0f0900ed8127c1cea085504bc8221c1142094f014e80a3405320295014580d8c1a9209e1002f817140b8605bf02e081e3c1102087900828209c004a02db0713834b41026000900028126c08ee07cb0482822c41a220093001d81ffc00ee08f7015b8196409d604d101da82d4415820513043780b56043201ea815bc1e3c1102082700128211c0eda07ab039c82284129e09e1077b82d44076a09d102758195c111a02b5809b807d606160173818682c5a026f02db01ab80d54042a0137058b404160f1e049f04bc8211c0eda07ab039c8221c11420495024982e0c0f9608130482822c41e06000b05c98024401260db905a2800e40fca004d06b882d44158208d1047c835f40ffe086f05a38223400de021901b482eaa00bf0e7500ed8215412f20d4904f98221c1e120945014980a44051a0299014d80a2c06c6033b04f0805cc03ea005f032c80da40c0205ff0446827d40bae00f10286814440a26050704b7825d41102086f010f83adc0be607ff007ec27641d5100f1842a814bc0a560a1107734017e10f2085504bc827cc110e094504a78253413c202d5016d80b74020a02d9016b822040a1a052f0295839e414220ee7015a817b40bd20351002f81ffc132a0eeb04d7825c4131e0b5f07704017e10de0881042a825e4108e076d03d581ce4114208ff04648068c034a0d53049c8245c02f60aff065d8017c0196099504d7815140a960176802fc127c00d600fd03e58126c0942081303c78002c00be02b7007840b5610aa097904f982514129e09e1016a83bdc1dda052f0295826bc14220ee702a4818140bfe021f027180d3c027607ff0775825c4005a047b02d640b5610f2085504bc827cc110e09450440814340a5e052b050883b9c056a05ed02f480d3c0276013f03ff8265419b902b58440827840c0a060102f081524111a0ee904d780ad412d6081302d8816dc09260a1f0520836ca03eb0879024f8215412f209f3042381db40f560739044382514114209e10413812540926049705c181f2c1026078f0297814ac120a08b100058299c14220b93004982bfc19220ee707468182c0fca04f5048d8287c1afa0aad0043822341196096b04cb80ad410de02d500fa83adc1a5a045980f18075205ab086f04238220414d60e6302d8405ce093e085504bc827cc110e028d014c80a5c06c6033b04f082a24111a03690242805cc0ffe0995079b80b54104e02db016e822040a1a052f029583b7409ee05e9066e40b560ffe0995042a825e41e2603eb069e8220202e70887042a827cc13c20a89044680da412f2084703b681eac0e7208a1014680a64052e0363019d805cc05b6013b016e80b6405ae08810286814bc19e20edd027b813ec10c605ed02f4808ec06a2086f01848232403460d53057f832ec116e0185018983b5c1906081300288126c0f95) (ReplayFast.packedGroup 2 0x7af039f8251411420951014780a4405320297018280a2c13c2088502868366c0a5e052b0678813dc09f60867011d839f40bda05e902f5821cc05b2092f00868355c05c602cd0160822dc100609950775826bc12e203af01d0822fc030a018901018082c02da0c0f060082fec18420bf5044b82f9c185e0a85040b83b2c1d1e0b5f066281644131a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x221016c80b8c0f260a71045bc205c055208a380858398205c702cf00fb8338a05b30d49073a8017c0442088f04458216413e6094d04a78387c1122036d04bc821240ee6) (ReplayFast.packedGroup 0 0x110c0c1413c2))))
def a1 : List (Nat × Nat) := [(47,0x17107f03e01e00c206082c00fe0680300140090040), (120,0x3e01b00d4068033018c0c204402100f0048), (126,0xfe07803981be0ce05802bc14c09f04701fc0e202e), (130,0x2f00fe07c03c01c20d806a83041700b004381f80d006002b0120080036), (154,0x4b81520a704381b807603701800bc04c00e), (155,0xbf03f810007f03d01b80ae04201b808803c01c009002800c004), (185,0x3f81f40f605a021008803c01c009002800c004), (237,0x7f03e01cc0d605f02e016e0a604b01e40ae036), (250,0x1fc0fa07b021008803c01c009002800c004), (272,0x5c41fc0f807803841b00d506103041700b0044021c10007e03e81e40dc0680300140090040), (346,0xbf03f810007f03e81b80ae04201b808803c01c009002800c004), (347,0xee06082e416e0b0057823810e02e), (362,0x15606b01fc0ec05802b813c08c016), (363,0x3180cc04e024011c084022009002800c004), (366,0xc603901a80c8056024011c084037017809c044006), (369,0xbc03e0100079034015c06e019), (556,0x2a80d403a01600ae055023811002e014), (578,0xfe06c02e016e0a0044021c0fc018), (726,0x2f014c09603f81f00cc06082e01600a604402000fc07d03b01b00d00580280110060019), (1105,0x17807c02000f2074034015c06e035), (1115,0x5e01fc0f805a02000fc07d03c81a00ae037), (1175,0x7f035c1920b8050021c0fc018), (1346,0x16f82e20fe072033813c098049023411408403f01f40f207203701b00d406803301780ac050024011007003500e006402c006), (1443,0x1f00f007483901920c6057829c10e068), (1446,0x25c0a9053821c0dc03e01800bc04c00e), (1493,0xb8851c1c807403901b00d4068033011008402d0110048014006), (1621,0x12c05601f40d803b01800b404800c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8590082806740b8a05c302df817040f260885043e8047c03fe082b0167800941c4e02eb06968205c001201c9024d82bfc03da01ef03e78144c02ca090504588058c05370931004940676020a0e75002f8216412f20d4904f9821240ee607af039f8222c111e0945045080a3405320305014d82784033a087d00ff820ac021e02d103c981284093a07cf040b82414055e0a67057f80b4c1122065702ff817740bae086705e582a1c12e602d98297814ac14220a688169c223c021e085904bc827cc1092088b045080db41c0a0e61016680b4c110a050d01d08354c0a5e052b02d8828440bda05e90775821cc15f608028168c223c10fa01ff04158043c10b209f304a78253413c2022104488195c151e05ff02eb8219c05b202e7040b8126c08ee07cf073380b4205cf088f043e807ec10b20979015783bfc001602cf00e88221402960a7c816cc27840cae05ff02ee8180413ea088f00878379405c6081704428126c1aaa07cf05af80b461162025985b28200a0443036d06ab407fe111e0495024981264092e07cf040b81e4c11620de505c980db40fd20d7d04484067610b2097904f9821240ee607af039f8222c111e08a1014680c1413c20a89044880db4033a082b0087808840f2604a1024e81f3c102e090501548292414ce0e61064c8221403fe050d01d0814bc0b260a868110c223c060a028d00ce820ac021e088b042c827cc13c20a89044880db412f20849060581ebc12a202970171822140a1a052f0295833c409ee04fb0433808ec1cfa05ed02f4817ac10e60259024d8128407ee0607040b83814059a02c106da8226c180a0c0105fd8308417ea089705f3830bc05a2026701348088205a302a904398219c10b208850286825e41092077303d781cfc128a08a104a782534052e02d104668232c030a018904d780dcc0416016d01d782a1205a3029900d1806941aa6016d076b40966111e010f03e78182c11620b650511828740443080304ca838e2033b088f04458216413e609e105448224406da097904a782534092a0493024c8125c0f9e081703c98241411620093004880aa4172603f10027839840fd2088502868366c1a7a052f06788394c133e04f707858219a020b0e75002f8216412f20d4904f9821240ee607af039f8222c111e08a1014980c1413c202210082817140b8605bf02e081e4c110a087d069a80b44057e02cf0494820ac1532019d044882a5414fe0a8b06848205c097e07e9026580abc022e000b0401803bc04b2005500298296a033b082b04478253c129a09e101b6836fc1bca07cf040b80f94080e0eb30265813341006026b0133821cc132e057302f2817e4161e04e68082c08841a92005f042c827cc1116088f073a8253c129a030504f08387c1122036d0082821f4054e0cdd042c827cc129a094f070f82244111e087d015380db412f2094504f0820ac090a0dbf06f2837540f9e0817055180f940c120407016c82a6405a2052f07598132c1006026b0133821cc132e057704d78151414d208668082c017c111e088b06a48216413e60e7504a68253c1c3e089101b68088412f2030504f080414033a07930497829c4116e088480cec223c1116089101b681cfc129e094d03b98312c17c2085904bc827cc10920c0b03d78228412a2028f014680a5c060a09e105b18043405c6088502868366c0a5e052b0678813dc09f60867011d839f40bda05e902f5821cc04ce025f012b809a4100609950775826bc12e203af02d1822fc0896044d00c2806241a9e0b5f02698080c0416019d04e3826341c76059903f4830c40556090305f28375417d602c105f88307417ee0bfd060880b9c0c4a0c4101778181c14160c37020a830cc016a00b7009180164162d02ef842481dcc0f5e073f03e7822c41c8e00908173c222c0fd209030447822440556081703198049c140e0ef300594041600be088f04458352410b209f3073a82534129e0e1f044880db404420979045082544051e0297018282784105601050242807dc17320817017780b441532052f0295833c409ee04fb043383a3404760acf0401809ac04ce087304cb82b040ae609af02bb80e9c0bca08bf0587839741daa018901c7811f40a76047106628189405ce0a0b008d82dce0c0e07ce8567c2514129a09950265826bc09da08bf076342a661056088f0286814440a0e097304ba821cc03b6026702d6c132c100502ef84478216413e6094d04a78387c1122036d04f0825e41056048505cc8205c0c720b7301778046c055607cf055180f9419d6040703f48240c047a0a990297833c409f605ac854cc25e40a0e0acf07604088600be085904458223c1cea030506a4808840b8a05c302df817040f260885043e834d4059e05c1043e8170c0f260979044780a4c10560a99044882a5414fe0a8b040b812fc0fd202af008b8002c01de0057002181f3c1adb03e5020342a661056088f02df82214060a088b02e28170c0f2605c1043e834d4057e02cb054c825e413e6084903b981ebc0e7e08a101478278406da02a706df837940f9e0817056180f94080e0ceb020180f2407960eb303f481484099604cf0481808f410060efb04668232c119200b3077e821ca1a6b088f031c82244152a0ce3877f8205a0c73036d06b6408861a92005f042c827cc1116088f073a8253c129a030504f08387c1122036d0110821f4054e0639066ec2d8c125e0c83844280b3c1b610b6380868355a0c73085904f982534129e0e1f04488223c054e088b01b6825e410920773060581ebc0e7e08a1014780a44060a028b04f0820ac090a0dd506ab807ec02360de503e78205c15460ac3030480f94080e0ceb01e581fa41206023d016c80b44059602bf0759836d4099604cf044d8200c180a0efb06008232417f6087306108141c1d6902d98415825e413e608a104a78253413c20885028680eac0c720d3d068f8352c09120ebf02d88267c161e045d04728139c0bee03bc8110c017c111e088b06a48216413e60e7504a68253c1c3e089101b6825e40441) (ReplayFast.packedGroup 2 0x989026580dc416a604ed01c5807b6095209c48082c0674050a02890482808fc04760a7b03d9804140f81016580ce827cc1a5e0ab903f581f4c12fa016504c4820340393099d04d74067612060b6880b2c098414aa02890481808fc047607d304058041613120b3a802fc352405160305014680a741cea08a1002f8223c1116073f03d781dcc1092))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x989058840b4e13c20d9b026580f74173604ed024583aa4136609cf02d382794149606048168c278413e60a9b00ce834bc020a0261056981d8c0fba07f7044f813e41b22) (ReplayFast.packedGroup 0 0xfc61bb2))))
def a2 : List (Nat × Nat) := [(47,0xb883f81f00f006103041600680300140090040), (130,0x17007803841aa0d0054021810007d03881b80d0050), (178,0xb803c01c20d506482d01600a004302000fe07d03881a00a0034), (206,0xb803c010007d03881a00a002d), (228,0x34019e0b00578280118088), (246,0x6d030417a0ad04f027012408a), (255,0x2f012807f03e01c20c105c82dc16007e03881a00aa040), (272,0x17807c01f40f20710340154070019), (300,0x2500fe05702a00fc06801c00dc052008), (333,0x12805401a00ce04701c00c0052008), (360,0x17007c03c01c20da06c035c1aa0ce06483041700b705802a011008604001fc0fa0710340140090040), (361,0x7f03d81e00e607083601ae0d5068033818e0c105c02dc1600af05482280fe071030010006c02e), (364,0x6c03501a00cc0648318184088042015409a048), (371,0xbc05501fc0f806c03501a008703f01a00b804d02400dc06a019), (375,0x12807f02a00fc07203501a00cc03801800b4032006), (504,0x7b03841b00d706a834019c0c405b82c015c0ad054828011008604281800ac004), (726,0x1fc0c105f82dc0fc02e), (796,0x17807c01f40f207603881a00b0055), (1356,0x7f03e01920c706082e010e07e03881bc0ae036), (1383,0x6803301820b805b82d41600af050022010e040), (1457,0x17807c02000fa079034015406e019), (1465,0x1fc0e907383240fc028), (1601,0x5e01fc0f806b02000fc07903a01a00aa037), (1649,0x2f00fe07c02d00fc07903b01a00aa019), (1690,0x5e01fc0f807083041700b003f01d80e206802c0154080019), (1718,0x5c02dc1600a9052022010e028)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1501f181f54021a002500f580d2e069600fe8399c25f409f2089f04d782cac133a0a1303e882c440c15070f81b58067412fa094904a3834bc13e609e104ac80e4406fe038b01ca826bc02ca099d02b28266c0ff607d10302807dc0b920e2304e281fb4098a07668082c352400be01cb019e8091406d6019d04f9825f409f2052f029482884113e02ff0178827840a3608cd00b280aa40dfa098904d7812141196037f01ca82a14020a08eb02e4818140bce09fd0387807dc1c45070f848881ccc0eca07a504358098402ba01a501448325c126a023b00bb41bf60fc2015b03ee4121612fa04f904f982cac14fa0d468082c352413c2005f01b5827cc119a016501548045c0396033d0122825f409f2052f0294828840a36019d04a48251c1a5e02f301788256412be037f0542826bc138208cb01bb80414090a0a4d00ad8207c07ba04cb00ed4121613e6097d027c814bc1046048501ee81c3c080d010584f9825641496039504af825f409f2052f0294828840a36019d04f083614020a0e030305835cc04c2090504588024c14060a0d037e8207c10d60d7906bd8109a048b036b00ce825f409f209f304f08366c1a1a08cd00b280aa4150a0ab104c48262c04890ab184be813e41a1a09f30595829f41b210a8584a48251c1a5e09e1054482564071609af06cb813b402560a4b02548271413ae0b5303028173c1b3e07f48525c067414950a7d80ce8227c16220a4b83ee809840512023f011d82cec0fb508cd80ce825f4072205b1067382c9c1312024583ed833d40fb901cb802f8352413c201cb04978292c048a0ad5046681e321497073b03d681dbc1ca20cef06fd424be14ea0783066082c6a048b09e104f982a24048a0ccd03c88233612fa0b1a8122c27cc06d609e10122829e4198203b7054d826c412a60aeb058082dda048b036b00ce827cc1a5e09e1027c825f40a5e05290510823340b260245058d81dec125307790705826240391024584be813e41a1a02448466c25f4033a09f304f08059414e205b103bc826241ac905938154837a2048b097d04f98357404c20289011f808ec05a60d6280e5c017c1a9209e101228072c15aa0853039b81dac110e04f904be827cc058e052f054483a5c111202e306ea82d8c10fe02a901558366c102205b106f54072e13c201cb039d81eb40ede08550728833bc13e60a89044680da4033a0d2f03f281ffc131209af04ce821bc04c20289011f808ec1676086280e5c2784058e010d01b58375405d20d2700e58164c0e5e075d053a821440e7a0857032b829fc0ba204bd05ad8178c1b55073d81b58067405a202a9015581f64120a080903df80e441729059381b5834bc13c209f305448164c0e7a0ccd03b8820041e66089f027c825f41b360d0d072582954120a090303e681f9c131203c305a9826bc1622040701c5837b4116f09c503b3c12a409d9059384f980dac1a5e09e100ce80aa40556016502c9827cc13c20a9b03b382a9c095e0aed07248254a0ecf09f304f08252409f203910297835cc0b2e05b10673811ac133e0989058781f440fc208e702f5813440b4a03be82d8c0f1c1b05058381c8813e412920e0106734091600be0d4904f080914110e073b03d681dbc10aa0e510413833bc13e604f9059e82a240a5e0a21044680da4033a0d2f03f281ffc131204cb05a9826bc09da099d0254812dc1afe048b86cd82712048b0d4904f081bac048a07a9056a8214c0e6e076b0412833bc13e60a89074b822240916058302d8821fc058a0d27008d838b20b0709e10429827cc15120e9703b581cdc0f920d83008d839641a4e087e8245c278410a609f3054482224171e0e97037681ba40ed6073703d4833bc15aa04f9029782cf4104a0699037181ab40d9e069104088045c1bca02a9069381b6c1baa087f0164834341b36050f043681aa40ece0dc506d4837841c0e05d3056f8122c07ba03f506ed81ff40c660583013a82824147a06d506ee4122e1b52048b06f18374a0ecf087f04f08214c13e60a890444813e40a5e0b3d051081f241b0a060b06c8822c41bf20a0d02e7817541b76086101278049c17260415819980ca2048b005f06a48278406d60d2f012281cbc0eba07a1053a81fcc103604cb06848215c033a07d90168824140f7e03c301ee82c8c080d02d180ce81f6413120283052a808fc0476084d0425827bc16750245802f80dac1a5e0d4904f0827cc15120415016883334105208010265813b4095e07e7048180a0c04820245043280b4e13160b3a8168c352400be041501b5834bc13c2019d03b3825f405a2011706f280aa41a4e0dd5016480b4a0ecf0929053b40b4606d6019d0697827840ece02d1045b8233412530ad705538132c16e908cd844f813e4072203c701b8826240fc207d1069380f7402360406845bc22dc095e04ed026581fec1b9207b4845bc1f841b9207b283b3c29dc0faa063781c88262407a20b2a8168c278413e60d9b054d82a2406d60d2f031b80b440b620ad706d7826cc173502d184f9834bc020a02d10130809941a1a0505027c83b3c133a0ad6831bc278413e60d9b01b5806740592063706ea80aac0ece02d1068682ac41619076784f0827cc1b360a9b0544816c4154e0daf04d882e520b6309e104f982a6c129203c7072c4105613c209f3054480dac1a5e05b10666820a410020815027c825f4022e0de5069383ccc1a1a0e4b052a82414120607cd020a81f9a0b6309f301b58278402ca011706f280aa41a4e0dd5016480b4c0b2709a104be825fc15b6010501308099415a60499828283b3a05a7019d04f980b4c14ee082303ea813e413120d0d040f809840512023f011d82cec103902d380ce827cc1a5e09e1024280b4c0a5e0cf1027c83b74157a05e9011d82e1415a5048584f0827cc15360adb03fd81f840ece04f902658262409da09af05a9812a4096e099d04e2821ac1ae60a5506c282414082b03dd01f8c0f0c080d02d384f0827cc1536019d0697814141b36050b016880b4c15ae07d1044f813e407e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x49904bf82b6c15360b5d04a982336136209b301dd4126613e604988411c27cc047e023b055e81e9609de05cf0387c26440a9d0105802f80dac1a5e0d4904f0827cc151201cb017f813e412fa052f029482884020a0801038781ccc133a09af04c48262c0fce086503b2c240c14b9073384418146c02b608708387c34bc13c209f305448200412fa04f9029782524128e089f06cd834340a1e087101308295411a6090504818068c0f9a07e702f6826241622060505a980e2c1a9e08b68082c352413e6097d027c814bc0a520a21002f80dac1a5e01cb018180bec05e2033d04f080674048a0105028481c3c0e66099f04ad82624131607d103f081f6c058a01f7011d80a0c05120905013281ecc080e) (ReplayFast.packedGroup 1 0x105802f80dac1a5e0d4904f0827cc15120105056b83334033a0aa7041180a0c051208dd046f8241404c20265053d82bac15a6099d068a829dc021a))))
def a3 : List (Nat × Nat) := [(130,0x7f03e01e00d806a83241840c105c02c010c07f03c81c40d00600280120080019), (229,0x17807f03e01e00d806a83081820b805802180fe0680300140090040), (290,0x5f02e00f807803841b00d706a83241820b8058021810a07f03e81e40e20680300140090040), (360,0x2e00f0070835419008504001fc0fa0710340140090030), (361,0x3b01c20d5068033410a04c), (421,0x26c0b603f81d80de05f01c00dc04c016), (504,0x5c02c015a0a9053022010a028), (522,0x9483f010007d03a01b00b803c), (578,0x2e00f807803a41cc0e106a8338192094046021410007f03e81c40d0050), (581,0x7083601ae0d506802e814009e04e0248114060), (588,0x3b81c20d7067832411c04e), (705,0x4041e80de06d03601ae0d5064831c1820b805a829014008a04402140a8034), (713,0x17807c02000fe07d03c81a006e035), (728,0x3e01e00d8068032416a0a504402140d0048), (795,0x1aa0c905a82b4110085), (894,0x1ac0ce06382b008e02c), (903,0x3b01b80d0066831015a04c), (921,0x7e03981ac0ce063830810c07c), (926,0xb803c01c20d5064030417008503f81f40f207503881a00a0048), (946,0xb803c0100071034014009a02d), (947,0x6082f81760b805802b4140040), (978,0x7603841aa0d0066832415a04c), (1041,0xe106a832415a08604201f40e206d), (1115,0x6d030417c0b805802b414009e04e0248114040), (1126,0x1b00b80500264126088), (1172,0x1cc0d6068031c1840b005782801300880430214058018), (1175,0x6c03541900b80500218090018), (1317,0x5c01e00e106a834019c0ac046021410007f03e81c40d0050), (1368,0x2e00f807803841b00d706a832412808c04282000fe07d03881a00a0048)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2890482809840fee07dd043481f0c16a602a701e18101c1bda04ed025d812dc0952032904e280824040a0605042d827f40c5b04f302aa41896111a036900ce834bc0fca07ff04c4826bc133a086f01308295405120905011f81f2c053f03c3014f4072e12fa09f304f080dac02a601cb04c48262c12ba07e703ef81f6c1c5e023b03f080a241a1a05b5813081f72039709e104f9825f406d601530697826bc0396099d040081fe40fa20e2f015381fec1a1a05e9027e8258c09e604ff030281fd40412023b014182c7411b204bb00c280cdc1b3d01cb84f9825f413c209af01b58054c1a5e01cb040081f9c0aff08710130829540512090503e680f0c080e043502158090c0c2a086480e5c27cc12fa09e104d780dac1a5e094700e58158c04c20a55014482414047e061702bf8257c076e077901e181dda0aff057f02c980c3c1ad6046503bc415fe0afe040701ee816d20c2f08cb03bd80ddc0c1b09cf01dc416d60fda07d502c2c10d40855057f86e8838420ac7097d04f081e1c10d20d6b07178203410d6059306ae4072e06d6097d044f8158c0396095f02d880efc12c60b1106c883842077f07df06f281f4a0397056301b5834bc0396023f01df4158e06d6090506df811be14aa086881dfc0efc08ca07df03e881ecc16c6040701ee81f5208cb04af021340efe061e011706f28368c0ff20cf303e240c3e0fd607d303db80a7e0856043502034072e06d60d2f014180a24120a026103e18101c0fee086901ee82d8c103d015386978240c033a0283052a820040482087104ce82194020b098b04d7402061a9209e100e58041415aa085304be838ac10a609f3056a825f409f20529029782884110e09e1054483a5c1112076b039b81ea4060602fd017980cf40102058504c3826241316095903f182184049e037f070b8054c05520127009580cbc0baa0b55018780c240c0a062d0312811940bde055b02b18185c141604ed04e2827ac0c19015384f08214c13e60e17027c825f40a5e0d0d02848221c10fe02c500fb82a241d2e058504cf8261c0a52095904c582184131207e301bf80efc12b608bf05108227c053e0da904f08214c13e60a89044482184049e087f00fb80b141d2e076b039b81cd40f52084503b48054c08de05d50302817bc0be20e5d00f5812d6004a08248237c093c030e03290198804bc0246012d018580c2409da046b023a827a40c4a09c505058239c0a76032b8656805d202a702a7015580a940b2e046f05aa82914030a01870505815fc02a6091d029d8245402f3017900ba40a7e1112086101278214c0a52052f05108221c1d2e07a7039a821140ed207c906c28182c023608b104808024c08d60b55048c812d4030a0329019580a9c053e030900a982ee400f30079065c40efe10fe076b039b827840ace02190302807ac0b920025000f800a4104a0e5d056f80efa0b0b085304f9825f409f2052902978288413c20a8904448221c0ed6073704d7815941336060502e7817540ba605c9043082714039a081100e781f8c09520b8d0128828341bfa060a80e7c222407c2012a80e6c25f40b620ce68095c0aa41bcd00818429827cc15aa097d027c814a40a5e0a2104368020415ca087e8040c214c13e60ad504be813e4113e02ff017e80bec05f202f7019e807340fc6098904888214c13e60ad504be82784131209af0465813e40a5e050f06cd821b40f4e07a9039a81dac0e6e0769062582f8418560be305f4814a414420887054483a5c11120c3f042280bfc067a039101c5820441b2e02a90276804ac095209c504738275c16a609cf030281ff40b9e05d502c2809d410c20329019683adc0346022f012380c2c061a030702da80d1c06820c17060e82fdc17fa0c1100408310c14060a09031a830cc104a0c3d003e8321a01030c0703fe8214c15aa097d02978143c0a520a2103b581cdc0f4e073503d4821140ed202f700e7836a418660c35061b8226c190e008106b38384a039f07fd0429814a40a5e0a2103e48340c11fa0a010065801bc187501cd84f08214c13e60d9b04368221c15120e97044482b5409f2097d0297814a4113e01cf04d780f84039a08b70488c2c441b220b2a845bc27841512088903b581cdc15aa039101c5820441b2e02a90093813b4065204a902ea8271413ae060480e7c27841b360887054483a5c1112076b039b822fc133e095b04c38262c12b20861012780dfc1c6a0825028082d7c09da04b50587835d411ce03bf0302816940baa018501948073c0e7b02ab02cb414060ffa0275009d8232411f600cb0035801fc090b040703e440dfe1112024f04438204405520127019481754040a0b5505078381a039b0853056a813e412fa09f302978143c110e09e1054483a5c1112052901f080dfc16560d910509816c4079e0811008b80aa4024e0329007781754039a0e0681bfc2b5413c20a89044480f84135e08cb06cd821b41d2e089f03b581cdc0f4e0735042281da412be039101c580e5410220d97008b80aa4024e04ed007780cbc09860055002180c1c137e07c9020380ddc07ba03e3041280b1c06fd03e181278094c1676086081bfc0ca4065e05d50184818140bda01a3013880d141bad010580e580be405e2005f06a482784020a0855039781d7414ea092f01b580dfc10ae0e1f0545827bc0fb2084d04818295206ff085501b5834bc0fe6089f042081d6c0f3e072d00ce80b440e7a07d9046e8237c120a098903df825ec07860401020380f7407c2081b054b8043412320501050682c441792042701bf80e541012012b001f803bc00420c8f00334041600be0d4904f0827cc15120105039d81eb40ede0e510446833bc09f2036900ce82cf40a5e0d2f03f2828840ffe098904d782d4c133a0d7f02428366c0716024585af822da020b0d4904f0827cc151201cb019e8017c06d6010501228333414f2019d066080edc154e0a9b04d88208c12a60283048282baa048b036b06978278413e60a89027c825f40a5e0529058d828840f22077b00ce809141251) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x95f02d8814a40a5e0a1305108182c078607df03ee81f4c03f60a55008b8002c11ba08df0020800e40063003101dd422de06d6097d04a48251c0f6e0a5503fb81f7410b60b5305c68109c09e60553025b822da125309f904e241ede12fa09af04658251c129608dd046f824140f6e0b8d0232810ac084e030f025b8045c122a0407021a81fe406ee07f500fd8002c138204f302a9800e41472053d037a8105a122b097d04a48251c0f6a07c105a9813cc12230553045bc271413f2054e83dbc25f4113e07df03a681f5c0e4207d103cb81ecc0fb602a700fd8101c09e60b2701ee8153c001e07d5010480744021a01550020800841771063584f9825f413c209af04a3825241c3e036b00a9834bc0506) (ReplayFast.packedGroup 0 0x8b784be822dc12c6))))
def a4 : List (Nat × Nat) := [(24,0x6c02e014009904a0220032017), (60,0x14503901a80c8042014809c044007), (64,0x7f03e01e00d806a83081820b805802180fe0680300140090040), (130,0x34019a0b00500238110085), (149,0x17c07e02000fa079036017006a02d), (169,0x2e00fc07803401600a0044021410007f03881a00a002d), (188,0xa283280d405a027012c08400a), (229,0x1780b803f01f00f007083601a80c906082e016008604281fc0f207103401800a0048), (230,0x3e01e00d806a83401920b504602140d0048), (231,0x2f80fc07803841aa0d00460214100079038017006a02d), (290,0x6d03041700b005782b414009e04e0248114040), (335,0x7602e01600af05682a411e08c0440214058028), (391,0x7602e01680b0052023c11808801a00b8058028), (405,0x3280d405a027012c08403a00f007002400a), (447,0x5f01f80f807803a41c20d806a831016809404001c009a02d), (479,0x2f00f806a02d015808003c81a0058019), (496,0x1e00e106a834011808503e81c00da02d), (562,0x76030416a0b0056829011802c), (567,0x2e00f006a033810007f03881a00a8030), (578,0x7802e01600a605202200e0028), (602,0x1e00b6038015c032017), (640,0x9703c01700b0057029011007f038013c06e02d), (689,0xbc03e01c20d806a03381920c104282000fe07d03c81a009c018), (703,0x5c01f80f006702e01600af056823c11808804282000fe07c03881a00a002c), (706,0xec05802bc15a0a7052023c11802c), (730,0x19c0ac03f81c40de02c), (774,0x6c02e014009f04c823c110018), (779,0x36019c0b8057028011e08a044021805c018), (786,0x5c01f80f807803401700b0050022010a07f03c01c40d0050), (790,0x6e034019a0ca064823010a04c), (794,0x5f02e00f007083601a80ce06483041700b0046021810a07f03e81e40e206c03401800a0040), (926,0xd806a834818809403e81e40ea054), (987,0x5502300ec06a034019c0c906103041700b0052028011808604281f40f2071032013009004001880b8058019), (1115,0xb805502300f807803b01b00d406803381920c206082e01600a0046021810a08003f81f40f2071034019009804802000b8058019), (1160,0x3b01a00cd06202e813c09c049023011404c), (1162,0x7603401920c105d02a013808c042813005c028), (1172,0x3741960ba04f027012408a)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe1f044482b5412fa088703d48278409e6052902978181c0aca060501048172c0bb2012b0408816c41cba040705b88209216eb07c9017e80cf4133a07fd04658221c111202a7074b82b5410a6097d044f81e9c0e6a084503b482184040a08bd0198804ac030e0185018580c24102204ff02d8814bc1a1a04070284815740ada087f00ba8325c010708a9004182da600460c7684e4c214c13e6073703b58387c0e2602f9017880cf412fa09e104d78266c10ee0887044480a9c1d2e038100fd8046c16ba0b690279836840a5e0d0d00078159410fe06050104827240b96012b040880df41cba04b5825a834b216d308b1017e80cf4133a07fd047d8232c111202a7074b8214c12fa0735042281da410c20b0b0102822f40662032900c3831e4030a030b018680c24025a08f7027f832b40a5e055d00ba42d7605e6030104ce81ff411f608cb043b8221c111202a7074b8214c12fa089f03d381cd4108a076900fd8046c11620af900488298c008e004905dc82bb410c204f30593814bc02aa000f02ae8074416ab020902aa41c4e11120887074b8214c12fa09f3043b81dac0e6e09e10717821fc1a1a0505053e813f412c604f304b0837941be2081080f3c214c13e60ad504be82784135e08cb043b8221c0e6e076b070f82224054e0e97054b80cf415ca03770580836a403ce070d01048081410c204f3067041c361112085304be8221c025603290408804bc0b620ced02764079e05f20877044480a9c15aa085304be8278407020ad50429825f413e60da9019e821b413c209af0465821dc111202a7074b81cd4108a076900fd8046c161604f306d0814a40a5e000f03038079c19c206f3844481dac0e6e09e10104827240b96012b057d8204203cf08b1048080c0405e2033d0102822f40de6070d019880ca403ae0c7906968146c0616030d0183804b40e2608f700f382c7e195e01bc8585c22c4120202fd019e82224054e0e970429825f4113e07a7039a821140ed208610102822f40662032900c2831e40616030d018480c1c025a04ff00a3823dc162e0b13029782bb402ba091b0161809c4190d0b01817c8221c111202a7056a8214c12fa09e103e482c040703078d06e080edc0702081100938010c022600ee8580c1f24120202f30429827cc15aa097d04f0826bc11960887044480a9c1d2e089f03b581cdc0f4e0735042281da403f6011b045882be401220b9300238012410220aed0430813cc164e0529029780e241442060b057d828340b96054e857dc365c1cb50aed845882404067a0205045e80cc406520c79018580c34025a08f705d182c5215cb09e104eb827540c0a04ed0104804bc06510a978429827cc15aa097d04f0826bc10ee0887039b81dac1c3e0889015383a5c113e0e2f043f829f416c60de506df83754104a081103e480b240b620da902038100407ba0e6f0593838a406e10a7d8443837041b7a0a5d84088252e0b26082480e5c020400be0d4900e5829d41ca20abf04f980dac1a5e0ad7052e83334033a02a704a582a9c116609a104d38330412fe0a79053d807ec120a011b06df80a0c050a0a55057c80bc405e60af1011f8099415a60091024c82b6c150a0ab907138013c14fa042b04c28254a150b0aa707268119214fb09b504d9829dc099603ed02464297613c206570545817fc154e05d70481829741579094b84f0827cc15360e5101b5834bc15ae019d05538252c133e0991055e808ec05060289046e8237c120a02610132829ec15d60ad3068a8254c09320a7704d8826cc15b60b0b01dd82916021a0b5c84a5c394406d6019d055382a6c1a5e0ad704d78267415a60261052a80a24148e08dd046f82414047e0953053d82f24136209b3055c80eec14f2057f80fd8045c19a901cb80408017c1a92094b044f8251c129201cb042a81cb40f3e075b04208213c06d60635070f815fc10ae08b304d38330412aa0b2304ab80674054e078303df81f6403f60905008d836fc05060af9017880c040476023f011a8212c08ca054f04048082400160f0300e882294126b0bb900aa418d613e209ef04258213404c20a5501448240c047607d905458215a0aff0d2f03f982524128e09e1070f8215c02a607d904c4826bc133a084d013082954061f02890482808fc053e07be80e5c2524128e005f06a48278413e6097d070f8189406d60d2f00a98072c100207e704c4826bc133a057e80e5c352400be008104a38252413e60e1f04f0825f40c4a01cb017e80cf406d6015306978227c061e08bf04cf8256c1312098b04ae81f7c0e9a07d7039081f440f2e07db029780a9c04760205014180a2406620d5f00c28237411a6090501308097404ca030700a381ecc0fba0a5b068a8101c0932050903ea80f8c0fc2002b8015831da061f0d49002f80204128e094904f98387c13c2097d03128072c067a036b0697826bc061e099d03fc80a9c0c6a023f011d81fd409e608b782a9815740a5d063584f0827cc12fa094704a48387c02a60d2f04d7826740fa2099b014180a24120a07b501e1836a4080e04ab030b81fd409e60b270297815740aaa020904e48172c0652033104e2812ec068a04ed021781314163d061784f9825f413c209af010280ca409760b1d0279815341b2a052e8255c251c12920e1f04f082e34084e04bb025b80ca4138a0209070a40c3e128e094904f98387c13c2097d03128072c060202f1019e80dac02a60d2f031a808fc046a0229011d822dc061e096304af814a40a5e03b70509828840ef203c3030540c3e12fa094704d78185c16a60949018781f7410b6078705c6813cc0aa60b2702a780de41251030f84a3825f4135e061701b58098414aa0905018782e3408560427021a812dc080e09148187c25f4128e09af030b82d4c05f20949044f81f7c0e9a07d7039081e5c0f6607db03bc80a9c080e04010303813cc0aa60b2702a7835ac06f2038106f680f7407c6052f04fc80c3c138a04ed03ea8042c095602c70077803cc00ce00d90647832d402ba0c86845bc0dac116d) (ReplayFast.packedGroup 2 0x85304f981cdc0ed60e1f074b82224054e0ad504be82784135e033d057280bfc05f2086d046580e04161604f30382836840a5e06f30380818140aaa07070381806a21393085304f982b5412fa09e104d781cdc0ed60e1f04448221c1d2e0877038980cf413920b71043082dd4040a0dc100958204216e307c904ce81ff41336085304f981cdc0ed6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9f3039b81dac1c3e0889015383a5c15aa097d04f0826bc119609c9054b8079c067a0ae501bb82c04078606f303868101c0412020506f68218409da04f302128153a0de7) (ReplayFast.packedGroup 0 0x3cf))))
def a5 : List (Nat × Nat) := [(21,0x179043015c08c0370130038010007), (65,0x17905382180ae046017806401c007), (229,0x7f03e01e00d806103041700b004301fc0e20680300140090040), (243,0x3e01e00e106c03501920c206082e016008c04301fc0f207003601a00c0055028012008002d), (391,0xb803c01900b805802bc15a08f046022010a08003e81c40dc068028012006202c), (448,0x4d01e00d806082e014008804281f40f207403800b4052018), (597,0x2f80ec07083601a00cf06082e01600ad052027811808504001f40e806c030015408002c), (602,0x2300f005b02600e005802b80e0032014), (703,0x1f009804001e40d005501a8080032008), (779,0xbe03f01e00ed07203841b00cf06483041600ad052023010a08003e81d00d806002a813409002c), (794,0x5c01e00e106883201820b805802000fe0710340140090040), (905,0xbc03f01f00f007083601a80cf06082e010a07f03801a00c0048), (1115,0x7603601a00cf066832418808f0460220098048), (1178,0x3100c804c0240114084022009002800c004), (1189,0x5e01f00f005b02000fe07d03c81c00d0035), (1314,0x1f009804001e40d005701b8080032008), (1326,0x5e01f00f005b02d010007f03e81e40e0068), (1342,0x5e01f00f006c035c1820a0044021410007f03e81c00d0018), (1346,0x1d80c105a82c011808604200b0052025), (1355,0x2f00f807803841b00d406703041700b004602180fe0700340180090040), (1398,0x17907e02000fe07d03a01b00c8055028013408402d014809c0440190090038014004), (1405,0x1b40ce06082e016a0b00500278138092047822810c040), (1413,0xbc83f01e00d8068033010a07f03c81c00d806802a814009e04801680a403200e), (1423,0x3480e405a02b014c08403a00f007002400a), (1450,0xd0066832818808c03e81740aa04c), (1454,0x17907e03e01e00d806a034019e0a8047823010a07f03801b00d005002400b4052019), (1460,0x179043015c08c02600c8038010007)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b301ba81f841dd60d1504e381f54005a02e301db80ed203cf094f04a68079c131a09c50254813b4074709eb021640d16145a061a80f3c1f440f6601d381ef8101a010301d3042a80204109901d3804182c8412060905047f8253c129a09e104f9825e41c3e09af00c180a240397036b06bb4060e04c2026503fb81f740f86017d81ef802be080e0085820d8113201070b21047f82654152607ff0040c098406d602888033c352413c206eb00408072c15aa0853039b81dac110e09f304be8387c03ce00af03f182624135e03a301d88021400ce0861027981854116d00678429827cc15aa097d04f081f8c131209af04ce81ff40d12099b01d8819dc074602f9018080cf411960683043b8221c0e6e076b070f82224054e06db05c783a5c0dda06e9044f81e9c0e6a07a9042281da40d7a0699036181b8c0d9a06ad036781b640d4602050128808bc048e06c5036982e3408560465021381a44102204bb025b8074c0d36032d04e281a9c0a52052f01b883434060e05e50510815740ad2056d02848005c0d82087f0365818140c0206af036b81ad40d52066901cd80b1403e605cb04fb813840dbe01d1035981ae40d42017d00c1816941b52062f06278019c0ce203b90041819f4080e008d033c80fcc090603a5023f81a4c0227066d0047c1a340cc5008d81f3801fc1049008385ef82f7418b60c6d063482f4417a60bd701fc8044c165a08fd00468023c18aa0bcd062e82f5418c20bd905ed8315c18ce0c5f06358318c18b20c6501a280d1c18a20c528033c0be405ee04c303788101c00ce0083064741bc611fa06f100468185e019e00d500694169605e607a7039a821140ed207c90089823f414c60a5b0037810d604e60c868042c214c13e60ad504be827840fc6098904d7821dc0ed6073703d481b84010a04b70257812a410c20811027981854164e054f02a9810ac002e05cb051c814f4073609c505a98273c082e06f501dc40ec6078607048042c2224048e022f0128821dc040a086d017f80c04067a085304f982b5412fa09e103f182624135e08cb015383a5c113e076b039b81b8408560465025d812dc1022032d018580c1c03a6052f01b8802140352001703e48101c034e039b021a805f406ee01bd03064074e12fa087704b0813fc0b5e01bd80fd806ae001601d08042c204410da02ff018082b5410a6097d04f98227c10ee076b03d381cd4108a07690294814bc06e20a21000b80e6c0352051b00d3805f403a201d300f9807ec153a0cfb06b081694104a01bd05b582aec11560085063b406a60a1e015b043f4069e035201ab00d3402be03ce087704438214c13e6073703b58387c111202a7074b82b5412fa09e1037181b340d9e024f0124802f404620253043081b4c131604f304d780e8c0aa6054f0294814bc1196033d017c808240b9605d9051081574065a0d97018580c3409da04e902fb81b2c015e0617059380ec4016204af025482044138a001702618273c0772039a830bc214c12fa088704af816c4079e08110261816be076e078c8261c045c0887000b007740ec60d0a09e1039b81dac10a609f3056a825f410c2098b04d78365c09da06a1044480cf410ee02a7074b80cb4060e030d0185821b40d6e06c50279814a40a5e0a21017c80c04119606a7034d81ac40db60b8f037681ba4113e07a7039a821140ed206bd036181ab40d460677059380ec406ee0afb04e281a44102209e504f38005c0d1a0681033480e6c1b5a067d020380f7407c60445022181a54104a0679034381b5c058e06df00aa80ee4098605af07044130e0ce20699036c81afc10fe050f06b0816940d52066d00aec1ae40cc901558180807ec03a2015505dc822a402ba04ab8010831da076308530430813cc13160877044480a9c12fa089f03d381cd4108a076904df8239c16a604c303fe83704072608fb00fd8074402aa0bb90654822a41b3100af817c80bcc0602085301278218409e60249043b8221c054e097d044f81dac0e6e0735042281da40f92060b048080e04142601fb008d822c4164e0b9300488003c102200af00e882c3c18f2015504738364a03cf087704438214c13e6073703b58387c111202a7074b82b5412fa09e100f381f8c131209af01d180cf40762099b038380f0c1b5204ab03818185c09e6052f02ae81554041205cb02ec80ca4138a04bb0389c13b40e1b09eb021741c1e10a609f304be827840fc6098904d78266c110e073703b58387c111202a70382812ac0e0606110279836020e0b097d01eac258c07aa0d808381c214c13e6097d04f081f8c131209af04cd81cdc0ed60e1f0444812ac09020701827e833e20763085304f982b5412fa09e103f182624135e0887039b81dac1c3e0889015380ec407860da90240813cc0dc204bb025b812a4065202090102818140aaa09d7068c41b86119604ed021782754086e03768240c1f8c11120861058e808141b0d03b1856a81f8c13120887044480a9c10a6097d01d8813cc0a52052f05108182c07aa0a0d0213812ec0652020901028153a07630ad50429825f40fc6098904d78232c110e0889015381cdc10c202050194812ec09da09d501bb810dc085e042904b18285c0c36052905028182a0747085304f981cdc0ed60e1f056a81c4c152d01e78368821dc110e085304f981cdc0ed60e1f044480a9c1d2e0ad504be8079c12b6098b04ac8257410c20529010280e8c067a012b019482044025e0def0507811aa0747085304f981cdc0ed60e1f0444821dc13160861010281b1412fa095d029781a9c12b2066b0359826240d0a095b033b8221c054e06db05c783a5c0dda06e9035e81a640d8609e1037181b340d5a06cf036c81a8c1c5e0713035f821fc0d6e086d053e8143c16c60de506df837540d520693041281a3c1022067d03e48101c05920e3501f3836a407ba06e102f18352c0cf20da5034481ff40d960605024081694074603b1023f804bc04ea09f9035081ae40ce6066d034681a6c0daa06f383578198a03cf087704438079c10a5) (ReplayFast.packedGroup 3 0x4611be08d904508253c129a036b01448098404ba0255013283b3c0ae6057702f2817bc0be2054501a28079c074a0365017d811fc131a041f04e2813b411d20cdf056f813241002075103f881c940f3207b503fd81fd40fda03c101fa80f14058a07eb056080d4c0552010b001680c2c060e00ff063f8022c19220ca1065b805340022012901058321208ff050702bb825e4135e094504a78253412a207d103d980dd40fc20eeb068a80f7c137609c703ea811341a62002d020c814fc076a06f501db40e96129e094d01d282634083e09c502768337c15be080103da81fb40782059303f540e9612f2094504a7825340fa2))
def a6 : List (Nat × Nat) := [(8,0x5c01fc0fc07c03c01d20e407083601a00cf064831818a0c206082e01600a0047023411008703f81e40e206c034014008003101700b005000e), (51,0x3f81f00f006c03081820b805802180fe0680300140090040), (64,0x2e00f807803841b00ce06082e016008703f81c40d80680300140090040), (65,0x2e00f8078023c10e07f03881b00d0050), (66,0xee05802bc15a0a6052823811a02e), (70,0x1e00a905381c005e027), (71,0x8003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681ae0d606a034c1a40cc06583280b2), (87,0x7702e01600af05682a414c08e046822005c028), (137,0x8003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681ae0d606a034c1a40cc0650164016), (170,0x5e41a80c706202180f207403201700aa04f026012008403701300880320140090038014004), (174,0x8003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb075039c1cc0e407183881c00df06f03701b60da06c835c1ac0d506a034c1a40cc06583280d2), (190,0x7702e01600af05682a411c08d044021c05c028), (193,0xce05c02c011c08d044021c0fe07103780b8058028), (211,0xa703380fe050027812808c00e), (212,0x1e00c906381c009e047), (213,0x15406a01d00b805802a811006a019), (222,0x15406a01e40e805c02a811006a019), (229,0xfc07c02040fe071), (233,0x5c02c015e0a9052022010e028), (418,0x3f01e00ed072033019606c), (465,0x7602fc1780bb05802b414802c), (472,0x1f00f006c03401920ad05282140d0048), (490,0x7c03c01b00d006482b41500a504402140d0048), (538,0x17907301fc0ec068033811805e026), (545,0x13405a01d00aa03c01c00d4048019), (576,0x5f01f80f007203301820b0052023010007403801b00aa02c), (597,0x179043011806e02600c8038010007), (609,0x13405a01e40e805501e00d4048019), (727,0x7803601700a004a02200e0018), (779,0x9702b80fe03001780a804c00e), (880,0x19c0c105e02e01600ad052028011e08c045021808002c), (889,0x8003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e6072038c1c40e006f83781b80db06d03641ae0d606a034c1a40cc06583280ca), (896,0x7683941b00d0064822010a048), (902,0x5f82f01760b0056829011802c), (905,0x3041780bb05c02c015a0a4050023008002c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97904f081bd409da0143056f8032c104a02c7003580d3c0f920219011282b0c1d12087e837ac0a9c025e0b0f04088130c008606f4835ac0bf405f202f701b280cf40ffa08fb04f081a4c04ea0a110443827cc1c3e0e97044482184090608bd027d80624030a016b02ea8082c0c0a0225022d8366c0d6a0e9f040880aa4024e0117019780c340e0604b7058c813b4001a014300778029c01990703809380bd411f607a7039a821140ed200b3023881bd600ae0484835ac0d94138a06b50378c12a40de1045b8443821fc058a034f009d8050c08b506b5817a80d9411f607a7039a821140ed209c50474811c40f920407035a81bc609da0143056f80d3c058e0824835ac04bc161e00b30258c015c10210471817a80bcc06ca08fb008d822c418f208f7058b8011401660097005b80c74018b00c501a840d6e1a9209e100088019c10a6097904b581a4c13e6096f0297814ac1422099503fe8264c12da099f04438253c129a0e1f074b82224128a06ad01b08120c06b603db0009c21fc1b3600130472812dc0ba60e9f01de820440b0e02a902d980b241ba903db8443837241a4e07c9008b833ac1021001384bc81a4c1422088704a782534138a001302548050c0cba0adf04128164c05c60811043f80f041dca0383850f8182a06c309e10429825e412d6069304c9825bc12da088704a78253413e60e1f074b8222419e208770153837941b7e0b63071783754102207c90412821fc059204870745812240bb204b105e282cca06b709e104bc825ac0d260a1104cb821b412da099f04438253c129a09f3070f83a5c111209450241813ec06b609bd02e983a7c0c0a0811011280aa4022e05930769837541cc20e99041240d6e0d4a0861045e81acc0d0a099503fe823ec13c2096b03498265c10da0275050881adc0d12099304b7825b40da2088704a7825341c3e0e9704448251412a206eb01ed819f40f92040701c18366c10fe02c507178349c05c60dd5008b8209405560811075d80f2c06b60361075540c860642018481c1c09d40daa06ab033d819bc110e0e1f074b81bb411120b8f037481a640d8609e1037181b340d9e06d903518271400260143056f8278c13d209eb034f81a54104a069d034681a04058e0593017182d8c0dbe0dd50347820440d7e087f035d80aac07960471073d81b740cea058d01c180e5c0b0e02250363819cc0cd206b90364819920027088702768004c161e02c9040880aa41ba903db84438387c1d2e088904f08372410fe0d9b035a81974009203fd01ed41ad6110e04ed000982c3c05920dc7040841a4e0772078c832ec221c15be09c504128278c13d20593059c82042091f094504a882ed20907086102818052c10ed045b843f83bc410490013844382714161e09e504088123c1295001180338253c129a005f06a48278400220013042a81cb40f3e075b042080dac1a5e063503f98387c132a0857011e808ec046a07d9042582644135e08b306608259c12d2097703c181efc0236090505488295404ba0265042683b3c0ae6044b033c821440be204cb026982394058a0d27040d80d94148a035300f3c23dc1629001380088019c129e094d002f8352413c206a304f9825e41c3e01e7022d8141c0a5e052b000982234047a04828009c28440a0e09f304bc82784135e094f04a68387c128a036b0697814fc002607e700a682ab4131a0eeb0761825c41c2e015185af83b22002709f304a7825341c3e097904f0826bc0a0e036b029f834bc142209450450808ec0cba0aad04c681fd4108607a303af81cc41dd60971033c82414050207c10203833ac078a041b040581144055204cb026982d7c103a08eb02f28385c058e05930085818140a06085d01b280be413f2015101aa80d3c0af2030d018c8088c01de0013058b419e61a5e094f04a680a1414aa02650771815ca0cbb0a110283827cc12f209e104d78253c129a07d103ed83bac131e054904b8818140bca05ef05af827140c5f04ed02b4c279c08a1053f8481808f404820285052a82a7c10c9045b84f0827cc03ce097901d28116c111a048383f2808ec155a0862822dc0e940d0606b704f9825e413c201e704d78253c129a0951034c81ab40dd606d901b5834bc0d0e04830556826340d66056904388053410ca0261052a8090c0daa09050369819f40f9a0aa301ef82b0c080e0ceb075480f140836041f034882054099604d305af8131c0cea0681022681a7410520d4d051880b1c14120a3303728116c0c7606af0346818bc06ca034f010c814fc1105062f8265820a4058e06df026981a7c0d2a067b037681ba412f209f304a282284129e094d0361827840dc606cd0367837a4055e02b3035d821ec0dba0d4f06cd835cc0d8e060503608220c0a3e04fb0112827ec05c606ab01b981a940d9206b903388333c0b4b066d032e415a613e6097904f0826bc131a0aad01b58253c129a023b03fa8216c04c20a55048281f0407be0ac30203833ac1d52041b04058132c09a60b5f0226820741a9a02c702c98282406ca063b01a78086410be053f8286839e20907036b01d2827cc12f209e104d78253c129a07e703e881f740476023f0130829540fb6090504c781ecc07be0ac307548132c09a60b5f03ea8172c058e06050112827f40bc6034f02ab81f8406ca04ef023fc38bc0fbd03a58481808f4111a032784388095606d60a5480f3c25e412d6096d04b7826540a5e014d01b4808f404760d2f03e881fd4152607ff0277813d414aa07f9048280a9c0f6a0ceb020381fac078a01e706f28045c00160301017c803bc064e01bc80f3c0ee40ef5014d8446820040103036b06974004600ce094f04a68017c1a9209e10590823fc120a090300418020413de0e1f0008821540fe607bf03ec80dac12ee03df014480534135d001184f78020c164209030482823fc13c209790283826bc0a5e052b0008822340ffe07cb03f280da407be028900a6c101c02530265004240046142209ef00418278412f209af028382c8412060905047f8234c0021) (ReplayFast.packedGroup 3 0x167810c808941cfa087e8009c278410a6097904b581a4c13e6096f0297814ac1422099503fe8264c12da099f04438253c129a0e1f074b82224128a036101ed8004c0905008986a482784002200670429825e412d6069304ca81ff4132e086d013a827cc12de052b02978264c12da099f04658221c129e094d070f83a5c111207a7039a821140ed209450450823ec06b60365017b80be405fe06b50678813d410ee0705037a81c0c09da05d900a181814166600cb01128003c0346034f049880b14058e0a6b00b382bfc011208ad0396c22d40e0f0045063841c1604ea05cb0302808940bc6045a8381c1ff411f6027504438253c129a09f3070f83a5c1112))
def a7 : List (Nat × Nat) := [(8,0x3f81f00f006c03081820b805801fc0e20680300140090040), (9,0x5e01fc0f807803841b00c206082e01600ad047821c0fe0700340180090040), (64,0xb803c00fe07903881a00a002f), (68,0xfe07c03c01b00c206082e016008f03f81b00d0060028012008002d), (98,0x2fc0fe04001fc0f406e02f00bc056027), (148,0x2c015e0ad053029411c08d03f81c40de02e), (166,0x2e00fc07c03c015c07f03e01c40d0050), (168,0x3681820b805802bc15a0a6050027012408e046822808002e), (179,0x2980f007083601aa0d0066031818a0b0050022010e07f03801b00c005f028013c09a044), (243,0x3f81f40f6066032010804402100e006402400a), (298,0xb803c00fe07903881a009e030), (400,0x2980cc03e81d40d8050026811007a00c), (403,0x2e00fc07803380fe07c03c81c40d0030), (432,0x17807c03c01c20d806683041700b0047821c0fe0700340180090040), (449,0x3e01ee0f00748390150068), (466,0x2e00fc07c03c019c07f03881b40d002d), (493,0x17807c03c01820ad053022010007f03801a00ae019), (557,0x5f81fc0f807803a41ac0b8053025810007f03801b80bc02f), (568,0x5e41fc0ac04001fc0fa07903701b00d005e02e81680a004201d00bc05a02901100700320120070030014006), (575,0x2f00f806a02b00fe07d03c81a00ae02c), (577,0x7803901a80cc0628308108070), (583,0x3901580a8052821c05a029), (600,0x1e00b405281c005a025), (671,0xb803f01e00d0067831818a08e04682000fe07103681a00a002d), (692,0x5f02f41760b0057829811c02e), (722,0x8003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a80d30690330016), (791,0x30417c0bb05c02c015e0a6050023808002e), (814,0x2f00f807803681aa0c105f82e014809e04e024811408003f81f40e0068), (828,0x5c01e00e1068033c18c0c105802bc14c09c047021c10007f03881a00a0030), (841,0x7803601700a004b02200e0018), (888,0x17e07f03c01b40c105d82e01600ad050027012408a04001fc0f2070037017808002f), (890,0x2680f006d030417a0b8058029813c09204502200fa079038015405a019), (897,0x2fc13409703f81f00f007083681b00cd064831818a0c105c02c015c0a604f027010e07f03801800aa04f02000b403200e), (898,0xbf03f81f00f007483841b60d806803341700a6050025810007f038018009e02f), (899,0x179042011005a02900a0030010005), (918,0xbc821008802d0148050010005)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e30072821fc03e6021f01628274c054e0973018180bec05ea09e104d7822fc0f4e0735042281da41142094f04a682d140ebe01ef00db806e4032e05e504368055c038207fd01018134c0996034f01a982094076a026d00cf80c34021a00ff001b80c740cba07c900458101c196e005d0757400de054e033d019482b14025a00370004831fc162d020382258114404ee01e5851a828740c4501c1817f80d9417520275046480c24034a0177064b832f400b3005906404065e10fe021f0162817cc138a06f502768132416be034f03fe809d404f205768072c274c129e094d04f080eac074205e302f4817b4104a078d037a821b4058e01e4802ac352400ce001100318022405fa02fb01b28214c13e6097904f0826bc117e088704a7825341c3e0e9704a28218400aa097104ba81a4c0a5e052b05088288c1dd6048307468182c0ffa04fb04128331c0276018501638043401fe05d500128181410fe00e182f4817b4032a086c802ac004410c206b306a48019c00c60089018180bf405f602f901b28214c13e6097904f0826bc117e06d104438253c129a0e1f074b81bb411120b8f0374825140d3206c3037181b340d5a06cf037581b640d46067b01af825cc0d56052f029582844090604fb0352806140baa02050363818140bfe06bb04e9801540ce2078d0667816bc1a860d05053880e1c0cda037b02c88161c0d82087f034a820940d220811033480dd40dba06b901628087c0552010b036f81b2401c205e504fe81adc10da06af007281a0c032a068703fe83b2409c2013f034e81a7c069e0101013b8036c0dae044d03468106c081a0677033f81982032b013b074840396102204210093836b4090900e184088209405f602f901b282714095204ed026482d7c06a607fd018e8344401de07c90064c0f14080d005584448218405fa085304f9825e413c209af045f8221c1d2e0365018180d7c12e6052f04a2814ac14220483027d806140406020b0102806240f4e0735042281da411420b45002a817940bce05e304fd821b410fe016d0162807dc0ebe01ef00c98065402ae034f01ab80c34060e031300df82dac15760caf04568320411e20141002c8014419660c78802ac278410a60887074b80d940606035f05a28274c1112086101018081413e6097904b9814bc128a052b05088120c09f602fb017a826bc117e084504508253c129a0055043f80b1403ee021f03af807bc0be601970070826ec131a09cb027680394104a010d009f803fc09b2034f0496803240c3e0937013d809fc02c500e583f181e9c0e6a084503b48133c0996034f01a981ff412560937018380c7411f60163005982bfc00b20cba8070c065c117e084503b480dd4138a04a902768131409920b5f01da80d3c06a607fd0495809e4060e016302bb807040dee01be802ac2d1413a6088904308080c040a05d5017d80bd406ca08bf03d3825440e6a094f04a681da418960be1061582f8c17d20887074b82114128a08a104f080eac0bd205a302f68209410da02c70086805b407b609bb04e3826341396059903f1813b4027e04d9007f80404069e035304968250c121e00c9018e8305c183a0bf705fe8304400aa065d03e48022c080e00e5022f811a401c1065d84808391c0165005584438222405560c3f0408818cc140e0a09061e830cc00aa0c8081edc22fc06ea09c502548079609da013f05af8079206bf09790443822840d2603730560814340a2205130436821fc043202c500fb807ac004a082500ed8133c099601e5872180d3a0113088704a78253410a609f3070f83a5c1112097904f08022406be069300f2825d40a5e052b0678813c410ee0e8d05b18209206bf085304bc8221c12e60cf1043b80a9c1c5e087f01d580e84104a0df5008681e3203cb09f304bc82784135e098f04438253c129a0e1f074b822241142037303498143410fe02c50717837241a4e02e306ea821dc0f920117041280aac09de04070408835cc1d7d00898429827cc12f209e104d78221c129e094d070f83a5c1112094503ad81e7c03ca07e304c68022412e6052f029582844090603db04b98221c129e094d04f98387c1d2e088904bc8228413c203ab01d08347c075e082503c682714058e0593008682d8c09520dd50408813b405560e8f032e83a4c0ffa03c101af834440f91079f845f8214c12f209f3044382514129a09e104de80dd4011209730297814ac1422048306cd80f6e10fe03db03c68341414e20a5c83adc221c129e094d0429827cc1c3e0e970444825e4128a09e104b8825d40d26052f0295828441446048307468182c104a03f501638164c05c60dd50408821fc1cf602ab06ba83a0c08d501e58429827cc12f209e104d78221c129e094d070f83a5c1112094500f2826e4138e09cb04e6813b40c0a054304b9814bc0a560a11024181d6c10fe02c502d78349c05c60dd5008b8209405560baf040841d7e168a01f700f541d6e110e03ab01d08168c104a078d016382d8c1baa06f18155816620a870979045080dcc1582050d0436808940be501e58429825e4135e08bf04a28253c129a037502118108409da008904b9827440a5e052b032e805ee142204828044c25e41142037303498143407b6087e8031c0044110e0d4900338253c129a085304f98387c1d2e088904bc81e9c0e6a084503b48228412a209e104658267c12d6096d04b78264c132a09970297814ac0ffa086d0508809d40d26008903f18004c06ca0301017e80bfc0de20cf1027a81c1410ee02a700fd81cc4137608e502ec812dc1632060502768003c044a014300e88075408b601a500d180d3c06a2020501008250403ca02c301848058402f60aff065d805dc19020543029b8018c1695073183f1809d41c3e0e9704f08271406b60b8d01128151e0a8e06048378c09d41422088704a78253413e60e1f074b825e4128a09e10241813ec02ce045b035a8366c06b506b584f0823940ba604b7058c813b40b0e014301a7816ce058a02c902d940d6e0de209c480b3c059c10c1) (ReplayFast.packedGroup 2 0x4e1026981a740d3e034f01a9809dc04da06d700d080714063a066901cc819740cfa07c9020381174079604670346819d40d1e066280d0c2224110e08770153804ac158a038504084017610fe021f02f98271400ba057700cf81ff416be062e80cfc04ec04f2034e802ec15bc0342019501a781ff40992044a801bc21dc110e0889074b80d9405f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6db007281b0410fe02c5010f807cc0dbe06c9001b819c40f1a0ccf02d7834140cda01eb00f781a54104a01b900dd81ae400ba05e5035b821b402ae0195034381ff40406) (ReplayFast.packedGroup 0 0x6f))))
def a8 : List (Nat × Nat) := [(27,0x2000ff07f03f41f80f807b03d01e00ee07603a81cc0e5072038c1c40e006e03581a60bf05f02f215609a04b02020fe07e03e01e00e907203841be0d806a03401940c606283041700b0056029814009e04e025c12408e045022010e08404001fc0fa07903a01c00d806802a8140098044021010005a0220090030014006), (42,0x7f03e01e00d806603081820b805801fc0d80680300140090040), (44,0x17907201d00d8068032811005a005), (46,0x2fc0fe078037c1b40d6068032818c0c105c02c014c0a004f027012408e04502000fe076038011c080037), (49,0x7f03e01e00d806103041700b004781fc0d80680300140090040), (68,0x2f00fe07c03c01c20d806103041700b0047021c0fe0700340180090040), (100,0x5c02c015a0a90530220050025), (112,0xbf03f81e00e106f835c10007f03b01c006e02f), (114,0x5f82680fe07803841be0d706082e01600a604e025c11008704001fc0fa079038015408002d), (179,0x14c07803841b00d5068033018c0c5058028011008703f81c00d806002f814009e044), (189,0x7803a41a80cc0628308108070), (202,0x17e07f02000fe07602f013c06e02f), (203,0x2fc13407f03c01be0da06b03401940c606082e01600a60500278138092047022811008003f81f40f207002a810005a019), (207,0x17e07f03bc10007f03b017806e02f), (242,0x3f81e00ef074833815606e), (257,0x7f03c01d20ce05f02c015e0a604701fc09e02e), (429,0x17e07f03c01b40c105c02c015a0a004f027012408a04001fc0f2070037017808002f), (431,0x17e0ab03f81f00f006c03241820b8053028012c08e04382000fe070), (673,0x7f03c01be0da064829813c096047021c0fe070), (675,0xed07083781b00d00668314140060), (729,0x6c035c1a40c604b01fc0f2077), (814,0x4b015807203601a80cc04201e00b40520220090030014006), (858,0x17e07f03841b00d706a831818a0c105c02c015a09d04b02000fe079037017808002f), (888,0xdc06c03541a409403e81e40ea054), (920,0x17e07f03c01c20da06c034019a0c506082e016009e04e024811808a03f81e40e0060027810005e02c), (943,0x2ac0d604b821c0f207602f015c08c019)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3900fd821a407160d9b06cb827140812044e800ac017c1a5e099f000083524002a00e5053a8212c00aa023b01208090c14aa085703ec8241409720d2903df403961a92005f0000800541a5e099f04f0806fc133a00e504a481d84047602410121833340e9e0657025c8058e09d6043702144039601ca016280dfc2b5c0fea023b01208090c029a07d101d88343a02c7085b011d8090410e2016300cb80686043e019b82f683a9201cb0a5504818058c0ae2022500cb80394157a023b06664065e13ae098304f08195c0bfe05cd02ee817cc1b2e0d548072c275c133e098304f08039409ca05ff04fa817cc1ca6017183f380596047607da80b1c267c130609e10302818040bc204e505328254c01cb00e5011d808fc0fb603b10213403960fce086501d88022604860426800ac34bc16420289048280984006e0055002e80054139e006704ce81ed4092a04a103f682d640ef5006783e1812540942081f05ac81e1a00bb086f04ce81ffa00ab07f304ce82132006f075304ce81d8a002b0289013082c84120609050697800dc002a0055017880bf400ba099d02f482b5c0f6a07fb027c81254093604a103fc81fb40fd60e2703bd40176164208d905698216c09f204ff00c2821a4151e02050009401561342005504ce817a40f6a0e1b07074015615a607c3027c8126c094208690406837940f0d001584cf8260c13c2060503008178409ca0a6504a9813f412c60015058e826740fa100378144809841642090304828237c11ba0d2f04cf8260c134209e10294814bc002202f1001b8159415a607dd03e18227c16220495024d8128c0942081f040681e1c148a000d001c821ac03f605e30729821a415120014801bc267c130609a104f0818140c0205e102728299412a6001504ce81ed40fa20da901fd82c72002b099f04d081f740f8603b106d482c72002309a1029780a2404c20b210482800440aca07c3024a8126c0942081f040681e1c19ca059300fd8392a00230289013082c841206090504cf8260c134209e10302818040bc204e505328254c00260011070c834340f86086902b18128c0441001180e6800420027087104ce80532002309e100b2838c4058a02c90788829841561000186a48278400ce094d04a782514002208530443827cc12f20e1f044483a5c006e001304d78022406ca0301017b80be40606000104c88263c0fc6024901188015412e209730297814ac19e2054502a4813d410ee060501538274c01ca087f01628087c03e60015043681794032e078d06678341403d6005d04124005610fe021f04e9821dc12e207a7039a821140ed208a104a78253413c2016303fe805c40bca0203026980d4c069e0307018b809c403a20a5b0004800540b5d017182f982d7c0ade044a80b1c21dc0f4e0735042281da411420ba9013a806540616030d018b80d3c104a01d100a080e7c0f1a00050070c0024162d00558429827cc12f209e104d7826440fc6088700d080d7a00030d49003380044006e0013004480c0c05fe02fd017d80bc406ca085304f9825e413c209af045f8221c129e094d070f83a5c111207a7042281da4128a08a1035681acc10c20251012780634045e0247036981a0c0fc606c504c68015412e209730297814ac14220483027d81a940316000104368385c037600e104e9817c40bd209c501ad821fc09520273013c80b1409da057705d48131402e203070412832ec1576002d00b1807a40ebe01eb00e1816bc0327058700df40386135e098d02bc815cc0a760a1d013c8182c0c42070b05af8101c083e04ec8000c25c413c209af04c68221c129e094d070f83a5c111207a7042281da402d6016f03578066c044a000103fe806ec1d9205e304fd8134c0996087f041280b14005a034f01a9809c40326030700f4807ac157601c300df40006044a07a7039a821140ed208a104f0809d4119200e102f28178c0346087f00ab80b14032a0ba901a782094061a030700a080e7c075a0a5b058981e34115a08f90000807dc0079019b8508825cc0d560971033d82784135e098d04438253c129a0e1f074b81bb411120b8f0374822840d3206c3037181b340d9e06eb036c81a8c0d96060502e48163c0b02058b02c681aec0d7206dd0335816bc168a066d00dd809d401c206d5010c8066c0d7e087f035b80eac07420d1f076e81a54104a067304e280b24143e063b0086804ec095206df03058290c1a22069f034e813b419d6068d033e827ac16be0691034081a240cbd01bb84c6805440ff900e184a78253404ea035b01d480e9c10fe082501628065200ab085304bc827cc110e094504f081a4c06be09750297814ac14220a23077583a340906060b03fe82094198e02c70086804ec01fe0025043f803841cf5001384438253c129a085304f98387c1d2e088904bc827841196099f04b5825b412de099304ca8265c0d26052f029581ff410da0275000980d8419e204f501b280c0405ee02f9043b81c14054e01fb002a817640c0a022500dd812dc0dea07e280ddc13b416660143000780d4400c7031700e8401560ffa09f304438253c129a070303984004e132a07fd04cb821b404ea085304f9825e412de052f0295828441326096d04b58267c110e094f04a68387c1d2e088904a28278410c2048301288093c0fc6001305c680d9400aa087f010c8116a00ab027504f08366c138a05d3035a808940c09003780088221c1a92006704a78253410a609f3070f83a5c12f209e10031826bc01120365017b80154132207e3001b825c4034309750297814ac0a8a04f102a48288c1dd60e8d03028182c0ffa082501fa80b1c0a02086d02bb817c4033d00378429827cc12f209e104d7826440fc6068504c780c0c05f202f501b280cf4117e06d104438253c129a0e1f074b81bb411120b8f037481e9c0e6a084503b48251411420699036181b8c0d9a06ad036781bac0db206a3033d80d7c12e606ab0297814ac19e2054502a5813c40a9204f5035e821dc0d5e06b10363818140bfe06a501538274c006d) (ReplayFast.packedGroup 3 0x72c13cc0a5201bf04eb808940386019700724070e133e098304f080ec40c2a0b37021381394096e05ff00e0c172c138900e582798240c120a099f04d081f9c149600e5011d808fc0bb2054e80dfc268409e6052904cf827840c0a060102e78176409ca00e501d881854084d00e583d981f7c093604a101fd81f4c0ef20b27000580e6a00230d2f04d082c84051208dd046f8241404c2005d00088267415ae07b502798125409420d0d0033c1fb40ef60a4503fd400461a5e0289013080174006e026505908240c120a08df046e8260c134209e103fb81f0c0fba0ad304cc81254093604a3025080f0c09e60067040f820340f0e0b27029480044148a000d01fb80bc410d6))
def a9 : List (Nat × Nat) := [(0,0x1fc0f807803601840c105c02c00fe0680300140090040), (8,0x2e00f807803841b00d006683241840c105c82c011e08604001fc0e206c03401800a0048), (9,0x5c01f80f8078023c0fe07c03881a00a004e), (10,0x3f81f00f006c03401980c206082c011e08604001fc0e20680300140090040), (27,0x49823c09c02e), (42,0xc8047813809002e), (46,0xf804781e009c02e), (49,0x2a80d403e81ec0e806d02c0154088014), (51,0x3e01ac0b6057026010007903400b8040008), (68,0xbc05802b414808c03881b409a02c), (112,0x2d015408403a011007803801900a8048014006), (114,0x5c01fc0f807803841b00d006703341920c105c82c012408f044021810a08003f81c40da068030014009e04802000c4058028), (177,0x8003b01820bc05802bc15a0a0047823008002c), (178,0x1980ac03e81c40da02c), (184,0x1f80cc05601c40da02c), (201,0x2a40d506282540e405a02a014c084012), (203,0x3f81fa0e106f83601a00ce06082c012408f04301800bc040), (205,0xe106f81fc0be056), (208,0x70837c0fe05f), (221,0x3c01b40c105c02c015a0a6050024811c08d04501c008002e), (223,0x7c03c01c20de06c034019a0c906082e416009204782140da0680300120058028), (224,0x70837419a0ba04f027012408a), (225,0x7c03c01c20d806803341920c105c82c015a09e049023c10a06d034018009002c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78501638164c148a0365042f8347c0bd20e4f0302815e4081209288281c352400be000100088020c0842050101408241411be08dd04bc82784135e094d04a280e9408be098d06978253c0a0606570544835f40972060102ff813ac044a09d902e682d7c138a07ff03fc81fb40f6a04c901638126c069e07eb01b283cea0a07097904f08020c084209af04a682514074a045f04c6834bc1142094f02818141c0a5e052b0508814fc047607f5043181f041dd60495024d8128c094203df040e8202c0f0a02c702c982914004e036501788217c1c9e003b068f817a4081201fb0302827140b92085c829fc2784135e098d0697825141142094f04a680534111a07cd076181254094203df070b83cdc1052079102288291408120883068f827120a07097904f08020c084209af04a682514074a045f04c6834bc1142094f0281808ec0fea086303e081254093604a101ef820741016078501638164c148a0365042f8393c0a1a0d1f0204814ac138a020302f18138c0c01050384a6825140106097904f081084135e03a5022f834bc029a088d03e681254094203df041481e44151a0a450441814340a5e052b076183cdc0405050184bc82784135e094d04a280e9408be098d06978253c050a0a550132813f40cae0a89065f812e40c0205ff0275827640b9a0b5f04e281fdc0fea07f904f58141c085a052f050d829a209fb097904f0826bc131a094f04a6811a40a0e057302f781794138a0cdf00a681386047607f48234c21c408cf023b042d4117e117e09e101ba81f6c139a023b02ff8195c0fcd03a584bc82784135e0903011e8090408be031701d28141c0a7e052e822fc295412f20d2f04f081fd410b6086502838195c0a5e052b02ff828441dd605dd04b8819e20843097906978253c129a09e104cf825ac12de09950549814ac0ffe0a55046e8237c120a090303da81f44092a04a101fd81fb40ef60a4503fd839fc1ca60427065f808fc0299008384bc834bc128a094f04a6827841642008301448236411ba08df04828240c135e0261013280e64155a098f03d981f440fba03df01fac112c0a0e0d4481ccc25e413c209af04a282284129e039901ed81254094203f50283812640a56057301fb817bc158203b505a28333a07eb03db02508125412f2094503fb8216c10de081f03c380f7c148a0a8d022582acc1c8a0f370534814ba07b7097904f0826bc131a094f04a681ed40f860cdf028380efe0ae603a182f782ad20733094504a68278406ea07b303e88273407be05ff0072c138c08950011802f83524002209ab04f8827bc13e6084b04268215414ea026101b580a140512090504818090c047607bf03ec834ac10ad0011802f8352413c20011007280dac0e7607ad03b7821541ca20cef0082826bc10c6098903f280e16120602d1812082c8201cb001100008017c1a9209e106978039410aa072f03ae81e8414ea07f301ad82a4405060a55013282134070a084b018b8262c10ae09af00ce808fc05a208b3066082554164607d9042781e0c084e046503df80a9c023e01fb026f8129c19b20af881c2c1d740e5e09e1011d8090410ae07d9032b812e40c0205ff0275817941d45035b84828240c0f7e07d904bd8070e131209ae8072c017c1a5e001100008352413c200e500e180c5c020a0ccd072882b5c033a023f055382ab41322082304598330412fe0abf053c829ec054e011f00fd8355c120a0af9017980a14070a0265024883362038701c306a48017c000200110072834bc13c2035b072882b5c157a0ad3011d8090404860ccd05538195c15120a57025c835f40c020abf0275829dc0be205e902698043c058e0adb00f980ba406ca02f1017980c0c069e025d014080d8412a60cd104d8826cc136a09b703a381d64070a09a701cf80e6414f5039f824d8128415720e27053c40e66157e0e51056d807cc14ee010f01cf829e4094e03990458839340121039f86b482b6c15a6049d054382ae4004a0a6700f582bfc1b9d0399855f8394415b601f3053b8043c14f204a707138009408da01ef06968189c1b0a01c7028140e16135e08b30660825fc094e0a7b05428024206c3098104c2810a206b70d2f04f08251c1292097d04d78261c1312036103e881f6c0fba023b03f38195c06b5036184a48251c1a5e09e100a9809040cae07f5042d80d6e0c02027f82f78179416be027b857b813aa03870d49002f80004002200e506978278414aa08dd046f8234c120a090300e18041414f60aa704bf82ada020b097d00824070e04c209e100e18394415ae0abd053d82a9c04760495024d81284199a0a77055c829e40cae0a89025c80b1c148a0601055f813ac1e76019b026982e720387026104f0825f4135e098904ae81f940fb607b30297808ec092a049b025081f9c0faa0779032b82a24077e0a45030080bfc0fc2019b02b3829b201cb09e1059080a2411ba08df04828240c04c2026500728394415a60a7b024c8125409420adb053b8291414f100e584be826bc1312095d03f281ecc0fba0d0d024a812840fc207d5052281de20023005f06a4827841306099f000880dac0cb2036903b7818040bfe088d04eb817340bba05d7057b8271410c604eb04f582d7c0ffe08ff0590832fc04820015821481f920023099f00008017c1a920d2f000a80c5c00220857042a829d400aa019d0130829540fb20289046e8237c120a0615011d81efc16760495024d8128c0942084f040481e0c04f60df28008c3524002a0317002f834bc133e098304d080004002200e5001b8004c033a0af1011d808fc12a604f302978154c0aba07f703ee82664038500e586a48017c00020015000880c5c14aa00e5046e8237c120a090304a481dbc0e96074f03b881254093604a30250829dc04fe0ab8818bc27840cae031382eb817fa04ff0a7904118164c157e027b81788002c037f01fb001c4039600be0a5504818241404c20d490000800540022098300f4806fc0ae200e480f4c394412a60a47052c4039614aa090304828268401c9) (ReplayFast.packedGroup 3 0x8384bc8020c084209af01d280e64062e0aad03f381f4408be0285052a809940fba05038283815dc0a03054502974117e0fca0979046e8237c120a07b3024a8126c094604a103ea81f4c0ef20593052280bc40fc2050d0678833dc0fbe002700fd800ea07330d49002f8004400020083021080e9412f209e104d7834bc128a094f04a68117c131a0501046e8237c120a050301cc8195c197e04b90300817fc09d609d902e682d7c138a07f703da827ac0a0e042d01fd814aa07330d2f00418108412f209e104d7822fc074a039904a68251408be098d04508253c08d205070297814ac14220a1d029f8182c04760495024d8128407ee07f50431820741016))
def a10 : List (Nat × Nat) := [(8,0x3f81f00f006c03081820b004301fc0e20680300140090040), (10,0x7c03b01780b005502300f002c), (65,0x5c01fc0f807803841b00d006483081820b9058028010e08003f81c40d0060028012008002e), (114,0x10107703041720b0057829811c02e), (130,0x34019a0c9058028011c085), (223,0x11804c01e40aa0380100064028008), (225,0x3401600ad0500238110085), (244,0x5c01f00f0061030412408a043021010007103701a00a002c), (317,0x4001fa0da06082f81600a004f0248114040), (319,0x10007e83841be0cf06082c015e0a004e0248114040), (360,0x17007801fc0e2068028013406002d), (393,0x8003f41c20d80680334140060), (395,0x3f41c20d80680334182060), (429,0xd006402c014008e04281c4090031), (432,0x1d80bc05802b411602c), (450,0xb803c00fe071034014009a02d), (463,0x11806082e4152086042015c0aa037), (464,0x3841be0cf05d027012408a), (479,0x3b81c20d0067831817409c049023811404e), (493,0xee07083401920c105802b415008e043813805c028), (506,0x1dc0d006783241820b005782b014c09c049023811a08a043821009c02e), (563,0x19c0cc03e81c40da04e), (564,0x1f80ce06601c40da04e), (624,0x1980ae03e81c40da02e), (638,0x17007e03e01e00ee07083401980c906082c015a08e04381fc0e206d034014009c02e), (640,0xd806803341960c90630234110048), (641,0x7703601a00cf066832411c08d044021c09c048)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39504128204403020593017f8069a06fb0a0105068156402de053c8047c1f8c117a085304f9813cc0a5e0529051082224113e088703d381cd4108a076904f08176c0b9e0395043b81f240c160d91015382404023a0335048c82c9c1022037d06e08124c1bea08b1017982bb401250083800882b540e6e076b03d48214c19de0d4904f98221c000209e104308023c131203b104d7813940106065705448152c1afa060102ff813ac10ee086d0412827d413ae056502ee80b1c138a052f0410827ac09fe02fd0217822f419b50083839b81dac10a609f303d4833bc13c20ad504c4826bc09ca03b104308221c111203370041821b4133a053f03fe80e5411f607c9017480474066608108272c278409ca04b70254818040bfe09f504eb82712066f0989021381c04163900838429827cc0e6e076b03d4833bc13c20ad504c4826bc119603b1004181604072a0337048081f220b0308890429827cc0e6e076b03d4833bc13c20ad504c4826bc119603b104308221c041a02050302817fc10ee09d70272813e4167a01cd059580ddc0a5e0a21040880e2c0352051b01548178c1bf209c50507818cc08120a09030d810c2066f088904438214c072a07c9008e80ccc10220dc1024980cda066707c904448221c0552012b002180ccc067a00910730822c414fa087e8047c004410c20ad5039b81dac0f52085306778352413e6088703d381cd4108a000104f081f8c117a008f032b82a3c1512060102ff821dc13ea05dd02a5821b40bde05e902f882bdc138a087f02758131c058a01f3026481ff410420365017e80c0c1752034f066d8061c127209170139813fc028e052f02848156c1682056f865e805d20a97085304f9827840cae05ff02ee8180413ea0ad5039b81dac0f520cef01128152c135e095d0294814bc1442056700d48146c0bd60d5504e28124416be04c9041281ff4058e0bba82a5c27840cae060102b88065a0673022500ca4023e002207e3043082b540e6e076b03d48214c19de0d4904f98221c000209e104448023c10da0413047d824040ffa07c904ce8126c1b52039504d782044041a020504ac8257406710413844481f8c10a609f30443827840a9609af04ac825740a52052f06868288410fe0413044380b14111207e3045e8227c0f4e0735042281da40f92060b008e824640ad6081106e081274092608b106e4807dc104a02f1017982d241ad2002500498234411f20b61069680064054e0aec82b5c049c00860e3102b1c0bd40165054b844481f8c117a085304f98221c13c2053f01ca81f2405d203350408414fe10a609f30106808140c0a087702b2813e40a5d02e983e48267c11120887042983704092605b106738209410ee0b5d05b14023e0022088903f18218415aa073703b581ea410a60cef06a4827cc110e000104f081bac0d46008f04d78256412ba02e9048081f240827049b06d480e541022020d010280ce605520e07043b40ba60022085306a4827cc0e6e076b03d4833bc15aa09e104d7825740a5e01a902948288412b20987044481f8c117a0887000080ba4044a0567028d816840bc6033901bf81ff416be020301fb81f241b0a041302cf821dc040a033504088124c170e08248209c22240fc608bd04f0808340bee03350275811dc1021037f813a82df20673085304f9825740a52095904448221c13c20339017f829f4023e0d57043b80dfc09360d588174c2884111207e3045e82b54110e07a904f0818140c02020d027180e540f92011d019a820441b8204930412800cc0ffa0b870225815ac040500338163822c411920b6501798042415c202e9001983442072b088902a58221a011f088905c781ba40fc60685043081acc0da206ed056a81cdc0ed607a90429833bc13e608870361827840dc606cd035681b3c0db208cb004181adc082608dd046f823ec12020687033e81f24092a049b0251812841b520695041281a4410220697033981e34058e0593009380aa4148a06df019e80bfc0d3606db035f821fc0256020d010281b1c0c0a05ff035d821dc044a04e3027c82cf40d9206a10353814bc1c0e03f701fd806a40b420df902d3837fc072a067b033b81aa4034e06b90319819bc04ee066900b7828f40dae06af00474104e0e6e076b03d48214c19de0ad503f18020c133e08cb044482184117a09f30443827840a7e020d0102818140bfe08770272813e4167a01cd029782884102201a9028d8049c055205e302d0837e40b360d850507818cc07160495051e828ec104a09d702718271414de059301bb8104c15f9053f844481f8c110e053f03e48152e092a049b0412820440b260545819e804aa0a7f099f04658222410c207e3045e8221c10a60335040883704092605b1019bc339c104a0877058582d8a066b012b00938010c0567033500594020e11120861045e8214c13e6088704f0815c40ada060502978083409f204ff043b80614066e02fd009582084102202c702498209200230001002f8352413c2001104a68253c010609f104f7827cc1096084d042a8098406d602850144834bc11ba08df04828240c0486023b03f981efc0fb20857024a8126c094204b9032b8206c10120783027580b1c148a04d304288118416be05dd05ad81934044a02b301a780d941ba9046182f18117e0b9a0b5a8041c0044128a094d06a4827840106036b032c80da410aa060102ff8223412f205cd02ee817440bae00f102868141c12de08810437826bc04320421845f80dd40be603a5825c80e6613b204ea8041c0044129e094d00008017c1a9209e106978020c10aa07f304ca80e64074a084b018b8215c033a023f03ec82644135e0cc104b3825a412ee078303df8047c120a0a91052a80994109a02b70225819e4094e04df02ec82ccc08c2046481d2c27840482023b03ec8215c0cae04b90732817fa07330d2f03f982654129e094d04f082c840512090504818098404ca07bf03ec8213412ee03df04d78112c131a04e305af817940c010083802f834bc0022000106a4827840105) (ReplayFast.packedGroup 2 0x89f044381e9c0e6a084503b4827840bb605cf01ca821dc0f92060b06c880a9c1202011d048c82c9c0666081106e0812740926039304588355c03f6082500aa80cf405e20039003a80cc411ee053f847c82c52011f085304f981cdc0ed607a90677813cc0a5e01a903f1814a4062e088904c58221c13c2008f01bec18140bc6037d0681812540936))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7a9067782b5409e6052f0294828841196098b018b815b40352051b0047805540a9e058782aa81606145a055985068186202ab085304f982b5409e6052f0294828841112) (ReplayFast.packedGroup 0 0x58d81ca8154c0b170a0d03054023e0fc6085304f981cdc0ed6))))
def a11 : List (Nat × Nat) := [(8,0x1fc0f807803601840c105801fc0e20680300140090040), (25,0x7c02d815008003f81e40d005002780e006e03001780a403200c), (65,0xfe07c03c01b00cc061030416008604001fc0d80680300140090040), (71,0x7c03c01c20d806683081820b9056023c10c08003f81c00d8068030014009e048), (170,0x1f80f807803841ba0d806b83341820b9044021810007f03801b00d004f026012005a00e), (345,0xbe82b00d803c01800b404800c), (372,0x1f80f807803601a00cf06082e416a0a8050023c11008504001fc0e006c034014009002d), (409,0x3f01f00f006c03041500a0044021410007f03801b00d005c01c00d406002d), (410,0x7e02b010007d03c81b00b803501800b405200c), (411,0x3f01e00d806803301920bc05802b414808804281b009002c), (412,0x17e07f037c10007f03b013c06e02f), (446,0x3f01f00f007483841b80d806b834019c0cd06483101840c105c828011808a04402000fe07d03c81c00d8068030014009e04d024011805a00e), (447,0xa703380fe05e028013c08c02f), (458,0xfc07c03c01820b905482000fe07003601a00b802d), (460,0x80037c1820bc058028013e040), (466,0x10007e837c1820b0056828013e040), (521,0x1f80f807803841b00cf06082e41600ac044021410007f03801b00d00600280134090030), (528,0x10007f03f41be0da06b03381980c1058028013808d04502100bc040), (559,0x4001fa0e106f036c1b0060), (560,0x4001fa0e106d83601ae060), (626,0x3841b00d006082f41720ad049023c114060), (671,0x3f81f40f6066032010804402100f006402400a), (674,0x17907e02000fa079036017006a02d), (677,0x3f81fa0f007083601840c105c82c010c08003f81e40e0060028013c090040), (684,0x3f01e00ed07503a415806c), (689,0xbc82b00d803c01800b404800c), (693,0x1f00b905601fc0fa07903b01b00d003501800b405200c), (695,0x3280e406a03301900b404e025810804400a), (704,0x3f01e00ed074832c15806c), (707,0x7e03c01da0e906e034019a0c405602300d804c), (709,0x3e01e00ed0748398150068), (710,0x7e03e01e00e9073034019a0ca062030417208c04001fc0e006c034017009802d)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10f010681814044a016f024a8126c104a081101638164c06ca019480b7c1f8c132a07fd047d8265c10da0887074b822240f92011d00b782044093a049303c6800cc1049016f83f1826540ffa08fb04cb821b404ea088700938010c0ad600b3016380bd4035e00bf04d682092021f07e30430822f4110e0e97044480e54030a07c9017e8063c066a05fb04084020e0022073703b581ea410a60cef06a4827cc110e000104f081bac15aa0083066180d9c05be0e970300817fc13ea05dd00b7832fc021e098901d8835f40972043104d78209409d609eb04eb835ba021f0cbf0429827cc13c205ff02eb821841512087702ee8180413ea0a8f036f82b540e6e076b03d4833bc110e068503f1822f40466024d00c5826bc12b6095904ae819dc0cd601d902f7817a415ee087f02758340403e60aa104128194c036a010f01588126c094202eb040881e3407ff02f107134076610a609f3039b81dac0f520cef0297814a4144206a70369827840bfe05d7035982a2410ee06bd054781b140bba060104fa81b9c0dde0887036181b8c0d9a06ad036781b640d4606b70436806a4044a06a9028d81b241aaa05eb02d4816840b4e0491026f82d7c154209c5035f81ae40cde0695041281a740d1207fd03728194c036a09e90264827ac021e027501588126c094203ff01fb81a340d3e0681034b81b540db606910339819f40cf6066480c5c218410ee0ad5044f8214c13e6088703b581cdc0f4e0735042281da413c209d7057b8271409d60d01026382a841b2e082503fe8194c0ae2056502f48157c021e02b10297821fc09fe01f3017580c0405fa01d900c5806dc03720175064b832f400f6025180af8246c0869016f80088352410a609f304f08221c01060cc302ff83a5c0bae086102ee8180413ea02df056a81cdc0ed607a906778000402de098901d8812e4135e04eb04eb80944138a08bd0386405be00220d490429827cc13c2088700418330c0bfe0e9702eb821841512087702ee8180413ea02df036f80d9c0dce06ef056a81cdc0ed607a90677800040dc606ad036781bac0d0a07e3045e80944135e095b04ac825740cee066b0353814a40a5e0a2100b7821b40bde05e9057b821fc09d60d01055082094036a049b0250820440f1a03fb871380f8605e20efe80dac14bc0a520a2103058361403630a0d0329405be10c208bd036881acc13e609e1054481af4151e06c503b581cdc0d8606cd036c81a8c0352022502b381aa40a3606c9035b835540bd605a902d08169c092204df05af82a84138a06bf035c819bc0d2a0825034e81a240ffa06e504f48132413d6010f013a8232411f6037f034681a7c0d020697036a806d40362018706e58032c02de067d03e4801fc0d5e049b0250819ec0d22067303334094610a609f304f0817fc0bae08610544821dc0bba060104fa82a3c15aa088703b581cdc13ae0af70275834041b2e082502b2817a4021e052f043f813fc03e60185017e8373405d607c9015780556093608108041c004415aa0d490429827cc0ed6073700008278401060155018b8041413160889012881f8c07620393830a80ba609ca04268128c214c13e6073703b581ea419de0ad50279814bc0a520a2104c582784049e0249012980f84017a055302a7821dc0aba05db0436806a40a360251024d8128407f6081105938005c030102518443821dc054e085302798227c0f4e0735042281da40f920d91048080474164e025106e08124c07260d5700fd82094060202f300e8835a41269025183e482404110e02a704088010c002e0add0596822c405f20a7c80aac020c00220ad5039b81dac0f52085306778352413e6088700008278410c2015504c480ec4135e04e500bf822240cae0cbf02a5818040bfe04eb0218821b413ea05ef02ee82d5a02ff025101278109a02ab001104308020c15aa073703b581ea410a60cef06a4827cc110e07a704228000413c207e305658093c117a02330126822240cae0a8f05448152c0c0205ff043b821b413ea05ef02f4817c40bba0af7043f827141a0204eb0162807cc11d204c70264820941542082103fe8194c06ca02f1018080bf4175202b101a7809cc011e04ff06c28126c094202e88047c062c03b2091704a083b1201070011056a81cdc0ed607a90429833bc1a9209f304438000413c206a3004180c5c020a098b0279822240a52052f05108023c076204e500aa821b41a1a0565043f818140bb605cf043b838bc067a02f100bf8109c0c22060b0199c1254093604a1041280ba610220e2703c6405fe1112088701ca804ac05d2081080aac1cdc0ed6085304f98278415aa01050047813940d3a07a9067780ec4164e06770279814bc0a520a21018b82224171e06a7046581ba4131606d103768221c0d8606e3036681ab40d9e06eb036c815b4035206b703548146c02aa06830213810bc0c220d03024a8126c094604a101ff80fdc0d2a08250348820440d2e067303c6819f40cf602c701548164c001a06df036d80d94060202ff03348069c02fe06b100c081b1c0c0a05ff04eb808940b5205a102f18169c067204e301bb81b240d7e06b9033781a1c0d42040d0204810ec0cfe09c5036b80e2c0d7a0665006dc1a3401b6068a80c0c17640b9e039a80bfc232c15aa076b039b8153402fe018103028275c0bc60377020482714071601bd043b4055613c2085304f982b54020a073703b581ea419de04f30297815b40a520a2100d48146c011e08cb04c580c5c066601550302817fc0a9e055504eb8178c09c60611020e8183c06ee0d03029e80fdc0e2a044f01bec09dc0c4503338429827cc0e6e076b03d4833bc09e6052f00d4814a41442031704448262c110e09e1038b80df41112089f044381e9c0e6a084503b4827840bb605cf01ca821dc0f92060b0153824041232033304088370411620d5700fd82bb415f1008f8429827cc0e6e076b03d4833bc15aa04f30297814a41442098b04f080414062e07e30047821b4133a056502ae81ff40c0a08fb02ed8104c0b19) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x37280c5c20940f9208870429821b4044a003302f981ff40a1a052f029582844168e0202808cc1f8c120208bd044383a5c11120127019a8010c0ad60205005980b1c10ee02f500d7802fc104a011904d64043e0fc60861045e8221c1d2e088904a281cdc0ed607a90429833bc13e609e104b782654132e052f029581ff410da0a11047d8120c09f6) (ReplayFast.packedGroup 0 0x317018b0283817a40a5e052b043f82844004a060b01da8063e1446))))
def a12 : List (Nat × Nat) := [(65,0x1fc0f807803601840c105802180fe0680300140090040), (71,0x1540a603e81a80cc03e01ec0e806a03301900b805802a814009a04402100e804400c), (109,0x6cc06e035), (135,0xfe07e03e01e00e106c03301840c105c82c015808f04381fc0e006c03401800a0048), (140,0x7e03e01e00e106c03041720b0056021c0fe07003601a00c0050026812006a029), (170,0x1e00c105c82a40e0034), (183,0x1f80f807803841b00c105c82b015008f04381fc0e006c034014009000c), (191,0x5e02c015a0a404601f40da04d), (192,0x70837419a0b404c0254124014), (197,0x3f81f00f0070837c1b40d8068032417c0b605802a013c098049023811008704001fc0e006802801200700370180064018006), (199,0x74839c18c096047022010e006), (216,0x8003f41f40f4074839417807c), (218,0x4001fa0fa07c03c01b00d006483101780a804401f00d0048), (296,0x17903f81d80d006702b80bc04c007), (372,0x3b01c20d806803041720b0056829012408f04602280c002c), (409,0x8c03c01820b905481c00ae055), (446,0x7f03c01de0ea07303380fe04f), (457,0x7083601a00cd06082e41600ad052024811e08c04501b40c002c), (496,0x8c83e00f2076034015406a019), (509,0x1f009803c81d80d005702a80dc06a019), (511,0x5e413005702a80dc06a019)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb21047f8241412060aeb00018100408060a290041809840ada028901b5835fa01070983001b8254c0786001183e8826740fb9000385908241411fe07cb03da80dac133a0aaf0144400061a9209e10000800440f520853039b81dac13e60cef00418251400060657054480c5c0c0205ff04fa81774006a097304b7825d4135e0543045f80e9406e90035839b81dac0f5208530677814bc02f6052a8001c22840e6e076b03d48214c19de09f30443822241d2e0035007681254093604a30250820941022078d02c980d9405e203030218814bc0a56060701fb8107406e60b450001833c410ee000b00fd834b2000709f3039b81dac0f520cef04f0826bc117e078d041280c0c086208a101b982d14142202f101b282224055202c7074b82514187e07a7039a821140ed20861024180634049e022f0123813ec0fc6098d00d781ff4072a0f3702288102c08120c39044d807541c2e061f04e28239c1a3e087f00fb8388c000e00030623804dc1892030b06b3407560ffa02030436406be05f602f1019e804ec01fe0101003e8036414b600070456800fc18e208f7047c8039e01ce035c8076c00d4110e0e970444825141142073703b581ea410a60cef04f9827840f92011d00d7826bc01da08250163807540a5e052b05088182c14460a1d01b980cd410ee048304108152405f605ff027181034089e0f26819ac221c104a02c703e4804741d2e088904a28278408f501d584f982784135e0887074b82224128a0973019a807540f1a07e3024e82a1c017a081104e38164c00860191017c80e1e070e0b2c8076c221c0f92011d074b82224114207a7039a8214c108a076902498125c02de081103c6814bc0a5602a90458828440c160e8d079a8246c06e6087f01d6807dc1b92033d017880bcc1e060d2d001d821dc000608df047b833c4012208610491803b4031a035d858a80cb2035f088703e480474128a08cb04b782654132e07fd0436823f404ea01af041280b1c0276006b006580d7405ee031181aa80836062202ec80d7c214c13e6052f029582844133e07c9008e81dac0e6e07a902498125c1022078d0154822c4174a010f0430833c410ee023301c981f8a021f099f03b581cdc049e07e30272805fa006b0887074b82224128a08a1039b81dac0f5208530677827cc13c2010f001a81254093604a10412820440f1a02c702c980d9405fa03030218814bc0a560a11030380fdc083a09af055b80dcc117e0861024182d1409f601850106818140bfe09d3027180ed40bd20d9b00d741076110e08250163825ac132a0997020e81ff410da0195010c83a1c10fd01678742816da006b010f044383a5c0e6e076b03d48214c19de09e103e4800d4104a02c700b382ab41196096f04ca8265c19e207fd0436821dc11fa013b0035809d4104204c9817b8032a02cf0887001a82094058e07c9008e8043c1d2e088904a2822840e6e076b03d48214c19de09f304f08059c03aa052f0295828440906060b05118287406e6047b81ca8113c0f1a0ccf053883444102202fb02c94113e1162043b85a280df2072b0e3903fe40df616ca01e380848344203ab09f304f0826bc131a0887016383a5c111209450286814440a0e097304ba80cd410fe086d03c680864093a0a8704088164c06ca019503fe806441e6e045102258102c06f90191840882f2c10ed016784a281cdc0ed607a90429833bc13e608cb04b782654132e052f029581ff410da0a11047e804ec00d6027502418032c09f6035d00c88059c03290035844381f24023a010f074b822241142073703b581ea410a60cef04f981e9c0e6a084503b48278409260497040881e34055208b1001a82ab412d6096f04ca8265c0a5e0cf103fe821b409ea0877047e809d41b7e000b00fd82be405e20301017980bfc1a5a01d5001c801ac14ce08f70646800bc03c60eb6801ac1f24092e078d04588221c11120493040880aa4023a010f074b825141142073703b581ea410a60cef04f981e9c0e6a084503b48278410c2003504d7822fc02de052f0295828440906060b079a83a3409f6091b043f80dcc058a01f706e4800a408f60365017880bf41a5a003b00c480614000e0003046f823dc1226020d064882be4162e0605004380c341d71016f824b81e34092208870286814440a26050704ba821fc10da021906e480bfc06fe07fd015b8114404ee0d0a801ac2184092e078d024982044110e07c9008e82224128a085304f981dac0e6e07a904658267c12de09950272814bc0a5607fd0508823f4006a0ba5058e400d6116202a900938010c172608bd056e80bcc15c2003505244043e110e0e970444822840e6e076b03d48214c19de09f304f081f8c021e016f024a8126c094604a101ca820941022078d02ed80b1c0b26060501b280bc40606041d0218814ac19e203f7043b80dcc001601fb021ac009c1a5904318163814340a260507043f821b4043201f705e341076132a09970209c1ff405bf03390436405be0fc60887074b8222410a609f304f081f241202011d00b7826bc117e02df041280b1c0ad60811024e81e34116203350297814ac19e204f102a4821dc0c1605ff0153807ec14460a1d027182be400d6040d822581ff2066b08870163814340a260507043f821b4043201f706e48009416f502df83f181f2412020493024b820440f1a01270021822c415d1016f844381f24023a07e304808222410a608cb04b782654132e016f067881ff410da08d5043b809d4054e023304128093602760b908119c1f2412020493024b820440f1a01d980938010c0233000b056e4043e0fc60887074b82224128a08a1039b81dac0f5208530677827cc13c20861045e8043c135e037504dc826f4139a060502ff8138c02320495024d81284104a081103c680b1c0b26036500d78141c0bd2052b043f80fdc004a0d3280d7c214c10da0225019c817cc0ffa050d01ef8062e0406052a808cc1f8c117a0887074b8228410a609f303b581f241202011d008c82044093a049303c68062c1049) (ReplayFast.packedGroup 3 0x271c100408060a29028d8056c0dfa03c3056d4102e0816017a823dc2684134a0625072840e960b7e05210076814741a5e0335020582954120a07cb02e1814740b7e05210076834bc066a040b052a824140eee07c7046f82374074a041d852281ee20817099f04c18269413c200370009808ec047e054f02a9817f40b9605d902ae80fde1b2e04e881d2c16fc0a4200ed019a834bc0a3a05c304cf82684134a0395052a815b411ba08df04828380c0e9607b503e381ddc14520a2705a98132c149a0a45024340e56133e098304d282784006e0013011d808fc0a9e05fd02e58176407270adf027440cd61a5e017b052a808be120a07cd00d7c08ec0f81017b8009811a40476099d03fa403b61342))
def a13 : List (Nat × Nat) := [(0,0xfe07c03c01b00c206082c00fe0680300140090040), (1,0x2e00f807802a011e07f03881b00d0050), (8,0xac047813805c02c), (26,0x1e00d806a03401980c606102100e0048), (65,0xc2054829414408f043013805c02c), (115,0x2f80fc04001fc0fa07403301900b804201a80cc04a02200f007002400a), (118,0xb803e01e00e806b031c1840b8058023c10c07f03881b00d0050), (135,0x1e00e106c03401820b9058029011e07d03801b40c004d), (140,0xb405401d00d005501e00e006a0300148090032008), (179,0x7f03e01ee0e606f03601ae0c605b02580ec056), (183,0xfe07c03c01920c706082e416e0b0047021c10007f03801a00a0029), (189,0x17007e03e01e00cc04781fc0e206d034014009c02e), (197,0xfe07803601a00ce064831817c0b0057829811c08803f813c09002e), (200,0x3c01a80b404e0254108070), (215,0x1980a803e81c40da028), (234,0x3f81e00e906702f81600a604701fc0e002e), (236,0xb405401f40e806802a80e006a03001680a4032008), (241,0x12905b01fc0ec03801b80bc052016), (262,0x2f00f804001f40f607903b01b40d0038), (279,0x1f80cc05401c40da031), (281,0xf006082e416e0a803e81d00e006802a80e005a008), (294,0x5702a00fe06e03400e006e03001780a401c008), (367,0x5f81fc0f006f833810007f03b01c006e02f), (392,0x2fc17807f03e010007f03e81e40ec06e03681a007c038), (410,0x17007e03e01e00cc054023c10007f03881b40d0050), (430,0xbe03f010007f03e81d00cc06402e010807802200f007002400a), (446,0x2d815007f03b01a007003701780a402c008), (451,0x4d01aa0b404c82540fa07901e00d4052024), (457,0x4001b40c105c02dc1600a004e0248114040), (458,0x17007e03e01e00e106c83341880c105c02dc16008f03f81c40da068028013808002e), (466,0x17007e03e01e00e106c832418e0c206082e01600a8047821810007f03881a00a0040), (507,0x10006d03381820b80580280138092047822810c040), (517,0x17007e03e01e00e106c831c1880c105c02c011e08603f81c40da068028013808002e), (518,0x7803b817c0b005302380e002e), (521,0x5f81fc0f006f833815c08003f81d80e0037), (526,0x7c02d815009804001e40d00570140080032008), (536,0x2ac0f0064831c10e07f03c81c006e019), (538,0x8c026012e05801c00dc032014), (541,0xb6054025c10e07f03b01a007003701780a4032008), (551,0x5b02a012e08703f81d80d003801b80bc052019), (573,0x5c01f80f807803081700b0050023c10c07f03c01c40d0050), (612,0xbc82b80dc03e01800bc04c00e), (625,0xe806b033818e0c205c02c0152088043013c058028)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52301b580da40e7207ab039d82f3c0f5a076d042381dbc10aa07e504098302419de09f302e181704120609af03c7821e4164208bf0005832fc045a0241011c8218c0bae01050301836ac154209fd04ec81954171202b9050c818c40a4a04f50504830e411360e7106248311c00a608ad01ec831cc01de01118088814f6080207ca8291c27841a120a8b054a834bc0a46090303ec8170c0b7e05c1028e4148e1a5e0a7f0545827841a120183025e8195c16420a55029181cbc0eba063503f98213416be052782e6838920a470cbf053f812f413c20d09054582a540cae09f302e1816fc0b82051d012081444129a094f04a2825e4135e08bf01ba8175c0c060dab02f2821bc0fee07870434821ac101a04cb070e80ffc103d051d83e981f940fa2077903f081f7c1c3a04cb01788389c0fa9051182e0816fc0b8609f304f080c3c0a3a0105072882b5c15720a79056d81444157d051d843181fd40f0a085f042e8202c0a2304cb070e80ffc1611047b823d804141ca20ab9053c829ec1c3a0117045880cd208f707c1043181e1410be080b008d822c41b920335817982e4a061f09f304d7825f40a4e0abd0114c175c0a9d018384d28260c133e09d5018780dac0306090303ec8170c0b7e02288187c195c13c2076f03f282bdc120605cd05908180c197e024104fe8154410c5022984ea834bc030608dd046f8240c0fca07d103bc81f840996030e80c1c34bc133e098304d28195c13c20b21052a832fc006e0af702e68180c0bca09fd03ee809040aa2085a8033c278403960d2f003380cd403060857031a81fcc033a07d90114824140f7e097701ef826bc156e040704258106c04760b810226408a6033a07d9069781fcc0c6a09e1054882c8414aa0265011d821341096099104d78259c12d2067902b9812dc0bf204e680c1c072c1a5e09e104f98170c0b7e097904d7811ec06b608dd046f82414120601830446805340f22088303f380f7c148a0ec90265820a2030709f304f0825e4135e05c102df8170c0b8a08a104a7825341a5e022900c180a240476023f028882adc131e07e503e881de40fc207dd01ef8291408060ac103ea81494074e04cb0276813a408a209e702fe827140a620b8880c1c27cc13c2097904d78253c129a026500c18141c0a37057702b9827f40bf20f068114c25e4135e08a106978098405120229011d808d40a220ab703a681f5c0e42079703f281f440ef207e103ef80f7c058a0e2f010c8100c05e20303069d814840c120eeb00dc82d140ebe003d00ab83bd20a2307f503c281f6c10c6085f01ef829141d9204cb040e40d6e12f209f304508253c03960d2f01428295404ca035b00a681e4410e203df068a8141c06e6057305a2813f613a603b481adc072c14aa09f304f0825e4135e0d2f00ce80d6c156e098f03e881f7407be0507033c411ee13e609e104bc826bc0b7e05c300e5834bc08f608dd046f82414120607cb03d981ed40f8e0777052281ee409c704cb0246c0fac1d91047b84f98278412f209af02e08170c0b8a01cb01428295404ca03a5044681f34029a079104388370c023608b1028380bcc0126057301f7817e40cf209cb027340e9603960a5504f98278412f209af06978067406b60aad04c781f940fa2077903ef81f74054e0507033c80fbc0f66011b01cac22c415f1035b8590808ec0396019d01428099414aa09f30697813f40fb5033580e5834bc1342096b04b682654152607f303ff8053404c20a5502e1816fc0b8208dd046f824140ef607fb03fc81ed4058a0e2f0522808641586036503f682efc03b5006780e5834bc13c20067019a81cbc0eba0a75042b818d40fe6035b00ce82c8414aa07d9011d808fc109a09890425826bc166a095504ab8109c0a9e04b702fe82d7c09d1033580e5834bc13c209f302e1816fc048608dd046f82414120600ed0575825fc153609af019a8394414f20adb056b8254c148a09b3053b80f7409960ef1020140cd603960d2f03128256c1312040703e881de40fc203dd0187c29140fa902438590827cc050a0a55013280c3c033a023b011f8090c020a0aa7056982ab41322052702918153c0bea05728187c333412fa015304d780a7e131207e68121c0674047607db004182af201db09050481829ec0f66008384be8070a00cf09e104d282684133e047b01b5834bc00ce07f3053a8215c00aa0153013082954061e07d88033c278408f6036b06978267c13420335007680e9411ba08df04828240c05020aeb01218019c01060ccd03f3805340c2a029e8041c0dac0476023f02464019e13c2047b01b5834bc066a00ed01d28241412060243057580a0411be08dd02df8170c130609a1001b8020c03d2040707108138c072a0066827fc1fec148a07ec8246c17040b7e05c304c180fdc12a60a79056d82afc15ae09b304da80b141c5e0219052280d94069e0a7702698102e07ba048c81fbc267c130609a104d28278412920e2102a78154c0bfa05cb02ec8158407ed024384cf8268408160ccd043281f9c029a0243014f4102e133e09a1011d808fc0fb607f5014f82af2074b00ed019a8278408f6036b06978267c130609a501428295414a60037000980e9402f500ed819a803b40b8205bf02e18171413c2047b01b5834bc133e098304d082c84051208dd046f824141206026101328294c0106003700098254c08020407044f838840c120371027181dec0ff607f903e881fdc0816000f071782914133602f103f6800e4022e07eb05bc80e240bf20e5d0278c14c416d904e384ce80f740f0e086b05228207a081707fb03fc81f440fea0e2f015382c74040a033d06c340cd613c2047b01b5834bc133e09a5000180cd408160a5504828240c0f9a0a7b03d9808ec047e04f305c68153c0bb209148205c000c13c2047b01b580cd41a5e099f04c182694006e0013057880e960476023f04a9813cc0a9e05fd02e58176409d20ae704ea8271201db05bf04f0811ec06d60d2f04d0814840a3a03a500768102c14aa056d04828240c09c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3b01ab8055c000a001f058a405ee0ef607b5008f8125402f5000386978000c0512049502518098400ba017b04ce81e1c10d60b49040f405ee0ef607fb05a481fb2029b077903f081f940f660a45024a81f52002705c102df8170c0b8a09f300e5834bc13c20285052a809940026024304a78228406b6097901d281f34111a014d03c88220c10e2011d06e1822c4056e05070179820a40ae600930012817bc07de0d328009c072c14aa0b2104f9834bc13c2098304cf800dc1526001300bd8067415e2023b011f8254c09e6054f02fe8172c0bb2001100c182714095203d985c5813aa0307099f04d082d4c133607f68033c000400be0d4904f08019c0cae0a95053f82a2c1a120ae7025f812f40306) (ReplayFast.packedGroup 0 0x18383e2808d4043201a301628047c0072))))
def a14 : List (Nat × Nat) := [(1,0x17007c03c01ac0c105c826011e08003f81c40d806802c0140040008), (9,0x17007e03e01e00e106c83241840c105c82c00fe0710340140080030), (51,0x1fc0f807803081820b805801fc0e20680300140090040), (65,0x3401920b0056828011c085), (118,0xd006482c01500a004702180e2031), (136,0x1f00e805c02c014808803c00e406a019), (166,0x7c03581820b9056026010006801600a0040008), (189,0x1f00d606082e415c09804001e40d005801700a0040008), (193,0x17e0a704601fc0d406702e415009804001fc0fa07903881b80da05802b814009e04201400880400190090038014008), (276,0x7e83b01c20d0066831011804c), (335,0xfc04682140f802c), (391,0x3f41d80e106c83241600a0047023010c04c), (410,0xbc82a00d003801a80b4052008), (458,0x7c02a010007903a01a00b003801800a404c019), (492,0x4001d80c105e02ec1600ad050023008002c), (507,0x7603841b20cd06483041700b0054823c10c0850278130080028), (517,0x5f02e016e0b205782a412c036), (573,0x1f00d606a03401920c205a02c01500a004c023810c08003f81a009802d), (582,0xc105f02e016e0b005782b414008e046821c08002e), (625,0x6082e016e0b005782b414008e046821c08002e), (632,0x3b81bc0db067833418c04e), (638,0x37c1ac0b604c025c124016), (639,0x7c035816c0ae04c02000f20680170080032008), (648,0x1fa0f807603841b20c9061030417e0b4058023810c08003f81a009802e), (653,0x7703841b20d006783181820b8058028012408e046822809c040), (654,0xf806b03501820bf05a02b013008003f81a005c02c), (659,0x8003f41c20db068033c140060), (670,0x7c03a01700b005202200f0028)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9040982344172600eb800580266013200388030c1cec0f5a076f06778170410f205bf04408170c0f1e049f042381db40f56073902e2827cc197e065704f080c3c135e08bf015c835f409720aad04c48209c054604eb04318394405b60025009d8126c048202370115822841026000b07138041c03ba0d110080803fc01b20cc9003e8296c029208ad06378018401d604050216807440a4209eb021c8177c06e604d904e98180a057309f3018781cec0f5a076f0677822040f1e049f065f8195c13c207e50120808e4045a086302eb804140c060e51010f8228405720495024d8209c102602db0012804ec1c4e010700f88344401fe01eb06648144c09fa0372815cc1f940f1e049f03b781cec0cae09e103e5822c40546049306808204c097e004305c98002c01320039056e82344057200b9032a821bc13fe03ad82f782bda054707cb04588209c035b02db005fc009406f900b983c781f2c116208a1010f81f9413e609e104d7822fc093e076f042381db40e7607ab032b8124c1a020813025f8010c1726000b004c806b4017e00f9071182b741e060b83005c803dc057202a301d6824340caa037304ff811e415ee00df02f783af41549030f865f8195c13c2099f012e809040fca0d7d025c8209c09d60429009f82754088e028184f58136204bb099f04408218c0bae060302a88275c043e055f04fe817ca016305c102df8170c13e60b21065f8195c13c20d2f059280a1414aa025d01328163c149e030f06be812e409d6011d0706802c405e2097f024d82adc153609af028e82624131a04d10140816dc047603db04a7833f408cf05cd02e440f6e0bc20a76808ec195c13c204b90275827cc0e76076f03ff821bc19de04d10288402c60cae09e1025c813ac1afa05c302c78293c0b8205bf02e2827cc197e0e0d017880bcc0162036102c68134407b6011d02538119c0e8a0787067781446135e0527067e40f6e149e09f304f081d2c07b60cef00e1829ea08cf065704f0812e409d604d1065f80d841afa08b100488248c07a60465056382624131a051104a7833f40b9a060305508179408ce0b308288c22c401220d5b04a982b6c157e0cd1053b826dc0eb20e270012835a40a220d2c82c6c1d440fe2072503cc81dec0ff607f903da816340fda011f04588389c004a0d690048834b4124603d30288c002419fd00b184f0802c4048205a7008e80244116608b1056440c3e0b86058f0527817040b7e027f070680c3c05e20495024d814440ef207e103ef81f541c4e07d28288c170c0b7e05c1024a8126c0a3a09f304f0825fc135e0cbf011e809040a22044b01ef82c240bc2010502f1c16dc0f0905e1856d80e7c157d051182e1816fc0b820495024d8147413e609e104bf826bc15360657026f81444129e09450140816dc0bae098f02e4c180c0b7b0aa10327416de10be085d040e816be1c4e080a828ec1dec0ff607f903f58389c0fd9027f84f98195c13c2073b03b781f940ffe086f06778090404fe08628187c170c0b1e0a4f02e0816fc0b8a09f3032b827841c1a02f1017980c3c0f66074d03eb81c840fa2077903f081f7c0f2e072303a781f74023a0c1b0458833bc113200910049826bc17de0923060a830bc0a3a0493023b81f5409d60e2706b4801dc148a00250268823dc1a5a03b506148002415820c4d06478256c00c9051d83e88147419b204a68187c3834060602f302e18163c149e05c102df8171413e6065704f0808f40482023902d3804741ab6030f0458822bc1156078903c081c6c0e86078b03c381e1414b60aff02eb804140c060a79010f8141c1a0d05a784f98195c13c207b503e181c7c0e9607c10677809fe0bae0b4f013f8180a08330b5f027540c3e1c1a02f305278170c197e0657008e8024401260b9300528169c061e094d04a780adc07de04a702258113409a204c7020c811ee146e0cd7059840c3e149e05c102df8170c13e6065704f080c3c08f609810249811dc161204eb003b8131c089a0419051c828dc166205f502eb815d60aea085a82d3c27cc0cae09e1039381d4c0fee07f503f5833bc0bae0b4f023b8180c0b3f064f02c8c2a8409d5058f865f8195c13c2098304cf800dc00ba0a9302b68297c048209530008835f4097204270275810a407a2043701e181636094e011d03da415b61526099f04f9815c4133a0ad302b68216a0ae309f3056b81fd40adb04f301144004e03960013042a8215c1c8202f101798005c11ba08df048281efc092a049b0251812841036080903c18291403fa0565801c82144001604f582de8213a002f019d03ec834bc0fe607a103ae81cbc10aa09e1059080a1414aa023b011f8099400aa084d0425827bc132209af0459833041646078303df8047c01220093000b8013c07a60808800bc1194084e04a7026f83362002701cb06978278413e605c302df8004c11ba08df04828240c029a0017029180a240aca097f024a8126c09460ab702b5813d41b1e088c82b5c1e140476079082b2c241401da07cd04bc8153604760549855681f020a4705c502e1816fc11ba08df0482805ec1206014d04f98278404c2026500c1825fc092a049b0251826bc13120281027a81dbc1102086f07288209c0a0e002502b9833dc0bde03b4827ac17040b7e05c302e28383405e204f48140c27cc0f0e074503bf81e2c14f2050702b9833dc0bde002d01da4060e120a09f304f080f6c01d9001780e5834bc0b8a05c302df8237411be090500bd8240c029a08d30001826540502001680bdc05ec0ffd001784cf826840b8205c304f98005c0ede088d03c7821e40f960e51011d808fc093603c304318204c164e04f300058148a002f099f04d0817040b7e05c302e2827cc03960e0d01b280bc405fe017b04ce8060c092a049b0251813d40f220a7903a281e240efa023b011f80f0c0f0a0b2702798005c0a47018102a7413d60072035b052283c3c074b000b040240d6e101e000b043a4090e10be023b04414060e0f9a07c303de81c740e92079503e38060c0eed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xaa102e3823940b1203bc8058c27bc0eba072f042a832fc0cae09e1011e80904109605d70301816ec0bca05ef042882bdc03f204eb032682d7c169e0b330660816240b8d006186a48017c00020067000982c84197e065704f0827cc0b8a05c302df817040162036b013e80da40e7607ad03b7821e419de006103ff802e4097204eb026880974135e0cfd04c68119a04bb0cbf04cf80974086e02410214402e60ffe073b03d681dbc19de088103c7827cc197e065704f081f940482023901168218c04ba05d70082826bc04fe060307288263c043201dd0409802e4092a0827016d800941c4e01f100f58144c09fa0cf6805cc127c017204a680eec11dc0b220b30805cc1e3c0f9608b103f28127c0926) (ReplayFast.packedGroup 1 0xb98660826ba002f05bb042a80dac0eba072f0590832fc0cae09e103c1807f419ca02f3000b8193c0c9a))))
def a15 : List (Nat × Nat) := [(9,0x17007f03f01f00f007083641840c105c82c00fe0710340140090040), (11,0xb803f41f00f0070837c1b80d906403081820bf05e02e416009804601fc0e2068028012006e030), (48,0x3f81f00f006483081820b003f81c40d00600280120080030), (76,0x9482600b00380100064028008), (88,0x7e83e01c20d906783201820b005782380e206d030012008002d), (92,0x3401600a004c8238118048), (95,0x5b02a00fe076034015c07003701780a4032008), (117,0x12904c01600aa03801a8080032008), (142,0x3f41f00e106483081820b0056828811c078030013808002e), (189,0xf806b03041720ae04c02000d005801700a0040008), (193,0x7703841920c105802b415008e038813806202e), (214,0x2d815007f034015c07003701780a4032008), (238,0x4001fa0ec06f83701820b905a82c014009c04902280f8040), (289,0x1f80d606601c40da056), (320,0x3f817e0b605702ac13c03e), (337,0x1f00b605401fc0f006802b80e005e019), (429,0x1ac0d405a0158032015), (466,0x16c0b402a80d8032015), (470,0xfd070837c1b40cf06082f412408a), (493,0x11806b03501820b905b02a410c084), (524,0x4001b40c105e02c015e0a004e0248114040), (573,0x8003f41d80eb07082e816a0ab04f024811407c), (634,0x1c20d906b83200a8048), (654,0x8c03581a80b605a02b813002e), (657,0x7c03841b20c906103041720b004702000fe07103781a006202e), (676,0xc905802b41500a00470220098028), (678,0x3241600ad054028011c08803e81c40da028), (690,0x118070836419009802c015809003801a8080032008), (693,0x1f80cc04c01c40da018), (694,0x7e83b01c20c9047813809802e), (696,0xfd07603841920ae046021809802e), (698,0x7703781a00cc065023809c04c), (719,0x2000fd076037c1b80c105e02c014009c04902280f8040), (727,0x11806602d013005702a813006e019), (731,0x11806b03501980b605a0260098019), (734,0x4001fa0ec06f837017e0bc04e024811407c), (753,0x8c03581a80cc05b02d013004c)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad5044f8041406360860818ec0cbc016601f9802382c52018f09f304f0826bc117e05c303c68170410ee08890443816fc10fe0e2f03f1802c405ea0365019e80a9c058a05c5009c8031c0f9201f9043680c7407d2046700978139c09da05f90224811040ae6052102014119e0f9209af045f822240fc600b1017a80cf40f4e0735042281da406520d8b00598081410c20105056a8228407be015f023340c76110e02c50444821dc1c5e0365009c81e340fc600b1017a80c0405e2033d015381e9c0e6a084503b48233c11a208c10462810dc148a011704128204408e2012f02768050c069e0355010a80c74162e000900eb807840079047183e481f8c111207a7039a821140ed20d8b005982c5c0796089f020380f9415a903e9843681f240fc602f704448170410ee05bf043f8170c0f1a09f304f080fa4025e04e70276817e4028600cb00468100c0a420d1281f4c1f24135e08bf044481f8c016202f7017a80cf40f4e0735042281da406520d8b00598081410c20105056a8228408ce005b020380fa407ca00cb009d8209208cf02f506c682c5c11ce001f010e8050418fd01f983e482224027209af045f81f8c0f4e0735042281da40432034f01ab806540286014101858209409da012f0194802cc040a0861008282b54114203e5058b8057e00b604068063c21fc058a088901b2804e40f1a07e3005880bec05ea02f1019e80a9c0f4e0735042281da4023608b1021b807e418f208f7022a8132c09da012f01978362c016600b5002380114018e0b1506c68246c02be0c86822ac2094087300250688410de11a208c10462800e4080b000901e7c362406ed01398186804e406a90377819480cc402460371818582c5a02f7085302e181e340b82087704448221c0b7e087f071781f8c016202ff01b280b140f4e0735042281da402f6036981298093c0492027f043680d6604ea0219075b8055c069e035700a082c5204ff086104cf827cc0ed6073704f08265c13360b35056a813cc0a9e05fd00edc176416cd00e381b280864069e035700a082c541236006f00ab8321a014b08b1008d808c405ee02f3015380b140f4e0735042281da417260091053182d9400ce0811005280114192a0825048f80c1c037200cd0645804e401c5017b84658214c0b86078d02e0821dc1112088702df821fc1c5e07e3005880bfc05f20365019e80a9c058a076b039b81e9c0e6a084503b48278402f60447022282654133a0999027681bd415aa086d0097823ac113e0219013a80cbc069e01a30186805040299017b84cf81f8c10a605c1043b8221c0b7e087f0444838bc05fa033d01538170c0b8a09f303b581cdc0f5209e100bd809d404f2086d04cb82b54113e027f03e48388406b203290095804bc102204e7027680f1c0bfa05f902008101c06e201db02908181c011a0389045e82db407e60adf0298814e4030d0359844480824040a01da813fc09d410da0997056a8227c04e6026f046581f8c05fe02f9017980cf410a605c1043b82224054e05bf043f8170c0f1a09f303d381cd4108a076904f08046c04fe04e702fe80ae403b60205018d80d1e061a033080edc265c15aa099f04298218409e601db02a740c6e116200b1017980cf4117a0205063c80cc411ee030b0187c2c5c162a006d016dc011c012d02b984588046c05e6033d044480a9c058a07a7039a821140ed20b93053182d9400ce0811064a82094123e030700dc80cbc191601230071c115401c5027f813a821b404de07e3044480a9c10a6012f019780ca4060e020901028019c03b6001680bdc232c0fc60887043f822241c5e02f9017b80d94054e02c503c681e9c0e6a084503b4807e40f92017b02768050c069e00cb010c8023410da040704cb82b54078e03cf0408809f6024e04c280bdc1f24111207e3005880bfc05f20365019e8221c054e087f01628214c025e032f01948362c061a020901028005c03b6086d010c805ec03e3014301a74076e10c2099f04298265c15aa04f302aa815740a66052d03048186202f7086103e480bfc06ca0887043f80b140e6e021901a7806540282082500bd807c415aa096b04b682b0c03b501f9805880c0c05e2033d015380b140236011d00a1804e4028204ed009780cbc06520d8b01a3807e40046025d8696807f6038a01ee80fcc2c5c116a047080f8c267c11960945027980ddc0ac2055480bdc1e9c0e6a084503b48264c13360ad5075b8227c029b0159058b4019e1162011b00338024a023b02f701b280d3c06aa00cb010e80854061a03090183801bc00da0b13072382c5c020f091900a783202016308e5047c804b4117202070045c001418f9006783d381cd4108a076903e48046c116200910037801b41c8d001784cf8232c111202a703b581cdc025e03290102821840a9e0551027982b5412da099304cb81bd410da05350009c086404ea01a48001c000400be0d4900338004c002e08dd046f824140006085503df80dac092a049b0251812841036080903c1807f419ca0a4501788159200c3000b04274000e12060905047f8237c11ba065704f0827cc0b8a05c302df801841afa04b902758000c06d6073903d581cec0eda084703b78127c0f1e088103ff81f2c104e002502688131c09a602db01da800ec19ae010700f88180c01fe021f01f1807ac114e0931004583244113e0d3907284000e0cae09e1046e8237c120a090302e1816fc00c204b90275835f40b8205c5047f805ec14ae04d300018148c05120cbf01b0802c41c32049f03c782204104e011d00128086405b6003b005cc0d64069d00b1865f8195c13c204b902758134c098e04d106be827cc06ca02f10058833bc19ae09af0301833f413fe064f018d8179c06a100b184a48253c07b6074a8001c12e4133e0003021b832fc0851006183f280dac0299001786a48017c0002006700098195c13c20b210030821540e5e075d01b5834bc050a0a5503f98099400aa084d04f7802c40fb20d7d025c8337c103604eb02688335c0c0605e5067e802e4002d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa583c680b1405f6011b022a822c4016202f90178831e4014a08f702244119e13c204e70276817e415be053102bc40296058a02fb008d8115407d603e50052411261142078d03b581cdc0f4e0735042281da415820b4501d3834b40dea0009018dc23ac162d00c784f982784135e08bf02e0821dc110e05bf043f822241c5e076b039b8031c04ea0273013c821b40636051b0220c1f240a0e0521056a80fa612b60400818dc170c0f1a05c1043b822240fc600b1017a80bc4067a02a702e281e9c0e6a084503b48046c1162031b0462810dc0246031c818dc170c0f1a08b104368170410ee088903f1802c405ea033d04f981e9c0e6a084503b48278418f208f7018e804bc024604e702fc815cc0a0e) (ReplayFast.packedGroup 0 0x14b0507023380294118a0449003880f9415f1))))
def a16 : List (Nat × Nat) := [(1,0xfe07c03c01840c105801fc0e20680300140090040), (9,0x14e06701fc0ae050027812805e00e), (11,0x2f814e09a03f01e00ec06e03401920c105e82e016008f04402000fe07903801b00ae05502800bc05a019), (48,0x1a80c802400d4032015), (51,0x12807802a00f207203801a80d003001780b4052019), (69,0x17904e01700aa03c010007403200c), (82,0x2f213408c03e01e00e106c834019e0cd06483041700b70580270130092047022811008704001fc0fa07903a01c00dc06d03401600ae055028013808003a01c00c005e02d0148070018008), (88,0x2f207d02a80b403a019), (92,0x8c83f810007f03b01b80bc03e), (99,0x1fc0fc07c03c01c20d906483041700b0056023811008003f81c00d8068028010006002f), (113,0x2f20fe04001fc0fa07603701a00c8057027810805e029011007002400a), (131,0xbc81d00d80680328154048005), (142,0xbc83f815c08003f81f40ec07403701b00d005702a810807c03001780b405202200e004801c00a), (156,0x17e07f02000fe07d03b01b807602f), (166,0x2d015c09e04702100e804401e00e0048014004), (175,0xb805802a414c08801680a004a005), (189,0xfe07e03e01e00e106c83041700b0056023c11008003f81c00d0050024010006002f), (237,0x10007083741b40cd06082e01600a004f0248114040), (248,0x17e07f02fc10007f03b01b80bc02f), (252,0x7f03e81ec0cc04201680a404a02200f007002400a), (254,0x2ac0d603b01780ba05802b815402c015), (302,0x15608c035813007602f01740b005702a80e0032016), (318,0x2680b403e81e40e805501a80b4048019), (319,0xf007603841b20cf06483041700b004781c0098040), (348,0x5e41f80f005402000fe07903801b00d406802b815406002f01680a4032004), (365,0x128034019407003001680a404c008), (391,0x12803f81f40f6068033016808403a01c00c005e02d014808803c01c0090028010004), (397,0x1b604201d008803c01c009002800c004), (398,0x17c09603f015808003f81f40e806c033010807803001680a404401e00e004801800a), (419,0x17c07e02000fe07d03a01b00b803b), (428,0x2fc14e07f033810007f03e81d80c8057028013c08402f011007002400a), (436,0x5f829c0fe07803841b20c906082e016008f04001fc0fa07603801b40ae050021010005e02d011007002400a), (440,0x3f81f40f604201d008803c01c009002800c004), (443,0x17c07e02000fe07d03a01b00b8042016808803c01c009002800c004), (487,0x2f80fc04001fc0fa074036015408403a016808803c01c009002800c004), (500,0x7402e01600a9046822010a028), (514,0x5f01f808003f81f40e806c02a810807402d011007803801900a8048014006), (539,0x5f02300fc04c02000fe07d03a01b00b005502100e807002f0168088038019009003c014008), (540,0x26c0b603f81d80ae03801b80bc052019), (544,0x3c01b20cf064831c1700b004682200e0028), (548,0x9a04601e00cf064830417a0b805b82c014c098044021c0fa07903801600aa03a01c00b403c01c), (554,0x4d81e00b603f81d80e005701c00bc052019), (563,0xe106c834019e0cd06303041780b805b82c0138092047022809c040)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76904cb82b54113e00ad01298093c04fd00ad805680cbc1b16030d0187402f600da00968056c048c015a0097003680f3a002f05c303c6816fc10fe088701628170410ee0889071780bec023604550458802c405e20365019e80a9c0b8a09f303d381cd4108a076904f0804e4002e09af00528108c086e04ed00a18132c0239001782e28170c0f1a05bf043f80bc4023608b1027e8170410ee0889005880bfc06ca02c504f981e9c0e6a084503b48278406d208cb008d82224016202ff017c80bcc067a02a7016281e9c0e6a084503b4802f4065e0329018480c1c04120067037f80474028604ed02128005a017b08cb005880bec06ca07a7039a821140ed2012f00bd813b40286011c8039c214c0b8208770443816fc10fe0889071780bc406ca033d015380b140b86078d039b81ea40ed60cef02e2827cc0f4e0735042281da413c207e300588031c0ffa01570039802f404a6024f01248218407ea07c901fb826bc020a098f056a8228407be0403029082c1c168a027704368187c08090277813b80fac1a2a08e701da40fde0f92086104ca8267415aa03f7043640fd610c207fd04448221c058a078d04f981dac0e6e07a7039a821140ed209e1008d822c409fa03c904d780414131e0ad501e680fac10da061f01fa410160aee0d41022540fae0432027701388112c162a04d301a940f3607de03df057c40f2610c2088904f981e9c0e6a084503b48267c132a099d056a821b409e6027102a782c540bb6032c8039c170c0f1a05c1043b82224110e05bf043f838bc0fc600b1017d80bd405e20365019e80a9c058a05c504f981dac13c2007303e480f34135e04b100978049c09da081102698132c09a2082500868009401fe03b501f18101c0806095b01e4814841dd60ad481e6c1f240fc6088902e0821dc13e609e104cf82654133a0ad504368388407d6032901048081410c203f702aa828b40c3203cd05068100207d70995056a81f24025e0127027682044087a0d368039c1f8c111202a7016281e340f4e0735042281da4023608b1027e80fac135e08bf0288804bc024604ed02698132c104a0025007f834b400e6040481f5c1e34116204fd03f1822240f4e0735042281da4132a099d056a821b4113e027100bd80cbc1b16031d018682c5c11ae02318011800ea02f7099d043680864132a0ad5044f81e9c0e6a084503b4804bc024604ed02698132c06a6082501858009401fe0073058b4055e0ffa05c303c68170410ee088903f1802c4060602f9017880d94067a02a702df821fc058a073703d481dac19de05c504f9830fc0f4e0735042281da413c2017b005e8094c049e0249011882184087e09af00828263c15aa08a1010080fac0f9203df0201814840c120b0705a28055c10da0d31061c8226c08ce082501da8043411ce0d2d06b383ac208f30c4906234119e10da09e104f982184020a0ad504d78263c0ed60737023c8119a02af09e104f9821840b7e087f016281ff4087e0105056a8170c0f1a09af03e48228407be0403029082c1c168a05c503b581e9c0e6a084503b48086402ae034f04738134c076a04ed023c8075207d708a103fe81e340fc600b1018180bc406ca087f016281cdc0f4e073503d4821140ed2011b0458813f402ae086d0283811c4162e08e9018680d5c06aa0137010f8134c1216082502b980fac0c3a0bb68238c22c4114202f3017880114001200910696800a4160d0201810082e9a02af021901a780d5c09a6030b018682c54194e015705e380512087f086102df821fc13e609e104cf82654133a0ad50436813cc0432054f01a7817f409a604e880bdc1ff40b86078d02e0821dc111207e3005880bfc05f602f5017880d94067a02a702df821fc058a05c504f981dac13c2017b04d7822fc08e2086d028d81f24088204b100978139c09da05f90265813440ae60825021f80094080e03b504ad833dc15a904b183e4826bc117e07e3044480ca40166020504308041415aa03df020380f2c0961051b83f182224054e02c503c681e9c0e6a084503b48046c116204fd0288804bc024604ed02698132c069e0825010a8009401fe0d2d0039803820a2307e3044481e9c0e6a084503b480cbc06520d8b005980c34040a0045043082c5c020a08a1056a413f6003e04a3847b800ea08e309af045f81ff4111207e3005880bd406ca033d043f81e9c0e6a084503b480864069e0357026980c2c061a03090183813b4025e03290059802d4040a0861008282b541142047103e480f7c08a20407020181bec03a90471818180bd40cba004500ab82c5c0893001f00f5405ee0fc6088902e0821dc0b7e087f04f981e9c0e6a084503b4827841196099f04ca8267415aa086d044f80864069e035700d18069409a6030b018480c1c02ae01590276813a414b60c970097817f41232032901028218402ee04f3029b8038e0c32054e8063c1f8c1112085304f981dac0e6e09e100bd826bc018e00bd012782184020a098f056a8029404ea027904368141c0ae605f902f78179409ce0b0f05de4029613c209f3012782184020a0ad504d78263c0492025302e181e340b8208770443816fc10fe0e2f005880c0c05fe02fb017c80bc406ca02c503b581cdc0f4e0735042281da4014a07c90071821b40a0e044902768119c0286082501a780d54021a0025007f8087408e1044983e4816fc10fe02c502e0821dc0b86078d02e2811e4104a010d009d81124043a034e823cc1f241142086102e0821dc0b86078d03b581cdc07ca0403056081494074e06f502988172c171104498162804e40f1a07a7039a821140ed204490412804ec004a00ff01aa811c600fa0b148224c0f94089100e38450821fc058a07a7039a821140ed2021901ac80d3c06ae019500a082c54104a015701f281d7c158100a58443816fc10fe02c502e0821dc1c5e0365009c8278413e6024f04308041415aa09af04c780924117e05c303c6802c405f602f9017880a9c0b8a076b039b81e9c0e6a084503b48046c116200e3022a8029410d9) (ReplayFast.packedGroup 2 0x4070408801a404f900cf846581114011a00cb00678050c014e00a90276812bc015b04c304084005e0b86078d02e0821dc1112088702df821fc1c5e00b1017980bc4067a02a702e2827cc13c2011b0458813f4002e02750139809e410da00ad04d78262408460ad502738141c018f05f902b9402b60b86078d0458822240b82087703d381cd4108a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8770444816fc10fe0e2f017c801a4011a02f7019e80a9c13e609e10067826bc155a00a504c48108c10c20ad502768081407be01430194802a401a1006983e480a9c1506) (ReplayFast.packedGroup 0 0x15b0531027682b7c071200ac8052c005c0f92088702e181e340b82))))
def a17 : List (Nat × Nat) := [(11,0x1fc0fc07c03c01c20d906483041700b0056822010007f03801a00a004001800bc05a029), (52,0x2680f005c02c015a0a604401f40f207002a80b4050019), (57,0x3f81f80f807803841b20c206082e01600ac04001fc0e00680280120080030), (82,0x1fc0fc07c03c01c20d906483041700b0056822010007f03801b80d005002000c005e02d), (86,0x4d01e00cf066832c1820bc05c02dc1600a004a824811408503c81d00e005502000f0048019), (94,0x12803400e006002f0148090010007), (99,0x10107703841b20d0067831811c04e), (113,0x7e03c01d40e406e034019a0c405602300d804c), (189,0xbf04d81fc0f006082e01600af050023c10007f03e81d80e005702000f407002d0148078038019), (256,0x17c07e02000fe07d03a016c0aa03c), (280,0x11804c01600ae0380100064010007), (484,0x2f80fc07803b01c20c9057823c10007f03a01c00de06402600f003c01c), (486,0xf8057829c10e08003c81d00d005801c00c0052008), (501,0x2fc0fe06082c015e0a604702000fe07d03b01bc0c8057027810805c02200f007002400a), (548,0x15606b01d80bc05802b811803e019), (568,0xbc831815e098046821c0d005802b815407003001680a4032005), (572,0x164812408a0420048014004), (593,0x8c02600b003800f806402c008), (638,0x8c02600b005701c007c032008)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4cb02678133415be07fd066b82e7c0c0602750028c179410d9001784298170410ee05bf043f8170c0f1a073703d481dac19de05c504f98221c13c208890153838bc06060073000b81ff400a2006904d78262415aa014501ef81f24023608b101e64051613120ad5045081ff410fe078d03b581cdc03760ec904e08132c104a0025021880ed416a1001f810280c0c05fa033d00588093c06ee033100c28007c043a030901838051c03d600dd84958296a00d30303017c80bcc05e2033d02df821fc058a05c1043b8170c0f1a05c503b581cdc13c2099f04ce8265410da0ad5010c809b404e2009d0034803740f920e2101e18032c028a06e0806ec2b54113e099f044480a9c0f1a073703d381cd4108a0769008d822c409fa000500a481b84095e04bb04088080400160b2d058b803cc009a00ab806e8296a00d305c502df8170c0f1a087f016280c0c133a086d010c80274132a0ad504cf80bec05f202f101b280cf4111205c1043b81dac13c200b1005581f2400d20e21021e8032c09da0145800780356095e00d3825b80e6a01570995056a8227c111202a7016281e340f4e0735042281da413c2011b0458813f402f60201058b80c34065e02530127809240791009d8011801b602b201ea8028c1ff410ee0887043f838bc05fe0301017880d94054e078d03b581cdc00a209af05568262410c20ad501028033c00da07c901ef82a34037604030764827040a420eeb026582d140769006d84c482b54114207fd0443838bc05e20365015380b140f1a076b039b81e9c0e6a084503b48046c116204fd000280f3403760ec904758134c162e030d01aa401460ffa02c503c681e9c0e6a084503b48232c133a0995043682b540432089f01a780d5c034604d301868056409da0bb3025782044022e000b0713834b4003e0144800bc170410ee088702df821fc11120e2f017d80bcc060202f1019e8170c0f1a073703d481dac19de09f304f08005c02460051013a809bc04e600d5013c821b400da009d0053c26bc131a044102b9817e40bde05e505b3402760f92086d02e181e340b7e087f009180bdc060202f1019e8170410ee0889015381cd40ed6073703b48312c17c207a906778171413e60c3f03d3821141196099f04cb8266c133a0ad506188227c1c4203c305f28032c0802040705f58003c0a4206090303802341b6e03f300698029c0156009d00a78239411f2020701cd831f4179208bb00994053e0f1a07a7039a81ea4108a0769065182c5c014200230208834b414160117048f820441626024b05e4402761112030d004e80cb40856018d0099c185410c100ab83c68003c113e0889015381dac0e6e07a7039a821140ed2032901978120404120205010380c340aaa0531065182c5c014200230207834b4138a011701c482042014f09e1025d8242409ce04ed0213810bc0bf204c5051782db416860c3d060f8227417f2089b05ff8300c18260c3302988092c1639006d8436816fc10fe02c502e181e3413e6076b039b82784023604550036826bc1312098d056a8141c0ae605f902f280e4a00db05c303c68046c0b820877044480a9c0b7e087f02e28267c132e0ad5005580804014e006d018680cb4031a0861030a809fa014f0889010081e341162000503d381cd4108a0769019480cbc040a030d005382182015705c303c68046c11620997056a80524133e05c502e0821dc000a08890153816fc10fe09f303d381cd4108a076904f0812ec09ce04ed02fe804cc02fe00aa80a4c0f0c07ae00908099c12ec132e0ad504cf81e3410ee08b1000281dac0e6e07a7039a821140ed208610279815540a620adf01de80e24071a081106db80484014d00ab8153808140662030b018682c54194a014700de804ca00a305c303c6816fc10fe0123017e80be405ee0301017880d94067a05c1043b82224054e02c502e2827cc0f4e0735042281da413c201390028802ac135e0aad045f82624131a0861056a80814114200d1005480804019e0b17047c8022a024708e7000f808740282011d8462823dc18fd00d183e4827cc13c209af04c482b54158608a104448170410ee0aad043080814131a08bf02df821fc0ed6073703d381cd4108a076901948061c06620185025d8245c127201490273813b4192e05f900a180d3c0432086d00ba811040a76053902b982d7c0c4100ab83e480b1410ee078d03b58267c015604ed0257812dc0976081100058389c0986039b041280f1408020407029280f9415aa00cb844f82c42015708cb03e48050c088e034f006580864011a086d02038265c07860ad48028c0b1411120365009c80bf4060202f1019e821dc054e078d03d381cd4108a0769008d822c409fa00050028826bc155a08bf04c48218415aa02050450802ac01520201058b8033e001200ad80a4807420157020501988061406160149058b401460f1a02f104588001409fa088901b2804e405fe02f3019e81e9c0e6a084503b48267c00a200a90100801b415aa08a104cb82c5c10da000901ac800e412460921046b831c200db078d0458800140e6a0769027e8327c0f4e0845044f8029c162e086100368008c14c60247004b83c0c078600648054c0c64097603550052c050c09d90005847c800140071005184cf81e3405e208b1027e8222406ca0139017f80bcc067a07a7039a821140ed200a501948362c040a0861005382b5411420997058b821b406b2091900a780144190100a78458813f4113e04f3058b8008c14c60d2d000782c42014b08cb01b2804e405ee04bb02768050c088e034f01aa8032c042a03090183801bc00da0ca5058982c5c0266091900a7801341901001782e0821dc110e05bf043f822241c5e02f9017b80cf413e609e1000b8029404ea00d5013c821b4014e09af021181104018e04e68053c1f240b86078d02e0821dc11120069004680a9c13e6076b039b81ea413c208cb04cf825b4088a00d3056a8029c015200ab044f83884078603290588810040412020503038218404fe03f302aa810940159) (ReplayFast.packedGroup 2 0x367074b813a415ce04e7078082a54151604bf025e80bc405ee02f9040881f8c1c4e02af04128130c099604cf026682b7c0086005703fe8335c0f9204070301802340bca0bc104364005e0006088700008352410a605bf043f80b140b82087702e181e3413e6076b039b82784002e0657054a829fc1a120ae70408812f41c3a036501788389c104a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xdb700118045c162e08110103812bc03ae04ed00f082efa002f00030443800041a92085302df821fc058a05c1043b8170c0f1a073703d481dac19de09f304f08005c1986) (ReplayFast.packedGroup 0 0x3d8007800f40072))))
def a18 : List (Nat × Nat) := [(2,0x8c02600b005501c0074032008), (11,0x1fc0f807803081820b805801fc0d00600280120080030), (15,0xbc83f01ac0cc04001fc0fa07603a01bc0b005702a814009a0420168088032012006002800c004), (30,0xbf05502300fe07803501820b805b82c015a0a004c025410007f03e81e40ec07403801b80b005702a810808003a011008003c0190090028010004), (40,0x1e00e106f836c0e004e), (54,0x15606b01d80bc05802b813c02c007), (78,0x15606b01d80bc05802b813c032007), (82,0xc105e02e01600a003f810007e02f), (83,0x7803b81c20d9068033c1920c105c02c015a0a004902381140880380138080028), (84,0xbf03f81820b805802b414008003f81f40ec06e036810007a02f), (85,0x3501980c804201d80d4066022009002800c004), (86,0x15406a01d00b805802a8134028005), (101,0x31015a0a904a0230110085), (103,0x15406a01d00b805802a8134032005), (104,0x2fc17c0a603f81f80f007083641920c105c02c015a08e04402000fe07603a01c00dc06c028010005e028), (105,0xd406082f41680ad04c0254124014), (106,0x6a030417a0ad04c0254124014), (110,0x1c80de06a032011c084022009002800c004), (142,0xbc82780bc03e017807c032016), (145,0x2f207f02b80bc03e019), (153,0x1e00ed05681c00da04c), (164,0x128056829410a06801c00c0052008)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x457038c817ca021308e504c380e24077900f984478126c092a08170415803ce059e0efe8068c223c023e09e10458802ac10560025016783bfc018200c3824d8205a0183006b025382d94096601090275802d6027a00fe8055c223c023e09e10249807fc1a020817007c812fc055e000b072a402a6111e088b01b68224406de01fb04f981dd41092077303a081ebc0e7e09e1069a813a409ce0a95016780b84057e02cb0172812fc097a081704158002c09960adf0401823ac0b9a060302f38179413fa0873013382324050e0cbf0120808e4045a086705c4832f409e60177066580694114201b3052d8014e00a600ee8039c223c03f6088b06f2839cc05c60817041582a541122019d06df801cc0fd207cf0141833ac11fe00a781ee8200a010f000104478352400be0741042c81ec40eea0cef0026821f403f609f3042481ebc111609e10442816fc010e036f054080db40c02089104fa817a40bd605ed070f82a3c1aaa031702ee821cc19ae0af7008f8124410ce0b5f0550827ac10560803047f8099c119202870115832fc04820237032981fa40562042d017580ec408c602cd01608332c102e0cbb04508143405ce01610045c077c0345008782df827cc0eea07b103a08222c111e0de5040b8021c050608ff04828240c100607cf03f48126c1516001f044882d8c10550087844783794102e01fb03ba81d0413c2007304488195c152a0d550259832fc0c0205ff008f8177415de0aa10329401ce111e0de5040b8222c033a0dbf011f808ec0fd207cf05e48264410cd004d842c827cc1116088f04f0817041512089101b6806740fd200170141823fc120a080303e78012c110a01f7017182e641056081701ee833aa0097080303f4821640b8209f303ba81d0413c20d9b002580134199608a104ca8143407be0f3704d78347c08a2006984c682dfa009b07e9042c8170413e609e104a2836a4131203c3027c826bc16560d0d01c5839aa0097080303f4821640eea074100258332c132a03df04d78263402a1004b84a282624078604f904d782d4c16560d0d01c5807b40dc1001f86778348c07ba03f104a94005e13e6023f011d81e9410cd000382e78153a00030d4904f08000400060769042281ea410a6073503d381cdc0ed6088704f9817140b8605bf02e0833bc0f1a087f043b80b14002e011f003480d9405e202f3017a80bec05fa0303003981f2411620005027e8007c0cae0e3704128129c08aa0025023b81ff400760d2d02758235c11be000900078134409a604c700488024c1ad20cd70080801d40c06021f00f7806dc037201c500e382c5c121e0907048680d3406a60367002582c6403ba0cbf03098061410c1004b83d381cd4108a076903f1802d412660e46800fc1e3410fe08770178801cc0f9208b104438047c1d2e001f046f82914007208250005800a609260810800fc1e3410fe08770178801cc110e011f03e4822c4000a004b03fe82224054e0e97018180bf405e6030101b281e9c0e6a084503b48024415f2001f03f180134125a008b04d782ab4117e0989043082b54040a08a101e68033c191e0c9100148021c094e0e2701e980194124e092300c24022e0fc607fd043f801cc110e078d008f80b140f4e0735042281da4133e099d04ca821b415aa0219004e8227c07ae0c8f06488022c104a04a700128389c08ee0d2d00328003c12320923059382c72011707fd03c681e9c092603ed04088389c010d004d843b8221c054e078d043f8047c00e607c90458813f4000a02c503d381cd4108a07690026826bc155a0989043082b54040a08a101e68033c005202b50412400a61142007303e481e340926016f040882d4400520f028026c21fc0f4e0735042281da4133a0995043682b540432009d044f807d406ad001f844382224054e087f0178801cc0f92078d04588047c1d2e0af90179802440ffa04fd000280c0c06ca02c503b581e9c0e6a084503b4808cc00920045002382094004a0b4906b4801d400ee0d2d046b82c54001e0137000f82c9c15aa0995021880fac16a2086d01da8187c13a2040c800fc222410fe07a7039a821140ed2001f04304012e10ee0887044480a9c1d2e07c9045880bec05f202f3018080d94023e02c503d381cd4108a076900918115411fa049305318024415f2081100258013400de000b06db82c5c027201210137802ac01e5007383c6812540936082507138204200d30887008f821fc058a085304f981dac0e6e09e1041083bfc05d60e2f066183a5c102202b1024d8124c08ee07c90412813ac1162002501be81ff409a204c7066b8180c0c9a0651010f82a84145609ff02f982674135e0b4f04c68261c159a0ad5050a82834007b050702964005e0006088700008352410a605bf043f80b140b82087702e181e340e6e07a903b5833bc0b8a0017046e8237c007a0a9504088045c00160ba1077f400f611be08dd02e0821dc0b7e087f02e181e340b8a09f304438278411120e97071782914067a02f1017c82094007a07fd0265813b409d205fd02fc801a40fc604af06748204200d3082503fe8132c09da0887044480a9c1d2e08df046e821fc058a078d03b581cdc1202012f03e48080407ba0407020183bc40c0e0029001d8045c102203c7075982b540c7a0a3f0520825ac159e03a700ea82c0c0de9003d81788237c11ba08d902e0821dc0b8605c504f98221c0ed6073704f0823f411f607e3001e809d404f200c30060821b4014e07e303e481e340ed6073703d48267c132e099b056a83884078600cb0007800e4022e081105e4812bc07120e5d02178270c145e0416801ec170c0f1a05bf043f8048c05fa0301017880d94067a05c1043b8221c111202a7074b80b140b8a09f303d381cd4108a076904f0804e4007a09af0556803441312098d0430802a4031a0ad501008033c1142008b058b400f6110e087f0162804e40f92099f001e82b5412d6096d04cb8100c08b602190436400f60f920877015380b140f1a07a7039a821140ed2089f0710800f40195) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1090055c26bc132a0cca8054c223c1116004d043e801cc06da089101b7807ec10b209f303ba81ec40e8209e103f4802a4023e00f903e7802ac105602cf077f80bac102e02b102598127409d600d104018399c098e04d102df8335c0c060651032682a84145609ff00848332c132a09af04c78271c159a0a03050a82834142e063f0296811b40a0e) (ReplayFast.packedGroup 1 0x30603f6077503a08278415160d7d025c8047c01f2082b027581f3c004a02cf045883bfc05d608170158812740182080302638134419ae0603032882a84131a))))
def a19 : List (Nat × Nat) := [(0,0x7f03e01e00c206082c00fe0680300140090040), (1,0x7603841aa0d0066831011804c), (11,0xfe07083541920ad03f01f40e206d), (15,0xd706483081700b705802bc15a0a90510248114028), (20,0x1e00c105c82dc0e0034), (30,0x74034019e0c9062022010e048), (37,0x3f81e00e106b83541820b005482200fc060024010005c02c), (38,0x1780b803f81f00f007083541820b004401f80d00600280120080019), (41,0x13405a01d007803801a80b4028005), (52,0x6d02bc15a0ab04f024811a08a), (57,0x1780b803f81f00f0070830416008804001f80d005702a8140080019), (67,0x2f00fe07c03c01840c105801a00c00560280120080019), (69,0xaa83380dc05e028013c08c00e), (83,0x1fc0b7054829c0fc02e), (84,0x5e02e00fe07c03c01c20c105802b011007e03401800ae0500240100060019), (85,0xfe06802c015e0a0046022010807e), (90,0x13605f82d80ec03801b80bc04c016), (96,0xbc04001fc0fd07c03841a00c105802b411007e03e01e40d006002b8154080019), (97,0x1fc0c105c82a40fc034), (121,0x17807c01e40d005702a80dc06a019), (132,0x1b80bc05a828013a085)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0d0294814bc080e0e5f008581b840c0e050f01f1831d405da04a9062280b3418920db5044d839c2002f079303e7812841516089104f08170c076e080304f981dd40e82088b058d8005c06f60ccb01448265407be09af020383b2408360b5f02268385c04d208728007c352400020859000481e4c0b8609f303ba81d041116088f002f82784050600a904428002c0fd2000f04488195c15120e1f065f835f40972060102ff813ac10fa04a1024e81294105609f504ec8177419ae01f303e78205c16be09eb05948200c085a02f300358013c0129000f84458216413e6079302e18002c0fd2074103d881dd419de088f04f08005c047e023b043e8219c054e0aad04c88003c09420497024e8129409ca07cf04158205c1cc20427017980ec4009e0ccb004a826540037006b04014003e132203b901db82e3412d609cf04a98258406f209108005c08f404820891018b8219a0013000103a0821640f62077506778222c111e005f06a48013405e202fd000d821f40016036d04488002411ba08df04828240c0f9e07e9001082a2a0013000104478222c0016036d044880dbc1a92005f03a0821640f62077506778013405e202fd000d821f403f60303017f80be405ee02f304f9821240ee607af039f82784003a07e90545835f40972011f0415813ac008e00250167803440f9e0d69045882d9401220803073381344098e05c302df8335c1c4e0d2d001d80014094e060300048003c11ae03d3064782c64158e006505af8219c124e092302f3801de03fa01848023c222c06de09e101b6822440fd204b90275835f41056085904f981dd41092074103d781cfc110a05bf023082a040c0203170733817740bd205eb02f68219c100609c5043982aa411d209eb01338232416de028700668068c00fa007b01158354c02d200a0800ec222c06da089101b7807ec13e6074103d881dd419de084903b981ebc0e7e09e1000e8047c027a082b003f82214004a02cf006881f3c1ad208b100618024c01220b930401801d400ee004500238205c028a04b3024e80a1c09d604d1026380ed419ae0603009b821cc133a05e50560826bc16be098704a9404de04ae021b052d80486037201ee8068c126c026d00c3809e820ac11620b6505288030a00ff088b01b68224406de09f303ba81d0413c205bf06aa81804062e04df02f48219c1cce0873012082bd41005001d84f981dd40e8209e106848139c1c3e0a95025f812f40b8605bf040b82214055e0e2700908130c1056080300218015c15be04cf03e78101c0b9a03e7030182dbc0bca08728005c00041a92005f03a0821640f62077506778013405e202fd000d821f405f2030104458223c00fe08dd046f82414120607cf03f4800841516089104458240c0fd2088f043e8237411be090503e780084151608ff0401807ec0e82085903d881dd419de09e101538002c003a0885001c820ac099603dd027682a0c080e04bb040b80106078a04c2801cc237c11ba010d0013c00940081002180fd8047c093604a105828205a003b085902df821f4111e02a704458240c0fd2090503e7823fc100608df046e807ec13e6074103d881dd419de084903b98302c0f5e073f04f08007c1056010d00688002c00820039000e8009c00420d3f01dd8254c188a095904af80de412c20da9062482d4c08020d1b06868181c11360873012f836d2001707e903e7821f40016000f040b812bc19d603c10276810cc08020def008bc2834085900d184458240c0fd2090503e7823fc1006085904f981d040f62077506778223c13c20289011f808ec046a0867006882ab41322099500f480f0c0f6d007f80008223c1a92005f03a0821640f62077506778013405e202fd000d821f403f602fb0179827cc111609e1014280a0c01520885008b822440cae0cbf003f8200c028a07e90545835f40972011f0415813ac004a04d102638335c0bfe060303278170c15420d2d04728003c163101458448832fc0cae01fb04f981dd40e8209e101208219c062e05d702e18180c0242011f009e820ac004a0e2706968205c001e04b3059980772027b0495024981f3c1cda08168090c2784152a0d09040b8132c1c4e082a803fc2244197e065703ba81d0413c2026704398048410ce024103f482a2c1afa04b9008f820ac09d600250167804f401fe006b003f81f3c19d6013782508389c102d0121832b827840bae060302f2817bc15ee04eb03278340415520aa104f682d3c133a04d8808bc222c05060285042c827cc0e8207b103ba833bc111e09e100ce808fc047607e9043382ab4132200d104398099c1006099504cc8254c09e6055302a7827e40bb209c50254803e6081204288068c264419de09e10556827cc166a099704cd8254c09e6055302a7815740bb2052f04e28170c0bfa0b8d025482cdc023e0d0101e180f44094d00a980008222c00be028506a48216413e6077503a0827840b7e00a904488195c1aaa060102ff811840bd205dd043982d7c018302670401402a610b205bf044580a0c050a09f303a081ec40eea0cef00ce808fc047607e9043382ab4132200a90401826541332095302798154c0a9e09f901d88176401570b3704e2402a610b205bf04f98099c04d6087302f4834340a0a06050025c150416d9001b842c827cc1116088f04f0817041512089101b6806740fd20017014180a2411b208dd046f823fc120a07cf002582214003604950250829141055001b8447807dc0f9e0803042c8222c00e6082b0012829140036010d00208205c072e0ceb01dd8021c12e20cca800dc1f3c1006085903ba821240ee6074103d781cfc022e0041000d8001c07760087066582284132a03df04b98325c135e0aad0203814bc131a0ec904338106c09f60b5f02268062411d60269037c8096c02e9008784c480f0c1655007383e782164099603dd02768101c0762041f0055401361a920001042c827cc0e8207b103ba833bc1116088f002f8013410fa0087003980dbc06da00c103f48240c015100c1844880304111d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7750677827841a860e5f04a9800861cae0816800ec1fa40f2607cf025082a2c1122088f0153827840e82085903d881dd419de09f302e1801cc10560c8304f081d0410b207b103ba833bc13e607e903c98170c0f9e04a10039820ac076e03b9042481dcc181607af039f8222c111e0d6106a180e7412a60e5704c4825840762037906d48205c135e) (ReplayFast.packedGroup 1 0x1d843e80a9c003a033d001282214005a003b06658265407be097305568101c0a5e086700a582cfa0077094504c482d4c0765002583c981f3c0942085902e181d040f62))))
def a20 : List (Nat × Nat) := [(4,0x7f03e01e00c206082c00d00600280120080019), (5,0x1fc0e106c034018207e03881b40c002d), (7,0xfe07c03c01840c105802000d00600280120080030), (11,0x5c01fc0f007083541920c105802b411008003f01a00c005002000b8050018), (13,0x1fc0ae03f00dc052027), (14,0x3f81f00f007083601a80d006483081820b805b02c015e0ad054828012e09204402000fc07d03c81c40d0060024010006e02c014006001c008), (16,0xfe06c030414008804281f8068018), (19,0x11802c015c0700370100064028008), (28,0x8c01e40b005701b80c4032014), (29,0x3581a00c105b02bc15a097049022010a016), (32,0x4d01680ad05482940f207402a80f006a019), (37,0x7703781ba0cf066831818a04e), (57,0x1fc0f807803601a00c105c02dc1600af056828011007e0340120080028), (59,0xab05301ac0cc03b01b00bc05802b81540a004d022005802a00c), (63,0x2e00fe07803841ae0c906082e416008103f01e40d0060028010006002d), (67,0x3541920ad0548250110085), (85,0x3b01b40b0056829013c09c049023011402c), (96,0x1fc0ae03f01c40de04f), (97,0x9403f81820b903f01a007003001780b4052019), (124,0x7602f01760b005782b411802c), (139,0x7483941780b005682a814802c), (144,0x15606b01d80e605e02c015c0aa016), (155,0x5581be0d603b01c40de06603201600ae0550278108044016009002800c004)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cd008181654100e095f02c98101c07ba0818808fc20bc10760aab0286814bc19e204fb00c280c8c1baa02c7040c8042e15a20d3c8081c20e404c607bb041a80a64060a083b01b5820bc09f201cd0297834340b2a08070287820cc12be02a902c98232406fe040706ea8206418f6034901f382b6200e707bb041b820d40ba2082f02e0820e4107e036b00ce80a5c06c6023d04f9817fc0c0a064300cd817a401d20833027c813bc09f602610555820c4009a0aa3045e81fbc030a099501ef8348c063e0203040c804fc06a10049841b820bc106a05c1041c820fc1076036b00ce80a4c051a0297018280a2c047a09f3008d822c401ae07ef002482384134609a904ef8006400e60aab02868348c0a5e0cf1040c813ec106202c7045e8375401eb032300c2401260fde083502e8820bc0b8209f30395817fc0c0a0d9b03238190c0bd205eb002481c2401d204f9027782aac106208a104ca80f7c0a1a08bd04d780dcc06ea05a30690403a60b8209f306fc814ba0093083303f7820bc107e0757039582e4c0126009104038012408e6046b01c880e3c155609c504ca8143407de09e900c54035e106e05d10417817041072083f041d80dac033a0297011e827cc04c6002d0322801340c0a08e104d1826a401a208bd063d8232410660499068682c340a0a0a1d0277813dc09f60579030581c44031100d18418813bc14e5004d841b820bc0b820299014b80d8c13e6083f03aa820b40f36072900cd817a4106608c901bf806940a1e052f0678813e409ee04fb041882aac117a016d045080614063e032305d480af405860bab00b04008e105e083502e0820e4107e083b01b580674051e0299014b80c1406c6023d04f98017c0f76002304d1826a4009a02c500fb80b8c1baa0b99040c80a94100e01cd055582b4415460407069e82a0c079600cd006b825cc0a0e0ef104198034404c2021903f78036609ae034e806bc20bc0a5e0cf1027d83ab4106100d1841f81d54105a079b039480d64106500cd809680286117200b28026c017c004609dd04ed826a4134608e103dd820fc1072083b01b58196c105e083502e080674052e030501b180cec047a09f3041b80134106602610050801fc019a0aab02868348c07be0ac30297833c410320ea9027d820c4058e013f045e837541e3603548066c1eec105e083502e0820e4047a09f3041d80dac039a04f906d48201c055205930095820640baa03dd0703802a612be0406803fc02841072023d041d80dac033a0297041b801341066082f02e0827cc0eaa0757039581ca4005a007f046a822b415560c4702868348c1892052f06788206409f60831068e8061404160ae28050c20e4047a083b01b580674052e08370026820cc105e05c1014880a6413e6075503ab81cac105a079b039481fbc005a08d50456822a415fe007f05558311c0a1a0c490297833c409f6083100c28082c0baa0ae305ad8089c0282037f05b78025612620d52803fc20cc1072083b01b58067405320305019d808f4105e01cd027c8201c0a5e02a900938143c1baa032f01a080dfa004707bb041f820e41076036b032d820bc106a05c100ce80a7405320297018280d8c0676023d04f981cac0bfe05d502e98173c025608310403822f4004607ef002780b8c103203dd05418101c0b620aab01ba83a02009f082f04f9820d40b82023d02ff8173c106205d5045e8061409f6052f00c380dac0256080702e98180413ea075503ab81cac105a079b0394820dc0336004d02f5814340a1e05a10419827141556026100b5823a4113e039100d18165c118608c701558013a0047082f04f9817040bfe05cf041881754117a0185027d814bc030e0601041f81d54105a079b039480074058a01f7010f816a41752030b0184801ec0ace050902ad8141c03d6017505558008c113e0c96803dc20cc00eb015b01bf4017e107e0839041d80dac0cb6082f041a81704033a0293014680a5c060a028b01b1808f413e60dc90458820dc009a08330130800b40fde005f04708268c135209df000c801cc1556050d069180f7c0a5e052b06788206409f60203041880b1c027e08bd01a78062403320c7a8039c20ec0236082f00e6813e4100e0d9d01548010c024e00658006803ba003308b1041d8046c106a0839011e820bc0eaa082d03cd81ca41726009300488201c008a01cd0555822840a1a03ef01b980ebc16c2052f0678800fc09f6083101cb80064117a020b00c24017e052e0835041b801341066082f02e080a64067609f303aa81d5c0e56082d03cd81ca40c0205ff06cd8066c0bd605d502e98173c138a08310474822f4030a0187027d805b402d6052f02868142c0a1e0aab00d18227c118608c706d38013e175a0b168016c0a5c106e004d014c8007411c2002c8026c20bc0b8205e9068682d6c09de04fb02ea8011e19a608308016c20dc105e05c1014c820cc11920c7b045e820c419e205cf028782d6c004b019b01bf40076106e082f02e0827cc0c0205ff00cd817a40baa05cf0419820c406fe08bd02878003e030a0009827d814ba00030d4904f08017c0002088f044581d040f620775042c833bc13e6000903c98170c001e036f01b682a040c02089102ef8175c0bba0a89070f8219c10fa04a1024b81274094a07cf04158205c120a0e69000e81fa409720e6702758200c13b20aa10554801ac19ae01b504f58052c004a087302f482214059e01f3017580c0405e602fb00e88025401d201028012c241404ce0b6f01438035c197e00950027810b2003b088f04f98205c1cd2088b03e78241413c2036d044882a2410fa0a8102eb8219c0eea0741070f8177c1092077303d781cfc0482007f045e8010c050e08850167807cc05d602f3017c80bf41ad20a6705798336c030e006b003a8051c126e0803052d8399c01b20017825f803d2001f0d490000821640012079302e1827cc0e8207b103ba833bc1116088f002f82784001e08dd0469823fc120a0903040181f3c0fd204a1054580ee400e6089104158005c0039) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x141845e8047a027b07ef03dd820bc106a05c104f9820fc1072083b01b581d5c0e560b3d027c807340c0e0d0d04038164c1032012d81ee8101c1d52095f026a8166c024f057b04e24040e107600490039826a4134608e103dd820dc106a05d10417817041072083f01b580674052e0305011e827cc04c6004d05ad819140c8600d1045e8047c09f2) (ReplayFast.packedGroup 1 0x39c2a0c17610049841a81744105e05c1041c820fc1076036b00ce80a5c060a023d04f9820dc009207bb00398268c135209db04ee8040c027a0aab0286833c41062))))
def a21 : List (Nat × Nat) := [(0,0x3f81f00f006103041600680300140090040), (4,0x6c03541a00c90630220090045), (7,0x2980d806a83401980c906302200d805c028013409000c), (11,0x2680fd06082f416807401c00d4064024), (12,0x29812808c03e01e00d806b83401800af054026011c08c04401f40d0054028012008003001680a4040019), (14,0x14e0a604001c20d5060028011007f03601800ac050024010005e02d), (17,0x2df03f81f80f807803841800b805802200fa06803001500a004802000c005a019), (18,0x29c0e106f83380fe056028013c08c02f), (22,0x17108003841aa0c004401fc0d806002b014009004001800bc05a008), (35,0x14c06603000d805c028011008002d), (36,0x7f03f41f00f007083001700b004401f40d006002b01500a004802000c005a019), (38,0xb883f81fa0e106f835418008804001f40f206e03601a00ac050024010005e02d), (39,0xbe053829810007e03841800a004401fc0fa07903881800ac054028012008002d), (47,0x3f81f80f807803841800b004401f40d006002a014009004001800b4052019), (50,0x13405a02540e803c01c00d4048019), (57,0x12c05c02d41520a605282200d803c01800b405000c), (58,0x14e067031c0fe05e02b814009e02f), (61,0x29c0ce06383000fe05e02b814008002f), (63,0xb7c10007e03e01e00e106a830015209e04e023011007f03e81a00c0056028012008003001780b4040019), (74,0x14606b83240ac048023810804e006), (80,0x9602b00d803c01800b404801d), (84,0x5c02c01520a604a822010a028), (102,0x9602b00fa06c01800b404801d), (104,0xec06e03541a00c90600230098040), (107,0x7f03f41f00f0070835418008803e81a00c0056028012008003001780b4052008), (108,0x2fc0fe05f82dc15e08003f81d80dc05e), (116,0x7a03841b80d706a83241880a004401800a8048), (122,0x2980fd06601f40ea06c028013408800c), (133,0x35c1920c005b82a411c0880438210080036), (143,0xbc05301fa0f806c035c1aa0d006002a411c08804202000fe07d03601a00a004d024010003200c), (147,0x6b83541a60ba04f027012408a), (150,0x1fc0f007303701b00d706a83381880b805b82c015e0a904f027012408e045022010a07f038815005c028), (160,0xbc05301fa0f806c035c1aa0d006002a411c08804202000fe07d03601a00a004d024010005a019)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50d01ef814bc19e20407027d820c4048208bd00c280624122600df076d8015c19260c9b01078238c024a00bb0059824ec013f00a3004f4037e0f760807007f82a0c079600b780598025e121200b6801fc0a64060a000103dd81fbc1a92083502e8820bc0b8209f3039581e740eae0cef041f820e41076036b03aa820b40f360729044f82514167a04f906d48181c0a5e0d0d0287820cc04c20dff04d1826a413b609dd00e68201c025a08190163837a40c5602a10156816540b3a095f02be8101c141603e3048e837da000f07ef041b820f4106a05d104178170413e6083f041c820ec06d60755041681e6c0e52011b0458804ec001a0aab0450814341a4603df04ca834fc0a5e052b0678833dc10320d1f027d80ff4106203af016380904117a0b2101b180a2c060a029706ea806140312062b04898010c0c0a08e104ee800fc11da020f064d8001c106a075703958201c072e046b02cc812b4024d004383f7820dc107e083900cd817a4005f0833074e8080a001b082f04f9820d40b820837041d8046c1162013b03f7820fc1072036b03aa81d5c0e56082d03cd81ca4113e0945059e813e407f2052f06868143c10660261052a80a2c0532028d0149837fc11c209a304d48276c13ba09df0101807341b3a080700068010c007e0097045283114191a0c950624804fc15c608e30092803bc01ee093f007d8037c1032047d0017404fe11e608f500d1404ee0fde08350417820fc01360aab0286826540a5e052b027b8182c1dd60a23050e80eac075201318225811341032010d809f8040613d604dc804dc20d41072083b01b5820bc09f20d850686801cc10660807052a8016e051a0b928022c0004106e0d490011820f4106a05d104178170413e6072b03ce81d5c19de083f041c820ec06d60755041681e6c0e520263069780d8c060a0297014a80a3c008a07bb004882aac15460ac30286814bc19e204fb041880904117a018500c48244c00b6081901638043402760dd501a780d54127a019b049c8181413460e8704b880ebc080e01010487803fc055a009a807fc1eec107a0807054180f2c016604c10477804c40422020e804dc2284052a0373076d80ebc14b6007d803e803fa00b708bd041c809040f7606090555814341142028f041e820d40ba205c104f981cac0f3a0757067781d54105a079b039483a341a7a0407068f8268c11960d9b06078300417f60c2505f982fb4112a0c2d00ac83b6c115a005b0403831ec150608f7047c802dc041e009b065840566188e0c9b06248083c1a2e08928048c0a64106a05d10417817040f36079d04168308c17ea089705f3830bc13e6072b03ab833bc0eaa072904a2813e40122052f0686822a40a1e0833062280dfc1bfe0c49010b8088c13b609dd044982b8c184e01518471830b4112a0bed05f983064184a014b84e1801ae1aa20bfa8022c0a3405320297018280d8c107e0263041b820f4106a05d104178170413e6072b03ce81d5c19de083b01b581d54105a079b03948046c1162006f004882aac1142050d0297814ac19e204fb01fc820c4048208bd00c2806241226014b0403818a402a208190163804ec00d60dd501aa8025c127a092500228055e193a02ba80a8c20bc106a072b03ce81d5c19de05c1041b8143419e20831045e827cc0a5603f90450822c4051a0299041e817440eaa082d03cd81ca41a4a0d3d04198268c11960605063d8066c11f2037f01078084c19360a6b00228025a029708bd0555822841162028d03aa820b40f360729052883b6c10320c9b069e8083c012708cb047c831ea01230299041a81744105e05c104f981cac0f3a0757067782cf409f20da90303814bc1a1a050f04198232406fe0dff01128238413520b5b063d822f4165e00d105058190400e3057d02ce401be106e083502e8820bc0b8209f303aa820b40f36072905c98024c01220b6505318201c00de007100228206415fe062906a9801cc155603ab069e82b04134608cb0419818140217019b00d1401ce09f2004981c8816520047000103cd81e74105a0c2305fa8225c17ce0c2f06a4820bc13e6072b03ab833bc107e0839041d80dac033a0305014c80a44004601fb06f282d8c1b7e0e2f031c8201c103207bb041b80b240b7e002d03f78012400e6014702d88052c08c2010b02ff82d6c13b609dd00cd817a4138a08330229812b406fe047502878053e12c2052e8085c19240c96010a80a5c191c0c86010a80a3c1fbc1032083f055582b441142050d01d58347c090e014582448050e0286014182298136a02170807001681fbc0f76082f041c816c4080e046b01f3825840a5e0d0d0287820cc02070ddf01bf401ce105e09f3040382064107e083b041c80dac033a03050717820dc0b7e002d016181eec054e0291014c80cec047a065b00398268c0206010b05554040e105e09f30403820ec1072036b00ce80c141c5e083702df800b40fde07bb015380a440532033b06d4816c4080e03e7008180824040a0b5b04188066c0bd204f30419804f60a5e012f828780dfa020707ef0403808f41076036b041780cc406520343009782dbc1b4a0833003fc25841a19007383f7820bc106e05bf03dd8206413e6082d03cd817fc0c02020900cd817a40662083301a180dfc16de050f0453829ac07ce0e9a8024c20bc1a92083702df820e4107e083b01b580674052e0305011e81e6c0f3a082d061182fd4112e0be70617827cc0e56075706778349410660261000e81744009a060505ad8268c1352064500e68050401a1001d841f820e41076036b032d80072005b07bb041780f741a46040702d882aaa003b0839041d80dac033a0299014b808f4005a001d046d826a413b609dd003f4008e1072083f041d80dac033a028f018280d8c106a0023002480b1403ee0d2706e480b8c1baa0b9903dd82064064a03150403801cc043e0ba901ab82f0c0fde026101328135c07ba0b970419401ce0f7605d10417817041072023d04f98181416b609a903228073401a20ad1045e801cc080d) (ReplayFast.packedGroup 2 0xcf102778155c1352055b03024001e00020023041e820fc1072083b01b5820bc1a92083700228001c00af0b21014282954197e02410132820cc007f056d024c4001e00020d490395820bc0f3a0757067781e6c105a0c2305fa8225c17ce0c2f001180114000e07bb03f7820dc107a083502e88170413e607550394820e4052e028f001f82aac1142))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x913006f402ee0a0e05130059c3adc106500a3856882aac103209f30691834f4028e09a302d581812008b05d104178170413e60839059082954197e02410419820c401a2) (ReplayFast.packedGroup 0 0xef822e812241482063c806fc20d4105e052f0678813ec10620241045e806140312))))
def a22 : List (Nat × Nat) := [(3,0x7f03e01e00c205c02c00d006002b01500a004802000c005a019), (6,0xb7c0fe07c03c01c20dc06002c011008503401800ac054028012008003001700b4052019), (14,0x5be07f03f01f00f007083541800a904401f40d006002b014009004001800bc05a019), (17,0x3f81f00f006102e016007d03401800a004802000c005a019), (22,0x7c03c01b00d706803001700b705a82c015e0880340120080028), (23,0x2fc0fe07803a419c0c005802bc14c08e04001fc0ec07102f010006e02e), (31,0x1fa0ee07603841ae0cf064813809802e), (33,0xbf03f81e00e9070837c1800b0053023810007602b010006e02e), (34,0xb803f41e00e106a830011008003f81a00c0050024010006002d), (36,0x7a03701b00d506202d410a054), (43,0xb803f41e00e106b832418008003f81c40d005002000c005c02d), (45,0xb882a00d003801a80b4052008), (53,0x19dc1b405a), (55,0x29c12807e83841800a804401fc0dc06803001580a8050024010007003001780b4052008), (56,0x7a03cc1b80d806b8354188054), (57,0x7a03701b00d506482d410a054), (62,0x13605b01d80ce03e01c00dc05e016), (63,0x6c035c19e0c904a822010a048), (72,0xb883f41c20d706103001600a904281fc0dc06002a014009004001800bc05a019), (73,0xb8823c0a003000e8064018008), (75,0x12c05601b007a03b01800b404800c), (77,0x7c03c01b80d806b83401800a804402140fe06802a012008003801800b4052008), (79,0x12a05681a807402e01680ac04400a), (81,0x7f03841b80d806b83241800b805a82a4110084030015c080036), (89,0x29c0ce06001fc0dc057028011808002f), (91,0x9602b00d803b01800b404800c), (93,0x5381920c7060021c0fe06e02b814008002f), (111,0x29812c06e03601a00c606002e014c0a504401f00e206002a014009004001a00c005a028), (119,0x1fc0f807303581a60b805b82d414c0a504b02540ec036), (128,0x3f81800bf05b02ac13c03e), (129,0xa704b819c0ae03f81dc0e2050027811805e026), (133,0x5381c20df06701fc0dc056028013c08c00e), (134,0x7f030017e0b605582780fe037), (151,0x29c0d7067032418e07f02f014009e02f), (152,0x7f03b81800b605802bc14c09e04701fc08002e), (157,0xfe07c03c01b80d806b83401800b005402200d0054024010007003001700b4052008), (158,0x29c0d806b834019c0c906202200fe05e028013c09002f), (159,0xa703380dc050027811803e017), (160,0xfe06002fc16e0b505982b813c03e), (161,0x1fc0c005f82dc16a0b305702780fe02f), (162,0x1fc0f606002fc1700b705a82b814c09e04b01fc06c02f), (163,0xfe07b035c1920c005c02d415c0a90440210080036), (165,0x19dc17605a), (167,0x6c03401920c604a822010a048), (168,0xc985bd061030014405a021010004401d), (171,0xf403e01d40e406402a0108068022009002800c004), (172,0x5bc06e027812408a04201f00c005d02d0150084022009002800c004)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 0 0xdf83158201c00e60aab056882a8c1586040700518037c0a3e097302ca803bc0b39
def a23 : List (Nat × Nat) := [(111,0xa604b01fc0fd07c03841b80d806a83401920c005c02dc1600a904401f00ec07503881800ae054028012008003601a00c005a028)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1955 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1955 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1955 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1955 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1955 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1955 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1955 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1955 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1955 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1955 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1955 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1955 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1955 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1955 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1955 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1955 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1955 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1955 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1955 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1955 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1955 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1955 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1955 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1955 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1955 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1955 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1955 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1955 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1955 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1955 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1955 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1955 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1955 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1955 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1955 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1955 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1955 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1955 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1955 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1955 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1955 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1955 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1955 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1955 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1955 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1955 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1955 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1955 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1955 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1955 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1955 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1955 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1955 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1955 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1955 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1955 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1955 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1955 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1955 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1955 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1955 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1955 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1955 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1955 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1955 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1955 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1955 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1955 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1955 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1955 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1955 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1955 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1955 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1955 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1955 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1955 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1955 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1955 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1955 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1955 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1955 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1955 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1955 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1955 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1955 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1955 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1955 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1955 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1955 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1955 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1955 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1955 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1955 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1955 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1955 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1955 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1955 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1955 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1955 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1955 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1955 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1955 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1955 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1955 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1955 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1955 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1955 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1955 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1955 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1955 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1955 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1955 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1955 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1955 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1955 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1955 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1955 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1955 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1955 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1955 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1955 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1955 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1955 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1955 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1955 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1955 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1955 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1955 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1955 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1955 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1955 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1955 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1955 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1955 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1955 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1955 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1955 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1955 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1955 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1955 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1955 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1955 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1955 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1955 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1955 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1955 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1955 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1955 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1955 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1955 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1955 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1955 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1955 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1955 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1955 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1955 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1955 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1955 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1955 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1955 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 29, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1955 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10269) : outRef i%2≠0 → outRef i/2<1955 ∧ newAt (outRef i/2)=i := by
  by_cases he0_80 : i<5120
  · by_cases he0_40 : i<2560
    · by_cases he0_20 : i<1280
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
              · by_cases he18_19 : i<1216
                · have h := routePg18 ⟨i-1152,by omega⟩
                  rw [show 1152+(i-1152)=i by omega] at h
                  exact h
                · have h := routePg19 ⟨i-1216,by omega⟩
                  rw [show 1216+(i-1216)=i by omega] at h
                  exact h
      · by_cases he20_30 : i<1920
        · by_cases he20_25 : i<1600
          · by_cases he20_22 : i<1408
            · by_cases he20_21 : i<1344
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
            · by_cases he22_23 : i<1472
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
              · by_cases he28_29 : i<1856
                · have h := routePg28 ⟨i-1792,by omega⟩
                  rw [show 1792+(i-1792)=i by omega] at h
                  exact h
                · have h := routePg29 ⟨i-1856,by omega⟩
                  rw [show 1856+(i-1856)=i by omega] at h
                  exact h
        · by_cases he30_35 : i<2240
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
              · by_cases he38_39 : i<2496
                · have h := routePg38 ⟨i-2432,by omega⟩
                  rw [show 2432+(i-2432)=i by omega] at h
                  exact h
                · have h := routePg39 ⟨i-2496,by omega⟩
                  rw [show 2496+(i-2496)=i by omega] at h
                  exact h
    · by_cases he40_60 : i<3840
      · by_cases he40_50 : i<3200
        · by_cases he40_45 : i<2880
          · by_cases he40_42 : i<2688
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
          · by_cases he45_47 : i<3008
            · by_cases he45_46 : i<2944
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
            · by_cases he47_48 : i<3072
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
        · by_cases he50_55 : i<3520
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
              · by_cases he53_54 : i<3456
                · have h := routePg53 ⟨i-3392,by omega⟩
                  rw [show 3392+(i-3392)=i by omega] at h
                  exact h
                · have h := routePg54 ⟨i-3456,by omega⟩
                  rw [show 3456+(i-3456)=i by omega] at h
                  exact h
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
      · by_cases he60_70 : i<4480
        · by_cases he60_65 : i<4160
          · by_cases he60_62 : i<3968
            · by_cases he60_61 : i<3904
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
            · by_cases he62_63 : i<4032
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
              · by_cases he63_64 : i<4096
                · have h := routePg63 ⟨i-4032,by omega⟩
                  rw [show 4032+(i-4032)=i by omega] at h
                  exact h
                · have h := routePg64 ⟨i-4096,by omega⟩
                  rw [show 4096+(i-4096)=i by omega] at h
                  exact h
          · by_cases he65_67 : i<4288
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
            · by_cases he67_68 : i<4352
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · by_cases he68_69 : i<4416
                · have h := routePg68 ⟨i-4352,by omega⟩
                  rw [show 4352+(i-4352)=i by omega] at h
                  exact h
                · have h := routePg69 ⟨i-4416,by omega⟩
                  rw [show 4416+(i-4416)=i by omega] at h
                  exact h
        · by_cases he70_75 : i<4800
          · by_cases he70_72 : i<4608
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
  · by_cases he80_120 : i<7680
    · by_cases he80_100 : i<6400
      · by_cases he80_90 : i<5760
        · by_cases he80_85 : i<5440
          · by_cases he80_82 : i<5248
            · by_cases he80_81 : i<5184
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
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
          · by_cases he85_87 : i<5568
            · by_cases he85_86 : i<5504
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
            · by_cases he87_88 : i<5632
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · by_cases he88_89 : i<5696
                · have h := routePg88 ⟨i-5632,by omega⟩
                  rw [show 5632+(i-5632)=i by omega] at h
                  exact h
                · have h := routePg89 ⟨i-5696,by omega⟩
                  rw [show 5696+(i-5696)=i by omega] at h
                  exact h
        · by_cases he90_95 : i<6080
          · by_cases he90_92 : i<5888
            · by_cases he90_91 : i<5824
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
            · by_cases he92_93 : i<5952
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · by_cases he93_94 : i<6016
                · have h := routePg93 ⟨i-5952,by omega⟩
                  rw [show 5952+(i-5952)=i by omega] at h
                  exact h
                · have h := routePg94 ⟨i-6016,by omega⟩
                  rw [show 6016+(i-6016)=i by omega] at h
                  exact h
          · by_cases he95_97 : i<6208
            · by_cases he95_96 : i<6144
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
            · by_cases he97_98 : i<6272
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · by_cases he98_99 : i<6336
                · have h := routePg98 ⟨i-6272,by omega⟩
                  rw [show 6272+(i-6272)=i by omega] at h
                  exact h
                · have h := routePg99 ⟨i-6336,by omega⟩
                  rw [show 6336+(i-6336)=i by omega] at h
                  exact h
      · by_cases he100_110 : i<7040
        · by_cases he100_105 : i<6720
          · by_cases he100_102 : i<6528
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
    · by_cases he120_140 : i<8960
      · by_cases he120_130 : i<8320
        · by_cases he120_125 : i<8000
          · by_cases he120_122 : i<7808
            · by_cases he120_121 : i<7744
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
            · by_cases he122_123 : i<7872
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
              · by_cases he123_124 : i<7936
                · have h := routePg123 ⟨i-7872,by omega⟩
                  rw [show 7872+(i-7872)=i by omega] at h
                  exact h
                · have h := routePg124 ⟨i-7936,by omega⟩
                  rw [show 7936+(i-7936)=i by omega] at h
                  exact h
          · by_cases he125_127 : i<8128
            · by_cases he125_126 : i<8064
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
            · by_cases he127_128 : i<8192
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
              · by_cases he128_129 : i<8256
                · have h := routePg128 ⟨i-8192,by omega⟩
                  rw [show 8192+(i-8192)=i by omega] at h
                  exact h
                · have h := routePg129 ⟨i-8256,by omega⟩
                  rw [show 8256+(i-8256)=i by omega] at h
                  exact h
        · by_cases he130_135 : i<8640
          · by_cases he130_132 : i<8448
            · by_cases he130_131 : i<8384
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
            · by_cases he132_133 : i<8512
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
              · by_cases he133_134 : i<8576
                · have h := routePg133 ⟨i-8512,by omega⟩
                  rw [show 8512+(i-8512)=i by omega] at h
                  exact h
                · have h := routePg134 ⟨i-8576,by omega⟩
                  rw [show 8576+(i-8576)=i by omega] at h
                  exact h
          · by_cases he135_137 : i<8768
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
      · by_cases he140_150 : i<9600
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
          · by_cases he145_147 : i<9408
            · by_cases he145_146 : i<9344
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
              · have h := routePg146 ⟨i-9344,by omega⟩
                rw [show 9344+(i-9344)=i by omega] at h
                exact h
            · by_cases he147_148 : i<9472
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
              · by_cases he148_149 : i<9536
                · have h := routePg148 ⟨i-9472,by omega⟩
                  rw [show 9472+(i-9472)=i by omega] at h
                  exact h
                · have h := routePg149 ⟨i-9536,by omega⟩
                  rw [show 9536+(i-9536)=i by omega] at h
                  exact h
        · by_cases he150_155 : i<9920
          · by_cases he150_152 : i<9728
            · by_cases he150_151 : i<9664
              · have h := routePg150 ⟨i-9600,by omega⟩
                rw [show 9600+(i-9600)=i by omega] at h
                exact h
              · have h := routePg151 ⟨i-9664,by omega⟩
                rw [show 9664+(i-9664)=i by omega] at h
                exact h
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
          · by_cases he155_158 : i<10112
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
            · by_cases he158_159 : i<10176
              · have h := routePg158 ⟨i-10112,by omega⟩
                rw [show 10112+(i-10112)=i by omega] at h
                exact h
              · by_cases he159_160 : i<10240
                · have h := routePg159 ⟨i-10176,by omega⟩
                  rw [show 10176+(i-10176)=i by omega] at h
                  exact h
                · have h := routePg160 ⟨i-10240,by omega⟩
                  rw [show 10240+(i-10240)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10269 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10269 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10269 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10269 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10269 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10269 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10269 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10269 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10269 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10269 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10269 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10269 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10269 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10269 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10269 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10269 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10269 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10269 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10269 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10269 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10269 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10269 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10269 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10269 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10269 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10269 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10269 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10269 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<10269 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<10269 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 35, newAt (1920+i.val)<10269 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1955) : newAt i<10269 → wantedMask (newAt i)=get4 s24 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
