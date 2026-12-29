import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x12a45690c384a8145cb622d48b440bec48c0b84478145047614ec2e011dc5122d0c2b614082b8115450313f84fd0a5c475130cb512d0844e2d68b5003080c1121cb4f2d00053112c43710d836309b0b3f0bdc0ba02e42f202e02b3013004a0ab82ad039409d027007e01ec07a00a8029 else 0x13384d019684d1196c4792e2cb882e0cb7c2de0b6f2d9cb5f2d54b491a6c3810e0838b194c38c1950b860c4831418dc6360c4c6a418d42e80b946181a3c6172decb5408682192d94b4703bcb590324b642d18084020c05a01645f02dd8b732dacb632d70b532d1440a155c30f12a851b) else (if page < 3 then 0x2980a0b29f8a632a1894329789462800a5c143050b142892a282892828b0a0824a4a3a2824a2922c4a1d22c08af286c8ad286888d21609fe215c9fa21589f92788925246498d24208cd227488320f85c02e44b922e40b7e2de4b572d2cb812e3cb7d2d58b4a14806e613c87131be8706 else (if page < 4 then 0x2cc4a471cc47351cf87321cec7411cf07431cfc7341cf4a4328cca372be8a342cbca3228d8b372844ae82848b2c2850a132b98b322bdcae42c4093124b892f2b7c9302bf0ae02bc890d26fc5dc17745e227505de17845e317949d526b0a8026bca852a8099528c0aa1288097825f4a1f else 0x8ac6851918612159449f0ccc50510fc7651d787591d447161c106f21b9c6d51b106b01a7c698198063b18a4620181057f15cc55a154052313d84d412d449311704260e683150ba429f08940f1032c0870174ac92ca0b3d2cf8ac42c90aa72aa0b3a2c74a8c2a34a8e2c58b3629cca74))) else (if page < 7 then (if page < 6 then 0xc4ba82e9cba51d687531d2c7491b246c81b1c6831a08644190c642190463e18f462d18b062a184060c18205631584560157455c14d053314c052c14a049b12684981250469119c466119046311803300cbc32e0cb432a0ca03270c983240c8c31c0c6c24b0928241090023f08e8231 else 0x214484c212c84a210483c21105091d287481d1c4911c0445a1bbc4421c086f01bb86e51b846de0bfc6a618942fe18906a30af069218042bb1a3868117c867d19ec67c10f851510f450110ec5000c400e903a02f30b900800ac42b0147c30d02d00b3028809f026803f00f403a00c0027) else (if page < 8 then 0x183856622904700b2ca9101acba6084c71920e020714b89b71d38afe2c8c7cf1fac7b907ec0191818551035c687272caad2928a0e1548a752898a242ce0a072814b342cb8b2b2530ada252cb132b64b112b60b0f299ca5a295c991222488620849932058960205495622b08a622888a0 else (if page < 9 then 0x24d48672734a922ab8b052ac4aaf2c7c91124409122c645b218c06482944a7a20b483719b42c210b442f1d186eb1b706db0c142d41d746322e905672e8c5102e8846e1284ba112807571b40670192861414dc46f0958b9b008409229346492b3451916d87a61f148c3080c9991034828 else 0x23cc8051b3884717d05ce25fc1d501b05771a68554155842b1ab057815e80d917b006301c03eb0fa80dd03383e80378429154c7ef2b048fc2c949c32bd884523fcad328608bb2c88abc2afc93721909df16a4869024490022cc08f22f886023048c8218843427dcac22af48e324d8871)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x161474d28ac6712120ab71d709c92ad86ab2bacb082bd0aec2c1cb0925bc89822d0ae92bb498a2c38a972bb8b0b2c34aa5198421827f4a4f0e243e10d6021c12ac71229e021704503a20f8866f0f4420f081487c15d45760d6c3640e007e81fa457c044890a151412824e450702d48ed else 0x15a05df0f1020900206661b5800d13f06f72c306f3065c11317a461b1084a84269cad4205011c20948e116bc45112fc651049035c222c3f20478a2f16741192c28a7c1a2caa627d8a8818d0a10046c3d527443a9173cacc29b0b2115ac06701904d22ae433527083370cec1002c78a99) else (if page < 13 then 0x1e5c76c2ca41381978ab8106c9700cac57417a8424029407701d468912e48fa049c357043c3ee1df48fb1b683e023a82c901e434f0f3416a0d9c5cd1e006cc045c77826247361f90a5426a056d2e74a810b141010b6011d029ca870f386c602ac9b32c5c64e0f903fa0f9485d00d05ac else (if page < 14 then 0x13183aa1ef865d0b583ba0d1c14709f09cf0cd8318089888129e48da12880a4028c78b20a40ed1eb49ad04406ae1abcaba2bc49542ad0a501dc87931e4480a0854257083020b2b5c8fd2e80b9e18cc61514e03380ce464b1db477c1f30792278c7951e6079b2be48b81e64ae728d4a40 else 0x8a082c0838204277886e0bd42a02a8804f247c7a80eb440c007028909cc25c0f007301f400a8042040226900da16fc73905d413003fc7fd1b1438e04940d515f49d304b07c21f047ed13583d60f2056a01242f8041c78c0d449da101c24e169811a06dc5240b6ca681cdc3f8040c7b8))) else (if page < 17 then (if page < 16 then 0xef43b206a41b611101ab0bb42ef0bb013e04d81390a846b40aa02a60ea0a442c1013223dc2161b6439d28a077623187fb0ec472b00047f61f8c926202495a26882702030169042880804181620e4034319dc14905204da1ca45971c9892c16c4a3d2aa834b0d043fd04248de0f3c7c6 else 0x134c6991e8017304cc4ac1b047ca07cc2340da87aa13a44ad129048027c84a51eac6651c60b3b2e54168059c1910afc27609c40330d2039f1b0c3bc195c39c053c384054434c0e9812e0fd86a2054014b1a28391057c3850eec3b00e8c12d1a341641b440cd04f43b40ad04820bac3b5) else (if page < 18 then 0x1a7059a16707d7228ca3b05e02610bc00240ab02aa025009601940971e348dc1fd4abe29bc69e16247d624087a921508f9215455f1dbc68c0c0c41610707e113ec82a225489223d09f326748351074a032684a5b22085ee2b3c177108849d12704cf05487c82acc1f016e0aa424386f4 else (if page < 19 then 0x9ac71503102671f001760dc86e8097c35e09a8516012c2e2237c417141828604982901e782cd23b090f20043fb2938a531914a8a168c9c6205c7942aeca830f089aa26b84b71ba46ec1d14a4c13e85b313dc50f03301532048181068c33c06a080d0ebc59b14fc7ee0430b1203f0789 else 0xbaa080442710a04d819546d814784621654714197c45f1a444b612e07d10088a460d402cc04c47d829b428d0a2c3ff1d9c0321c5c2ea)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x2ad8ab62ad8ab62ad830b18b4ab62ad8ab60408ab62670ab60e70ab618dcab62ad8ab62ad8ab62ad8ab62ad8ab62ad86d62ad83762ad8ab62ad8ab62ad83402ad8ab62ad8ab62ad8ab62ad8ab61534ab62ad863d11e400109480001c6472e08f423b1bfc2120b902cc07e87460d94672 else 0x2ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad80b62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab60a8cab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab6) else (if page < 3 then 0x2ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab612fcab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab6 else (if page < 4 then 0x2ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab60758ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab6 else 0x2ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad815e2ad8ab62ad8ab62ad8ab62ad80e02ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab61c14ab62ad8ab62680ab6))) else (if page < 7 then (if page < 6 then 0x16c8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab6 else 0x2ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad87f12ad89522ad8ab62ad8ab62ad8ab62ad8ab6265cab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab6) else (if page < 8 then 0x2ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab6 else (if page < 9 then 0x2ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab6 else 0x2ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab6)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab6 else 0x2ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab6) else (if page < 13 then 0x2ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab6 else (if page < 14 then 0x2ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab6 else 0x2ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab6))) else (if page < 17 then (if page < 16 then 0x2ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab6 else 0x2ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab6) else (if page < 18 then 0x2ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab6 else (if page < 19 then 0x2ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab6 else 0xab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab62ad8ab6)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x1f407a03b016fd02080f40770407a03b00ec101e80ec05b0407a03b01acec25b3b08fcec223e80ec06601bf4076033015f902080e4033e4082039014f902080e406b04072035014f902080e406f0407203700cc101c80dc0530407203701acdc223b80cc04e017ee03901b80cf901b80cc02fc80dc066027b301d80dc0676603701a80cfb01b80d4067c4082031008f102080c4053c4082031017cbc23f2f088ef01780ac04f2d094cb423fd80bc05600bec05a02b005f602f01680ae5211f9484477017809c00fb80bc052027ca02d0148097501680a404b8408202100fc1010807c0231f088db01d807c0376c03e01b005f601f00d802fb00f8074037f00e806c0175c06e01f00bd700f805c00fb807c02e007ae01f00c805f700f806402f3405a011006cd00880340176804401a00b9202900c802648064022009a4032011004c9008802400f48044012007,0xa650a370a0909db09ad097f09690953093d091008e308b508870859082b07fd07cf07a10773075d0730070206d506a80679064a061d05ef05c10593057d056705390523050d04e004b304860470045a042d040003d203a5037703490333030502d702aa027d0251022301f501c8019a016d013f011100e400b60088005b002d0000) else (0x3881bc09e02fe206f03380bf881bc0ce04fe206f03580bf881bc0d604fe206902480a6c214fb08536c2149b08506c213bb084bec212db084a6c211fb084470817c0ba059be057027807ef816c09e01fc205f02b807f0817c0ae04fc205f02d807f0817c0b604fae852fe817409a01dfa06102e8077e81840ba04dfa05d02d8137081740b601dfa06102e816f081740b604df206102c806708164092019f206102c8127c81840b2057c205902b81269e141a7847f7817c09e00fde04f025803e9a12da68446e813409600da584967813409600ba484b692111b204902380264811c08a009ae04f023801e7812408e007ca04d02481168213ba084de8212fa084b682129a0847e82111c102080e40438204101e80e7e810407a01dfa04101e80b7e810407a035,0x92a08fc08ce08a0087208440816080007ea07d407be07a80792077c07660750073a070c06de06b006820654062605f805e205b405860558052a04fc04ce04a004720444041603e803ba03a4038e03600332031c030602d802c20294027e0268023a020c01de01b00182016c01560140012a011400fe00e800b9008a005c002e0000)) else (if page < 3 then (0x3ec17a0bb059e082e416a0a9f906082e416f820b905b82d7fc1ee0bf05bdb82cc14e097f705f82dc1677e0b7059825efc16e0b3053fb82e416e0b3bb05b82cc067760b505980cedc16a0b3019f88304162091f106082c4153e20b10568247c41820b1056f882c415a0a9f105882bc123e20c105882bfc41620af054f882c415e0adeb05782ac117d60bb05782aeec15e0ab045f582b415608beb05782b41575e0ad055822eec15e0ad055dc82a414e089e7057829c10fce0b7057829edc15e0a7043f382bc1520a7af054829c10f6e0af054829f9415a0a9052f08304142091c10508264123820a104f82773c15e09f047d6827412208dad0488234117520990488226a4122089043c081c40c2041bf8586fa179be8586fa141be84eefa11fbe8446f6145bc8586f2141bc847ef2111fa07503280d7e81e40ea065f103881bc063e208103881bfc40e206f034f881c40de06d,0xa920a630a340a0509d609a709780949091a08eb08bc088d085e082f080007d107a207730744071506e606b706880659062a05fb05cc059d056e053f051004e104b204830454042503f603c703980369033a030b02dc02ad027e024f0220020a01f401de01c801b2019c01860170015a0144012e011800ea00bc008d005e002f0000) else (if page < 4 then (0xfd07c83d41cb0007883b81d80e806802c3c41a20b1038c041e20b1038c041e20d1038f883a4162071f107483440e30107883a40e3e20ed06881c6020f107681c7c41da0e9038f883bc162071f107783440e3fe0f107782bfc41da0cd056fe83c41da0adfd07883b419be20ed07282b7f41e20ed072f683ac19a0adf107683ac15bfa0f107683afc41d20c9054fc83c41d20c9f10748394153f20f10748397e41d20e7054f883a41ce0a9f1074839c193f20f1074839ff41c20dd066fc83841b20c9f907083641afe20e10688247c41a20c9048f8834419a091f10688334193e20d10678247c41c20d1067f8834419e0c9f1068833c19ba20cf063823e000c105f02f01700b00506082e4142041c105e8284083820bd05c81070417a0b9050e082fc142041c105f82c4083820bf05c81070417e0bd020e082fc17a0a1ff05f82ec13ffe0bf05d82dffc1820bf04fff830417e0b7ff06082fc177fa0c105e8277f41820bd056ff83ec17e0bbfb05d82cc157760b3055826efc1760b304ddf82ec1660ab,0xc140be50b8e0b5f0b2f0aff0ad00aa10a710a420a1209e309b409850956092708f808c9089a086b083c080d07de07af07800751072206f306c4069506660637060805d905aa057b054c051d04ee04bf04900461043203db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x13c09000f0042140ab9c0850276402140917408501d5602140593c08500f78830416607102080cfc41820a5038810404bfe07ffd03efd81efdc0efde06feb035f3819f940cbc2061df02fee8177640b3ae057cf027e681372c09792049c7023de80f6ec07772039b701bda80d6c40635e02fad016d580ae9c04f420219f00fce807664033220118f007c680362c0171200987003c041fe0f1060c041fe0f1070c041fe0f9078c041fe0fd078ff83ec1ee0bfff07d83dc1bffe0fb07582effc1fa0fb05dff83f41f60ebf907b83d41b3fe0f706b82dffc1ee0e705bff83e41ee0b7ff07c83dc1affe0f907b839ff41ea0e505afe83e41ea0b5,0x7c10792077d075b0739071706f506d3068a0641062c0617060205ed05d805c305ae05990584056f055a05450530051b050604f104dc04c704b2049d04880473045e04490434041f040a03f503e003cb03b603a1038c03770362034d0338032302f302c3029302630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 7 then (if page < 6 then (0x5801f8b1c0f811bbf581a77f81f807e03e7e03e00f8078fc03e01cfe00f0073fc07001f00c1f00e003c0183800e6060fc03e0157e00f0055fe06701f809df80ce03e013be019c0780276701cc09dc00ce030013b380aa04ef806601e0099c00cc03001333819804e0267e03200f8048e006401800919c0c80270123f017407c01d5d01cc075c00ba03000eae80aa03ace05d0138075f80b603e00dbe016c07801b7002d80c0036ce05b013806d740b601d00db801580600165601540599c0ac02700b2d81580360167002a00c0028a802a80a33815004e0145d02a0074028b605400d8051580a801600a3f013c07c00f7c02780f001e9e039807b8013c06000f4f015403d9c09e027007b3013c04c00f64027809001eba04f00e803d6c09e01b007ab013c02c00f54027805001efc04801f0021f009003c0043801200600084801540219c0900270042e812003a008540240050010,0xaa70a960a7e0a660a4e0a1f09f009ce09ac097d094e092c090a08e808b9088a085b0839080a07e807b9078a075b072c06fd06ce069f067d064e062c05fd05ce059f05700541051204e304c1049204630434041203e303b403850356032702f802d602a702850256022701f801c9019a016b013c010d00de00af008d005e002f0000) else (0x14e097043e3823c10f4e08f043cb823c10f4e089043c7822410f16087e6033f6073ee073ea073de06b015fb03781af7819c04fdc0de067ea065012f3035f3033eb033f3032eb032e7032df02d806fd817c0b77c0b604bba05b00ddd02d812ef81740b77c0ae017ee05f02bdf02b811ec815c02f7c0b2057ea055aa045ba055b2055b6055f406a025ea03901af2035012f501a80cf50198097d01a80cee80f403b7403a00df403a00df403a01bb203900cd900c8026c806402fc806402f5406ba80765803c0175803c0172c01a00bd8034017e00d005c7007801e7007801ee00f003c7004801fc012007,0x7490727070506e306c1069f067d066806540640062c061805f705d605b505940573055f054b05370523050f04fb04da04b90498047704560435041403f303d203b10390037c036803540340032c030c02eb02cb02aa028a026a02490228020801e801c701a6018501650151013e011d00fd00dc00bd009f007e005e003f001e0000)) else (if page < 8 then (0x78833c1780b005682140e2048afe0ba01d7703041760b00578238117888150028b4c01c00c4001f20f607403601712803280e00600290130023771ac6aa013c05e00ff507881d40e3ee0c8063821aaa013c03e00fb602d015806dfe0df04ffe03d41c80b403a7f837c19ffe0e106fda0270130084e106082d0142084c105a0284122084aa802f008803eaa002800de20d104881300917804001e40ec06803081240712c03600c005a02a0120032bf8156000f7070835c1a00a08003f41e80ec06e02f37c1ae0be05c02dc1650007c83d01e20d805c02a6f008003c81a00aa038b5057f05afd83ac157da0eb055fd83b41d7ee0e7053f4839c14fd60e7eb072f38397dc1ae097f706b831f7c1ae097f706f835f7c1ae0c7f706c835f641ae0c7df06c835fd41720b5f505a82cef416a0b3dd0508276e41320899904b8226d410b6a09d9d042da82666410b3a099ab04d822eac11e08bcb046822eac11a08b,0xaef0a8c0a670a1109ec09c7097d0926090e08dc08ad087e084c081d07fb07bf079d077b074c071006d406a2067d064105dd0586056e052404da0491043a03f003cb03a90387036503430321030c02f702e202c0029e027c025a0238021601f401d201b0018e016c014a0128010600f100dc00c700b2009d00880066004400220000) else (if page < 9 then (0x7b02f816e0b2053025b601700a004c82581110007083781b00d00504001f20f607a03601710007e83e81d80dc05e4001c20de06e03601a10007e83e81e80ec05e4001fa0fa07a03701790007e83e81e80ec06e70028413c09c04c02430014209e04e0260121c00c005082701300908003e41ec0f40740362000be05e02e0160040cc05d02d816604cce05d02d816604eff06082fc1680b3f807b83981ac0b6c80540260112086e606b032018e086bb81c80b405602a4cc0a803400e00623e07403601a00ca0440125840e806c0340194088024e86072e8471707503980d4066e8470307503900d4064e8470307303900cc064b4c09c00e5a604c0063b583f00f997c19804cd3865fc460ba01d65e311dfb05a00d31117eefd1744150028ba60ac0165fa2e9dfa2e882b0059dac1f0078dde0e00306b106b01580a9a7419c04ecbe0c802462305b00dae982a00515f8120010afc555aa8086042001aaa022810800aba05b02d01675fc19c04ee40640316cc076035c00205a028413e0910427f83c41c20c905a0244109d80dc066832818808caa802f00f803e000e106f03601a009d9e0480184082021afe085,0xd630d1a0cd10c870c3d0bf30ba90b5f0b150acb0a820a3909f009a6095c092008e408a8086c083007f407b7077a072306cc06b40668061c05d005ab05860561053c052404ff04e704c204aa04780453043b040903e403bf038d03680343031e02f902d402bc028a02580229020401e201c001ab016f011900d0009e005400180000) else (0x1fe0f105b82c015e0a60477c83841bc0d006082d0109fe0f1070833c14008e03077030416e0b0057823810f4803881940b004d024811bc41820ba05a02cc0e20418003fc1dc0de05f02dc1374e02f014009e04a023003a5006801c00c00520260045f010007d03a01b00b803cbc02000f207603a01a00b17804001e40ec06802c00e2f008003c81d80e806801c4b00d803c01800b4054024be02000fa07a03a01b00b97c04001f40f406c02e00f2f808003e81e80e806c01e4b00d803c01800b405400ca601b00b805002681280891002800c0040011007002290068028012408c04400458010006102f01700a0020b002000c205e02c01400414c036014009a04a022003220050018008002200e00658010006102e01600a0020a601b00b805002681100192803400e00600290130092f008003c81d00d005801c7202dc15e0ab0538213fc1ec0f1077038417dfe0f1070833c17c08eff07d03d81e20ee070ff83841b80d00608283f41e20e106f036019ba00b00500244118087ee06f033c1940c60477703781a00cf065031be81dc0ec0758328155d80b005682a814808c8003fc1f40f6077037bfc1f40f6077037817d0007f83e81dc0de05f7b02f81700b7059025b401600a00488238111e80bc05c02d41640a48002f81700b00500102e01600a905302901114a035016809c04b0057703781a00cf063023bb81bc0d006783181174a035016809804b0057602f01600ad0550232c01400910470230111b80d0066832818808cec06e034019a0ca0466802c012208e0460222480a401a00b0050025f607703a01ce0c60534001fe0fa07b03b817d0007f83d81dc0de05f6f02f813e09a04b023bd817c0b805b829812dd00b805802a414c088,0x13d91383132d12d71281122a11d4117d112610cf107810210fca0f730f1c0ec50e6e0e170dc00d690d120cbb0c640c0d0bb60b5f0b080ab10a5a0a0309ba0971092808df0896084d080407bb0772072906e00696064d060305ba0571052804de0495044b040203b9036f032602dd0294024b020201b8016f012500db009200490000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0xe6040d62073ec075035c1980cb05e02c015bac41ae05a02a7703a81bc0d7067823810f0007f83d81dc0d605f7f83f41e20eb06b032c1760b303e4001f60e106b03401410007f83c41d60de06b02fb580b7d60d6067832ff41c20dd06b7083741ac0cddd06b032f7c1ba0d6fb06e835be81bc0dc06b0328135d40d7066032c115ac0cf065822f5819e0cd065ef8358197c00dd06b8330139fe0fd07d835bf01f60ea06b82ebec1ac0cbfb06f835bfc1f60eb06b7f83ec1ac0bbb002000c205e02a8142aa053029006c03401700b0050026812401f0007f83b81bc0be05a02cc1560a78003fc1f20ee06f02f81680b3d6206102f815003fac4b4c16004001e40c205e02a0140041ac4b4c16004001f40c2054028008003f5f812004f007fe02e808203d016f1707c02b80f0071037fc03dc18e0b6ce05d027807400fb501100280134060029010004401d69822009002800c005e02d0106b12d415fc2c008003e81840bc05402800835881680ac054b4c16004001840bc05002681240419c0ae00f803f3817403a00f803fa01c80d806483181117c04001f40d805501e5f010007d036017c0b603cb002000fa06102d814004001fb50090020808403fac40be054027807e000f907083781a00b40500212000fd07083781a00b40500212e815807d02080f62007102480c0052020008803bdc16c0ae053823fb585e01c20d906482000ec06802080ded3155022005002480c00400110074001fe0fd07b03b81bc0d8063025bc41c80b405982a014a08403880ce9806c02e014009a00f005c001fe0ee05b82cc13e08e,0x1240122c121411b1117f112910df106f10250fce0fb90f8a0f5b0f2c0f0a0ee80ec60e7d0e410e120de30dc10d850d560d1a0cf80cd60ca70c780c2e0ba10b300acc0a8d0a0d098d095b091f08d308a4086807f5078f070206d0065d062e05f205a9055f050804a40465042603c2035e032202be02820202018f011e00ae00570000) else (0x197817403a8003fc1fa0fa07703b01820a1020c001e40e8068030816c0b005001c0083380aa01f007d401a007003000a0037203501980c805a02b01526607203501980c9680ac00a0034c816403601a00cec00ff04281a3fc1f00f107703ac1c20d6c104281a3481600a701840bc057028013c094020007554088014009a030014808002200eff07d03e01e20ee07303841a00c1020c281a00939e0c00428087fc1fa0f1077037817c0b7ff05f82d016609ff107703ac1c20de06b033c18d9e0af0488216aa05840d0058028012406002d010004401df00e807003401920858003fc1e20ee06f033c17c0910476902000be05a82c0081888aa80e806082c013208401b80bc04fa209102f815006002fd620e002f815009f698220084028013408202f010004401dac42c008003081700a002000fc001f20f6074026411397c2c00e0066032010005e0280082d3155022005002080b40400110074001fa0f407883701780ad8002f81780b004c81022005002680bc05a020008803bfc1fa0f607883b81bc0d6d204001fe0fd07d03b81d80de06e02db2f838019805d02b4001fe0f60770378177fe0ee074039c1ae0c60534001fe0ee06f035c1820b7d620e002e815809bfe0f107703b01d00d006082a78813409404401800b40400110076b12d3058010006102f01500a004d0106002f41740b40560286bf0440120087028013406002f0107883041740b605981c4083980c8062e901fa0bd05ac001fe0fd07b03b81d60debe02000fa07a03a017008203bd621600a402000d006102f81600a80500248080011ac4198071034017c0a8050026812406002d0100044011d08e2e0e503881bc05f0007f83e81dc0dd05f7202c413c01e8003fc1e20ee07083401820be05057f04f007b11027803d4e068833415e09e02f015c09e01e008803bfc1fa0fa07a03c41d80dcfc07d83b41ae0ba,0x1585156014ef1472144313fb13a61369133b12fe12ce1278125611cb115810db10b9108a10340ff80f950f660ed90e900e1f0dd50d550d0c0ccd0c4d0be70b9d0b2a0ab70a600a1609b2095c08de089f085507ff07a8076907060697061705ce055b050504e304b3045c03f80351029d0251020701d801670142011d0092003c0000)) else (if page < 13 then (0xaf048823c109140860427503981c91104001840b6050010007c02c00ee8471707281c40de04f8003fc1f40ee06b82fad40278120061010eb82e815609c04deb82780b401ebe02000fa07a038818409a03ca401a00c2057028012408c044c460e00600278043b00a003c01800bc05a020008803801755029c06e02f014009e00e0068026d302000c205e02800c004001f008803801a009c44055ae0177f83c41a00cf06082f811d6a0aa811005a8140092030010004401dac4b5016005a82000fa06102e81500a002000fd54088014006002d014808002200ecbe16007003041680b0050024411c08404001780a0020f106682d01600a004882381090007f83c41a00cf05f023ba11c0c0d40660326b10b002000fa07903081780a80500106902000ff07702d014009f0475a805a80700316982c008003081780a002000680275896982c008003881840a8049020808003fac42c008003e81c40c205e02a0124082020d6255408f03fc1820bf02f015004001f0075a805a810404201fc105b02d0166071020f883241820b4048823810988c348100077034019e09104201822007102480a40400110077883b81c80de067833419408d0424001fa0f407603801980bc04e7c03d41e20e405a01c7c41c80d0067827c109fe0fd07c83841680b3d203fc17e0b404fe5e0d203fc1c20d806782fc09a03bc4457fff07883b819e0c105d82df1100d0038018ba05b014009e04101d00c005202000f804401d6004001840ae050010007c0336a0aa811004e02600a0030016808002200e88014006002d010004401c00b8003fc1dc0e706b030416f6003881840bc0570248104041a741be071037818222080030815c0a003b010007c01c00bff07b03c41dc0c104fff83f01f20f107383901b1c80e206f03201680ac054027d8010006102a8140041fe0cf06482000f805d01058010006102e015c0a0020f1077037819e0cd065021f4014007003701800a4040011007001f2f0384142040,0x16a816791657163515c41578152e14ef14b31484142013bc137d1301128e11f411dc11c7117110f110570fe40f300ecd0e760e370db70d530d210cae0c210b940b070ac80a7f0a2909b6095f08ef088b084207f907b00773070006e80692066005c9056504d80474041d03b9037a02fc02b3025d01fb01b1015b010400ae00320000) else (if page < 14 then (0x2000ff07883a81bc0ce06082f813e08003b01bc0b004e02080dc05f88819c09003881b80c205e02780c005e020ff078830416e0b005782b4122084e8471706082dc16009104201c40de04fd6216006002000c205e02a014006002000f80671105001ca0c005b82c015e08003880ec060020b4c55407003381800ae04001c40a8050018008003f6981c00ce06002000a805002700c004001f0075540b081c40dc05e028013c082020008c001f60f707083401410007883b81d00e606e03341940c904f007b480ce04f02400f2076030815c082037010007b3813c090007f702f81600af0540284120089f707883a41ac0c905b4001e20ee076034016c0b0053828012208ec440ac0165fa08802b010006102f014006002000f804401c00b8a028012806002d0150080034011007002fb81820bb05b82c015e08e042622042e9c07883841a202d006e5e0d204001fe0ee04f82441090007f83c41c80bb04fe9c06402d80e206802080c005e029010004401df80e006b83300f805de040e006b83300bbfe0fd07883901bc0beff07e83d81e20e4070833c199e20ea07483901c00d904c4001fe0e4068033c17dfe0f1072038417c0b4059fb83c41c80de06c034019e0c905b0220109e20e406f033c19a08e0427883b81bc0cf0648238109e20ee06f033c19a0c904267024005e00fc4409000867024003e00fae048007c01ffe0fd07d839019e0c78003fc1c80cf05f023ae916a6e8169f4e0330099a70190048cbc0b601b5d22d3827803d6a413c01ed600ce0276803201600ab054024411c08604278833c1680ad050024411c084ee06f033c1920910427703781a00cf0668238109e20ee07482f81760b005782a414b3e09104782133c12208f04267827c11e084f1076839819ba00c1057828012208caf04f823c109e20ea0748327c41da0e6056f883bc1c80af,0x153e146513d8136812e8124e11b4110d10730ff30fa90f1e0e860e570df40dab0d200cfb0c540bca0b670b4f0b030a9d0a5309b90970093108e80885082f07e5078f070506af0659060305d405af05800551050804be04a6048e04690444041f03ed03c803a3033302d00287023101c1019201630134010500bc008d005e002f0000) else (0xd600ce04f003fc41d40d8068033018c0b6054029c130089043622048007c01f7409001d007c01fd80ea05e02e81600ae0568293c41ca0ad05482981119780c205f01d80bc04c02000f806e801360400104076037018009804001b00c805a000ff07703781ac0c105deb10a082000e206102a012408202000f801f2f06901e20ee057827c123e20ee06082bc13e09104265e0a003b81800af04f82000e203601800834810005802781200610200086aa053025c0ee074037819e0b805802a411c084036014009a04401d80c005e0110036220608184042011afc11004802100a004d02480c005e020008d200d00610280124088019008e220b002000c205e02801340920340107f83841a20c104f81c7b81bc0c105802bc14009f0424400e2050016808002200e005d5408f04400bc050018008003e01100765e0a003001740ac04001c40410007f83f41dc0d6057827e580ce05602a00d806502700f006000cd6211f078833c18009e03881bc0c20418003fc1fa0f10770304176071afe11e03881bc0bc02000f803aaa06902200de068833c1820b404701bc082020008803ad304401e20ee06f033c13c0840388140082030017808003c0110074041fe0f1077037819e0af0427883941c00de03881bc0c1e20e407002dc0fa07103781800be01fc4411e08802d013c05001b80d0060020008803a820ce05d02781200500180080019f80ba056010407bfe0e106002d41438882820ff07702f016a09f047014009e030010004401d0007f83c41a00cd064830415e0910424001ee0f107703901ac0d006683241820be0578244109f20f107083781a00c906082e01520a504267027812005e02e81640a004e01a00c2c010007a03c419c0c105682000f206102f014009c020c440f7067030416e0af053821809c03c01062207883b81cc0c105b82bc11608402080f4077410340178070030014809804001f00b001f480ff067030416e0af0270080037ac4aa811e04001f40c205e02800c004001f008803bc41c80c105b82c015e08e0425a60b0040419c06102f014009c02000ffc83c41820b00548298149888068021d203c41800b405802bc14009f04882100210005a82c0140040c4411002800d006002d010004401d55025c07103700dc06002f016803b2f030006b6a09f04001840bc05d02c814008202000cfc82e416b0007e83e41e20dc06c02f01700b5038e5f0b004001fe0f9072036017c0bc05c02d015206f03081780a8020c4408003081780a004101d80dc06002000f804401d0007e83b81ca0e006082f01700b20580284122084,0x1d781d461caf1c7d1c411bde1b951b221a8a1a3319a6194d18f7186a180616f716b8162b15c7154714fe149b143713b7135112fa127c11fc11981132107e0fa30f3f0ee90e6c0dd20d610d250ce90c350bb70b050a7b09fe094c08bf0825079a07290682061f059f054905240499045c03e90376035102c702a50227014c00a50000)))) else (if page < 17 then (if page < 16 then (0xa0030010003c01800828008002080f00700300104b806002f015009801d2e03700c005e02a0074b80dc03001780a804d2e03700c005e0260074e80f403c01d80a80353a03d00f007603200d4e80f403b01900a80351e02f008003e01a00747804001f00d005801d1e02f008003e0160074780bc02000f806802d7e04001fc0ec06e02f4d80ec03801b809802d3603b00dc06402600b5a82bf044016a090042014009a0300178082000ff07d03d81e20af8003fc1f40f6078833ed3030012008002800ec060029008803bb81600af055023b1103c41dc0cf06080bc01fac40d40660325000f207102080f00600290107883941820ba05a82b815be20e406f035c1a00cf066822c109e20dc06803341940c80467883781a00cf06682bc1090007d03d01b00b804101e00e0060020f1070834019e0cd06482100e30006082f816003d010f703901be0ce06582c015e084ee068033c18209f04265e0d20384142091f107203841bc0d6068033c19a0c40427403401920c405082672f06901c20a104fe5e010807c023fe0f10678334192084aa811e05d02d80bc054010007c01d5502c205e02800c004001f008803bc41dc0e706f033c1920c404255408f01bc0c205e028013c06002000f804401de20ce04802000e206102a814004001f0076701840be01fc441600a003e01ae08003e81840ba059028010406002000feb10be04001fe0fc07703901be0d705f02ec10007d03601940c2054b083f019c09004001c40c205e02800c004001f00769d08f03f019c09004001c40c205e02800c004001f0077f83801820bb057828410807102801000610007f833c15e084038e902000fd06082f816e0b00500210081e20e106082bc13e084038c001e20e106f0370182091d2040017c0ba05b02c00817e0af8003f41d80df06b02f32f030416c09002f014009204101d808003fac019c0b605602a013c08002f0104076030010007f2f85801e20d104882000bc020aa814102f014006002000f804401d920b4058028012208ecbe16007003200e205e02d0150082020e106782d0122084,0x17d8178e173716ed16a31659160f15c5157b153114e7149d1453140913bf1375132b129e1254120a118a114e10f510c3105f10090f990f430eed0e700e0d0dc30d600d170cd80c5b0c120bd30ba10b580ae50a720a0f097508eb08bc07fb0720067b05c7053d04f30475041f03c80371035c0312028501de0178010500bc003c0000) else (0x70837c0de02fbc01f40f207603781940b1fe0ee07603a01c80de068033c19a0ae04f024010988c2220c0037815004001f00762208800d006002d008803af808003e815408202dcbc0ff070030413c09102fe5e07f833c18209104265e2aa04781820ba05b02780c205e00755407f01b806002f01680a8021888182061010807ffc1760b404f82441094007f83841800b50186b10be03f01ae08002f810405b3a07f83f41c20d0067030414005f027010405e02d96019407803501800b4055ca0c105a82c01520a6ce06002d00fe06e030813806002dcf05a027c122084a3c3c34bac42c011e07002000a002000f803ba11698aa8141072838019c071028008003e00ecbc0ff077830016809002800e406002000765e0a002b01000380180080038018aa8141037014006002f0100046d31550180080037014006e03301800bc0400119781d80a003801b80c004c020008803800fac4b4c11f06002000c205e02800c004001fa0030010007101b80a4041fc0e0067017e800c003c80f0060020ddc06102f813f11050018008001d80c0052020d625a80a082000c205e02800ec04001f00770017c09e01fd625a808f01780a803b010007c01dac4aa816106b81e80bc05c02a00ec04001fa0030010007101d80b404169825e0c00400140060020008803b58850410007f03701840a0020ddc0d702d6b12aa04780bc05401d808003e00ed6255408f01780a8037010007c01dbb80b4056ddc06102f807f77169823c04f010007c01dbb80be04f00fda60a0030010007901d80c00416982800c004001f406e0300105a60a0030010003701800b404169828011006002000a0030010004401dbb81ac056b4c14104001e40c205e028008003e00ee040e00306002400a003c01c00c00400110070032aa04780bc05b010007c03200ea003000fa038018008348140060020006e030010005e7407a01e00ec06402a9d00f0076032015006a800c004000e0060020,0x1657162815d1152d14c7146e142413cb137f12ff1299125a121111c7116110bc1065101c0fac0f700f690f620f5a0f510ede0e440db70d440cde0c440bb90b2c0ad50aa60a5c0a2a09c4093709080895080807b1073e06d806b3064005cd05a80576051d04eb0485041f03b9033903140294026f01f2018c014200de0094004a0000)) else (if page < 18 then (0x1ac4b500b503c81840ba0598003e417c0b005002100810007702c015e0a00470103b81c80b705802bc13e0848003fc1dc0bb04f82381170007f83901bc0b405982bf58969823c05e010007c01dbb8aa811e02f007c03a011b081e80bc05c02d812803529023009802c00e004001ec207602f01600ae04600b47c0ec05e02c015c08c01694812805401a00700300174d02500a803400e006002e2205801c008003201600453c09402a00d003801800bee07202dc1600af0470213401680b0056828012208eff074039c16e0b00578213fc1fa0f9077037817dfa0f907b03a01820b5d620ff07b82dc0c20598002d41600af03f0103b81600af055027c1090007f83901a00cf0477f82dc16809f0488213fc19e0b704f826810fdc0c105d82bc15a08eee05b82c015e09f043de80fc07b0350168075dc0b0057829810c084bb01f80f0077033015ab807c02e816809801cce04f018409c021c4609e0480184043fe0cf05a027c1093201d00d8068033a804c0240112086ea05d02b015608acc056027011a08aee05802bc14c08eee05802bc1540a6c005f82e816c09ee605b02a014e086c004f0184043be0ce063829ffc1c20a104fdf82f416c0b3b9053824011344026012008bc80cc062d0023c0c0037817804001f007600278120021ff07081bc0599c0ac03781900599c06f03200be3c0b6037817807602000f803b1183fc1dc0e106082f8122084ff072038419c0c005f6b108003901c20d7068830417c0ba05b02c013c07d03d01e40ec06f027803bfc1ce0e106b034019c0c105f81bc0ca04e020ff83901c20c105dff83b81d60e106b033c19008fff070833c10a068,0x12f912a0124911f2119c114510ee1095103c0fe50f8e0f370ee00e890e320ddb0d840d2e0cd80c820c390bf00ba40b5a0b110ac70a7e0a3509ec09a30959091008c6087c0840080107c50788074c071006d40698065c062005e405b505860557052804f904c904a70443041403e503a9037a031602b00267017200db009f003c0000) else (if page < 19 then (0xb5055406702d412006f030817804001f008ff033c0dfc206f01780ac017888b501100480124068030010007c023dc0d006683041680af04882123c11004801bc0bc02000f803b2f030012006f02f013405e01fed40e503901a80cd5501c00cc037817804001f00e80471103001620af037817804001faa814102f00c004001f008e5e057829c072035cbc128057829c0de03800f805c00f97815e0a702080e40339781c20b0055829c12208ecbc0ce05802ac14e09e048823809c021ce05a82cc09c033cbc0ce0578138042011aa81100268124060020008803aaa04b825006802080ec06e02f01480471183fc1c20cf06082fc11e084c44140060020006002d0100062000ff07703981680b304f823bb81c20d7067833019208fe106f034019a0c105a0213fc1ae0cf04001f00ba0208003fc1c80de05f02d0167fe0fd07d83dc1c20b4059f7034019e0be04f821009d0007f83901bc0c105bc001780b00578280081fe0fd070834019e0a08003fc1c80b304f8217901bc0d006782381090007f83f41c80de05f4001fe0e406f02f816f40060020006a0208003fc1c80b704fc001fe0e405d827ff01c80de06a033019009c02eed40ea07301c80d4066ed471707301c80cdda8e06072c00596000cac808100065888ba20b401a6f01e00b405402000880380191e05b017807602000f803b8013c090042d5408f040019c0c105a82c014005e027007c01da70b4c0d104882000fe06e030813c04000eaa814102f010407603301800bc04001fd803c01800bc05a02a013009001ddc0ec07583781a00cf06682132f050018008002e80dc0600208003fc1c20d00580280108040bc02000f206802b8124082037ee05c02dc1640b0057829810969818006f02f007c02200e8003fc1f80ee07383781af6008f038013c090008003bb81c80b005782b411c084,0x152414971475143913b9135612f2128c124d11da1174111b10dc1069101d0fc40f440f080ebc0e560dd60d700d0a0ca60c500bfa0ba40b4d0af70aa10a570a0d09c4097a093108e7089d0860082307e60784073806f906d406bf06aa06950681064f05ed0596056704cd044003c0035102ee0288022401c0015d010400ad00560000) else (0x3b584001e20ee07603a01980c8062030417c0b605a02c015e0ab050027812208e0468210100071030810406002e01500a404c02100f004001e00c00367030416009e042008403e00fc005a80872f030004340060020006a030cbc14e06402d01600a004f824410806e02f013fb501c80d406603265e02000d6bf82a0068028ff05802b414008402068033c19408e037f4238b82c015208e04201bc09f6209101600a377830414009103c81640affe0c1058027c11c08402080bbfc1ac0c104f823810802ede05a02cc15e0a004f8212300c004c02000b004401c008003c001dc0e8073038419a0b0ed616007b03941b008003081780b6049010007f2f05002000b505802bc15608001b80c005202000c6222aa044015e0a704201240400110076782bc13e084c460c005ae2205802bc13c021008e220308084023ac422208003f81b80c2020dde0af04202071103b01ca0ce05782ac11605e02700c004001f008803800ffc06fa004e80de03b01a80a804001a,0xb9609b709540932090d08d0083607f707d207a00757071b06b50686062d05ca0574051e04af045803be031702970268024301f701c5016c013a007900640000))))))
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
noncomputable def rootMask (i : Nat) : Nat := if i<2986 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010002510000001112405188014002601100020002000000020001464240019040
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<2987 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<2987 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<2987 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<2987 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<2987 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<2987 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<2987 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<2987 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<2987 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<2987 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<2987 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<2987 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<2987 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<2987 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<2987 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<2987 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<2987 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<2987 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<2987 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 31, refAt (1216+i.val)<2987 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1247) : refAt i<2987 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<2987, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1247) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<2987, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1247
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59835180166026e005983da8016608760059831380166083a005983308016604ca005984c18016607c20059835d8016601fa0059807c8016602060059808380166020200598082801660e060059829f8016601aa0059806c8016605f200598352801660d4e005983678016612b6005981fc80166015a00598012801660086005980388016601ea005981ea801660ec60059801d80166003e0059804c801660ff6005983f5801660bea0059802c8066606de07ee807ac215401eb043b007ac189c01eb041d007ac099401eb0983007ac0f8401eb06bb007ac0bfc01eb00f5020c404de1246013780288249201eb0855007ac215c01eb06a3007ac005401eb0031007ac1ed401eb043b007ac189c01eb041d007ac260c01eb03e1007ac041c01eb0265007ac1a9401eb06a7007ac000c01eb095b007ac266c01eb0025007ac092c01eb091d007ac1fac01eb04b7007ac1dcc01eb0353007ac156c01eb042b0414400be10ae002f842a800be04a2002f807e800be01f2002f83e9800be05f2002f821f800be0876002f8313800be083a002f8132800be0faa002f84c1800be0206002f82f4800be10e2002f835a800be07c2002f835d800be0d4a002f8083800be0462002f84ad800be0086002f8017803d60cfa00f5820d803d6044600f583fd803d601ea013780c7804de06660137826081cfa01eb0857007ac215401eb0853007ac260c01eb0103007ac17a401eb043f007ac21c401eb043b007ac1ad401eb0265007ac0f8401eb06bb007ac1a9401eb0627007ac107401eb041b007ac000c01eb0223007ac19f401eb0231007ac0ecc01eb03b1007ac1f5401eb023d007ac088401eb05ff007ac04dc01eb0037007ac1b7c01eb015f007ac077401eb07cf007ac22e401eb0587007ac03d4033304b700ccc156c0333057b00ccc16b40333019901c1c069c0f250333842b80cce10aa0333842c80cce00b60333813280cce01fa0333807c80cce0fa60333817c80cce087e0333821d80cce0faa0333833080cce1306033381f080cce04420333808280cce0c4a033382d880cce0ede0333847b80cce0d460333813380cce04aa033382c380cce002a033383f080cce0cf2033381b8817d2026f0855009bc215c026f0239009bc260c026f0103009bc17a4026f043f009bc21c4026f043b009bc1ad4026f0265009bc0f84026f06bb009bc1a94026f0627009bc1074026f041b009bc000c026f0223009bc19f4026f0231009bc0ec4026f07d5009bc08f4026f0221009bc041c026f05ff009bc00dc026f06df009bc057c026f01dd009bc1f3c026f09ab009bc22e4026f0587009bc03d4026f04b7009bc156c026f0383009bc16b4026f04b1009bc1b3c026f013701fc403d610aa00f5842b803d6020600f582f4803d6087600f58313803d6083a00f5820d803d6130600f58110803d6020e00f58132803d6049600f5822c803d6133600f582d6803d6002a06a28017c215c005f08550017c0ecc005f043b0017c189c005f041d0017c0994005f07d50017c040c005f05e90017c041c005f03730017c03d4005f04190017c17fc005f003b0017c00bc0ff50231842b808c610aa023184c1808c607c20231811a808c60ec20231827d81cfa005f08570017c2154005f00fd0017c03e4005f025f0017c1f4c005f02f90017c10fc005f02650017c0ecc005f08910017c03d4005f05ff0017c0ccc005f06a30017c040c005f05e90017c10ec005f06270017c1074005f03730017c1064005f09830017c21c4005f06b50017c08dc005f002f0118c0fe4046301630118c073c0463085f0118c1734046308b90118c105c046303dd0118c161c046309250118c08c409e707b50279c007c09e704f302cec00940b3b007102cec022c0b3b07eb02cec26040b3b00110311413ce10aa04f3842b813ce10b204f38429813ce130604f38081813ce0bd204f38448813ce01fa04f3807c813ce0fa604f3817c813ce087e04f38438813ce087604f3835a813ce117204f382c3813ce0f6a04f38313813ce083a04f38132813ce07c204f3835d813ce0d4a04f383af813ce0e8a04f3834a81a9a066708570199c2154066708590199c260c0667025f0199c2244066703e10199c0994066703b30199c15dc0667056d0199c040c066705e90199c03f4066700f90199c1f4c066702f90199c10fc0667043b0199c189c0667041d0199c0dcc066704190199c21c4066706b50199c1984066706bb0199c1a94066702210199c0414066701910199c13cc066704c10199c1974066704ab0199c232c0667073f0199c06bc066702690199c161c0667098b0199c1a9c0667001f0199c256c066700710199c184c066707ef0199c0dc40be90223842a8088e10ae0223807e8088e01f20223812f8088e0fa60223817c8088e087e0223821d8088e0c4e0223820e8088e0206022382f48088e1122022381328088e1306022381f08088e0d76022381d88088e04420223833e8088e0836022380188088e0d46022382d68088e08b2022382ad812da01eb0855007ac25f401eb0221007ac0f8401eb057703b74039610b200e5807480396008a00e5802180396099e09028024c2154009303d9034c4002610aa0009842b8002610b200098024800260702000981f880026130e000981ec800260ca60009831d80026053a0009814d800260b0e0009814b800260526000982e48002608760009807a8002600be0009832a8002601ca0009807680026099200098277800260ffa000980048088e06660223821c8088e0862022383508088e07ee022381188088e00f6022384588088e028e043c80f3c215403cf085700f3c1b9c03cf03d900f3c079c044701f70111c08ac044708fb0111c0124044708af0111c1f5c044703810111c19f40447013f0111c088c0b3b022902cec08e40b3b023702cec1dfc0b3b03f102cec261c0b3b079102cec08f40b3b01bd02cec10ac0b3b01f302cec07bc0b3b063b02cec194c0b3b059d04dec15f4137b02fb04dec24ac137b022d04dec26ec1379) (ReplayFast.packedGroup 3 0xf5817c803d607e200f58215803d6131600f5829f803d60f5e00f5826a803d60b8200f580658182200b30855002cc215c00b30859002cc260c00b30221002cc1ab400b3018f002cc064c00b30103002cc17a400b303e1002cc24f400b301b5002cc06cc00b301f3002cc07ec00b30945002cc1af400b30265002cc1aec00b300fd002cc03e400b30107002cc040400b3043b002cc1a8c00b305ff002cc189c00b306b5002cc161c00b3041d002cc1ed400b30137002cc067400b30059007ac10ac01eb080f007ac0b4401eb02d7007ac0bac01eb03f1007ac256c01eb044f007ac0be401eb00ad007ac010c01eb064f007ac1b3c01eb00f500ccc02640333076301fc4016610aa0059842b8016610b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x85900ccc215c0333009900ccc260c0333089500ccc003c0333021f00ccc06cc033303e100ccc04040333026500ccc16e4033305a700ccc02b4033300a300ccc093c033304cb00ccc12d40333025900ccc092c0333047500ccc095c09ed00f5842a803d610ae00f5842c803d604a200f584c1803d6020a00f58313803d6083a00f58330803d6087e) (ReplayFast.packedGroup 0 0xccc21540333))))
def a0 : List (Nat × Nat) := [(4,0x1ac41c00ce06082d81680b005782ac13c0910470234108041014809804001e), (23,0x72833c18208e037819009a02f), (36,0x33c1820b4056824411c084), (44,0x32f039019e0c104701bc05e00e), (114,0x97838013c090018008001c00c), (122,0xcbe622070033c0de04d018007c02200e), (155,0x100076037), (204,0x38419e06f0328134092030017808002200e), (243,0x6883381820b405802bc13c08d04200a404200f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff823b807fe079201ff82a9807fe07da01ff80ff80cc60af20331821680cc6017a05fa8196c0efc065b03bd023b40cae10a6032b82cd80cae0406032b822580cae077e032b81de811da040708530101c21540407059b0101c076c0407020301e440ca610aa0329842b80ca610b2032984c180ca6020a0329813280ca604b2032982c780ca60b8a0329813480ca6106205608100c214c0403059b0100c260c040302650100c2364040302010194c1c240653031b0194c11e4065303a902b140c7610ae031d842a80c7610b2031d842980c760f4e031d821b80c760862031d835580c7602b2031d84c180c760442031d813280c760e92031d816280c7605b6031d834e80c760206031d82f480c76020e031d808280c761066031d838180c7601c6031d835a80c7609a6031d826a80c760cfe031d812b80c7604b2031d817f80c7611fe031d82cd80c7605c2031b842a80c6e10ae031b838481c1a05ff0855017fc097405ff069d017fc18ec05ff03d9017fc0b3c05ff0653017fc02e405ff05ab016a40b6610ae02d9822180b6605e602d9817180b6601f609b08168c215c05a308550168c0b0405a3043f0168c224405a3065f0168c1e4405a309830168c088405a302650168c05dc05a3020b0168c03ec05a302310168c1d2405a304430168c0bcc13610231842a808c610ae023184d7808c602b202318083808c6020a02318132808c60bfe0231827a808c600ee023183fe808c6048a023184b482422041708550105c215c041709af0105c260c041702210105c041c041701050105c09940417069d0105c0b8c041708d50105c1d24041705750105c17fc041704f50105c01dc041703c70105c09140ff90177842a805de10ae017784c1805de044201778132805de095601778243805de0b5a017782ee805de0a9601778105805de088601778179805de05c60177807d824ba00cb08590032c215c00cb08550032c08b400cb077b0032c041c00cb00250032c136400cb02250032c046400cb09830032c189c00cb041d0032c1e1c00cb01050032c24dc00cb02210032c040400cb02650032c1b5c00cb01150032c08c400cb00810032c1ff400cb006500bbc017402ef033100bbc0fe402ef04df00bbc09a402ef036700bbc0b4402ef03e100bbc03d402ef07db00bbc12ac02ef0177035140b4610ae02d1842a80b4602c602d1802e80b46048a02d1812080b4604ca02d1844880b460cbe02d183c880b46058202d1821f80b4612d202d1835180b46121202d1824080b46094202d18349813d2058308570160c0be4058304270160c03ec0fa50231842a808c610ae02318083808c6020202318082808c6045a023183bd808c61246023184d7808c6065202318196808c6087e0231807a808c609be0231817c808c6084e023181b3808c601f607d2808ac2154022b0859008ac215c022b0105008ac041c022b0627008ac1074022b022d008ac1dec022b07af008ac1354022b00cd008ac134c022b0251008ac188c022b00cb008ac146c022b026b008ac260c022b026d008ac040c022b0101008ac1984022b0357008ac042c022b0231008ac248c022b0925008ac26bc022b0329008ac0cac022b0411008ac10fc022b00f5008ac0be4022b079f008ac14a4022b0119008ac114c022b00b9008ac137c022b089d008ac045411890251842c80946063a0251818d8094609b20251801281fa2046308550118c215c046308590118c0d64046303550118c0d5c0463025f0118c0414046301070118c189c0463041d0118c08b40463077b0118c1ebc046304d50118c032c046304d30118c095c046307870118c09ac046309830118c0994046302410118c24dc0463010b0118c0204046302210118c0f8c046307fd0118c0914046300670118c01940463005d0118c0fe4046303c50118c0b040463042d0118c1e94046302d90118c2514046306190118c24bc046305570118c1534046303e10118c1a2c046302e10118c12cc046300ff0118c1eac046302390118c197c0463003d0118c21840463014b036f4088e10aa0223842b8088e10b2022380828088e020e022383138088e083a022381168088e0ef6022383d78088e09aa022382698088e0466022383118088e0e560223818e8088e0f5602238012813620333085700ccc21540333035900ccc0d540333026b00ccc260c0333010700ccc04140333010b00ccc0204033303e300ccc1ff40333024500ccc019c0333006500ccc0174033303f900ccc0f14033302c100ccc10b40333020b0496403d610ae00f5842a803d610b200f584c1803d6020a00f58132803d60c4e00f5820e803d60cc200f5836b803d6087e00f5817c803d607e200f581f0803d601ea01998220806660d7201998212806660042019982158066613160199829f806660f5e019982698066609aa0199805c80666085201998294806660a36094c8010c215c004308550010c2164004306d70010c0994004309830010c0f84004306b90010c15f40043044f0010c0fc4004302fb0010c0bf4004301af0010c1f240043065f0010c1644004304130010c189c0043041d0010c1984004308950010c088c004307bb0010c1f34004305790010c19f4004304190010c18140043097b0010c00840333024f036d403d610ae00f5842a803d6130600f581f0803d604ca00f58119803d60dae00f58116803d6087e00f5817c803d607e200f5817d803d605fa00f582be803d6089e00f58128803d601ea019980d980666043e019983cd806660cbe0199807c8066601fa019982c8806660fa60199844d80666119e01998361806660446019980cc808c6084a023183d6808c612a20231833d808c60a96023182f5808c60bb202318257808c60382023180e8808c606fa023180bb808c60a1a0231835f808c608f602318202808c60f720231845a808c607ba02318235808c602c6023180be808c60e5a07188111c21540447021f0111c08cc0447022d0111c1c5c044708970111c009c044702410111c2514044708850111c105c1249) (ReplayFast.packedGroup 3 0x333811080cce01f60333834e80cce05b60333813280cce0e920333816280cce082a0333820e80cce01fa0333832f80cce0f22033383d380cce0652033381ae80cce07e20333817d80cce1256033381aa80cce05820333821f80cce0876033380ac80cce089e0333813080cce0206033382f480cce0d46033383c980cce063a0333811580cce0ef6033383eb80cce115e0333819580cce0c76033381ec80cce059e0333832980cce03fe033380c580cce031a033381ee80cce06620333833e80cce1162033381bb81252066303730198c0e04066308a90198c04a4092901ff842a807fe10ae01ff842c807fe130601ff8110807fe020601ff8082807fe035601ff8122807fe065a01ff833d807fe03b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x26501c1c1f5c0707010301c1c17a4070704f901c1c19f40707038101c1c22bc0707013901c1c1e440707098301c1c08840707074901c1c0b14070702db01c1c1a740707063b01c1c0f64070702cf01c1c23ec0707049501c1c07fc070704f501c1c1c940707045b01c1c06940707072701c1c0e5409510333842b80cce10a60333842a80cce1306) (ReplayFast.packedGroup 0 0x1c1c215c0707085501c1c05640707))))
def a1 : List (Nat × Nat) := [(16,0xd62622070833c19a06f018007c02200e), (50,0xc4411f03e81bc0c205e01a808003e011), (122,0x32f988819e06f018007c02200e), (138,0x62203e81bc0ca06102f008003e011), (187,0x6f03381820be05b81f00de06a), (204,0xe2e6220a004001ee0e406c02d00fa06f032810406a020), (255,0x3b59ac41fa0e606e030417c0bc05802ac14006f0308150092020), (256,0x4001fa0f906c02f816a06f), (257,0x10007e83941b80b5), (261,0x19782800df067030417c0b705a01f00de06102c813806a020), (273,0xc440ce03781840bc034010007c038011), (280,0x19782800c105d02dc1680af04201bc06a020), (296,0x2f016406002000f806402200e), (352,0x69d06701bc0d4064), (360,0x2800ce06082dc16808403e01bc0d4064030816406a020), (364,0x1f80ce03e01bc0d4064), (383,0x3381820b4058024411c08403081740b204e), (397,0x4001fa0f906e03601780b5), (398,0x62207e83381820af037818409c04101b808003e00e), (404,0x35895502000dd05f01bc0c205e02a00ec04001f), (405,0x74238184001fa0dc05a82ac0d4064), (406,0x2000fd07583701780ab), (408,0x1cc0b605802ac14e0a004c824411c08b), (409,0x1fa0ce06082d80de06a033818404001f), (449,0x3b598881fa0e606e03381820b705a02bc12208e037818409c020)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4270199c0414066702650199c19140667053d0199c1694066702cf0199c0f4c066702e10199c1a9c066701d10199c077c03f90077842a801de10ae00778083801de020a0077803b80cce00ba07fc8156c2154055b08570156c2164055b02330156c260c055b03df0156c0b74055b08bd0156c0414055b025b0156c109c055b043f0156c10ec055b04370156c10c4055b06ab0156c1a74055b02db0156c20cc055b00e30156c1354055b04d30156c20dc055b04150156c1074055b01070156c0a14055b072b0156c25fc055b09af0156c082c055b0703015e4098610aa0261842c80986082a0261820e8098602ca026180b18098602be0261814280986055a0261832b80ad2001708550005c215c001709830005c0884001701cb0005c002c04c301590130c197c04c300ff0130c224404c3029b0130c097c04c303e5049d4072e10ae01cb84c18072e0f2201cb80c98072e0cbe01cb807f80a6a001708550005c215c001709830005c08840017000b00e5c197c039700ff00e5c22440397029b00e5c097c039703e5049d4002e10aa000b842b8002e10b2000b801c8002e0206000b82f48002e1306000b81108002e020a000b81328002e047a000b81308002e0656000b82c38002e0d3e000b81508002e0876000b82278002e087e000b817c8002e0582000b81f88002e04be000b817d8002e1276000b817e8002e04b6000b830a8002e001601cb837c8072e0dce01cb813f8072e0ce601cb80e580cce0cea033381d380cce04220333833d80cce11b6033381aa80cce038a033380e380cce051e0333815180cce084a0333831b80cce017a033380708134a0397085900e5c21540397085700e5c161c0397043b00e5c10fc0397098300e5c08840397093b00e5c18540397025b00e5c0be40397010300e5c04140397026500e5c158c0397054d00e5c15d40397061900e5c099c0397020900e5c23540397067b00e5c0a8c039704d300e5c07540397011300e5c11bc039703ed02754002e10ae000b84298002e10aa000b81958002e0b0e000b821d8002e087e000b84c18002e0442000b812f8002e1276000b830a8002e04ca000b80818002e0bd2000b83e08002e05f2000b82c48002e083a000b83a48002e052a000b834f8002e053a000b83c98002e0526000b81998002e0456000b833f8002e04fe000b83398002e0396000b82a68002e0aea000b82148002e04ce000b83748002e0546000b81028002e0cf6000b80ea8002e0966000b83c78002e0472000b81c28002e0296000b81248002e0832000b81488002e0016091e80e5c21540397085700e5c21640397058700e5c10ec0397043f00e5c260c0397022100e5c24ec0397061500e5c1a7c0397010300e5c17a40397067f00e5c19cc0397027f00e5c08ac0397025b00e5c16240397041d00e5c041c0397010500e5c09940397067500e5c0e9c039703a100e5c0ea40397021100e5c19ec039701cb01aec0d5406bb028f01aec180c06bb041b01aec0dec06bb048b01aec071406bb01c701aec0a8c06bb042501aec18dc06bb00bd01aec038409a50355842a80d5613060355813280d5603920355809e816ba0397024500e5c018c0397005f00e5c0a8c0397028f00e5c072c07e90333842a80cce10ae033382c380cce08760333821f80cce05f2033381f880cce05f60333817e80cce04be0333815080cce089e0333808180cce020e0333808080cce04ca033383eb80cce115e0333848080cce134e0333811c80cce046e0333814880cce051e0333803c80cce00be0333801680cce09920333801f81392065708570195c2154065708530195c08f4065709830195c0884065702650195c1d24065701030195c17a40657074f0195c0f94065706870195c16b4065709a103c9409861306026181368098605be026184988098605360261812f8098607ca093a801cc215c00730855001cc214c00730983001cc088400730265001cc1d2400730103001cc17a4007300fb001cc03f40073065f001cc1e4400730159001cc00e404c3029b0130c1d3c04c303e50130c1a1c04c305ad0130c26840f250039842b800e610aa003981aa800e605820039821f800e608760039807e800e60cbe003980ac800e60f220039807d800e60d3a003981f8800e6130600398110800e604ca00398119800e600720261811a80986131a0261845e809860d6a0261821580986037a058a801cc215c00730855001cc214c0073035d001cc03ec0073069d001cc0fc4007302fb001cc24ac007300fd001cc197c00730159001cc1e4400730415001cc107400730355001cc0b040073043f001cc260c00730221001cc099400730749001cc0b14007302db001cc0d9400730363001cc098400730107001cc04140073032b001cc10ac00730895001cc0f7c007304c3001cc12ac007305dd001cc23640073045d001cc09a4007306a3001cc1e4c0073042d001cc15e400730079001cc018c00730023001cc1ff400730095001cc025c007307e3001cc1fcc00730015001cc00e407a9032b842a80cae10ae032b842c80cae0466032b81aa80cae0582032b821f80cae0876032b821b80cae0862032b835580cae01f6032b820a80cae083a032b807e80cae0cbe032b84c180cae0442032b813280cae0e92032b816280cae05b6032b834e80cae0206032b82f480cae020e032b808280cae0f4e032b819980cae06560395811580e560cfe0395841980e56106e0395814280e5612fe0395807180e5604620395826980e560e5604d48195c215c065708550195c0ccc065709830195c0884065700fb0195c1a74065702db0195c0994065707490195c0b14065704150195c1074065700fd0195c197c065707910195c1e9c065703290195c08cc0657035d0195c0fc4065702fb0195c24ac065703550195c0b040657043f0195c10ec065701590195c113c065702610195c040c065705e90195c041c065707d70195c13e40657071d0195c0cac072b067d01cac106c072b01db01cac0e0c072b06e701cac26140509) (ReplayFast.packedGroup 3 0x20b841b8082e01c6020b80128082e00e6020b82698082e09aa020b81308082e055a020b81008082e07b2020b81aa8082e11fa020b81998082e0d52020b84908082e00ee020b810581a8a06ab085701aac215406ab085901aac040c06ab05e901aac0f6406ab010501aac03fc06ab023301aac22f406ab04d301aac0b7c06ab069d01aac0fc406ab02fb01aac24ac06ab042701aac10fc06ab043b01aac224406ab025f01aac0b6c06ab098301aac088406ab042d01aac18c406ab09a301aac14f406ab072901aac14a406ab06a901aac0ad406ab002301aac248406ab003704c04080604ae0201810080d5611fe042c8199c215c066708590199c2154066702330199c22f4066702db0199c1a740667))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x20b82138082e087e020b821d8082e086e020b82188082e0d56020b816f8082e0d3a020b81f88082e05f6020b84958082e1122020b812f8082e1306020b81108082e04ca020b83a48082e058a020b816d8082e0a4a020b81198082e04d6020b80818082e0bd2020b80838082e020a020b849d8082e04b6020b81ef8082e05ba020b845e8082e1066) (ReplayFast.packedGroup 0 0x82e10aa020b842b8082e10b2020b832f8082e01fe))))
def a2 : List (Nat × Nat) := [(5,0x1fa0ce06081bc0d401e), (28,0x1fa0ce06081bc0d4067), (59,0x5000de04101d80dc06a020), (229,0xce06082fc0de01e), (256,0x1dacd625a808003f417c0b503781840ba059), (261,0x3f419c0c105f02b80de01f), (304,0x8803381820b102700c004000e), (342,0x37c19c0c105f02400f806f02700ec03e00e), (405,0x3f41820be05802bc13e06f), (409,0x5a60b004001fa0ce05802440de06102f013808201f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98300d1c08840347026500d1c1d240347018b00d1c068c044f08b30113c120c044f03bf0113c0754044f02090113c163c044f063102374078610a601e1811a80786028201e183cc81e4a0283023300a0c100c0283002701444000610ae0001842a8000610a60001800580006037e000180ac8000604ca00018081800060bd20001812f800060f82000184c18000607be000183c880006046600018110800060e920001846180006018e000183c98000600020141820180506004e02888000c215c000308530000c2164000308550000c260c000302210000c002c000301bf0000c1e44000301590000c0994000307490000c040c000305e90000c097c000307c10000c230c000300c70000c1e4c000308a50000c19f4000303590000c113c000303df0000c096c000300af0000c08cc000301070000c04140003088f0000c00040283002500a0c10ac0283080f00a0c0a24028303f100a0c0bf4028304cf00a0c04cc0283022900a0c1e2c0283018b00a0c078402830149024b4000610a60001842a8000610b20001842b80006130600018110800060016000180df800060f22000180ac8000604ca000183a4800060206000182f480006118600018063800060f260001805780006020a000183d480002018f08550063c260c018f02650063c0504018f04c50063c19ec018f02110063c075409650001842a8000610ae0001842c800060206000182f4800060cfa000181138000604ca000180ac80006118600018227800060f22000184c18000604420001808280006111e0001807180006004a0001804680006016a000182698000609aa0001812b80006000200c7821d8031e084600c7821f8031e00ee00c7817c8031e07e200c7817d8031e05fa00c784958031e026600c784548031e077200c781db8031e0aea00c782bc8031e069600c7806380a0609e20281814080c060a420301821280c06017e0301804d817da050308550140c2164050308570140c0994050301030140c17a4050301590140c230c050307910140c260c050302210140c041c050302250140c1b940503089f0140c22d4050305c30140c1364050301ab0140c10b4050302810180c09240fa10133842a804ce04ca01338461804ce0cfa013384c1804ce134e0133809e804ce070a0133833d804ce0422013380ea812ca000308570000c2164000308550000c04140003088f0000c038c000304d30000c095c000300250000c041c000306270000c1ad40003041d0000c1c0c000309930000c13640003041b0000c1a8c000304250000c0894000300010099c1484026701d301fc402be10ae00af842a802be001600af80df802be0f2200af811e802be007200af84c1802be044200af8132802be0e9200af8135802be04da00af816f802be126200af8162802be04be00af849d802be015e0133835980ab2015f08570057c214c015f08550057c260c015f02210057c1a74015f02db0057c0994015f07490057c0b14015f04150057c1074015f01bf0057c1e44015f025f0057c24ec015f025b0057c0f7c015f02dd0057c08cc015f08bd0057c0ca4015f04270057c10fc015f043b0057c0564015f01030057c17a4015f067f0057c1f5c015f08af0057c1c74015f09010057c2294015f07930057c0af4015f031d0057c02bc0267020b0099c04cc060301a70180c0cb40603067b0180c22cc060303b90180c04f4060301430180c0e04060305750180c1a6c0603048f0180c0e840603073103be402be10ae00af842a802be10b200af815a802be00f200af8119802be117a00af8213802be087e00af821d802be082a00af820e802be05b600af834e802be020e00af8080802be037200af80dd802be05aa00af8167802be013200af8180802be083600af81ea802be027600af8189802be061600af83a6802be015e04d08180c2154060308570180c2164060301030180c0414060303010184c0c2406ab076d01aac135c06ab007701aac03bc0eb5020b842a8082e0cfe020b80ac8082e0d12020b82538082e0702020b81bb819f2037f085700dfc2154037f023300dfc260c037f022100dfc0994037f074900dfc040c037f05e900dfc197c037f00ff00dfc109c037f069d00dfc10fc037f03f100dfc10ec037f043700dfc10c4037f06ab00dfc082c037f019100dfc1184037f092500dfc0684037f01bf01aac22f406ab051901aac18fc06ab042b01aac06f406ab087f0289406fe10ae01bf842a806fe041601bf832f806fe01fe01bf84c1806fe044201bf8132806fe0e9201bf80c8806fe08c201bf8492806fe033e01bf80d0806fe057a01bf820a806fe083a01bf834e806fe07e201bf8162806fe05b601bf8213806fe112201bf8292806fe020601bf82f4806fe06aa01bf8215806fe112a01bf801b806fe00f201bf8022806fe0c8201bf80df80d76050a035d848f80d760daa035d800780d76097a035d80e181a9a037f085700dfc2154037f098300dfc0884037f026500dfc1d24037f00ff00dfc0b14037f089500dfc01e4037f087f00dfc0b7c037f069d00dfc0fc4037f02fb00dfc24ac037f010700dfc0414037f01bd00dfc1e54037f086300dfc11ec037f056900dfc025c037f01bf01aec1ff406bb006302164011610ae0045842a8011613060045844a80116087e0045821d80116020e0045808080116004a0045801e80116008a035d843080d7609ba035d83fd80d7610ee035d811480d760daa035d801880d760d6a035d825c8106a06ab085501aac215c06ab085901aac082c06ab065f01aac03fc06ab098301aac088406ab026501aac1d2406ab019101aac118406ab092501aac067c06ab019b01aac0af406ab042701aac10fc06ab043b01aac10dc06ab043101aac1aac06ab041501aac107406ab02c501aac1a7406ab052501aac08cc06ab010701aac041406ab07a701aac21bc06ab070301aac20dc06ab00e301aac1ad406ab007701aac134c06ab04d501aac0ccc06ab025701aac096406ab06a901aac248406ab08ff01aac0c6c05c1) (ReplayFast.packedGroup 3 0x1798081805e60bd201798110805e604ca0179846f805e6018e017981bc805e602f6017981c8805e6071a017980bc8085e0b3602178236806aa02f7085500bdc215c02f7015900bdc1e4402f7098300bdc088402f7026500bdc1d2402f7010300bdc17a402f704f500bdc242402f7047f00bdc05ec042f01a5010bc0ea4042f02170113c18c4044f056302384068e10a601a3842b8068e10aa01a381b98068e02b201a383c88068e130601a381108068e04ca01a383a48068e020601a382f48068e0b9e01a383c98068e11be01a383cc8068e018e01a381bc8068e115a01a380d18089e0b76022782328089e07ba022780bd8089e0732022783188089e065a022782de822ca0347085500d1c215c0347))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x583a480016020e00058082800160722000581c6800160b3600058236800160356000580be80016073e000580bd8001604b20005826a800160c2a000581448001605620005815f80016087e0005826c80016000a099480bdc215402f7032d00bdc16f411650179842b805e610aa01798429805e60346017984c1805e607be017980ac805e60f22) (ReplayFast.packedGroup 1 0x1610aa000584298001610ae0005842c800161306000581ef8001604b6000580ac800160f22000581108001604ca))))
def a3 : List (Nat × Nat) := [(0,0x3f41be0ce060824010c06f035019407600e), (2,0xb005002200fd06f830416c0b505782ac13c09004501bc04000e), (34,0xd3855408f83841600a004201bc0ca03c01b80bc05400e), (87,0x1fa0ce06081bc0d404e), (99,0x7e83901940b7057829c10806f), (153,0x3a11c5c1fa0e406502c015e0a904302100de04f), (160,0xe0048010404201f), (188,0x3f41c80df065030416e0af04f024010e06f), (189,0x8003f41e80dc05e02e815608a), (209,0x7e83901940c1057821c0de040), (223,0x1fa0ce06082b80de01f), (240,0x4001fa0e006082f81740b0048021004201f), (261,0x68030415e0ab0538280122084)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89821d8022610d60089831380226083a008980ac802260206008982f48022613060089808380226020a00898132802260cfe0089837d802260fae008984578022609f2008984498022604720089811b8022602720089820d8022600f2008981fc8022600ea008980448026e0ffa009b80478026e12ce07228044c215c011308550044c10ec011309690044c2594011306230044c0074011307f30044c200c0113036f0044c09c4011305f302f7401d610aa0075842b801d610b20075821d801d6020e00758080801d6020a00758075801d6012e0075803a8022609a60089826a802260ffa0089826e80226063e008981928022612d206228026c2154009b08570026c2164009b00010026c0b04009b043f0026c10ec009b000b0026c00e4009b09830026c0f7c009b00730026c21ac009b025b0026c041c009b01050026c090c009b07030026c01340d6900738407801ce05d6007382278193a009b08570026c214c009b08550026c0004009b02c10026c10fc009b06a30026c260c009b02210026c002c009b01bf0026c1e44009b01590026c0994009b07490026c1e4c009b043b0026c189c009b041d0026c00e4009b07d30026c096c009b00af0026c08cc009b01030026c17a4009b01070026c0414009b067f0026c1f5c009b08af0026c08dc009b004d0039c166c00e7018b0039c063400e701a70039c18ec00e700050039c0f7400e706a50039c19f400e7041b0039c0cc400e703810039c005400e7009b0039c04f400e704950039c1e2c00e703f90039c089400e700890039c23b409dd004d842b8013610aa004d842c801360016004d80df8013604ca004d80ac801360206004d82f4801360cfe004d845780136046e004d83eb801360472004d8000801360582004d821f801360876004d831380136083a004d801c801360fa6004d812d80136015e004d83c8801361306004d811080136020e004d808080136009a00738105801ce0356007380f7801ce0372007380dd801ce048a007383c7801ce0d4e00738352801ce0cea00738108801ce00e6009f80a48027e0cfa009f820c8027e0276009f81bb8027e003e009f80538027e07f2009f824a8027e0452009f84738027e11ca009f84708027e09de009f82688027e013e04f08039c215c00e708550039c056400e707910039c260c00e702210039c06ac00e702650039c040c00e705e90039c19fc00e708af0039c1f5c00e707490039c001400e708b30039c01cc028b038100a2c05140929004d84298013610ae004d842a80136037e004d81328013602b2004d8081801360bd2004d833f80136115e004d83eb801361306004d8110801360f22004d83a4801360f26004d82cf8013607be004d812d801360466004d808380136020a004d811a801360352004d8380801361202004d8002801360f16004d833e80136027a004d80a9819ea000308570000c214c000308550000c2164000309830000c0f7c0003025b0000c002c000301bf0000c0564000307910000c08cc000302210000c0994000307490000c040c000305e90000c041c000301050000c097c000303590000c0004009b067f0026c1f5c009b08af0026c1c74009b09010026c08e4009b02370026c1e4c009b00050026c19f4009b03810026c054c009b067b0026c0ee4009b013d0026c0edc009b07dd0026c09a4009b004d00bec01cc02fb023500bec0f6402fb088f00bec1e2c02fb08d700bec038c02fb003500bec0fc402fb02fb00bec10ac02fb092b00bec134c02fb04d500bec10b402fb020100bec1aac02fb042100bec10cc02fb006900bec00b409910073842a801ce0cfa007381c0801ce0cfe007380ac801ce0f2200738105801ce03560073824a801ce0376007381cb8116a009b08550026c215c009b08530026c260c009b03df0026c040c009b05e90026c041c009b01010026c0924009b059b0026c0634009b01a70026c0f74009b04950026c08bc009b02250026c013400e700290039c022400e702b90039c0ac400e7002d0039c0fcc00e7003f02724013610aa004d842b8013610b2004d84c18013607be004d812d801360206004d82f480136020a004d84478013601c6004d8039801360caa004d8402801360fe6004d821d801360d46004d8026805f6003a06228002c215c000b08530002c2154000b09830002c0884000b07910002c0564000b02650002c1d24000b07930002c040c000b05e90002c19fc000b08af0002c1f5c000b03730002c0ddc000b08b30002c0efc000b01d50002c163c000b05fd0002c1b84000b04770002c1254000b01b90002c063411610001842b8000610aa0001800580006037e000180ac8000604ca00018081800060bd20001812f800060f82000184c18000607be0001812d800060f2200018119800060442000183a4800060002000581b98001603c2000580d18001602f2000584478001601c60005801280016011a000580be800160fae00058457800161202000580028069606fe01a581bb80696028601a5845980696077e01a580ea806960b1e01a58244806960cea01a582fe8069608ee01a582c18069608ba01a580c680696034a01c581078071608fa03dc80bec215c02fb085500bec260c02fb022100bec040c02fb05e900bec099402fb074900bec1e4402fb015900bec0f7c02fb01e100bec096c02fb088f00bec023402fb002500bec038c02fb037300bec08cc02fb037900bec0dec02fb037500bec0df402fb08ad00bec001402fb017d00e2c05ec038b018b00e2c0634038b01a500e2c069c038b08b300e2c0f74038b03b500e2c0efc038b01d500e2c11f4038b048900e2c19d4038b058300e2c083c08b9017b842b805ee10aa017b84c1805ee04ca017b8196805ee02f601c5833d807160c6201c5810280716038a048a80bec215c02fb085500bec216402fb025b00bec260c02fb022100bec041402fb026500bec096402fb058f00bec158c02fb04d500bec084402fb061500bec19ec02fb043f00bec16bc02fb01c700bec1e340d49) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9b82e78026e0f26009b84d78026e089e009b84908026e0f32009b83278026e0d52009b81ec8026e05f6009b835a8026e103e009b83d78026e0446009b80128026e09aa009b81928133a009b08550026c215c009b08590026c0004009b02c10026c10fc009b043b0026c002c009b00390026c260c009b03df0026c01cc009b086b0026c10dc009b04310026c1aac009b06270026c1074009b025b0026c02bc009b01bf0026c09ac009b01030026c17a4009b01070026c0414009b004d004dc1a8c01370089004dc1ad40137096b004dc1ebc013707ab004dc25fc013704d3004dc0094013702d1004dc2484013704cf004dc1364013706a903314022610ae0089842a8022605820089821f802260d46) (ReplayFast.packedGroup 2 0x1842b8000610aa000184298000610b2000184c18000607be0001812d80006015e0001800580006037e000180ac800060f220001801c80006044200018132800060e9200018081800060bd20001808380006020a00018000801360582004d821f801360876004d831380136083a004d80398013610d6004d80268026e0afe))))
def a4 : List (Nat × Nat) := [(0,0x7e837c19c0c103781a807600e), (2,0x7e830416c0af056024410e06f), (57,0xe003501980c8060), (58,0x32f04ec15e0a703781840bc04101e00b4054020), (68,0x19c0c105782440de06a03301900c205e02080ec06c01f), (189,0x8003f41c80dc06302f01740b4055829811406f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50005c0f7c001702dd0005c22f40017029b0005c096c001704150005c1074001703290005c0d7c001703f10005c0bec0017092b0005c109c0017043f0005c10ec001703b10005c080c001703830005400e610aa0039842b800e600020039807c800e60cbe00398132800e602b200398457800e601ee003983c8800e60656003984c1800e6000a003981ef800e605ba0039845e800e604b60039814d800e60d3a003981f8800e605f600398213800e6087e00398110800e60e9200398162800e605b6003981af800e6089e003981b3800e606d2003981ad800e606ae00398081800e60bd200398224800e61202003981dc800e6056a003982ba800e600f20039803a800e60af20039801181fca001708570005c2154001700010005c03e40017065f0005c0994001701590005c040c001705e90005c19fc001708af0005c1f5c001709830005c0884001700f70005c1a74001702db0005c1d24001702c50005c1e440017032b0005c0014001703df0005c0b74001708bd0005c0a6c0017025b0005c10540017041d0005c0ca40017035f0005c0fc4001702fb0005c24ac001702630005c0ec4001702030005c0f640017063b0005c0b3c001701ff0005c062c0017018d0005c22cc0017033101ee4001610ae000584298001610aa0005842c8001600020005807b8001601f20005832f8001602b2000583c88001606560005814d80016082a0005820e80016084e0005821f800161306000581108001604ca000583a480016058a0005816d800160d3a00058081800160bd20005808280016090e000582ee8001611b2000583648001604ce000583c980016057a000581708001600c600058005800160cfe00058002800e60fae00398457800e61376003984b1800e610e60039816e800e6065200398101800e60c7600398167800e6017a003981e8800e6022604d28005c214c001708570005c2154001709830005c0884001700010005c03e40017065f0005c1e44001702650005c121c001704ab0005c154c001703a50005c03dc001705dd0005c0af4001701590005c1d24001707930005c109c0017043f0005c10ec001704370005c10c4001706ab0005c0cac0017029b0005c0b14001703690005c1acc001702850005c14640017031d0005c0b74001708950005c12ec001700790005c247c0017000f016a4000610a60001842a8000610ae0001842c800061306000181108000604ca000183a480006020e0001808280006007200018005800060466000180df800060f22000180ac80006015e000180008029e095600a782438029e0bba00a7846c8029e0d9200a782a98029e0f2600a7812f8029e04aa00a781d28029e058200a783e98029e087e00a783bf8029e087600a782ff8029e0d4600a7821b8029e0cc200a782188029e0d5600a780028029e0d6a00a7828c8029e013e00a7841a8029e01b600a7844a8029e097600a783068029e00f200a783538029e05e200a780078029e00c600a7839c81ff2013f0857004fc2154013f0859004fc189c013f041d004fc260c013f0107004fc0414013f088f004fc1c0c013f096b004fc0094013f073f004fc01dc013f0711044a4001610a60005842b8001610aa0005842c80016087e0005821d800160c4e0005820e800160f2200058132800161306000582ee800160d4600058110800160e92000582ff8001602b2000583c9800160d9200058119800160206000582f480016020a0005833f800160fae000584578001612c600058439800160e7e000584378001610d60005807180016011a0005826a8001600ee0005812c800160406000581ec800160c7600058329800160d4a000583ad81a9a000308570000c2154000300af0000c002c000301bf0000c0564000307910000c08cc000300390000c260c000302210000c0994000307490000c040c000305e90000c041c000301050000c096c000303df0000c0004000b022b0002c02c4000b06b30002c0fa4000b077f0002c17e4000b09bb0002c148c000b07d70002c22bc000b041d0002c0fc4000b057d0002c1f4c000b02390002c189c000b02fb0002c113c000b025f0002c10ec000b02fd0002c1f04000b071d0002c2404000b09a70002c0134000b04230002c0014013f08a9004fc0ee4013f0575004fc1f74013f0255004fc15e4013f0269004fc008c013f009b004fc0904013f03c1004fc26b4013f06ab004fc017c013f0433004fc01e4013f07fd004fc025c0fe5009b842a8026e10b2009b81ec8026e0ca6009b832a8026e0b6608ee8000c215c000308550000c2164000309830000c0f7c0003025b0000c02bc0003000b0000c06fc000301590000c1e44000302330000c0884000302650000c1d24000301030000c17a4000301070000c041400030001004dc17fc0137043d004dc0b1c013703fd004dc0b24013702cb004dc10fc01370437004dc10740137086b004dc113c013702f9004dc0b0401370431004dc0fc40137025f004dc1aac013702fb004dc1f04013702fd004dc24ac0137004d004dc026c013f07b1004fc038c013f0025004fc134c013f04d5004fc0804013f0259004fc027c014f00a70075c04cc01d703f90075c188401d706b50075c19fc01d703d9032a4029e10ae00a7842a8029e10b200a784c18029e044200a781328029e0e9200a7821e8029e02b200a780818029e0bd200a780838029e027600a781bd8029e07f200a784808029e0c4200a7800281ad2013f0857004fc2154013f0859004fc21ac013f0437004fc0564013f0983004fc0884013f0265004fc1d24013f0103004fc17a4013f0107004fc0414013f08af004fc230c013f08ad004fc19fc013f0373004fc0df4013f06b5004fc1064013f017b004fc062c0db9009b842a8026e10ae009b80ac8026e0206009b82f48026e04ca009b80638026e0df2009b80bc8230a009b08570026c2154009b08530026c0564009b07910026c260c009b02210026c0994009b07490026c040c009b05e90026c1e4c009b01a30026c031c1185) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5816e80016087e0005820e8001612ba0005838f800160f5e0005821d8001600ca00058269800160e5604d48000c215c000308550000c260c000302210000c09940003026b0000c1d24000300010002c03dc000b00f90002c0b14000b065f0002c1e44000b01590002c0cac000b029b0002c00140017000b001cc1acc0559000b842b8002e10aa000b80028002e0002000b807c8002e0cbe000b80ac8002e0206000b82f48002e04ca000b833f8002e0016003983e0800e60072004c8005c2154001708570005c040c001705e90005c0004001700f90005c197c0017067f0005c260c001702210005c03dc0017069d0005c0b6c001702650005c1d24001702c50005c0564001707910005c0cac0017) (ReplayFast.packedGroup 2 0x5c2154001708570005c2164001701070005c189c001706b50005c088c0017041d0005c01940f550005842a8001610ae0005842c800161306000581f2800160dce000581ef8001604b60005808380016020a00058213800160d3a0005817180016082a00058142800160536))))
def a5 : List (Nat × Nat) := [(0,0x7e833818206f), (2,0x3f01be0ce05782400de04e), (5,0x311033812007d03781840bc04f010007c03800e), (77,0x32f83801820b4058024411c08404001e80bc05b02b012804001a), (79,0x622072837816c06f02f0104076037010007c02200e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29d001cc0a940073025b001cc1e4400730101001cc041400730265001cc08a4007300390026c1354009b01130026c03cc009b011f0026c013400cb06750032c1e8c00cb02690032c154400cb05810032c10f400cb04e10032c0efc00cb007f0032c092400cb049701484013604be004d84c18013607ca004d82c3801360876004d821f8013605f2004d81ef80136053e004d814e8013604b6004d83c88013604ca004d82b1801360a9a004d82ba801360852004d813380136009a006581028019605460065805d821f2009b08550026c08a4009b067b0026c013400cb02990032c003c00cb02910032c1a0c00cb014b02594013610aa004d82c2801360d160490801cc215c00730859001cc215400730587001cc10ec0073043f001cc0be40073029d001cc1e4400730983001cc041400730265001cc0964007300cb001cc031400730299001cc19bc00730529001cc15d400730267001cc005c007304d3001cc044c007300f3001cc21f400730585001cc0a8c007307cb001cc0814007301d103754005e10aa001784c18005e04ca0017805d8005e0172001781518005e052e001781028005e03a206ea8009c2154002708570009c214c002708590009c0004002700050009c03ec002700f70009c260c002703e50009c1b9c002703df0009c096c002701590009c040c002705e90009c0884002701070009c0414002702650009c005c00270013001cc0a34007302ef001cc110c007302f3001cc1e840073092b001cc25c4007304d3001cc1354007302fb001cc1f04007303f1001cc0be40073043f001cc10ec00730627001cc1074007307ab001cc0094007300b5001cc133c00730325001cc00e4009b056d0026c204c009b05e70026c02ac009b030f0026c1264009b00d1045f400e610ae0039842c800e610aa00398083800e605de00398179800e6088600398495800e605f6003981f8800e605f20039821f800e6087600398313800e6083a003983d5800e6004a00398267800e604520039826c800e6016a0039821b800e604b200398082800e60d9a00398414800e6069600398278800e6060600398050800e607aa00398169800e60dba003980db800e603c60490800bc214c002f0857000bc260c002f03df000bc0f94002f0141000bc1d94002f0615000bc0a24002f043f03da4004e10aa0013842b8004e10b2001380008004e000a0013807d8004e01ee001384c18004e07ca001383738004e07be0013812d8004e02b2001383c88004e0206001382f48004e0442001380838004e0202001380828004e04ca0013801c8004e0c2a001381448004e00e6001382158004e087e0013812f8004e0876001383e08004e0c4e0013820e8004e002e00138009801360ada004d833a801360742004d81d48013604d2004d80268019600ca007583a9801d610160075808b801d60c46007580858138a00cb08570032c215400cb043f0032c10ec00cb04370032c10c400cb06ab0032c0a2400cb01070032c040400cb01050032c009400cb01190032c138c00cb03ed0032c042c00cb01090032c25e400cb02ed0032c1a9400cb01d102334013610aa004d842b8013610b2004d8083801360202004d80828013611e2004d8012801360232004d826780136064604e08009c215c002708590009c2154002706150009c10fc0027043b0009c10dc002704310009c1aac002706270009c1074002709830009c0f7c0027042b0009c0a240027025b0009c041c002708290009c004c009b05630026c0c54009b096f0026c23c4009b00250026c133c009b09790026c1c44009b02290026c1a94009b02b90026c06dc009b01e302484005e10aa0017842b8005e10b20017830a8005e087e0017821d8005e0c4e0017820e8005e01ee0017807d8005e1306001781ef8005e00e60017812f8005e08560017812d8005e020e001780328005e0026001784788005e064a001780128133a002708570009c2154002709830009c1e44002702650009c0884002703df0009c10ac002708290009c15d40027054d0009c208c002701070009c096c002706150009c10fc0027043b0009c189c0027041d0009c25ac002704370009c10c4002706ab0009c03dc002700fb0009c01cc0027025f0009c0564002701030009c17a40027004d0009c01d4002700190009c005c002700130040c0afc0103041b0040c188c010306490040c1864010302310040c04fc0103067b0040c054411590075842a801d610ae0075842c801d604ce0075807b801d601f600758039801d604be007584c1801d6020e00758132801d60fd200758087801d6004a00758474801d610fa00758267801d6013a00758176801d607aa00758102801d60c3600758006801d60cf60075815c801d605ae007580a5801d603b204b28032c216400cb08550032c096400cb00c90032c0d2c00cb034d0032c0b5c00cb07ed0032c009400cb00b50032c133c00cb04d90032c13c400cb02290032c0c0c00cb03d50032c186c00cb02b90032c078c00cb04910032c102400cb01b702094013610aa004d842b80136020e004d812d801360c2a004d821f801360876004d831380136083a004d84b580136086e004d8218801360d56004d84c18013607be004d84078013605fa004d812f801360f22004d80828013604ca004d812b8013604a2004d8311801360c92004d84d7801360102004d80cc801360ffa004d82ba80136048a004d84b48013600ba004d81d580136090602be801cc215c00730859001cc215400730001001cc0014007300f7001cc260c007303e5001cc1b9c0073025b001cc056400730791001cc088400730107001cc041400730265001cc1ea4007307a1001cc134c007304d5001cc146c00730257001cc032c007300cd001cc002c0073043b001cc10fc00730441001cc0be4007302c1001cc0fc40073057d001cc193400730579001cc14a40073025f001cc0bec00730575001cc02e40073092b001cc235400730425001cc10b4007301b7001cc1b8c0073060f001cc1a2c03f9) (ReplayFast.packedGroup 3 0x43f0009c2254002702f90009c0a7c002704290009c19cc0dd10005842a8001610ae0005842c8001602b2000583c880016000200058081800160bd2000584c18001604420005808380016020a000581328001604b6000581f28001607be0005837380016000a0013807b8004e0026001781528005e0b0e0017813f8005e053a0017834f8005e053e0017821d8005e0ce60017821f8005e05f2001781608005e04be001783e08005e0072001782678005e01c2001782698005e09aa0017812c8005e0196001780628005e0532001783378005e0a520017800b815d200730855001cc215c00730859001cc097c00730983001cc0f9400730587001cc10ec0073043f001cc0be4007303df001cc0a7c0073))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8550009c214c002700050009c260c002707910009c08840027056f0009c09940027076f0009c121c002702670009c0564002701030009c17a4002709450009c19ec002707930009c0ee4002702050009c22bc002708c30009c22b4002706870009c0dcc002705870009c0a740027069f0009c0a4c002702a30009c22cc0027043b0009c08ec0027) (ReplayFast.packedGroup 0 0x9c215c0027))))
def a6 : List (Nat × Nat) := [(2,0x1be0ce06082bc12006f), (9,0x72035819c0c105782400de01e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d8083802760202009d80828027601ee009d80bb8027601ba009d83068027606d6009d81788027609be009d804e8029e022e00a78033821da014308550050c215c0143043b0050c189c0143041d0050c17fc014300270050c040c014305e90050c041c014301050050c25ac014307fd0050c0284014f00a70055c0904046100a7842c8029e0e2200a783118029e004a00a7818c81fa2014308590050c0c540143001d0050c1c440143002503f64005e10aa0017842c8005e10ae001784c18005e0442001783c88005e04ca001780028005e090e001781048005e04be0017804a8005e087e0017821d8005e086e001782188005e0d56001783138005e083a001780098005e00ea001780408005e004e001780058005e0ede001783598005e0002001780818005e0bd2001780838005e020a0017801c8005e0e7e0017800b8028612fe00a184b5802860f5e00a1834e80286046200a1826a8028601ee00a1811180286019a0176803ac214c00eb0855003ac216400eb0857003ac001400eb0265003ac260c00eb0221003ac002c00eb076f003ac004c00eb06b3003ac1e4400eb0487003ac056400eb0001003ac040c00eb05e9003ac041c00eb0105003ac249400eb05cf003ac1e4c00eb0541003ac252c00eb016d003ac097c00eb04a3003ac020400eb0095003ac08d400eb03db003ac10fc00eb0039003ac1cfc00eb043b003ac26bc00eb0017003ac1e8400eb0223003ac1a7400eb04d5003ac03dc00eb00cd00bb4002e10aa000b842b8002e10b2000b80098002e1306000b81108002e0f22000b81328002e000a000b82438002e04ce000b82558002e04d2000b80ac8002e0002000b80818002e0bd2000b80838002e04aa000b82d68002e120a000b81038002e00ea000b810a8002e0cf6000b812f8002e012a000b821f8002e0d46000b800580286124a00a180bf80286128600a1830081e720017025f0005c02540017043f0005c10ec001706270005c1074001706610005c0204001706b30005c260c001700270005c002c0143069d0050c0b8c014302e10050c14a4014300630050c0284014f00830053c2254014f0039000b4028610aa00a1842b8028610b200a1801380286020e00a1808080286020a00a183fe802860f8e00a181a481e1a001708570005c097c001700950005c10fc0017043b0005c189c0017041d0005c1984001700810005c1acc001700f70005c03ec001702d90005c002c014300a10053c0bc4014f042d04b84028600c6009c8005c215c001708550005c097c001700810005c009c001700950005c10fc0017043b0005c1acc001709830005c020c001700850005c2254001700390005c002c0e7d009d842a8027610b2009d842b80276004e009d808180276020e009d808080276020a009d83fe802760f8e009d8088802760f0e009d81a48027609ce009d81b581832012b0857004ac109c012b00f701604020610ae0081835a80206050a0081821d8020601ee00818160810fa00eb0853003ac215400eb0983003ac088400eb0791003ac099400eb0005003ac121c00eb0207003ac16b400eb0013003ac1acc00eb0233003ac099c00eb04ab003ac09a400eb0159003ac000400eb0551003ac1e4c00eb03b3003ac013400eb00750040c08d4010300270040c162c0103028d0040c1ad4010302850040c0a2c0103043b0040c2224010302f9021f401d610ae0075842a801d610a60075842c801d6130600758110801d60f22007580ac801d6000a00758132801d60b5a007583c9801d6000200758009801d6090e00758103801d6009a0075844a801d60a6e00758255801d60aa2007581df801d60fae00758456801d606f60075811b801d604c600758359801d604ce00758134801d60206007582f4801d6020e0075803a8020601020095821f802560876009582ff802560d4600958313802560d6a0095820e8025608360095800a80256012a009d84b48027612ca009d8311802760e22009d800e80276004a07ea804ac2154012b0857004ac041c012b0105004ac1ff4012b009503f14020610aa0081842b80206020a0081817c80206084e008181608020610ca0081828b8020602420081819b8020605d20081843e80b9a00eb0855003ac215c00eb0983003ac013400eb0895003ac14dc00eb06b3003ac040400eb0105003ac019400eb043f003ac0be400eb02c1003ac0fc400eb057d003ac0bec00eb092b003ac110c00eb042d003ac042400eb04df003ac046400eb011704ba4019610aa0065842b80196020e0065821d801960bfe00658351801960d6a0065844780196004a006580468019600ee08768026c2154009b08570026c2164009b06b30026c041c009b01050026c0504009b00390026c005c009b02f90026c10fc009b043b0026c17fc009b06a30026c1ad4009b088f0026c1c0c009b008d0026c0bbc009b02ed0026c01f4009b006303fe400e60f4e0039841a80b72002f0855000bc215c002f0859000bc1acc002f0107000bc0414002f03f1000bc15f4002f02fb000bc10ac002f092b000bc1ea4002f07a1000bc110c002f064d02164004e10aa0013842b8004e10b2001384c18004e0442001383c88004e04ca001380028004e090e001381338004e0956001380ac8004e047a001380008004e0206001382f48004e020e001380098005e0b5a001784828005e040e001781d78005e002e003983cb800e611a200398343800e60eae00398242800e61342003983ce800e602620670800bc2154002f0857000bc214c002f0269000bc0004002f0983000bc0884002f0103000bc0404002f0105000bc0a94002f029b000bc161c002f0293000bc0a8c002f00f7000bc10ec002f043f000bc0b04002f025f000bc0424002f067b000bc0854002f0793000bc0a54002f007d000bc018c002f04df000bc048409cd0013842a8004e10ae001380818004e0bd2001384c18004e00260017812f8005e002e0039814d800e60b0e0039807b800e6087600398160810fa002f023d000bc1a1c133d) (ReplayFast.packedGroup 3 0x67816c8019e0c460067806781382002f0857000bc2154002f0853000bc097c002f0095000bc10fc002f043b000bc1984002f0013000bc01d4002f0081000bc009c002f0005000bc0994002f0983000bc0884002f000b000bc1dbc002f056d000bc1acc002f0791000bc121c002f0267000bc0004002f0103000bc041c002f0105000bc0824002f00170033c225400cf05370033c028400cf009d0033c1a7400cf02e10033c1c8400cf04290033c0d1c00cf033f0033c1fac00cf010f0033c009400cf04e90033c019c10ed009d842a8027610ae009d84c1802760442009d813280276090e009d810480276012a009d821f802760876009d831380276083a009d83308027604ce009d82558027604d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1780ac8005e0002001780838005e0202001780828005e07620017812f8005e01020017804a8005e004e0017821f8005e0876001782ff8005e002e0067822e8019e0d46006780e68019e013e0067801c8019e112a006784cc8019e0a6e006783538019e001e006782678019e0e720067848f8019e022e0067803b8019e0ffa006781b48019e00c2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x17842a8005e10b20017803a8005e000a001781328005e1306001781108005e0016001783b78005e0026001783598005e0466001783c88005e0956001781348005e090e) (ReplayFast.packedGroup 0 0x5e10ae))))))
def a7 : List (Nat × Nat) := [(5,0x1ae0ce06082bc12006f), (9,0x19c0c105782400de01e), (11,0x1ca0ce06082bc12006f), (28,0x7003380be01f), (38,0x1f80f807003381740b604801bc08201f), (50,0x19781740b604801bc0bc041016808003e00e), (58,0x19c0c105782400de040), (64,0xce04801bc0c8010), (74,0x34e83380de064)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45820a80116083a004583908011609f2004583f6801160fce004581828106a004f08550013c215c004f063d0013c1b6409e90017842a8005e10ae001780818005e0bd20017833f8005e02ca001784c18005e0442001781368005e04ca001784698005e07b208fa8005c2154001708570005c0014001701030005c17a4001700170005c248c001709250005c002c004f095f01ec4002e10ae000b842a8002e10a6000b842c8002e084e000b821f8002e002e000b84d78002e124a000b80028002e04ca000b84c18002e0442000b80818002e0bd2000b83698002e00160027816e8009e117a002784398009e082a0027820e8009e0536002782038009e08760027816d8009e0d3a002780b28009e020a002783898009e08be002784908009e11fa002783548009e05c20027829e8009e01c608f2800bc215c002f0855000bc214c002f0859000bc0014002f0265000bc260c002f0221000bc040c002f05e9000bc109c002f043f000bc1b4c002f000b000bc0b74002f08bd000bc21cc002f0415000bc1074002f029b000bc101c002f02df000bc113c002f069d000bc0fc4002f02fb000bc0bf4002f0591000bc2244002f02db000bc0004002f02e3000bc0414002f0027000bc005c008b00450026c10a4009b05290026c0834009b051b0026c0af4009b00e304124011610aa0045842b8011610b2004581338011605ba0045821380116087e0045821d80116082a0045820e8011605b60045834e8011613060045808280116008a004d84128013610a2004d83f4801360d46004d8089801360682004d81048013610fa02e08022c2154008b08570022c2164008b04370022c10c4008b06ab0022c0fc4008b02fb0022c0bf4008b01050022c038c008b008d0022c134c008b04d50022c187c008b06590022c095c008b00cd0022c06640c450017842a8005e1306001781108005e04ca0017800b815d2004f08570013c2154004f08530013c2164004f00050013c0994004f09830013c0884004f01030013c17a4004f04270013c10fc004f06d30013c002c004f02dd0013c22f4004f08730013c1054004f041d0013c0a6c004f04070013c10ec004f04370013c10c4004f06ab0013c0b6c004f00010013c0b8c004f069d0013c0414004f01910013c063c004f06410013c0af4004f02c50013c038c004f008d0013c1354004f053b0013c1964004f00770013c24840d510017842b8005e10aa0017842c8005e1306001781108005e0202001780828005e04ca001782bc8005e0a36001780718005e023e001784138005e0c82001782ff8005e0f4604868005c214c001708570005c2154001702df0005c113c0017069d0005c0fc4001702fb0005c0bf4001705910005c0014001702650005c260c001702210005c040c001705e90005c109c0017043f0005c1b4c0017029b0005c0b6c001700010005c0b8c001701650005c0404001701050005c22540017087f0005c2214001701bd0005c04d4001707950005c08ec001702c50005c2434001702590005c1cdc001700370005c002c002f04bf000bc09a4002f0571000bc1384002f0579000bc046c002f002303f94002e10a6000b842a8002e10ae000b80818002e0bd2000b820a8002e083a000b80028002e04ca000b84c18002e0442000b82138002e087e000b83698002e0536000b82038002e1122000b816f8002e089e000b834e8002e07e2000b817d8002e05fa000b82c88002e10fe000b84a28002e057a000b80b28002e026a000b844a8002e110a000b81628002e006e000b80008002e037a000b84868002e0476000b839b8002e008a000b823d8002e04ae000b82c58002e0336000b80ce8002e08c2000b83ca8002e05b6000b80838002e0202000b810c8002e0796000b84438002e0852000b82b38002e0bc6000b83538002e09fa000b81078002e0382000b848c8002e094a000b83528002e0686000b81378002e09ee000b805281392000b08570002c2154000b09830002c0884000b02650002c00140017065f0005c03fc0017000b000bc072c002f029b000bc005c004f02dd0013c1d64004f08a302c54005e10ae0017842a8005e000a0017832f8005e01fe001784c18005e11220017812f8005e0442001780058005e0536001784998005e058a001780008005e05c60017849a8005e08c2001784928005e00fa001781328005e0396001781f28005e0956001781348005e057a001783088005e04ce001782138005e087e0017821d8005e050a0017816d8005e0d3a001780828005e13160017800b8009e0ade002782148009e0cf6002781028009e05c20027805d81bfa002f0855000bc215c002f02db000bc1a74002f0983000bc041c002f0101000bc0414002f0207000bc15e4002f02e1000bc0314002f006303e34004e10aa0013842b8004e10b2001380838004e02020013801b8004e0cce001381ea8004e0062001383fd8004e1226001380218004e108a00138197821da001708570005c00140017065f0005c03fc001704270005c10fc0017043b0005c0a14001700010005c0b8c001708910005c1ed40017000b0009c00e400270115016e4002e10ae000b842a8002e10b2000b80028002e0cbe000b807f8002e084e000b821f8002e0876000b821b8002e0862000b83558002e082a000b820e8002e1122000b812f8002e050a000b80008002e05c6000b835b8002e0206000b82f48002e1306000b81108002e020e000b80808002e112a000b843f8002e110a000b84a28002e058a000b815e8002e006e000b803f8002e123e000b83338002e0daa000b80078002e07aa000b816a8002e0062000b84a78002e0ff6000b81c88002e071a000b802181872000b08570002c2154000b00010002c040c000b05e90002c260c000b02210002c0994000b07910002c0564000b00050005c121c001700130005c002c002f076f000bc15bc002f0075000bc005c004f09450013c19ec004f03b90013c0814004f08c30013c22b4004f004d0013c0dcc004f08950013c08ec1165) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1650026c0994009b07d70026c22bc009b09630026c0b74009b09830026c0884009b06d30026c21cc009b09610026c1e44009b029b0026c1054009b041d0026c0b6c009b00010026c0b8c009b069d0026c0404009b01050026c0f64009b063b0026c194c009b06a50026c1a9c009b06430026c032c009b00e30026c03bc009b00f10026c0114009b02bd0026c2094009b05030026c1514009b04190026c02e4009b014f0026c054c009b04290026c15440ce90045842b8011610aa0045842980116084e0045821f80116000a0045813280116130600458110801160206004582f4801160da600458005801160cbe0045833f8011602ca004583eb80116115e004584b18011610e6004584b0801160536) (ReplayFast.packedGroup 2 0x19e10aa0067842b8019e086e006782188019e0d56006780838019e020a0067803e8019e0ffa006780308019e00be006783248019e07f20067800e8019e0276006783f38019e060a041a8026c214c009b08550026c215c009b08590026c0014009b000b0026c197c009b00170026c109c009b043f0026c040c009b05e90026c19fc009b))))
def a8 : List (Nat × Nat) := [(2,0x67030412006f), (5,0xce06081bc09c02f), (9,0x31115500ec06f01e00ec06e02f016808002200e), (11,0xc105782440de040), (19,0xee06082d01660b00578238108041), (34,0x23c0ce06082dc0de04e), (38,0xce06082d00de04e), (51,0x6222aa050023c0b5057829c10807d037817808203b01b808003e00f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67f0015c22bc005707d70015c005c005707910015c03dc005700010015c260c005702210015c04140057043f0015c1e24005702f90015c0b040057020b0015c0fc40057057d0015c097c005701350015c0bec0057042b0015c24ac005705470015c1354005704430015c0314005700cb0015c15e4005707830015c11040057072f02ba4006e10ae001b842a8006e10b2001b80058006e01fe001b832f8006e04ca001b80028006e02ca001b80818006e0bd2001b833f8006e115e001b83eb8006e01ee001b80828006e00ce001b800d800ae00560089821f802260f120089817c802260582008981058022604be0089809a8022611be00898428802260846008981f4802260c4e041c8015c2154005708570015c002c005700ff0015c197c005702650015c0014005701650015c040c005705e90015c19fc005708af0015c1f5c005700170015c03ec005700f70015c258c005706a30015c237c005706d90015c097c005705ff0015c022400e5001b842a8006e10ae001b80338006e0016001b807f8006e0cbe001b81328006e000a001b80b28006e0206001b82f48006e0cfe001b84578006e002e001b83b48006e0002001b80838006e020a001b81218006e013a001b817c8006e0efe001b80158006e087e001b83f68006e0fd2001b83a38006e123a001b80488006e0876001b80088006e002a001b820e8006e0bfe001b820d8006e07aa001b84648006e0276001b800d8027e07f2009f802f8212a013b0855004ec215c013b0859004ec03fc013b065f004ec0994013b0165004ec040c013b05e9004ec19fc013b08af004ec08dc013b0017004ec1e44013b00fb004ec03dc013b0983004ec041c013b0105004ec0fc4013b057d004ec1f4c013b02fb004ec113c013b025f004ec0bf4013b092b004ec2404013b09a7004ec110c013b009d004fc020c013f009f0050c02440143003f0050c1ff40143004d0050c017c0143005d0050c2234014309ad0050c21440143041d01f44027e10aa009f842b8027e10b2009f80818027e0bd2009f80b28027e0afa009f82278027e01fe009f832f8027e0cfe009f81f88027e05f6009f817e8027e134e009f807d8027e01ee009f83e98027e04ca009f83eb8027e0472009f83c88027e1306009f80838027e0202009f80828027e09ca009f84308027e005a009f81fc8027e135a009f84468027e083a009f81f482142013b0855004ec215c013b0859004ec260c013b0105004ec2254013b02b9004ec0adc013b0433004ec2144013b06ab004ec0fa4013b052b020e4019e10ae0067842a8019e000a006780b28019e00160067807f8019e0cbe006781328019e0206006782f48019e0cfe006783eb8019e0472006784578019e002e0067807d8019e01ee006780008019e020e006780828019e01ce006780768019e023e006780228019e0056006781f88019e0afa006783e98019e05f6006782278019e04be0067817e8019e1256006784808019e134e006782218019e00ce009d81538027600be009d83fe802760a22009d81fd8027602a2009d833e802760286044c8033c215400cf08570033c03ec00cf00f70033c1f4c00cf01070033c041400cf08750033c020c00cf07fd0033c218400cf005f0033c26b400cf041d0033c0fa41049004d842a8013610ae004d808180136020e004d836f8013607f2004d80168013600be04c88015c2154005708570015c0114005702430015c0014005701650015c002c005700ff0015c197c005702650015c040c005705e90015c19fc005707d70015c08e4005708af0015c1da4005701070015c0404005702f90015c1dfc0057043f0015c1fb4005707e90015c1d1c0057091d0015c10ec005700110015c00540057041d0015c17fc0057041b0015c0f54005708c90015c04ec0057030d0015c006c005706df0015c0fe4005703cf0015c00ac0c450045842a8011610ae004580058011601fe0045832f8011604ca004580028011602ca00458081801160bd20045833f80116115e004583eb80116002e0045807d8011601ee0045800080116008a004d817c80136087e004d84b1801360d46004d846f801360db2004d812f801360bfe004d8044801ca008b08550022c215c008b01650022c03fc008b065f0022c0994008b01030022c17a4008b067f0022c1f5c008b02390022c005c008b00fb0022c03dc008b01070022c0404008b03f10022c15f4008b07d30022c0bec008b044f0022c097c008b02fd0022c24ac008b06f90022c2404008b09a70022c110c008b04230022c1b7c008b03f90022c020c008b002d02724002e10ae000b842a8002e10a6000b80028002e02ca000b80008002e0206000b82f48002e1306000b81108002e020a000b81328002e084e000b834e8002e05c6000b816d8002e087e000b821d8002e0da6000b821b8002e0536000b82188002e0d56000b8005801160cbe0045833f801160fae004584578011612c2004584b18011610e60045816e80116009a0045803a8011601c60045803380116008a06a28033c214c00cf08550033c215c00cf01050033c1a7400cf00010033c0b8c00cf02db0033c001400cf02650033c260c00cf02210033c040c00cf05e90033c109c00cf043f0033c1b4c00cf029b0033c10ec00cf04370033c10c400cf06ab0033c002c00cf065f0033c059400cf067f0033c22bc00cf07d70033c258400cf09630033c21cc00cf02dd0033c013400cf00750033c038c00cf04150033c107400cf00670412401d610b20075832c8135200cf08570033c215400cf08530033c013400cf00050033c002c00cf065f0033c005c00cf04270033c10fc00cf02650033c260c00cf02210033c040c00cf05e90033c1b4c00cf067f0033c059400cf07d70033c22bc00cf09630033c21cc00cf09610033c08e400cf029b0033c10ec00cf04150033c107400cf00010033c0b8c00cf01070033c040400cf00e70033c03b400cf0067003ac14c400eb08c9003ac0fec00eb06df003ac106400eb0083003ac0c2c09b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6783558019e00ce008980268022600e60089816c8022609a60089826a80226019a00898065802260d4e008980dc8022612ee00898398802260c920089805f81a92009b02650026c22bc009b02370026c1f5c009b025f0026c2404009b004d0044c04f40113013b0044c19ec01130153033e4019e10aa0067842b8019e00160067807f8019e0cbe006781328019e000a006780b28019e0206006782f48019e0cfe006784578019e046e0067800b8019e01ee0067817c8019e0582006781f88019e0afa0067812f8019e05f6006782278019e12020067817e8019e134e004c8015c2164005708570015c21540057000b0015c03fc0057065f0015c0994005700050015c0594005701030015c17a40057) (ReplayFast.packedGroup 2 0x6e10ae001b842c8006e10aa001b80058006e01fe001b832f8006e04ca001b80028006e02ca001b80818006e0bd2001b833f8006e115e001b83eb8006e002e001b807d8006e01ee001b80008006e1306001b81108006e020a001b800d800ae01c6002b801a800ae007a002b8022800ae00560067821d8019e12c60067821b8019e0862))))
def a9 : List (Nat × Nat) := [(5,0x6703040de04e), (13,0x19c0c1037817804001f), (38,0xc4412805802bc11c0840378194082037), (58,0x1ac4b5016005a82000fa06102f015004001f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d8490800b60d52002d81b8800b60d3a002d81f8800b605f6002d8495800b6136e002d816d800b6081e002d8082800b60666002d829d8110a005708570015c2154005708590015c0004005709270015c24a40057095f0015c109c0057043f0015c10ec0057070d0015c2484005706a90015c0dc40057069d0015c0fc4005702fb0015c24ac005709b70015c1e440057040f0015c260c005701030015c041c005701010015c0414005702650015c2254005703df0015c087c0057088b0015c130c005705410015c12ac005702670015c0b84005702690015c2524005704430015c020c0057083d0015c04440057011d0015c1384005702590015c00ac005b04e90016c095c005b04750016c06f4005b06d50016c1acc005b080d0142400ae10aa002b81d8800ae084e002b821f800ae0876002b8035800ae00d2002b81fb800ae07f2002b8067800ae02ae002b80e7800ae133202d4800dc215c00370791000dc000400370927000dc0dc40037044f000dc260c0037001b0015c00e40057081d0015c222c005702fb0015c19dc05f9001b842c8006e10ae001b842a8006e0036002b8359800ae0002002b8119800ae112e002b807b800ae0f22002b8493800ae06e2002b8207800ae1306002b8083800ae020a002b8015800b6005a003d801a800f60876003d821f800f605f2003d8160800f607e2003d812f800f605f6003d8215800f61256003d83d4800f610f2003d84ba800f601c6003d8046800f61086003d8269800f609aa003d837b800f6136a003d83ff800f61002003d8354800f604ae003d821c800f60492003d8193800f6048a003d822a800f6007a003f8123800fe116e003f8420800fe00c6003f821a800fe085a003f810e81c12007b0857001ec2154007b0001001ec041c007b0105001ec2004007b0245001ec26d4007b0439001ec1ffc007b0927001ec0dc4007b043b001ec10fc007b02f9001ec0fc4007b02fb001ec24ac007b0791001ec24a4007b040f001ec260c007b0265001ec10f4007b0417001ec20bc007b007d001ec2354007b042f001ec110c007b0155001ec086c007b093b001ec15d4007b07c1001ec0eac007b00c70241400d610aa0035842b800d604660035844b800d6020e00358082800d60c4e0035835a800d6083a00358483800d612d600358354800d6136a09208016c0004005b02330016c225c005b09290016c249c005b098f0016c059c005b01690016c10dc005b06270016c1ad4005b04310016c1074005b06ab0016c25fc005b02bf0016c01440591002b842a800ae10ae002b842c800ae0d66002b8000800ae0466002b844b800ae1306002b8083800ae112a002b8445800ae04be002b8040800ae012a002b8483800ae087e002b8354800ae0876002b8386800ae1242002b8388800ae01160866800dc215400370791000dc000400370929000dc260c00370265000dc056c0037067f000dc1f5c003708af000dc006c005703df0015c087c005701bd0015c130c005705430015c12ac0057073503764006e0466001b80008006e0036002b8453800ae136e002b8215800ae087e002b81f880be200370855000dc216400370857000dc056c00370265000dc19fc003707d7000dc03ec003700f7000dc000400370927000dc0dc40037044f000dc24a400370107000dc04140037000b000dc10fc0037043b000dc1c3400370627000dc1074003703e9000dc005c0037025f000dc17cc0037001b0015c17fc005708b70015c051c005701690015c224c005709210015c1aa40057084f040b4006e10aa001b842c8006e10ae001b821d8006e0c4e001b820e8006e0002001b83868006e124e001b81b88006e089e001b84948006e020e001b80828006e00a2001b83518006e0dea001b80b38006e109e001b849081aa2002f0855000bc056c002f067f000bc22bc002f07d7000bc24a4002f0927000bc237c002f0005000bc1a8c002f005102ff4002e10aa000b842b8002e02b6000b81328002e0cfe000b83eb8002e0472000b84578002e01ee000b80008002e124e000b81b88002e089e000b82078002e020e000b80808002e020a000b817c8002e0582000b81f88002e04be000b817d8002e11be000b84808002e05fa000b84d38002e000a000b80058005e0576001781598005e0552001784178005e00f2001780168005e012204e48005c2154001708570005c056c001702650005c19fc001707d70005c22bc0017025f0005c0014001709290005c249c0017040f0005c0414001700510005c10f4001702ab0005c01340017008f042040016029e000580a8800160cfa000580a1819ea000308570000c2154000309830000c040c000302650000c17a4000300050000c002c000300ff0000c197c000307910000c1da4000300350000c00f400030001000bc00ac00350001842a8000610ae000180058000601fe0001832f8000604ca000180028000602ca00018081800060bd20001833f80006115e0001811b800060fae0001811c80006002e000183b48000601ee00018000800fe020e003f8080800fe0b0e003f8152800fe0542003f821d800fe089e003f821f800fe05f2003f8160800fe07e2003f812f800fe05f6003f846f800fe1202003f817e800fe0526003f8148800fe134e003f8041800fe051e003f8016800fe00be003f8272800fe007e04c8801ec00e4007b0873001ec0a74007b043f001ec172405f10035842a800d6130600358110800d604ca003580de800d6026a058a8015c215c005708550015c0594005700ff0015c197c005702650015c040c005705e90015c19fc005707d70015c08e4005708af0015c005c005707910015c03ec005700f70015c260c005702210015c041c005701010015c08d4005707c30015c00a40057020b0015c06f4005702eb0015c01cc0057042b0015c203c0057044f0015c097c005703f10015c0bf4005708df0015c2404005702f90015c269c005702bf0015c0ae40057043f0015c0ac40057043b0015c00b40057004d0015c00fc09c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2b842c800ae0002002b8494800ae124e002b8083800ae020a002b8132800ae084e002b816d800ae12be002b821f800ae0876002b8386800ae136e002b8490800ae0d52002b8015800b605ba002d801c800b60de2002d84b6800b60456002d8359800b60fae002d8457800b6007a002d8076800b60e36002c801ec2154007b0857001ec0004007b0927001ec24a4007b095f001ec109c007b043f001ec10ec007b070d001ec2484007b06a9001ec26dc007b040f001ec041c007b0105001ec1ffc007b0801001ec2594007b03f7001ec2554007b007b001ec0ad4007b014702ff400b610aa002d842b800b610b2002d8000800b6124e002d8494800b612be002d8213800b6087e002d821d800b60e1a) (ReplayFast.packedGroup 2 0x370855000dc215c00370791000dc000400370983000dc040c00370233000dc00ac003700f7000dc006c005b027d0016c1004005b06d70016c17b4005b041d0016c10ec005b00e30016c03b4005b03e90016c10fc005b02f90016c0b04005b05170016c097c005b08990016c222c0cd1002b842a800ae10ae))))
def a10 : List (Nat × Nat) := [(0,0x33818206f), (2,0x1c80bb05782ac14e084), (5,0x34e833815e09104201bc09e020), (11,0x19781dc0e406002bc122084), (13,0x6702bc0de01f), (26,0x3110300168090037817803e00e), (30,0x50019c0af055829c0de04e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xff000dc224400370427000dc1a74003702db000dc10540037095f000dc097c0037043f000dc10740037043b000dc1c34003709b7000dc2484003706a9000dc006c0057016b0015c0af40057002b0016c222c005b02dd0016c1bcc005b029b0016c0f94005b06d10016c1b24005b021d0016c0b8c005b02e10016c2064005b01090016c018c005b01110016c03b4005b011d0016c131c005b053d0016c037c005b00c10016c13b4005b008501fb400ae10ae002b842c800ae10a6002b842a800ae0016002b832f800ae01fe002b8000800ae1252002b8493800ae0036002b80b5800ae057a002b84af800ae084e002b821f800ae0876002b8386800ae1242002b8354800ae136e002b820a800ae083a002b816d800ae0d3a002b813d800ae081e002b84c1800ae0206002b8083800ae020a002b8132800ae032e002b80c4800ae0536002b8292800ae0de6002b844a800ae10fe002b810f800ae097e002b840b800ae0222002b8046800ae0116002b8412800ae0a5a002b82e5800ae0f7a002b8205800ae0a2a002b81e5800ae059e002b8170800ae12160428800dc215400370857000dc216400370853000dc000400370927000dc24a40037000b000dc197c003700ff000dc257c00370427000dc10fc0037043b000dc1c3400370921000dc1aa4003709b7000dc10540037041d000dc0b6c0037069d000dc103c00370983000dc041c00370105000dc0994003702c5000dc11840037001b0015c176c005701730015c0a6c005706f30015c22540057021f0015c12fc0057082f0015c01e4005700370015c09a40057008b0015c025c005709150015c1fcc0057052d0015c172c005703530015c1ef40057057902b84006e10ae001b842a8006e10b2001b80058006e0cbe001b807f8006e0002001b84948006e08c2001b81628006e124e001b84af8006e084e001b821f8006e0876001b83868006e1242001b83548006e136e001b820a8006e083a001b84488006e04be001b816d8006e0d3a001b82078006e1306001b80838006e0202001b80828006e1116001b816e8006e0de6001b814d8006e07ca001b849a8006e0d92001b810e8006e05c6001b81708006e00fa001b80848006e1036001b80888006e01da001b808e8006e0a7a001b82768006e0a3a001b806f8006e0a52001b81a2821f2001708570005c2154001700010005c24a4001709270005c260c001702650005c1e440017001b0005c00ac0017000b0016c257c005b029b0016c00b4007b03e5001ec1a1c007b03b1001ec254c007b01f9001ec2344007b08af001ec00f4009b04610026c231c009b01750026c19f4009b03870242400f610ae003d842c800f610aa003d8429800f60002003d8005800f6084e003d821f800f6136e003d800d800f60536003d8015800f6124e003d8494800f612be003d84c1800f607ca003d84ce800f60f6e003d816e800f60d0e003d8132800f6005a003d81d8800f612a6003d810e800f605c2003d821d800f60e1a003d8490800f60d52003d834e800f6020a003d816d800f603f2003d8468800f6115e003d801e8013601da004d829e80136023a004d810d801360f22004d82078013602d6004d80c380136028e004d825680136056a004d843281172001708530005c215c001708550005c00ac0017001b0005c1e44001700010005c24a4001709830005c09940017000b0026c189c009b05870026c0f94009b06870026c013400d303b10034c097c00d300950034c10fc00d3076b0034c14e400d300670034c254c00d301f90034c234400d308af0034c01a400d7014f0035c061400d7067d0035c0dfc09090069842a801a610ae0069842c801a60e1a00698033801a6124200698354801a60d6a00698494801a6020e00698082801a6082e006982ff801a60272006983ec80fe200cf09290033c249c00cf01670033c05a400cf06a30033c01440bfd004d842b8013610aa004d8015801360036004d8005801360b0e004d8343801361306004d81f2801360f22004d8000801361252004d849380136081e004d808380136020a004d8132801361116004d8016801360d92004d84dc8013602ce004d80b480136007e004d802f80136009a006783ff8019e0a22006780aa82402009b08590026c215c009b08550026c24a4009b039b0026c249c009b01670026c26e4009b04370026c10c4009b06ab0026c1a1c009b06610026c0dc4009b040f0026c260c009b01070026c0414009b02650026c03b4009b008f0026c0114009b00b30026c035c009b00d30026c1ccc009b060d0026c0f9c009b06b50026c056c0099005f84948017e124e005f815f8017e00a202c88022c2164008b04d30022c1354008b070b0022c03340c91003f8494800fe124e003f8166800fe00a202c28005c2154001708570005c2164001700f70005c00ac0017001b0005c1e44001700010005c24a4001709270005c260c001701070005c04140017043b0005c263c0017043f0005c0be4001702c10005c0fc40017025f0005c222c0017042b0005c00b40017029d0005c19a4001705c90005c002c007f06e7001fc09fc007f003f0022c134c008b04d50022c011400bf008b002fc133c00bf04d9002fc191c00bf06a1002fc10c400bf0439002fc013c00bf0411002fc0a4c00bf016b014a4011610aa0045842b80116020e0045808280116136a004583ff8011610020045821c80116064e0045818f8011608620045835080fda007f0855001fc215c007f0859001fc041c007f0105001fc0384007f00ed001fc26d4007f0815001fc10e4007f04310350400b610ae002d842a800b60f22002d84c1800b604ca002d81f2800b60d0e002d84a5800b603f2002d8468800b611f2002d8457800b6000a04168015c215c005708550015c006c005707910015c0004005709290015c260c005701030015c1b5c005702730015c17840057027b0015c10ec005702790015c03dc0057043f0015c0b040057025f0015c24fc0057088b0015c07dc005701f10015c08740ba5) (ReplayFast.packedGroup 3 0x2b839f800ae035e002b8352800ae0d6a002b8339800ae0836002b8353800ae002a002b8017800ae0ebe002b8493800ae0cf2002b81b8817d200370857000dc03f4003700f9000dc260c00370001000dc0f8400370265000dc002c003704ab000dc24cc00370215000dc15240037025f000dc1f4c003702f9000dc10fc0037043b000dc1b5c0037068d000dc23dc00370577033e4002e10ae000b842a8002e0002000b81298002e1306000b80818002e04ca000b810f8002e03ee000b80f88002e043a000b84a38002e0bc2000b82e9809e2000308570000c2154000308590000c260c000301030000c041c000301010000c0414000300010005c103c001709270005c24a40017000b000dc197c0037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b842c800ae01fa002b807c800ae04be002b83e9800ae05f2002b821f800ae0876002b821b800ae0862002b8355800ae0c4e002b820e800ae0b0e002b8203800ae0cc2002b836b800ae1306002b8000800ae07c2002b8132800ae090e002b8106800ae0d46002b812a800ae020e002b8082800ae0982002b8328800ae0d76002b82e8800ae0aee) (ReplayFast.packedGroup 0 0x2b842b800ae10aa))))
def a11 : List (Nat × Nat) := [(0,0x19c06f), (5,0x8082f813e06f), (13,0xbe05d827c0de02f), (21,0x10007503941ae0be04f02380de02f), (31,0xfc06002e816c07c), (34,0xb5016005a827c10007d0308178082020), (47,0xe006002e816c060), (51,0x19781800b5)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b817d800ae1256002b817e800ae0cbe002b807e800ae01f2002b83e9800ae04be002b8494800ae009e002b821c800ae0862002b8207800ae1306002b8000800ae07c2002b8081800ae020e002b8080800ae020a002b8132800ae0056006b8215801ae112a006b80d9801ae043e006b825f801ae1102006b8041801ae119e006b831c801ae04ce006b83ff801ae0456006b8088801ae011a006b8045801ae023a006b8296801ae0a3e006b8350801ae12ea006b8432801ae0852006b819f801ae10fa006b829a801ae0a2a006b8102801ae0cf6006b8441801ae0f8a006b8285801ae03a2006b844d801ae080a006b83dc80f7200d308570034c215400d309830034c063c00d309290034c249c00d301690034c065400d308a10034c062400d300010034c0f8400d302650034c110c00d3021b0034c12bc00d300690035c18c400d705330035c11c400d704730035c07bc00d701df0035c075400d704b50035c126c00d7055d02b2401a610aa00698132801a6130600698000801a607c2006980c4801a6043600698257801a6031e00698494801a6030200698103801a6040a0069833d801a603aa006982b9812ca005708570015c2154005703f10015c0bec005702fd0015c197c005700fd0015c03e4005707d30015c097c0057040f0015c260c005700010015c0f84005701070015c0414005702650015c00ac00d305350034c087400d304af0034c081c00d302050034c19ec00d3056b0034c12cc00d3055f0034c075c00d302590034c018c00d300ed0034c1ffc00d308190034c020c00d3042f03544018e10b2006383058018e0c0e04288015c2154005708570015c21640057040f0015c040c005701070015c0404005701050015c018c005701090015c2024005701110015c03b40057011d0015c131c005703c30015c1934005700df0015c0cfc005704e30015c0d440a51001b842a8006e10ae001b842c8006e0cbe001b807e8006e01f2001b84c18006e0002001b81f08006e0206001b80838006e0202001b80828006e04ca001b800d800ae005600698110801a6043e0069810e801a6043600698207801a6124e00698494801a606e2006980b4801a602d60069801a801a6087600698211801a60cd20069821f801a605f2006981f8801a60fa60069817d801a608560069817e801a612560069829a801a6088600698031801a6021200698404801a6022200698076801a6023a00698263801a6078600698273801a60c9a0069806f801a604ce00698271801a604d204ac801ac215c006b0855001ac2164006b065f001ac260c006b0221001ac087c006b021d001ac086c006b0069001ac103c006b01f1001ac07dc006b01ed001ac0004006b03e1001ac041c006b0105001ac0994006b06d7001ac189c006b0661001ac161c006b093d001ac1074006b0407001ac1a3c006b06b5001ac225c006b00350035c21ec00d700f50035c1a8c00d7070d0035c248400d706a90035c01ac010302ef0040c0b5c010308190040c022c0b8d006b842b801ae10aa006b842c801ae1306006b8110801ae124e006b81b8801ae081e006b810d801ae020e006b8082801ae0a7e006b8410801ae05f2006b817d801ae0d4e006b8495801ae0b8e006b8221801ae011608188034c215c00d308550034c216400d309270034c0dc400d3044f0034c103c00d300fd0034c03e400d309830034c000400d303e10034c041c00d301050034c097c00d3073f0034c25c400d307d30034c193c00d308a70034c110c00d3042d0034c0be400d302fb0034c10fc00d3043b0034c1a8c00d3070d0034c189c00d305870034c018c00d309210034c107400d304070034c208400d308090034c1aa41021002b842b800ae10aa002b842c800ae0cbe002b800d800ae01fa002b807c800ae1306002b8000800ae07c2002b8083800ae0202002b8132800ae0956002b8243800ae04d2002b810a800ae0426002b82a4800ae04ce002b812a800ae041a002b8103800ae120a002b81d6800ae0cf6002b812f800ae0fa6002b817c800ae087e002b821d800ae0d46002b836b800ae0c4e002b82c3800ae083a002b8203800ae005600698347801a60a1a0069835a801a60f6a00698016801a606e6006981ba801a6083200698034801ae00e6006b844a801ae0366006b81e5801ae0cce006b8300801ae0106006b8221801ae05e609b08034c216400d308570034c215400d300fd0034c03e400d3025f0034c1f4c00d302f90034c10fc00d3043b0034c1b5c00d306270034c107400d304190034c1ad400d307b50034c101c00d302550034c260c00d300010034c0f8400d301070034c099400d3004d0034c12d400d3055d0034c1ecc00d306a50034c01a400d707550035c143c00d706df0035c1dd407f10069842a801a610ae0069842c801a601fa0069807c801a604be006983e9801a605f20069821f801a608760069812a801a6020600698083801a6020200698082801a6021a00698070801a601160069808b801a6007a006981b5801a60afe00698179801a605e200698271801a60f4a04ea8026c215c009b08550026c2164009b00fd0026c03e4009b025f0026c1f4c009b02f90026c10fc009b043b0026c1ad4009b07b50026c189c009b06d70026c0004009b01070026c0404009b01050026c06bc009b01b10026c1a9c009b06a50026c1d7c009b00e10026c045c009b003d0026c0dac009b02f30026c032c09c5003d842c800f604be003d83e9800f605f2003d821f800f60876003d8330800f612e2003d82fa800f60a3604428016c215c005b08550016c2164005b00fd0016c03e4005b025f0016c1f4c005b02f90016c10fc005b043b0016c1ad4005b07b50016c189c005b041d0016c101c005b06610016c1b5c005b09830016c0004005b03e10016c041c005b01050016c0994005b067d0016c106c005b049b0016c0054005b00310016c06cc005b01af0016c06c4005b073f0016c1a9c005b06a50016c1d7c005b005b0016c19e4005b07e10016c0dc40be9) (ReplayFast.packedGroup 3 0x24b000cc0eb4003307d3000cc193c0033056d000cc0be4003302fb000cc208c003306a5000cc2084003300190035c185c00d700b90475401a60dae00698494801a6124e0069844b801a6114e0069838b801a60f020069802780afa005708570015c006c005709830015c063c005709290015c060c005701810015c249c005701690015c0dc4005701890015c0654005701970015c197c005700fd0015c03e4005700010015c10ec005704230015c10fc005702f90015c0fc4005707d30015c0bec0057025f0015c24ac005700690015c00ac00d708970035c19a400d705df03c0400ae10a6002b842c800ae10ae002b842a800ae04d6002b8493800ae06e2002b821d800ae087e002b817c800ae07e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6a90040c161c0103040f0040c041c010301050040c01ac010307ff0040c2004010308070040c2054010300610040c0094010306230040c0c840fd5006b842c801ae011a006b804581cea00330855000cc215c00330267000cc260c00330001000cc0f8400330265000cc06d40033068f000cc1a5c003308cf000cc12740033025f000cc1cfc0033) (ReplayFast.packedGroup 1 0x9f08550027c215c009f08530027c2164009f09290027c249c009f004f0040c24840103))))
def a12 : List (Nat × Nat) := [(12,0x74208003dc1c009104201bc0d406602080dc04001f), (13,0x5f02ec15c06f), (21,0x31182ec15c06f), (22,0x1ca0c604802180ec06f02b00dc05e01f), (26,0x18882020b605a02b813c06f), (30,0x5801f80e504001c80d4066030815804001f), (38,0x1f80e506882400f406f030815805e01f), (39,0x62206002d013c06f01b808002200e), (49,0x1ac42c00d604001840b8020), (52,0x188819e0c005b02d013c021), (53,0xc4414105a027806e034018008002200e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b8011800ae0036002b8005800ae0cbe002b807e800ae01f2002b8000800ae1306002b8132800ae0326002b8346800ae0f7e002b8356800ae035e002b812f800ae0fa6002b8017800ae05f206a68011c215c004708550011c21640047001b0011c002c0047065f0011c03f4004700f90011c0064004709830011c0004004703e10011c040c004701070011c0414004702650011c103c004709270011c24a4004700230015c22e40057068d0015c0e440057098f0015c059c005700670015c0e74005709b90015c0e6c005706bb0015c10dc005706270015c10fc005704250015c10c4005702f90015c1aac005707d30015c097c0057062f0015c1af4005701ef0015c06cc005701b50015c118c005706330015c017c005706b50015c1d7c005700990015c00fc005700a30015c022c0057075d0015c1ffc0057008503244008e10ae0023842a8008e124e002381b88008e089e002384948008e0036002380058008e0cbe0023807e8008e01f20023800c8008e1306002380008008e07c2002380828008e04ca002380158008e036a002383478008e0d2e002383288008e0d2a002384678008e13520023824e8008e1156002380b98008e04be002384b88008e049e002380b38008e0fb6002383e98008e0c9e002383c08008e04d2002382a78008e05f20023817d8008e101e002383658008e1052002381d18008e087e002383528008e114e0023821d8008e0bfe002382c38008e0046004f84108013e11de09968015c215c005708550015c249c005703710015c24a40057040f0015c002c0057065f0015c03f4005700f90015c0064005700010015c260c005701070015c0404005701050015c00ac009f08950027c06cc009f023b0027c013c00d300910034c047400d300690037c10ec00df098f0037c10f400df043f0037c105c00df00790037c00dc00df02f90037c139400df03f10037c1f4c00df03610037c0bec00df025f0037c24ac00df06c10037c05cc00df07db0037c09a400df04df0037c110c00df09410037c18b400df06c70037c168c00df06310037c077c00df01c301e4401a610aa0069842b801a610b200698027801a601160069844b801a600160069832f801a6000200698083801a60c4e006982c3801a60d6a0069820e801a6080e00698388801a601ea070c8027c2154009f08570027c08ec009f08970027c002c009f00190027c0004009f01070027c0414009f07510027c20bc009f02950027c0a0c009f07790027c10f401e9002b842a800ae10ae002b842c800ae112e002b8493800ae081e002b8005800ae0032002b832f800ae0002002b8083800ae020a002b80158013e0c4e004f82c38013e0d6a004f820e8013e080e004f807a8013e0e1a004f80338013e0bfe004f84908013e0d52004f801a8013e0ffe004f84008013e102a004f803d8013e00de004f80128013e0c46004f818c81faa006b0857001ac2164006b0855001ac10dc006b0431001ac1aac006b000b001ac197c006b0627001ac1074006b0407001ac1ad4006b001b001ac260c006b0001001ac0f84006b0107001ac0414006b0265001ac03b4006b008d001ac022c006b0851001ac25e4006b05c7001ac0be4006b06a5001ac1ae40d4d002b842c800ae10ae002b842a800ae124e002b81b8800ae1252002b8207800ae0036002b8005800ae0cbe002b807e800ae01f2002b800c800ae1306002b8000800ae07c2002b8080800ae020a002b8132800ae0876002b84c7800ae087a002b821f800ae082e002b817c800ae07e2002b83e9800ae05f6002b8215800ae04be002b8495800ae1272002b80b9800ae02e2002b83ed800ae04d2002b8015800d601da0035808e800d60c160035801a8013e00fa004f82708013e0cda004f812c8013e018a004f82208013e0af2004f80d78013e0f66004f82ac8013e0c6a004f82098124a006b0857001ac2154006b0859001ac260c006b0001001ac1f6c006b03e1001ac0414006b0265001ac110c006b05b7001ac1abc006b094d001ac141c006b02570266400ae10aa002b842b800ae1306002b8000800ae1252002b8005800ae0032002b84c7800ae082e002b81f0800ae0cbe002b807e800ae01f2002b821d800ae087e002b817c800ae0fa6002b812f800ae1272002b80b9800ae0fb6002b80b8800ae02de002b8493800ae06e2002b81f8800ae05f6002b8495800ae087a002b8208800ae0872002b8207800ae0036002b8083800ae020a002b8132800ae105e002b83ff800ae0492002b803e800ae00f6002b8221800ae0b6e002b82cc800ae0d5e002b833d800ae0a0e002b82d7800ae03d6002b80fa800ae0d8a002b80e4800ae0712002b8282800ae088e002b83bb800ae085e06a8800dc215c00370855000dc002c0037065f000dc03f4003700f9000dc006400370001000dc260c00370103000dc041c00370105000dc1b5c003705e9000dc17b4003705df000dc178400370881000dc09dc0037043b000dc24a4003700ed000dc10fc0037082f000dc1ffc003702f9000dc09d400370249000dc1f4c003703ff000dc097c003701f9000dc05840037093f048d4002e10aa000b842b8002e10a6000b80008002e1306000b80818002e04ca000b83c88002e0036000b81c78002e0726000b81c58002e0bd2000b82eb8002e1102000b82348002e1236000b80978002e0016064a800dc215c00370855000dc260c00370001000dc0f8400370265000dc1d040f350019842b8006610aa001984c1800660002001981f080066020e00198132800660cbe0019807c8006601fa0019800d80066032e001980c780066032a001980c480066124e001984948006602d200198015800660dae00198313800660b0e0019801a80066083a0019820380066095e00198034800660032004f83518013e087e004f807a8013e05f2004f835a8013e0fa6004f80da8013e0d1e004f812f824f200330587000cc1b5c00330927000cc0dc40033044f000cc103c00330001000cc013c003306b5000cc1e040031) (ReplayFast.packedGroup 3 0x330016c010c005b003f0016c0134005b01910016c1a8c005b088f0016c04dc005b09590016c0354005b019d0016c0fe4005b05f50016c0db4005b002d0027c0dd4009f037b02404013610ae004d842a8013610b2004d8082801360056004d821d801360b0e004d84c1801360036004d8011801360002004d8438801360d6a004d83da8013607c2004d80d9801360e7e004d801f8013604be004d8132801360016004d832f801360faa004d8330801360032004d82ff8013601fa004d807c801360956004d813480136009a004f81358013e0bba004f846c8013e0aa6004f84478013e129a004f806a8013e099a004f82fa8013e017a02f0801fc2164007f00d9001fc02e409a5002b842b800ae10aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x43f0016c00ac005b043b0016c161c005b09830016c006c005b08710016c1ad4005b07b50016c189c005b041d0016c0994005b07d50016c1984005b00190016c17fc005b00fd0016c03e4005b03e10016c040c005b01070016c0414005b01fb0016c07cc005b01b30016c06c4005b01ad0016c1cfc005b06a50016c1d7c005b00e10016c0094005b) (ReplayFast.packedGroup 1 0x16c215c005b08550016c2164005b00230016c002c005b065f0016c0004005b025f0016c00bc005b))))
def a13 : List (Nat × Nat) := [(5,0x15e06f), (12,0x2ec15c06f), (13,0x10a06f), (17,0x40018006f), (21,0x40013e06f), (22,0xd3810007283440de04d), (26,0xc445a60a0838012006f02080d004001f), (31,0x58010006102b812404001f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x780458001e00ee0007800e8001e00f6000780438001e0c46000780088001e000e001f83f58007e11c6001f81a98007e003e003b83b8800ee067e003b8018817c2003b0855000ec215c003b0137000ec01dc003b0627000ec1074003b000b000ec197c003b0107000ec0414003b07fd000ec0184003b0623000ec0074007707eb001dc005400770055001dc0f540077003b0401400b610aa002d842c800b610ae002d8005800b60032002d82ff800b61306002d8000800b607c2002d8011800b6128a002d8351800b6026e002d844d800b60cbe002d8132800b60876002d83ea800b600b2002d821b800b60862002d8355800b60056002d82c3800b60036002d8438800b60d6a002d83da800b6020e002d80d8800b60f5a002d8361800b60cf6002d80cf800b60336002d801680106009a004180208013e00fa004f80278017603fa005d80e88017603a6005d8176801760562005d829780176011607d08027c2154009f002b0027c10ec009f05870027c260c009f001b0027c008c009f00010027c21c4009f06b50027c1ed4009f06270027c1074009f02650027c002c009f065f0027c1f54009f00190027c17fc009f03e10027c075c009f03bb0027c0ae4009f04af0027c099c0025004d84298013610aa004d8005801360032004d82ff801360002004d84c18013604ca004d84a8801360c52004d80e0817aa0083002f0177400b610ae002d842a800b610b2002d8011800b60016002d800c800b60bfe002d84c1800b60002002d81f0800b6128a002d8351800b6026e002d80d8800b60d86002d80cd800b6033e002d800d800b604ca002d844d800b60f5a002d833d800b60056002d821d800b60b0e002d8438800b60d6a002d83da800b60cbe002d83ea800b6020e002d8082800b604ba002d8381800b61042002d817d800b6005a004180178010605e600418221824aa005f08530017c2154005f08570017c006c005f09830017c0004005f03e10017c0994005f089b0017c1eb4005f067b0017c06c4005f00230017c2514005f05990017c0844005f01d50017c11cc005f01fd0017c16d4005f01d10017c1b8c005f05550017c0e440c61002d842c800b610ae002d842a800b60056002d821d800b60b0e002d84c1800b60036002d8011800b60002002d8438800b60d6a002d83da800b60016002d800c800b60bfe002d809b800b6020e002d8082800b604ca002d832f800b60faa002d8381800b61042002d817d800b605fa002d806c800b601aa002d801f800b60362002d8017800b60c4e002d820e800b60cc2002d807e800b601f2002d8136800b60202002d803e800b6005a0041822b801060bea004182768010602120041829a801061182004180e8801060026004180fe8010603ae06de8017c2154005f08570017c2164005f01370017c10dc005f04310017c1aac005f06b50017c189c005f001b0017c002c005f065f0017c041c005f01190017c045c005f011d0017c1f7c005f0077039d400b610aa002d842b800b610b2002d809b800b600fa002d821b800b60862002d8355800b60d6a002d8313800b60036002d8005800b60cbe002d8083800b60202002d8082800b606d6002d81b7800b60b2e002d83e3800b60232002d808b800b600ba002d83ef81cea001f08570007c2154001f043f0007c00ac001f043b0007c161c001f09830007c006c001f00230007c0004001f08710007c1ad4001f07b50007c189c001f041d0007c0994001f000b0007c197c001f07d50007c1984001f00190007c17fc001f00fd0007c03e4001f03e10007c0414001f03b30007c097c001f002d0007c003c005f073f0017c00bc008306850020c00fc0083004f0020c0354008300d90020c17d4008303710020c0dac0083036f0020c15fc0083004d0020c01f4008305970020c046c008307f10020c20140083004103b94013e10aa004f842b8013e10b2004f80838013e020a004f83d781352009b08570026c2164009b08550026c10ec009b04370026c10c4009b06ab0026c00ac009b05870026c260c009b001b0026c008c009b00010026c21c4009b06b50026c1ed4009b06270026c1074009b02650026c002c009b065f0026c1f54009b00190026c17fc009b03e10026c040c009b01070026c15fc009b02f30026c076c009b05a90026c07f4009b03f90026c067c009b052f0026c1774009b00330026c010c009b09590351400fe10aa003f842b800fe0002003f84c1800fe020a003f806581822001f08570007c002c001f00190007c17fc001f065f0007c03f4001f00f90007c0004001f09830007c2254001f00370007c003c007f091f001fc01fc007f0079001fc15fc007f0601001fc25c4007f09410221400be10aa002f842b800be10b2002f8005800be0cbe002f84c1800be0036002f8011800be0002002f821f800be10e2002f821d800be0d6a002f8313800be020e002f8015800be0b0e002f83da800be0d4a002f83af800be01c2002f812f800be0cc2002f807e800be01f2002f8082800be007e002f8017801360bea004d80618013601aa04d48017c2164005f08570017c2154005f000b0017c197c005f09830017c006c005f00230017c0004005f043f0017c21c4005f043b0017c1ad4005f06270017c041c005f002b0017c161c005f07b50017c1a94005f075f0017c045c005f008b0017c0434005f002d0017c040c005f01050017c0db4005f036b0017c00bc009b004d0027c0734009f02f10027c02f409d5004d842a8013610ae004d82bf80136087e004d8015801360876004d82c3801361306004d800d801360046004d80008013610e2004d835a801360f6a004d8132801360016004d832f801360faa004d800c801360bfe004d81f0801360206004d8083801360b52004d80fe8013607f2004d80cf8013602be004d836780136090e004d836f801360412004d803c801360fa202f08017c2154005f08570017c15fc005f036f0017c002c005f00190017c0414005f01db0017c0774005f02f30017c1cdc0cd9) (ReplayFast.packedGroup 3 0x1180ef800460d16001180f180046120a0011836f800460e6e001182ac800460cce0011825a8004607aa0011812580046002a00118018800460006099a8007c2154001f00230007c058c001f00010007c06bc001f001b0007c260c001f03e10007c0994001f09110007c07f4001f01cf0007c07240cf50007842b8001e10aa0007842c8001e087e000780158001e0876000782c38001e13060007800d8001e0046000780008001e10e20007835a8001e0f6a000781328001e00160007832f8001e0faa000783138001e0032000782ff8001e07c2000780838001e020a000783538001e001e000784a28001e0d460007809b8001e005a000783528001e0ebe000783c68001e004a0007802d8001e00e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11842a8004610b2001184c18004600360011800080046000e001183d9800460d4a001180d780046087e00118015800460876001182c380046004600118438800460d6a001183da800460c4e0011820e8004604ca00118005800460cbe001183ea800460032001181f08004602060011808380046020200118121800460d9e001181fc80046001e) (ReplayFast.packedGroup 0 0x4610ae))))
def a14 : List (Nat × Nat) := [(3,0x34e040019806f), (7,0x100076033415206f), (8,0x69c08001bc082037), (23,0x10007e83901c00cc06482f016006f), (31,0x19206f030817409a020)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f83af8007e0b82001f80568007e0146001f800f800b60b56002d81a1819aa004308570010c2154004308590010c00040043001b0010c000c0043068f0010c00ac0043027f0010c0a74004305890010c00440043000b0010c0064004300150010c10f4004301370010c08ac0043000f0010c11040043065f0010c03f4004300f90010c001c004302f90010c1f4c004303f10010c040c004301070010c0414004301b30010c06c40043042b0010c1094004308bb0010c0264004300250010c1d7c004305c10010c02b4004300a30010c007c004305ab0010c0d0c0cd5001f842a8007e10ae001f842c8007e0202001f80828007e00c6001f826d8007e069e05788001c2154000708570001c21640007000f0001c1104000700110001c002c0007065f0001c03f4000700f90001c001c000702f90001c1f4c0007025f0001c0fc40007002b0001c008c0007001b0001c0064000709830001c0004000703e10001c040c000701070001c0404000701050001c0994000706bb0001c24f4000706ad0001c1094000701ef0001c07ec000701f30001c06cc000701b50001c02640007042b0001c007c0007043d0001c22ec000701370001c06740007019b0001c00840007001d0001c16240007027f0001c10740007075f0001c0f5c000700e10001c02b4000700a30001c00cc000700430001c1704000709590001c0a3c000707630001c00c4000700030016c1fec005b05930016c1654005b02390016c0a44005b00df0016c125c005b02290265400760022001d809b80076000e001d817c800760016001d8358800760a7e001c8010c2154004308570010c21640043001b0010c002c0043065f0010c041c004301050010c0f340043060b0010c0a1c004300e103af4007e10ae001f842a8007e0056001f80118007e0016001f832f8007e0002001f80838007e04ca001f82c38007e0faa001f807a81ad2002308570008c2154002309830008c0004002303e10008c008c0023000b0008c197c002300fd0008c03e4002300070008c0be4002307d30008c097c002309450008c00ac0023001b0008c041c002302650008c1a8c002304230008c0a4c002307d50008c0054002300f50008c24f4002301b5035a4003e10ae000f842a8003e1306000f80008003e07c2000f80118003e0016000f832f8003e01fa000f807c8003e000e000f817c8003e0fa6000f812f8003e128a000f80158003e0036000f835e8003e001e0011835180046084600148007c2154001f08570007c0004001f001b0007c002c001f065f0007c03f4001f00f90007c001c001f02f90007c1f4c001f025f0007c260c001f03e10007c1af4001f002b0007c0064001f00110007c0054001f043d0007c04dc001f08550007c215c001f002b0007c0004001f001b0007c002c001f065f0007c03f4001f00f90007c001c001f02f90007c1f4c001f025f0007c260c001f03e10007c1af4001f00110007c0054001f068f0007c0fc4001f01af0007c1b0c001f00230007c255c001f042b0007c22ec001f07b30007c1094001f022b0007c003c003f0287000fc008404fd000f842b8003e10aa000f80158003e0002000f800d8003e0016000f832f8003e01fa000f807c8003e000e000f817c8003e0fa6000f812f8003e1306000f81f08003e0d7a000f80088003e002a000f83478003e07e2000f80d78003e0d86000f80118003e12ae000f82158003e1176000f83d98003e084a000f81158003e0206000f80828003e04ca000f800f8003e0042000f82c48003e083a000f80128003e005a000f80198003e0086000f84ac8003e051e000f8007800ee03be003b8345800ee120a003b8031800ee0ab2003b812c800ee0c6a07ca8016c2164005b08550016c215c005b002b0016c1624005b041d0016c008c005b000b0016c197c005b00fd0016c03e4005b00070016c0be4005b07d30016c097c005b09830016c0004005b01af0016c1b0c005b019d0016c067c005b001b0016c0f84005b06bd0016c0054005b068f0016c0fc4005b09570016c10ac005b08bb0016c1ecc005b04250016c08ac005b01070016c143c005b04d90016c0a3c005b02250016c000c005b000f0016c106c005b01eb0016c0dec09010025842a8009610ae0025842c800960b120025820e800960d3e002580838009601c200258076800960a120025832d8009600ee0025835080096087204308010c001c004302f90010c14fc0039001f842c8007e10ae001f842a8007e0056001f80008007e0036001f80058007e0cbe001f807e8007e01f2001f80038007e05f2001f83e98007e04be001f84c18007e07c2001f835e8007e002a001f83478007e07e2001f80d78007e0d86001f80118007e12ae001f82158007e1176001f83d98007e084a001f81158007e0206001f80838007e020a001f819b8007e079a001f83058007e083a001f80708007e0baa001f82878007e056e001f81578007e03c6000e800ec2154003b0859000ec215c003b0983000ec0004003b03e1000ec008c003b000b000ec197c003b00fd000ec03e4003b0007000ec0be4003b07d3000ec097c003b0945000ec0414003b088f000ec038c003b060b000ec1714003b0617000ec190c003b094d02144005610aa0015842b8005600020015800d800560d1e0015811580056020e001582c38005601ea06b48008c2154002308570008c2164002300010008c006c0023000b0008c197c002300fd0008c03e4002300070008c0be4002307d30008c097c002309830008c0f84002306bd0008c1a3c0023022b0008c0fc40023002b0008c0064002301070008c04140023043b0008c17fc002306610008c161c002306b50008c04dc002307b50008c00840023042b0008c14fc0e05000780058001e00320007821f8001e0bfe0007800380046002a001183518004600220136800ac2154002b0983000ac006c002b0001000ac1ecc002b01af000ac008c002b03e1000ac0994002b0191000ac16b4002b0487000ac1564002b04b5000ac181407d5) (ReplayFast.packedGroup 3 0x2d813f800b60b12002d800d800b60016002d832f800b6020e002d8267800b60b72002d82d0800b60452002d8148800b60cfa002d80eb800b6029a04968012c2154004b08570012c0404004b01050012c0384004b01170012c018c004b051d02bc4007e10aa001f842b8007e10b2001f80158007e0006001f800a8007e0002001f800d8007e0d1e001f80038007e05f2001f81f88007e1306001f80118007e0016001f832f8007e01fa001f807c8007e0fa6001f812f8007e0042001f83618007e12ae001f82158007e1176001f813f8007e053a001f82c48007e0022001f800c8007e087a001f809b8007e0456001f80078007e0882001f80818007e020e001f80828007e049a001f804c8007e004a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f9000fc1f4c003f025f000fc226c003f03f1000fc008c003f0983000fc0f84003f0105000fc0994003f058d000fc0a74003f0021000fc1b0c003f0957000fc066c003f042b000fc22ec003f001f0012c0a5c004b07ad0012c00bc004b003f0012c19ec004b02a50012c01f4004b002d0012c0384004b0025026a400b610ae002d842c800b610aa) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x19000fc00ac003f0003000fc0054003f043d000fc04dc003f0001000fc006c003f068f000fc08ac003f000f000fc1104003f065f000fc03f4003f00f9000fc001c003f) (ReplayFast.packedGroup 0 0xfc215c003f0855000fc2164003f0011000fc002c003f))))))
def a15 : List (Nat × Nat) := [(1,0x32f840011c06f), (3,0x1a7020006f), (7,0x40019a06f), (8,0x4000de036), (10,0x65f311027811e06f), (14,0x10004801bc0c205402480ec04001f), (15,0x32f84000de01e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1983a88006608760019841c8006607f2001980ae8006612520019803380066082e001984938006600a2001983b3800660dea06808005c215c001708550005c24a40017043f0005c019c001702470005c105c0017070d0005c10ec001709210005c1aa4001706270005c1b5c001709b70005c103c001701250005c000c0017000b000cc197c00330687000cc003c003306b5000cc004c003301e5000cc1404003301f9000ac2154002b03e5000ac0794002b0687000ac1e44002b04ff000ac2344002b08c7000ac05d4002b067d000ac0e1c0909001380008004e10b20013805b8004e01160013812e8004e107e001380088004e0d3a0013841580b92002300010008c21640023041d0008c14e4002304cf0008c199409b1000f842a8003e045a000f80ad8003610aa000d842980036081a07148005c2154001700010005c21640017043f0005c10ec001700030005c02dc001700ed0005c189c0017041d0005c1b5c0017025d0005c2124001706b50005c23340017040d0005c1a440017083f0005c001c001706df0005c0584001707850005c194c001706a50005c26cc00170527016a4001e00020007801b821b2000708590001c0004000706270001c1074000706d70001c26440007085b0001c197c00070849035a4000610aa000184c18000600020003800d8000e0006000781108001e001a000780038002e05f2000b821f8002e0876000b80338002e117205868003c2154000f08570003c2164000f000d0003c001c001709830005c000c001702210005c249c001703710005c24a40017040f0005c086c0017021d0005c07dc0017001b0005c002c001f065f0007c03f4001f00f90007c0064001f00010007c0f84001f01070007c0994001f03f10007c1f4c001f02fb0007c097c001f02fd0007c24ac001f062f0007c24f4001f05350007c110c001f08a70007c161c001f05890007c0a54001f022b0007c1a3c001f098f0007c107c001f04110007c01f4001f04390007c20f4001f04310007c022c001f06a103a14003610ae000d842a8003610b2000d8003800361306000d8001800360442000d84938003606e2000d8207800360436000d80fb80036043e000d800d800360016000d832f8003601fa000d807c800360032000d80008003607c2000d808380036020a000d8119800360052000d80068003e087e000f817c8003e07e2000f83e98003e0e96000f817d8003e04be000f84958003e127a000f82218003e0456000f800a8003e10a2000f821e8003e01da000f803e81ffa001b08570006c2154001b00070006c260c001b00030006c0884001b040f0006c00a4001b09270006c0dc4001b021b0006c07dc001b021f0006c006c001b000b0006c197c001b00fd0006c03e4001b00190006c0004001b03e10006c041c001b01050006c10ec001b070d0006c019c001b05ff0006c189c001b09210006c1074001b06a90006c0034001f00ed0007c00d4001f09150007c1a3c001f00d90007c00f41279000d842b8003610aa000d84c1800360006000d8110800360e1a000d8033800360876000d8490800360d52000d8005800360032000d82ff80036081e000d810d80036043a000d808380036020a000d83ff800361036000d803e80bd2000f08550003c215c000f09830003c000c000f021b0003c07c4000f01f70003c087c000f02210003c07b4000f001b0003c002c000f00190003c197c000f00010003c0f84000f02650003c1cfc000f005f0003c10ac000f02ef0003c18bc000f093d0003c0fc4000f029f0003c1a3c000f02f90003c1cf4000f087b0003c10fc000f097303534000e10ae0003842a8000e10b20003800d8000e00160003832f8000e01fa0003807c8000e0032000384c18000e0002000381f08000e020e000380808000e04ca000380118000e0056000380038000e05f2000381f88000e0fa60003812f8000e128a000380088000e0006000d821d800360bfe000d8438800360c4e000d8330800360b0e000d83ea800360d6a000d809b80036083a000d83da80036001a000f82158003e112a000f80d98003e00ca000f803c8003e0cce000f83618003e0026000f820c8003e0342000f81a28003e0936000f823d8003e074604288006c215c001b08550006c2164001b00030006c00ac001b043b0006c161c001b09830006c006c001b00230006c0004001b08710006c1ad4001b07b50006c0044001b000b0006c0064001b05ff0006c04dc001b02650006c197c001b07d50006c1984001b00070006c0be4001b01070006c0414001b053f03814000e0022000380038000e05f2000381f88000e00560003800d8000e00160003800c8000e000200038001800360d1e000d800a80036087a000d809b80036003e000d8007800360856000d80a080032001f08570007c2154001f002b0007c000c001f00150007c002c001f065f0007c03f4001f00f90007c001c001f02f90007c1f4c001f025f0007c008c001f001b0007c0004001f09830007c06cc001f095703614003610ae000d842a8003610b2000d8008800360016000d800c800360056000d800180036002a000d821e80036026e000d8000800360036000d8347800360456000d8007800360882000d832f8003601fa000d807c80036000e000d817c800360fa6000d80118003604a6000d808180036020e000d808080036020a000d800e80036062e000d819a800360672000d819d80036067a000d81e6800360c16000d81438003608a2000d820e8003601c2000d80788003604de000d82f280036099e000d82dc8003609b6000d824680036001a002180548127a003b0855000ec215c003b0859000ec007c003b000b000ec0064003b002b000ec000c003b0015000ec10f4003b0001000ec006c003b068f000ec08ac003b000f000ec1104003b0983000ec0f84003b0023000ec197c003b00fd000ec03e4003b0007000ec0be4003b07d3000ec097c003b0945000ec0414003b001d0010c14fc004304250010c223c0043003f0010c038c0b89) (ReplayFast.packedGroup 3 0x857000fc1b5c003f040f000fc08fc003f004b000fc011c003f06b5000fc00340cbd001d842b8007610aa001d8000800761252001d821f8007600ce001d812380076082e001d8386800760876001d8490800760d52001d831380076083a001d836b80076136e001d820780076024a001d8493800760016001d83a8800760ffe001d841c8007600fa001d80368007607f2001d80ae800760032001d832f800760036001d835a8007610b6001d846680076081a001d83488007611ba001d81718007605ee001d81f78245a00370001000dc21640037070d000dc019c0037043b000dc2484003706a9000dc189c0037041d000dc26dc003703d7000dc20b40ff10019842b8006610aa0019812380066136e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9b70010c103c004301250010c00840047008b0011c004c004705bf0011c0794004706df0011c051c11a10021842b8008610b2002183868008600ce0021821d8008612420021835480086136e002184938008606e20021820780086024a0021840c80086121e0021840a800860886002181718008601c2002184958008609aa0021817d820ea003f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x43b0010c019c004306d70010c003c004306b50010c2644004309290010c249c0043016b0010c1a8c0043001f0010c1c34004309210010c1aa4004306270010c10740043) (ReplayFast.packedGroup 0 0x10c215c004308590010c21540043))))))
def a16 : List (Nat × Nat) := [(0,0x6f), (1,0x18882820cf05a027c060020), (3,0x15501fc03b01800bc05a010), (5,0x1a702820c004f8184076030), (6,0x6002d01600af04f8244108010), (7,0x1800b4057827c122084), (8,0x57e0a7044012005e02780c0040011), (9,0xafc14107f033812008003080c0040011), (10,0x3fc16e0b305802bc13e084), (12,0x32f05001800af04f8200076030), (13,0x197818008001800bc054011), (14,0x1a701f80c004f8184076030), (15,0x62206002d013e031), (16,0x65e07e03001760b0057827c0c200e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x25836f8009602c2002583c2800960ca600258352800960a4e06a68010c215c004308550010c2164004300010010c019c0043043b0010c1b5c0043000f0010c197c004306910010c10340043085b0010c007c0043070d0010c2484004306a90010c189c0043041d0010c26dc0043040f0010c0494004309290010c249c0043025d0010c1ffc004308010010c0084004b06a30012c05ac004b08cd0012c17fc004b07510012c20fc004b08390012c01ec004b006d0012c0584004b03f90012c188c004b04470012c0c7c004b012d0012c134c004b04950012c03a4004b01270012c1fdc004b07f90012c0c1c08350021842b8008610b2002180008008608760021803380086003e0021820780086024a002184db8008610020021836b80086001e0021832f800860d22002182068008610b60021838680086124200218354800860c4e0021820e800861252002184938008604ba0021812180086102e0021842080086121e002180308008600a60021820b800860dbe002181fc80086134a002182228008610d20021809480086107e0021824a8008609aa002180958008601d20021820c800860fee0021818881fd2003b0859000ec215c003b0001000ec10fc003b043b000ec019c003b001f000ec1c34003b0921000ec1aa4003b0627000ec1074003b06d7000ec26dc003b040f000ec0494003b0929000ec249c003b001d0010c17fc0043016b0010c1a8c004300210012c197c004b08470012c1ad4004b085b0012c21a4004b040d0012c1a44004b00250014c205c005308190014c2104005306df0014c0b8c005302f70014c2694005308dd0014c0fbc122d0025842b8009610aa002580008009610b20025812e80096087e0025821d800960dae0025803380096136e0025849380096003e0025831380096083a0025849480096003a002582ff8009602d600258351800960e1a00258490800960d520025820780096024a00258010800960cbe00258423800960d6a0025842d8009610d20025841f800960d22002582068009601da0025804980096016e00258011800960dbe002580b0800960f0a00258329800960d4a002584d9800960a4e02d48011c215c004700010011c1c3c004703ef0011c217405c90021842a8008610ae0021849480086124e002180b5800860d460021821d8008600ce0021800f800860c4e0021836b80086136e0021820780086024a002184c8800860d0e00218007800860d6a002180108008e03f2002380f48008e02ae002381fc8008e1082002380098008e07ca0023847a8008e076209528010c215c004308550010c10ec004300670010c1b5c0043000f0010c1ad4004306870010c2644004307910010c24a4004309270010c05ac004306a30010c007c0043070d0010c2484004306a90010c189c004309b70010c103c004301250010c0084004705390011c0b8c004708190011c004c004701e50011c0f94004708d10011c22bc0047014f0011c06140047067d0011c0dfc0909) (ReplayFast.packedGroup 4 0x627000cc107400330929000cc249c0033025d000cc20fc00330029000cc197c003300190015c17fc0057016b0015c1a8c0057090f0015c015c005704d50015c048c005706ef0015c1f9405c90029842b800a610b200298000800a604ba0029841f800a60d6a00298313800a6083a00298207800a6024a002981eb800a60dfa0029840a800a60d3a002984c480b92004b08530012c0004004b08590012c2154004b043b0012c1ad4004b00670012c007c004b070d0012c2484004b06a90012c189c004b041d0012c1b5c004b09b70012c24a4004b09270012c18ac004b03e50012c086c004b06c90012c0ec4004b00250014c197c005308470014c0f5c005306a30014c21340bb90025842a800960d0e002580f28254a001708570005c2164001700010005c214c001708550005c10fc0017043b0005c008c001706b50005c0074001700670005c007c001706270005c1074001709b70005c103c001701250005c000c0017000b0012c004c004b08490012c17fc004b062b0012c0f94004b021b0012c084c004b065f0012c079409550023842b8008e10aa0023842c8008e087e0023821d8008e00ce0023800f8008e0e1a002384908008e0d52002383138008e083a0023836b8008e136e002382078008e024a002384948008e124e0023812e8008e10b6002382068008e0d22002380078008e0cbe002380108008e01da002380498008e0016002382ff8008e02d6002384348008e0d460023841f8008e0046))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb83548002e003e000b800e8002e0046000b835a8002e0016002583ff80096100200258012800a60032002984c8800a60cbe00298423800a6003600298351800a600da002980b5817fa00330859000cc215c00330001000cc10ec00330067000cc007c0033040f000cc0494003309b7000cc2004003306b5000cc1c3400330921000cc1aa40033) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb80008002e10b2000b82078002e024a000b84948002e124e000b821f8002e0876000b83868002e136e000b80338002e0dae000b83138002e0b0e000b84908002e083a) (ReplayFast.packedGroup 0 0xec1ad4003b0991000ec2054003b03d7032f4002e10ae))))))
def a17 : List (Nat × Nat) := [(5,0x34e03000c201e), (12,0x32f05001fc0ce060027c120061), (14,0xc445a62aa05002200cf060027c1200840400140060020), (16,0xcbc140060027c122061)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1247 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1247 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1247 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1247 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1247 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1247 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1247 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1247 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1247 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1247 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1247 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1247 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1247 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1247 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1247 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1247 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1247 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1247 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1247 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1247 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1247 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1247 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1247 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1247 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1247 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1247 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1247 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1247 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1247 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1247 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1247 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1247 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1247 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1247 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1247 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1247 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1247 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1247 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1247 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1247 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1247 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1247 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 54, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1247 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<2742) : outRef i%2≠0 → outRef i/2<1247 ∧ newAt (outRef i/2)=i := by
  by_cases he0_21 : i<1344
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<2742 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<2742 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<2742 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<2742 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<2742 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<2742 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<2742 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<2742 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<2742 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<2742 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<2742 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<2742 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<2742 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<2742 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<2742 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<2742 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<2742 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<2742 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<2742 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 31, newAt (1216+i.val)<2742 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1247) : newAt i<2742 → wantedMask (newAt i)=get4 s18 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
