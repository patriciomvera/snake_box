import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x8983b108a43da08b03ef0ec03d8254c94702c40b025400910f180900f0c3c225489450dfc0410e400400e3403f0e30219098c2890b581ff07f8260097c1f20a1c28607d89440b6c2780224273090803908f423c00b402c0210083066802b02040aa02a407a01dc06201840600088021 else (if page < 2 then 0x25a0960255894c0bfc2fc0bf453a0a4c290148c29215e052109b826b142026d141c97025b8967257c955252c0961448511019c04613b44ec25b0964257895a25509480d683dc10e04770a343db10d427d108c3c70ed03b2114c2660ecc962091c39709142461084395108841c106c22d else 0x13004c216884c3168c5d913105a417685db2618985260c98025f09742570958253c982121847a11ec57b11f057c172498125f897225a44601188569118c56b16e4975104440f170041017345bf0f7c3e314983e114905b00f8852517183b50ee050c14245ae0edc50a16dc97d25dc971)) else (if page < 5 then (if page < 4 then 0x21708be1f6c85d224c850213884020f48a620fc88e22b07a51e9042a10a442822007941e4483c1e4885b20e8793219883b216077b1de47352134734212c732212881d1bcc8311bc882f1bc482e207881c206c78f1e187e41e1c7e31c5874e1de06eb1d3c72b1ca87291c5c6e51b886e0 else 0x17c05f817fc5fb17c45f918005fc17f886921b891521b091321b4914217c860219090d218490b24dc86324f884221148fe210c93421108fc24e88f91e6c79823dc799241c8f51e6890f23d89061d5c7581c786f523bc7fe13684d713604dc137c4dd13787ef22ac7eb23007ed2178895) else (if page < 6 then 0x113c3d40ea42b107a84240e0c382188861e185060d17105b51694594160057315b453f149c51813e048711b046410fc4150fd43e50f343ba0e6c3710c2c281092c23406fc0b7026006801208e1238892e238c92f25048e424c0942250c8c722c492224e487117b85f217e85ef17dc5fd else 0x165855c156c558155853014bc52e14b452a14a051c146c50213fc4fb11cc47211c447011bc46e113844d113044b1128448111c3d30f483cf0ea03a60e903a30e782af0ab42ac0aa02a50a902a30a882a00a5c1e607901e307701db07681d807501cf07301c71860610167055d14c8503))) else (if page < 10 then (if page < 8 then 0x1bb06e41b8c6df1b2c6b91b9c6ba1ae042718103cc145c516171c39a13dc5b10a0027e1454579144c24a13d856613d055315505520a3c0af09d427402b026a090023f018c43c0a30265023008a021408201e407800b80270090023007c02826549942648615183c608181c6051668597 else (if page < 9 then 0x19f869a19a419d066c6831ea401419a84fa1dc83ad131c7fb00f4809095855f202871921d00a611947021d7c89f214c855215083620e083720948ed2090938208c93524d89331ea08f222588212244820221488222047dd1d587551c6c7181b287da1afc7b81cd872c1ca06f41bb86ed else 0x264042e263c3aa0f5898e0f5498918485a0152853514144500eac1ef262001b01c8877105c50414d08e810d84ba196467608841a4080470612fc5881b401ec1f0040e0b784741cb45df23ec3ac095c8b416d8458264c1b019ac5d820f802600f81a611241ed14789101fd47f4244492c)) else (if page < 12 then (if page < 11 then 0x1e747a11f106fd20ac7d420604ad01a48e60df07731c2c0701d046f91b5870d1ce46fb20b08df23687601d847a01e7c80b20308b6233880d23409281df881912b04af12b874020587ab086087c1c9c8a41b746d51dd88bd1b6884909345451510546151c24f180861c185851f2644475 else 0x15800d003a077a014007e00bc33800d85f41c387d308a845a1844459021883402546b116741591ba84ea22c87fa133078d1d8c055012437612080a205f04eb05ec185138c04d13880580168059016c3440d0c0a4028c09a119869c237877024b475924247031dd006d1cfc8dc1f087d5) else (if page < 13 then 0x23cc2f90c5c4cd239c1800138797083021c20042b306281890adc8a00f9048b182485a152c8d621488d51f387d015f47521c908ff240c7d62410540173818806d418d0be81b7077452b20b48a206d00d208ac54e152433717301ae06945c1034c7110b3815705245de0b5c2f11a5c698 else 0x150c5a6002400300200f701bc5be0d505bb04380d11b246cc13846ce1b341fb0d2450b08b81bc150436e22a850f1b0c6bd06a41ba080022820003ae0fc821d1b1444121f40ad233c7f31e540ec12cc166026c75303802cf062c080006470c02943a70d2c0d50360133158c04c248c841)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0xd1c86f235017d18c02cd1dbc1171a2c5aa19b4057094c2c60ccc21010345e4132c634166c0d617cc18722647421a4c1510ba46a90be06af0f247ea18804141a6c34c209840a104898a22a025203140c41c146fe0368334051c7f21bd83400d4847606a01a3004c01200300100038004 else (if page < 16 then 0x14184510ad02b607b8536195868f14b062418bc64519f0647199061a198c64c24306521cf064e12248fd218891224c886b0e7c73b192c62324c48d7143847e155c575063860b187439c08786c70ee40520b3081015843e719e01961db87fc01580e71e0c33221d40ce1fa034a22e4570 else 0xdb06b0098833e22480c70b0c14004f44d114f420d0c600dc215811819b82c711105e20d202bb09742c1040c2c00d1414508dc342070081522303d716646401b4425a18dc0b202cc2a7033c8d81a282d0219c62e21ec1e21a9864619281b107c01b614001ab06a8771263498b0950520)) else (if page < 19 then (if page < 18 then 0x91024103c00e4037c0a01dfc108186416c199486519cc08e17ac3f6179833c133c4d509e40f617a410d08d8238160c34122683130c646411e3018105e41780fdc785054835c127048a056018c123435b160418312903f1064850d1784134057c4940bb045c12a818f0364162110036d else 0x68432f0c2040c06b463b1db01af153430702ec4c601288171c1027704ec04309d8146230803c0b4878a197014d1d8810c042c7fd033415002503f406080db13284c50fb44d217b017308803f3081416a0ca03630d985ed01f4190011c16d1fe416e03288e01a0058d0d5c34617d42c2) else (if page < 20 then 0x1e4039404006b405747e6080839206786b6047c35803306b303240c803a41190c0014e17a086a17745dc1320197132449d179479612d48680cfc2c90b103310c142bc0b144f9027c6940530479047011a0ae80cb0af442606b01a7116c69e0bac7821d7014809643350c5433906f41c2 else 0x90c2700c7c13a0c9031c058415508e45d205500f803c80f408d4584161831608245e30d3448824580b806805e70f4039d005801500a44ce1dac1b316a41390c34137215c13c18a44be0fe839317d83ea1d186a70c6c5ea178049e0d808f41ad469211781c81da42ea0b881360590670))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x444109044012b160831403ac34e03f80f50a6c1690d3c2fe049012704985620c8830103e858904a8125057031a0c4430e03a856403fc11b04105a105bc20701f012314e453e04e0076056c0300094035052c0f300c414a05ac20a03740c302641630c7808707d005e03e403b007032e else 0x59c1930ef467903000bc0b5412020a06e917543d915085d725009870bec23116b417e200c18404c407f061804b0b942e4047813f0afc11d05081f9117417605102ee11544bd09302c8082020304bc112048456a044c32005d430f07d44561304204164c10f0cf453b0ce80b90450537) else (if page < 24 then 0xf0038b0e283bf0f046421d686a81980571123c89b1c206841db462510b03671e2036a07ac6c40ac871d10687671b4c7141c987221da08291b641bb0da44e5186c36f1e106a021648d2074001e00a81530c4037903b83120eec1cd07382dd164867a163c13e02e82dc066065a1b20168 else 0x1fb83af10204040ffc3fe101c40110003fc0ff4402100c405101860121d841912dc41610b419404286bc040815e041814f05942e611482ca024c17f1adc4d30ae454c18cc2e11d2c92006640c1056865118fc64318f888f15bc49a12804a21e2c49822a468618c458509782720074389)) else (if page < 27 then (if page < 26 then 0x19501c90848258035c21603b4687027406a1230807163032508c889701ac22308c00370d5433b0d5859000cc1fc00c87471c3c32919a067b0234671191075e1a8c4b407f443412e06a412c4268088875d04a0425039855110c44b206f8491223477c0c307121d988af19208d90ca87ec else 0x4b817105c84b9124810110ec43a102c3a00454493126c4990da01700bb44bb170862d19881d2075c56712a456c0fa45501ea81df174c353161c3ee0d8432d0b8c1de1da85d4199860c07806a50cd812218e81e107c41d620a81ca19fc0bd02f8141072c17a0bdc48e01b819521c0073) else (if page < 28 then 0xfec4960a782ab1aa832b19bc63c0c981b209842880cb042018f4685083865b079c327175835122606721a742d1134030609bc661050c851227089414a40c2115009c18c862806884900dc81b8070475b0dcc3f80b2c005067c2850bd04f204d430a0c242ef172c2e817402e716a012d else 0x265c1c5071062c0718639000421503c43e805580d403840ab084c720129821100d02141c2821f104c0e308cc5c30aa84bc08bc7501e242a9199c1910a7457215fc5c50d4020f0a544d420e40de)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x66428106702a806842fe0a002a70b544a5088815502642d61c380e903540970adc2030238134058009b04602c10b281810f0c0f7056438e026009508e41d91a782bb0b6c29d08342040b5008d081809605403900ad414108cc2b8003c1390e441d605082be07d838f08281400114465 else (if page < 2 then 0x1d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d5075401fc18717bc7541d507541d507541d507541d5075403287541d507541d507541d507541d507541d507541d507541d507541d507541d5075400001a2 else 0x1d503b81d503b91d504a20ee8754128c4a91d507541d507541d507541d507541d507541d507541d507541d500121d507541d507541d507541d507541d507541d507540ca43271204328123447f0ab42b110282af10204700ac040912182850a203f30fc446e0a1c3f211d87541d50754)) else (if page < 5 then (if page < 4 then 0x1d507541d507541d507541d507541d507541d507541d507541d507541d507541d5059c166c6271d5063818982e60bc42eb0bbc7540b8c7540bb87540bb42df0bb07541d507541d502ea0b742e91d507541d507541d507541d507541d507541d507541d507541d507541d507541d50754 else 0xcdc257192070819246e41c3c7091c342f40bdc6de0bd86dc1d506dd1d5063c19006d618f46d41c0863f1c2c62d18c06c818b870018bc6c61c14754168859f1b085a01b406c016846d81b046cf1d507541d507541d507541d507541d507541b8c7541d507541d507541d507541d50754) else (if page < 6 then 0x1d507541d507540ca82e8096030e1d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d506ac1ab46fa1ab86fb1d506af1bf07101c447541d507541d50643191864a1b946471b8870a else 0x1d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d50754))) else (if page < 10 then (if page < 8 then 0x1d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d503511d507541d507541d507541d507541d507541d507541d507541d507541d50754129c7541d50754 else (if page < 9 then 0x1d507541d507541d507541d507541d507541d507540ef475400a47541d507541d507541d5007a1d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d50754 else 0x1d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d504e51d507541d5054d0ed87541d507541d507541d507540b784b51d507541d507541d503611d50754138049918a47541d507541d507541d507541d507541d50754)) else (if page < 12 then (if page < 11 then 0x1d507541d507541d507541d507541d507541d507541d507541d507540c347541d507541d507541d5075404687541d507541d507541d507541d507541d507541d507541d507541d507541d507540c3c7541d507540c4075401c07541d507541d502e00b007541d507541d507541d50754 else 0x1d500a002d43111d5005e0078754009068c155075406747541280362018475401ac75411801000b703da1a047540f285971d5075400c87541d50754048475404801270f4c0360f4803f0104040010844f1d5075401e07541d502d21aa85861be45811b487541d507541d507541d50754) else (if page < 13 then 0x1d5075408a43cb1d501241d50754064019617fc75404ac12a1d500ba0ac87541d507541d507541d506a41d507541d507541d507541d507541d50754123c754051c7541d50754059840e1d507541d500a206787541d50754122c13c1d5048202947541d500fe1d504b41d507541d50754 else 0x1d507541d507541d500c11d507541d507541d500a11d507540f447541d507541d5075011ec7540c2075419e42ba0b687541d507541d5019b17f87541d507541d5075419487541d5075416740b90eb410d01c475402b875404b00601d5075401e427a1d500a4029c0e61d500351d5062c)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x1d506411a8c122130475416147541d50754138803e1d507541d5019111344ed0f244c511780a6198412919a857213f07540840754082050c0a605e812cc2b40b4475418702fd0c007541d50754024c092153c54602a475403d85f214fc7541d507541d507541d507541d507541d50754 else (if page < 16 then 0x1d507541d507541d507541d504f8104c75413007541d507541d504ad13707541b542c91d502c71d506c718f86db1bf82f51d507540b187541d507540fd47541d5075404bc7541d507541d5030b1d500391d5060d1d507541d507541d505fa00f40b416440fb1d5009d1d507541d50754 else 0x1d5075403f07541d507541d5075403bc61f1d507541d507540c507541d507541d507541d507541d507541d507541d500f41d507541d50754198875411707541d5049a1d5008302101e7027c6a51d507540bc875419401701d504cb133c7541d507541d5075404ec7541d507541d50754)) else (if page < 19 then (if page < 18 then 0x6b475402f40b102b407516380d012b011213747541d5075414e07541d507540f003c2071475414200d31d507541d507541d507541d502c41d507541d507540c5859303e41ac0e6c38b03fc12d0e34754112c7540c080ed04b83f413600e704183941d507541d5013002a01091d50108 else 0x1d507541d507541d507541d50754109c7541d503bc00cc31315307541d507541d500f51d507541d507541d507541d507541d507540270754005430604940aa1d503bb048c7541d5011b1d5030506181101d5075409105f001741331d507540b9c115026875413b07541d507541a501f8) else (if page < 20 then 0x1668268032051004105e51d5026604e05121d507541d5050f1d5075402d87541d507541d507540afc4b00ef81350efc39c0b3c59e0ebc2f300a07541d5075408247541d507541d5075403e07541d507541d507541d5033a1d507541d507541d502e51d5075406e87541d507541d50754 else 0x1bc7541d5010a1d5075401880461d5006a0b907541d507541d502e2030c228062c7541d507541b7c08904e85031d502701d507541d507540b847541d500ec088c0ea0c540ee12ec3b50be02671afc2fa15d82d71d505111d507541d506be1d507541d5014e1d502110830754042c754))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x1d507541d50754113075402e0754031c754076810f1d50754036c7541d507541d507541d507541d5044e03707541d507540814754040c0b71d5075409782901d5025f0a3c7541d50754045c18a01700da107075410780eb015c1021d5001f00680231d507541d50020044475402ac091 else 0x1d5030a0c30754043875404c47541d507540a3409002281fc1d507541d501a311b07541804126039005f04a0034083c20e1d500f11d5075403cc17b0d9411d03c02121d503b41d50754062418403880d61d5043e035c23004707541d5035f0edc1851d507541d507541d50754036041a) else (if page < 24 then 0x4141f507e430410a47541d502d803387541d507541d500c90b382cc1d507540c8c75405707541d507541d507541d507541d50754109810c1d507541d507541d507541d501321d507540bc015b055001600747541d5075403e82250a2c7541d507541d5015305487541d503121d50754 else 0x1d5075406800221d507541d5017d00847541d502c51d507541d507541d507541d507541d507541d507541d503250c8831d0c703240c7c31e0c6831b1d507540c803211d503441d507541d5075404042c8056875403507541d507541d500cb1d507541d507541d507541d507541d5020b)) else (if page < 27 then (if page < 26 then 0x1d507541d507541d501711d507541d501721d50754053c7540b2c754022c08c03c8754047c754081c7540ad87541d507541d507541d507541d501821d5009e060c7541d507541d502d01d507541d507541d507541d502bd06900501d507541d501931d507541d507541d507541d50754 else 0x1d507541d507541d507541d507541d5075407547541d507541d507540b647541d507541d502c21d507541d502c30b347541d507540b4c7541d507541d501461d507541d507541d507541d5048c1d500e01d500e1045075409147541d501580af02f90c1c16b0c2475411407541d50754) else (if page < 28 then 0x1d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d5075406347541d507541d503031d5075406307540bfc7541d50754067c7541d507541d50754 else 0x1d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d507541d50754)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x1c4062029008f102080c4053c406202d008f102080c405bc406202f008f102080c405fc406202f014f101880bc05b2f08fcbc223b405a02b006fa02d01580365611bd602f015802f580ec05e02bec05e02b005eb01780b4057d80bc05a02b94847e52111d20390148097380bc04e007ce037017809f7017809c00f9c05e029013de029013801f701780a404f84082021008e102080840338408202100ee1020808403f8404201f008c1010807c0238404201f00cc1010807c0330807c032011c202100f80760808403e01d8403e01d008c7c223840be02100fdb01d807c037d807c03600bec03e01d00dd701b807c02fb807c02e007ae01f00c805f700f806402f3c03e00f003de01f007801e7807c01e00bbc03e00f005de01f008803ef008803c00f7804401e00b9a02d00880366807402200d9a02d006802e6804401a00b92029008802648064022009a4032011004c9008802400f48044012007,0xadd0aaf0a810a530a2509f709c9099b096d09570941091308e608d008a208740847081907ec07d607c0079207640736070906db06ae06810653062505f705c9059b056d053f051104e404b60488045b0445041703e903bc038f03610334030602d902ab027e0250022301f601c9019c016e0140011200e400b60088005b002d0000) else (if page < 2 then (0x2c212fb084b6c211fb08447f81840be01fc205f02b807f0817c0b601fc205f02d813fe81840ba01dc205d0268077e81840ba04dc205d02d8077e81840ba05bc205d02d8137c81840b2019c20590248067c81840b2049c205902b8067081640ae049a785069e13ba784be9e12da7847e9e1119e04d025802f5813c09a04bb604f026812f48164092009ae04f023801f3813c092047ae04f024811e82137a084be8212da084a68211fa0844704082031010fd02080f405bf408203d01afd02080f40770407a03b00ec101e80ec05b0407a03b01afb01d80cc037ec07a03b019fa03b01980afc81040720298203901a80a7c81040720378203901b8066080e406e0299b84bfb80dc066017ee037019809f7019809c02fc80dc04e017ee03901b80cf901b80cc04f6603b01b80cecc06e035019f603701a80cf88104062011,0x9e609d009ba09a4098e09600932090408d608a8087a084c081e07f007c2079407660738070a06dc06c606b0069a0684066e0658062a05fc05ce05a0057205440516050004ea04d404be04a8049204630435040703d903ab037d034f032102f302c60298026a023c020e01e001ca019c016e0141011400e600b9008a005b002e0000) else (0x810388184083020790388106040f2071030c081f40e20418103e81c40c30207d03c81c6040fe071020c081fc0e20618103f81e40e30207f03e81c6fe17dbf85e6fe161bf853efe14dbf8506fe129bf847efe111be8587e81d40da03dfe07b02d80eff81ec0d603bfe07b035816ff81f40f603bfe07d03d816ff81f40f606bbc8586f214fbc8506f212ffe07702b80dff81dc0ce037fe077033815ff81e40ee037fe07903b815ff81e40ee067ba8517c4102071018f881c40d2031f104081c40d3e207103680c7c4102071036f881c40da069e206d02680b7e81c40da02dfa0710368137881b40ca02de206d0328137e81c40da065e206d03580b7881b40d604dfa07103681af881a4092029f207103480a7c81c40d2049e20690328127c81c40d2065e206903380a7881a40ce049f2071034819ec214fb08526c2141,0x9e009b109820953092408f508c6089708680839080a07f407de07c807b2079c07860770075a0744072e070006d206a406760648061a05ec05d605c005aa059405660538050a04dc04ae0480046a043b040c03dd03ae037f0350032202f402c60298026a023c020e01e001b201840156012800fa00cc009e00700042002c00160000))) else (if page < 5 then (if page < 4 then (0xc105e82d415bfa0c105e82ef0417a0bb04ee082f41760adc105e82ec16bf60bb05982aef41760b3055fc83041720a9c105c82d4153f20c105c82df041720b7054e082e416e0b5ff07b82fc16fee0b7053825edc1660a704bdd82dc166033bb05a82cc0676e0b505980ceec16e0b5059f88304162091f105882a4123e20c105882a7c41620ad048f883041620adf105882b4153e20b10578247c41820b1057f882c415e0a9f105882bc15bde0af053823ebc1560a7047f582bc15608beb05d82bc157760af055822fac15e0ad055d782b415608bbb05782b4157d20b905482979c15e0a7043f382dc15e0a7b7057829c10fce0af054829ebc1520a7043db82bc1520a7e505a82b414bca0b505482979415a0a9052f08304142091c10508274123c20c1050827f0414209f048e082fc14209fd10508244113a20a104882373c15e091047d7824411e087cd056824411b9a091046822eb412208d045ce824411a08bc90548244113920a9044821f24122089043cc8244112087,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xf107682c40e3e20ed06881c6020f107681c7c41da0e9038f883bc162071f107783440e30107883bc0e3e20ef07481c7c41de0ed038f883bc19e0afff07883bc15ffe0f1077833fc41de0e7057f883bc1ce0cff107783ac15fe20ef075833fb41ca0cd056f883b419a0adfd07883b415bfa0f10768337c41da0e5056f883b41ca0cdfd07883b41cbe20ed07582b7f41e20ed075f883a41920a9f907883a4153f20f10748327c41d20e5054fc83c41d20e5f1074839c153e20e90738327e41e20e9073fc83641ae0c9f10708344123e20d10648247c41c20d1064f8834419a091f1070834419be20d10668327c41a20cf048f883841a20cff1068833c193e20d106783377419a0c5046ee833419608dd906483141139e0c9063821f5c19e0c9063c001820be05e02e01600a0808304142041c105c8284083820bd05081070417a0b9020c041820bf020e082fc172041c105f82f4083fe0c105f827ffc1820bf05be082fc16e09fff06082fc177820bf05d827ff41820bd056fe830417a0b5,0xbec0bbd0b8e0b5e0b2f0b000ad10aa10a720a430a1409e509b609870958092908fa08cb089c086d083e080f07e007b107820753072406f506c6069706680639060a05db05ac057d054e051f04f004c1049204630434040503d603a703780349031a02eb029402640235020601d701a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x16c08501b560214059500850144f021403d2008500878830416607102080cfc41820a5038810404be20b305281c4066025808207fc0fff607bf703bf481a7940cbc2061df02fee8177640b3ae057cf027e681372c0978e047bd01edc80e6dc06f6a035b1018d780beb405b5602ba9014d3809e840433e01f9b00dcb805e440231e00f8d006c5802e240130e0078083c41c20c18083e41e20c18083e41e20e18083f41e20c18083f41e20e18083f41f20f18083fc1e20c18083fc1e20e18083fc1f20f18083fc1fa0f1ff07d83ac177fe0f907b82dffc1f20f706bfe83e41ea0e58003c41dc0ec0740340161e20d105881c6020f105881c6020f106881c7c41d20b1038f883a41a20718083c41d2071,0x87508530831080f07ed07cb0782073906f006da06c506b0069b06860671065c06470632061d060805f305de05c905b4059f058a05750560054b05360521050c04f704e204cd04b804a3048e04790464044f043a0425041003e003b003800350032002f002c0029002600230020101d201a30174011d00ee00be008e005f00300000) else (0xe00398183f80fc055fc03e015798157800c0055fe06701f809df80ce03e013be019c0780276701cc09dc00ce030013b380aa04efe06601f8099c00cc0300133f819007e0247003200c0048ce0640138091fc0ba03f00ebf017407c01d7c02e80f003ae005d01800757405501d6702e809c03afe05b01f806df80b603e00dbe016c07801b5b01cc06dc00b603000dad80aa036ce05b013806dfc0ac03f00b3801580600166702b009c02cfe05401f8051c00a803000a2a00aa028ce0540138051580a801600a3f813c07e00f7c02780f001e9e039807b8013c06000f4f015403d9c09e027007b3013c04c00f64027809001eb604f00d803d5809e016007bf812007e0087c02400f0010900398043801200600084801540219c0900270043201200480085b024006c010ac04800b00215009001400427812001e0087f02140fdf008503c7002140c10a055ce042813b2010a048,0xa940a720a500a2e0a1a09f809c9099a096b0949091a08f808c9089a086b083c080d07de07af07800751072f070006d106a2067306510622060005d105a205730544051504e604c4049504660437040803e603b7039503660337030802d902aa027b024c022a01fb01d901aa017b014c011d00ee00bf009d007b0059004400220000)))) else (if page < 10 then (if page < 8 then (0x4b823c10f4e089043cb822410f1e089043e282162410b160878b042c38217980cfb81cfd81ac057ec0d604bda06b025fb03681afb819c04fdc0ce047ea06d032fb02d806ed812c037ec0b604bf605d02ddd02d812fb815c02fdc0ae047ee05902bd902b811ec8156d8156b8156e80f403b7403a00dba01d00dfa01d00df403600db203900cd900c805f900c805f2017004d501aea01dd40332c03600bac03600b9600f005ec01e00bac01a00bd80340173803c00f1c0120079c012007b802400fe009003d801f8b1c0f811bbf581a77f81f807e03e7f03e00fc078fe03f01cff00f8073f803c01cff81c007e0307c03800f0060,0x79b077907570735071306fe06e906d406bf06aa0696068206610640061f05fe05dd05bc059b057a05590538051704f604d504b404930472045e044a0436041503f403d303b30394037303520332031302ff02ec02d902b80298027702580238021901f901d801b80199017b016a0152013a012200f300c400a20080005e002f0000) else (if page < 9 then (0x2d01380980427083041680a10426082d0142091042554017804401f55003e011007f082d014209f0425a82bf8270131550014006e105a0284122084f10688244098048ee068033c1940c60476202d014fe03e0102071020c001fe0c105d82e016a0b00505380dc05e028013c09201f003c001c20dc06b83401416a0afe01c00c57f02ac001ee0e106b83401417c0b805b82c814c09e04c02277c1ae0be05c02dc1654c06601b00aa0500065e01000790340154071d00b805802a4148088be050027c1340960475a82bf82d7ac1960abfb07582afbc1d60abe7063829fdc1ce0a7ef073829fd41ca0a5f50728317b41ca0a5f50768397a41ca0a5f50748397ac1cbce0e5df06b825f7c1ae0c7f505e82d6f416a0a5f505c82d6e416a0a5f505a82cef416a0b3b905a82cf7417a09ddd04e8236f413a08db904c82266412e089b5042da82767410b6a099cb055822eac11a08b8f046822f1c14e087c7047821e9c11e087,0xb160ae70aab0a6f0a3d0a0b09cf099d0978093c090008b70897085b07f707930749071706ff06b50652060905bf0575052c04e304be049c047a04580436041403f203d003ae038c036a03480326031102fc02da02b80296027402520230020e01ec01ca01a80186016401420120010b00f600e100cc00aa00880066004400220000) else (0x1978c477ec168034c445fbbf45d105400a2e982b00597e8ba77e8ba20ac0165a62bff6b07c01e37783800c1ac41ac05602a69d067013b2f832009188c16c036ba60a801457e0480042bf1556aa0218108006aa808a042002ae816c0b4059db02d0166032afe0c802457f067013b901900c5b301d80d700081680a104f8244109fe0f107083241680910425a6030808402355005e01f007da6010807c023f20f105b82c01520a60446ef07883341820a003e01800b6041ce03f81840bf5fc10ba00b005002140217c0bc05d82c815409aac05401c4082031b4c061010807ebf82e8075dc0c105d82c015e08e045ff0380180081038f48394193888150028b4c01c00c4001f20f60740360171d08e2e0e5035019afc07f038815c09e04101beee358d5402780bc01f88c3480e10508244109ea0f103a81c6000fe07c83d01e20e605c02d81533603980dc012007a701c40dc05e027812403e007aa804f00f803ed80b405601b78838418208500857f0660133841be0cfe106f827f7c19e09fff06f833ffc1c20df,0xc310c190bf40bdc0baa0b850b6d0b3b0b230afe0ad90aa70a820a5d0a380a1309ee09d609a409720943091408ef08ca08a808860871083507df07ad077b074906f306800651063905fd05b405780546052104cb048f046d0448042303d9039a0343032b02f902ad027e020d01d0016c013a010b00cf00aa00880066004400220000))) else (if page < 12 then (if page < 11 then (0x5f02e016e0b2053025bd817c0b805b82c812df40be05e02ec16409ad0058028012208e0447b02f81700b7059029b0017a0ba05a02b0139e80bc05c02d41640a48002f81700b005001021804c016007001a00aec06e034019a0ca06249014806401a00a004bdc0de068033c18c08ee8068032418c0c40445280d405a026012c015d80bc05802b415408cb0050024411c08c0446702b813c08f045021ba01b00d00648310111a00b0050024411c08cd0058024411c08c0447b03b81d00e7063029a000ff07d03d81dc0be8003fc1ec0ee06f02fb7817c09f04d025811dbc0be050027c12c08ef605f02e016e0a604b7b02f816e0b2053025a000e106e03601a00a08003841bc0d80680282000f907b03d01d00b88003f41f40ec06e02f2000e106f03701a00a08003f41f40f407602f2000fd07d03d01d80dce005082781380980487a03b01d00e50620292000bc05c02c01400408002f81780b80500102000be05e02c0140040ec05e02c015a0a40467602f01600ad0550293e01720b605a02a0131580610160084023fe0c105f82d0167d40ba05702ac115fc0f7073035816dcc0d6067031c10d900a804c022410d9c0ae04f024011ffc0fc07d83a8175cc0b6057029c10d960ba05602af901680ac05401a00700313303901680ac0548d81c80b405602a51c0e405a02b01529607202d01580a93302a00d0038018e86072ed60fe03f76b07e01f32f8330099a70cbf88c17403a,0x109f1056100d0fc40f7b0f320ee90ea00e560e0c0dc30d790d300ce70c9d0c540c0b0bc20b790b300ae70a9e0a540a0a09c10978092f08e6089c0852080807be0774072a06e00697064e060405ba0570052704de04950459041d03e103a50369032d02f102b50279024a01f501b8017b013e010100c400ac00870062003d00250000) else (0xb4c0558801c4092030014808002200eb4c1100388124060020008803bdc16c0ae053823eaa022c0dc05e0278134092037013007c0117f06701b80bc05002780c0040011007002f3812006e02f014009e030010005c022007ed616008083fc1e20610280134092020a404400d00580280124060020008801ffc1fa0f4078837817c0bc05d81c7c41d40e506803341920c60444001f80e106c03401980a004e53019807102e013409402d008de010007903b01a00b004101bc001fe0f907a03c416e0a903c5f80fe076038817809e04101bd300d805c028013401e00b8003e41e80e805b82cc14f4e03701780a004f023002fe41c20de0680304168084ff078838419e0a004701829c067028013c09402700777030416e0b0057823810f4803881940b004d024811a000f907b03c41c20c905c4001820bb05b82d41600a0f106082e81680b30388107f41e20e106b83341400918003fc1dc0be050027c11d2803400e0060029013002220050018004401c00c0044b00d803c01800b4054024be02000fa07a03601700792c03600f006002d01500329c06e02f014009e0460075380dc05e028013c094046a701b80a004f025011801d4e03701780a004f025003a9806c02e014009a04a0224400a0030010004401c008a401a00b005002481180894802c014009204602200229006802c01400920440045200d00500248118088008a401a00b005002481180116004001840bc05c0280082c008003081780b00500105300d8050026812808800ca601700a004d02501100191002800c00400110070032f008003c81d00d005801c7202dc15e0ab0538213fc1ec0f1077038417dfe0f1070833c17c08eff07d03d81e20ee070f883241520a0048823bf41e20e106f036019b820b505682a414c088ee06f034019e0ca0474680b403a00e006c015d80b005682a814808c8003fc1f40ee06f02fbe817c0bc05d82a8135f80bd05d02d015809c,0x161c160415a0153a14fe147113e6135c12dc125e11ee118b112710c3105f0ffb0f970f400ee90e920e3c0de60d8f0d390ce20c8b0c340bde0b880b310ada0a830a2c09d5097e092708d00879082207cb0774071d06c6066f061805c1056a051304bc0465040e03b7036e032502dc0293024a020101b8016f012500dc009200490000)) else (if page < 13 then (0x3c41ca0dc06803341940c99981c80c205f02a007ebf0440120087028013406002f0107883041740b605981c4083980c8062eb12aa05380dc05e02a014009e0490076b106601c40d005f02a014009a04901800b40400110047d83b01b80d00670334188091aa817f06701b80bc05002780c0040011b5010007883841bc0d006681040420118003fc1e20ee07083401820be05057f04f007b58955029c06e03581780a8050027803b58955029c06e03381780a8050027803b11027803d69816bf80cc03881b405bcc081ac40e7d80ea06b83301960bc05802b758835c0b40548003fc1ec0ee06b02fb5c1980cb055c001fe0f107583781ac0bed6065826f7c1ac09bd602deb827813608dd705d027013608ad60678334197be0d6065fe03741ae0cc04e7d83581976004001840bc05502865f07e03300e206de846b12aa05381c806e03681900bc054028013c01d55029814803601a00b8058028013409200fe846b12aa05381ca06e02f01500a004f0076b1030817c0a801fafc090027803ff019809003881b4021f80ce06601c40da04ec705b02a014ff00f706382db3817409e01d003ed404400a004d01800a404001100753019807102f816c09a02d008eb103f81840be054d6205a02b0152d3058010006102f014009a0490106602b00fa071036e702b803e00fce066013003e00ff806402a00e2069b4c11002800c0052020008803ba01c80d806483181116004001f40c205b028008003f55029c067028013c05e02b013803b5884bc10006e03081500a004f010003b7c19e0c004081c6d4024008202100feb102f815009e01f8003e41c20de06802d01400848003f41c20de06802d0140084,0x134212ec12a2122f11d911b71137108310200fa00f200eaf0e8a0e0a0d8a0d650d4d0d110cfd0ce50c820c500c060bd70b800b5e0b3c0b270af80abc0a8d0a6b0a2f0a0d09c3098408dd085007c307840752070906c006910662062605b3054f051004de046b042f040003c40388032202d90275020201820146010700c800640000) else (0x7203501980c805a02b01526607203501980c9680ac00a0037f03b81a80c805b00c005c014006fe07703501900b4054005001a9c07203701780b4054028013c0360170074a80d403a01600ac0156007f82140d16007f83581920be04282000c205f0106082140d16107f83e41dc0d606082140bc058023008003e00eaa81100280134060029010004401dfe0f807003401920c10598217fc1de0d60638217fc1f40f807883b81cc0e10680304083f20e10648217841ae0cf06482163c11004281fc0bc050018008003e011b003801a00c904282000bc0500104281a00930a031008f0833c182085007f0834019e0c0057021410006e03401433c180085010ff83f41e20ee06f02f816f4e077838415e085024f402bc1520a6042e782bc122085b0048821403e00fe1048821401f0a02100f8046aa04400da05002480c005e02d0158047fc1e20e1067830417c0a0bc03b01d00d0067821410006d034016008202d014d381c0085028013c09202f850308084023e20e705802bc152085ee05802bc15a08e02000e806dfe0fa078833c1820b4059c680b403a00d8036000fd07d03e41d80e505e4001fe0f6077030413fe20e106e035c182091c4455408803b01d00c105a82c00a0030010004401da408002f816a0b00204b80e206e02080ec05e02d0075302200cc02a814009e049018004401c00ccc056026c11b698220084028013408202f010004401dac42c008003081700a002000feb10a701ec0ee06e02f01500a004f0075380dc06b02f014009e00e005dd01ac05e02b0037403841ae0d006483101114c036017c0b60500268033f81f00a804081c405197c2c00e0066032010005e02800832f96a02200f106880c0052020008803a2005002680bc05a020008803ba11ac4aa814e03701900a8050027807c01d97c1c00cc02e815b401600a004902300c00400110070022000fd07c83d81e20e506c7f83c41dc0ec07403401820a9,0x162315ce1591156314f41492140713bd138d130f12ed124811d51172113610b9108a104e0fd00f5f0f3d0f1b0edf0e620e330ddd0d930d570d280cec0cbd0c8e0c0e0bb80b130abc0a8d0a4409e1098b094e08f708ad086407bd0773070f0684065505d5056f04ef048b044f03f903a2035902e6026602020175013600ba00630000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x32f85801c00c105a02c0140091047021010005e0280082000f1077039419a0c90587f83f41f20f106f03701ac0bed625540a701c40dc05e02a013c09a04b023803bc419a0b4058028012208e0426b10b003fc1f60bb04001840a8050010007e000ff078834019e0be04762304001fc0dc06102f01500a002000f803b3c1820be05a027c109d08e0606a0330193c419e0c105a02a41220848003881b809a04901c00d406002d0148022d403c41920c1048823811208400e00635896982c008003881840a8049020808003fac42c008003e81c40c205e02a0124082020aa817f03881b80bc04f0208080023820b505702800e2041018f883841b80cf05a028013e084038e082d81680b30388107c41920c105a024411c084c461a408003b81a00cf04882100c1100388124052020008803be01ea0f107202d00e34e03881b80bc05b027813401df20f607883841920c105af883941780b505802b4119e20e4068033c13e084d3a1110700338100071037015004000ec460f104001c40be054018807f1186901fe0f1070833c15e084ed66230bf04001f80f8078838417c0bd05c82d01660af04001b80bc05400ffc83c41c20cf06082d01098881fe0c005f82d013c06e01d80af480ff05f82d013fdacc461a406b82d4142081c105782b4152031f107202f81600af05682a414c0a404265f0b003c41a20cf04001780a0020f107282e01600ad054829bc41c20c105f82f015c0a003881000635c0ac05401c4063888afffe0f1077033c1820bb05be2201a0070031740b6028013c08203a01800a404001f008803aaa04400a0030014808003a0110077883241820b505802a414c088f107083041600910470222d4155022009c04c014006002d010004401d6003881840bc057024810404197cafc11007883841a2050018008001dfe0f607883b818209fff078837819e0cd065021ec008003081540a0020ff067832410007c02e80832f02e80759c05500f803ed015805e01f007dd4014006a5802800d0d005001a6600a003494014006a803400e0060014006,0x179616e2168b1628158e152b149e144713ba1371133212dc125211d2114510b810450fef0f7f0f360ee00e6d0e160dcd0d690d130cbd0c740bf40b8e0b280a3309dd096a092d08d40898081b07a8075206d506990681062b05f9056204ef048c043603a9034502c5027c022601dc01860161013200f700d400b1008e006b00480000) else (if page < 16 then (0x69c06401232f02d806d748b4e09e00f5d004f007aaa8240021ac019c04ed005f02d81600a004f825c122084f1077038419e0b404f8213c41c20cf05a02441080710276803201600ab054024411c08604278833c1680ad050024411c084ee06f034019e0c90470213b81bc0cf0648244109dc0de068033c19a08e0426802d015e0ad0500244109fe0f1072038417c0bb03f7883401920c405802a414009104267824411e084f1076839819b9e0af0478213401820af05002441195e09f0478212000ff07e83e41e20b404201f80f80780388103c41d40e9064f883b41cc0adf1077839019ffe0f10778393c41de0e4057d7f04882281120340146802c015e0a00488232bc12208f042450218109d40e60724001fe0fa077035c17d820b004281c40937c04001f40f407103081340797806082e416e08003c81c40abae08502d74238b85381ca07b03b81b80bc050027803b58988c1ca0ba05b01fc0f6077ae04281ffc419e0c105a028012208e04200b00513c0610108047841820ae042f082140d20298003881b80ca05001c00c005a02901200235885801fe0fb07b82d016608003081500a002000fc001f00f707883b81ca0de068033c1820b905a02cc1438880ab5c02eff078833c1820be0488213a11a74aa814e07f83c41de0e003881780a800eff078834019e0c105f023bf41e20c105f02e016a0b00504a00f207102080c00520260045a82aa044016a05002480c00400110077883a01ca0c805c02d41600a90486b12d4058016a07103081780a80500248104041be0d605f02f01760b2aa811002800c005a029010004401d820bf05a02c413f97c2c00e0068824410005e0280082000fe07e83b01ca0dc06803341780bacbe10007f03c41ca0e006602d80ba059,0x1427140213dd13ab13861361133c12cc1276121311a3114010ea10a1104b0ff50f9f0f2f0f000ed10ea20e590e2a0d920d630d340d050cd60ca70c5b0c120be30bc10b9f0b550b190ab50a510a2f09a2093c091a089d086e083f0810078606df062d0615060005aa051004ba045703f3037303030269022001ad017100fe00800000) else (0x38104001a00c105a02c4120084010c001f60e106e03401820b40425a827c10006102f01740b2050020808003388819c0c105881c40c205e0278083e41720b5c4408003081780a004101d80dc06002000f804401d88819c0ba04001b80c205001d008003fa70c440e506082d416009c04c02400e206e028010406e02f010003b1103a01ca0c105a82c013809804801b80a003701800bc04000eff070037816e0b505702b414209f04802100835fc1c005f027d5406702b812008003881b80c205e02780c0040011c440ce04801c40dc06102f013c06002f01055408803380dc05e028013c06002f010004401de20e505e02e816a0b005702b75884bc10006102a014004001f0077f83c41820b705802bc15a0910426b12aa02000dc06102a014009e02000ff003381800a104881c4082036e006002dc1600af05682a414209e04882100e36a02c00e0048821410005e02800834e96a01c00ce06002d0122084038815008203b018008003fac42c00c004001840bc05402800c004001f00cda62aa038019c0c005702000e205402800c004001fb4c0e00670300100054028013806002000f803b58969823e0c004001840a8050018008003fa70b4c16007f03c41d80ea07403941a00ce04001f80c205e02800832f95f83480fc070834410007903701400600200076b01d80e206102f015c09e049020808002d6003c81c40c205e02b81400419c09e048003fa01700b705802bc1520a4d203f01f00f505a62205600b2020f106081f80c1dc0c105d82dc1600af0470213110216e902d40fa06102e8158031820bb05b82d013e08e04269c078834419e02d006e9c07883841a202d006e5e0d204001fe0ee070027c12206000f69c06402d80e206802080c005e029010004401dfe0fd07883901bc0becf06082dc16809f0425a60b0033010007d03081780a002000fff83901c20c105b82bfc419e0b4054828012208e0427f83c41c80e105f02d0167e20e807083701b00d006482d014009104381c4021dc0de068033c19a0af0427883b81bc0cf0648238109e20d006683101600ad050024411e084ce04800bc01f888120010ae048013c01fe20ef068033c19a0c904882100e2048ce048007c01f5c09000f803e000ff072033c17c08eba45a9ba05a7afe09c04c0070031a7019804c,0x1a4619d3196f18e51872185017a91729164e158014e914b71410138312e91286121311a3112310c010290fb60ef50e5b0db40d1a0c8d0bb20b0b0a810a1d09ee0998095b093608f90896087e082507cf0783073706b7061d05d4058b050b04c2045f04090365030f02b9023c020d01e801b9013c010d00de0094007c006400250000))) else (if page < 19 then (if page < 18 then (0x57f0d20500180080018008002f5fc2c00e405782000fc05e028008003e01b00bd041fe0e1060028413805001b804401d88823c11005a02780a003701a00c004001100755407f83b81c20d006002d013c090040014009e037017808002200ea0833817409e04801400600200067f83e81e20e106803341920be05e02d41600a104e0243c41c20ce064830416a09e04001fc0dc05402700ec04001f0077f83c41c20d0066832417c0bc05d82d415409e04e01fa5c0f107083381820be05e02e016a0b003f01b809c030017803bc41a00cd064830415a0a00488212000fd07883581a00cd06482f016a0b0057c001fe0f106803341920c10578244109e20e806702ac11207f03881a009c04101d80dc05201f005f882e01600a9053028012208e04381c73813c09002f01740b205002700d00610007883901820be05a02c01500a505002100e30106703041600a004f81c409c020f1072030417c0bd05c02dc14c0a50448210083f20f106c030417c0b8054829813e084020e901fe0ce06082dc15e04e010006eaa04b80e206e02080bc0360170077f83f41e20e106082f81760b404201c75885840fe071037015008202000f803b1105841f40c105d82dc16807102f008003e016ba411e07d03581820bb05b82d40bc02000b4001d00e507003301740b805a82000fe07c03881b80bd0007f03c81c40dc06102f015c0a00208003f41ca0e006602d7e01ac0cc05d02a00fe07d03881b80d806102f01400820390168083f01f00c805601fc0e206e03401840bc05602801040700370180083c41c80c105b82c015e08e04270827c123ac4aa817f04001b80c205e028013c09200ecbe5fa2e895501e20e006082d015c0a004882100fe0710370178076033018003b4e95501c00ce05702000fe0710370178076033018003b1103c41c00cf060828013a09104001b80c003801a80c3c41c20df0608274136091c4412e09603401980c1056027013209103701b009a021007622067030413e03a01b0086000f1070833c17c0b40580280108040dde0ff07883041680b3058028010808103c81c408155029c06e02f014009e02b013803b5884bc10007f03701780a8050027803a000fd07c83c41680b305802b414008403e01031100d00437e08083c41c00c103701800bdd08e2e6ee2aa05381ca0e006701c40dc05e027812401dfc0b505802b814009e0206220a703f81c00d006702d41600a004881c40dc04f02000beaa05381c00ce06601c40dc06002f013c01dc5c1f00e603881a409300078838419a0c105e82d01660b00500274122084038f42311053819806e03201780a004f00f803aaa04b80e206e01d80bc05200e8003f81e20e5068030416e0b005482801220840206ee0bf01fc0fa07103700dc03f0007f037019c0bc05002781280920378002d41600a00206ee09782000fe06e02f014009e00ec4411002800d006002d010004401d55025c07103700dc06002f016803b2f030006bc081e20c105a82c0108021,0x21f3218d20f320751fdb1f001e8f1dde1d131c621b961b261a9b1a1d195f18e2186517cd175c16c5163b15ca155714da145a13c013331281120411ba10e2100a0fa70f850ef80df60d420c8e0c380b770b1e0aa009f909860906086e084907e5073106db061a058d0541048f0402039c02f70291021401d7016400f1007e00590000) else (0x2fc16008f03801ac08003f81b80bc05402800ec06c033010007c01f8882800e506002dc15e0a80488200076020fe070017c03f8881e20cf05a02cc15e0a704201c4082031c4409000f803ff41e20d006783301820be05802bc15008e04277034019e0cc06302ac11de20c1058807c01fac42fc0f1070834019e0c105a021010007f03701780a9fc0ce02f807fa103f81f00ce066032013c090038810406001f008003bf81c00810388106200c804f02400e203000f0038018008ec07502f01740b005702b4149e20e505682a414c088cbc0e5030817c05a02000f806f7799781fe0e506000bc05a02000765e07883941820ad017809c00f9780c205f01d80bc04c02000f806f11044015a08d04581400600200074001fe0ee06f03581820bbd6214104001c40c2054024810404001f003e9c32f18881dc0c005f02d815e0a0048808003f9783480f107702bc13e091f1077030415e09f04882137702000fe06e030814009e0200077f83c41820be057828013e08ecbc14f05b81c40c204f020808003e00edde65e0a784001dc0ec074038018207102f014009e04d024810404001f0074001fa0c105d82e016e0b00505540a783040bc050020808003e0110076220a7839413c09002f014004000efe07003441900c104f824411c08704201c409e041017802eaa05381980c803701780a004f017eee2aa05380dc05e028013c09200eaa80ce03881b80bc05002780c005e020008803a000f6078830417c0ba05c02dc1600a605001c4083fc0e006883201820b704f82440fe071020e22097040019c0c105d02e016e0b2058029c14009f04702100dc030017e082e416e0b2058027c122084020ff03801a20cf064030413e071cbc55409702e816c06e01800bc01d88818206101080471103f81d00e006f03301820bf058027c12008e03881800a0049017d7e0880240108050026812406002f0100046aa04b80dc03b01b80c005e00ec4416004001840bc0500268124068020e005a8240082021a703441900710240087fc1c20d1060827c0e310038814005a020008803801755029c0cc06401b80bc050027803b200b404f023801eaa047c0e205e028013c06002f0077f83841a00c10578282aa053825c07102f014009e030017803aaa047822005e02800c004001f008803b4e98881fe0e10670303fc1e20ee07082d01660a004f82134e833813c07f02fe5e0a003001740ac04001c4041ac42c010007d03b01ae0bc04001840bc0500104001fe0fd07883b81820bb038d7f0b005001dc0d006002000e205e02800c004001f,0x1d3a1c611bd41ba51b181ae61a4f19f919bd190918da182617ea176c170916c0165a15e71581150e149b144413b7131d12c4126e11fb1198111810230fbf0f3f0ecc0e0e0d9b0d280c8e0be90b5f0a770a0709a4093108f20817078a072406a40668061e05d5057104fe04c2044f04060386030602ba024a020b01a5010b00a70000)) else (if page < 20 then (0x65e0d20384142091c440f106803241600a0048823805e027e846b12aa039410007f03881b80a804101800bc04001f0077883901c20de06b034019e0cd06202132f155025c0f107282f81780b805a82c010806e01800bc05200ecbc1a4070828413f97804201f008e2207883a01c00c9060819c0c002f013e22078834019e0c105a013802200fff078833c19a0c904255408f02e816c05e02a008003e00ec440e90678334192020aa816102f014006002000f804401de20ee073837819e0c906202130410006e03081500a004f018008003e0110074001c80dc06102a014009e030010007c02200eaa811f03701780a004f018008002200ef1067024010007103081540a002000f803b380c205f00feb10b0053810006e030814009e0200074001fe0cf05782100e39781fe0f106782bf0415e081038e901c20c105f02ec16008404081fc0e3fc0f804081c40834e07f83c41ca0e006f8344102071030017801dfc0fc04081c4083a408003f41820be05b82c01400840207883841820af04f82100e30007883841bc0dc06082474810005f02e816c0b00205f82bfa11ac42020c104001fc0e206102f01500a0020d6262204f02000fe06e028013c04001fddc0ce05b027810007f038817807602000fd801fc0f107002c0140091047021010007e03881780a004f02481040410007f03c415e0a0042017c03fac019c0b605602a013c08002f0104076030010007ff819c0c804f01c40a0048020808003fa701a00b0050024411c0840260123381980c805601c40dc05e02a813c09a01f0064001e20e106782bc140084c4611f060027812008003f81c40bc050027808001dd08d6217e07703781a00cf057821010007f03881780a803bd6216008f02000c205e028008003e00ec440c005a02400e206102f014004001f0076b1311058018008003081500a003d01a00c004001faa814102f014006002000f804401d5fc34814008f030010005e01d80c004001ff107202d01660ac05281c40675f812001f007c8015403e00fbc01fc0f2074034010406fe20ed068033c19a0af0538213a11ac42fc0f1070834019e0af047021010007f03881780a803700ff883941900b805a82bc152090c905a02c014009104769c311047c1fc0e0067033019008003881780680200076220d20500180080016808003197c2c00e006401c40bc05a02a010404188cb4c1a40a0030010002d0106b10d203381800b405602000c205e02a014009c04d0107082d015e091046003f58033813c00f,0x1c971c581bd81b171a9a19cc198d195b18db1868181f17ac176016ed168a15f3155c14dc1452142313a31359131a12eb126d12311199115d10df108910320fdb0fc60f2c0eac0e1f0d390cd50c2e0bb10b3e0aa70a5009a908e8086807db073406c1063405d1059f0570051904b603db0378032f027b02150195012f007b00320000) else (0xd2050018008001b80c00400179d00f0076032015006a800c004000e00600208883c41800ae03880e006002f015008001d40060020007803001050010004101e00e00600209701b806002f015003a5c06e01800bc04c00e9b00e006e032013005afc08003f81e80ec06e9701b805e02a013003a3c05e010007c03400e8f008003e01a00b003a3c05e010007c02c00e8f017804001f00d005afc08003f81d80dc05ebf02000fe07a037017ad415f82200b504802100a004d01800bc0415502fe06e02800c005e020008c001e20d006783341920b004882100e3ac425e08003f81b80c205001074235886901dc0c105a02bc14009e047021010007f03081780a80408003fc1f40f6078833efc0fa07883841820b405002780fe04f01d00c005e01e008003bc41c20b404f00bc03c00ff907b03c41c20c105e82e01680a905302100e3820bd03e0154059e20cf06082d012208401600a32f047c1e20ce05802440fe07703701780b405001980bc05000e0037032d415f81e20cf06082100fe07103081780ac05402080bc03e00e003622078833c18207f03881840bc056017807c01c007c440f1077037c19e0ca06082440fc041ee05802bc15408ec440f1077033c18202f007eb103501980c9e20e5062830416a0ac05402400dc02f014808001d4003c81c408203c01800a40416a0ac05402400dc05002080ec06002f014008001de20e506082e816a0ae056e2205602a012006e02800d006002f010003bc41c80de06b834019e0cd045821358997cb520f1070833c19a0800388150083ac4b5212e07883941c20c105a82b814206e0350104061ac4ba60f107282e016a0b003500bc04f00078838419e0cd06481c75882000fe07d03c81c40d806802f01500a0030017f883701a00cd0650320119e20de068033c19a0af0424001f40f406c02e01040780380180083c41c20d00678334192084038f8834019e0cd06482bc11c084038e901fa0f107083341820be05e82c01400840204001820be05800f4043e20e5070837c1a00ce0668327c41dc0e50678334192084ee068033c18209f0426b107281fc0f607702a00df5885f81e20e106803341920c1050024010007f03b81b80bc04100f8043c41cc0d006783281900af053823afc10007083401980a004e82000fe07703701780a804c01b807f2f06901800b404001fc0e206e02f00c005e01fddc62208f02d40bc01f00762209703401920b005002440dc03001780b401de20ee06803341920bb05802bc122084,0x1c7c1c181bce1b841af91aaf1a581a0e19c4197a193018e6189c1852180817be1774172a169d163715b915531478142e1362130c1275123911d610fb10130f6c0eec0eb00e570e250d810d1d0c790c230b960b260a9909e50965090e0867081107bb073e06db066b05d30589052604d00487042e034602d6020a01700117007d0000)))) else (if page < 25 then (if page < 23 then (if page < 22 then (0x6b104001c80dc06102a014009e02000f803b5896a023c05e02a00ec04001f00758410007203701840bc054028013c04001f0076b12d304781c002000f803ba11c0c2fc0e404001fc0f206e03681900bd4006002000e203b0168082d304bc18008002800c00400110076b10a082000fe06e03081400412f04f01fc0a004f00f003aaa04b80dc030017806c02e00e8003b81a00cf06082b81580a804f02400fe06e028010406001e8003f81b80bc03d01d80cc06002f0076b10bf058010007f03701840a0020bf02000fe07d037016c03fac425e08003f81b80a802000f803b58858410007f037015004001f0076b10a782000fe06e02a008003e00eddc05a02b6002000fe07d03701780760300106ee030817c03fbb8aa811e02f008003e01d0076ee03f81840bfbb8b4c11e02f008003e00ed6214104001fc0dc054010007c01dd08e0655409703900dc06401800bc05200eb4c14006002000fa0370180082d3050018008001b80c005a020b4c14006002000fa0300148082d305002200c00400140060020008803b7703580ad5500dc05e028013c056027010007c01d69828208003c81840bc050010007c01d69825e0c0040017806002000f803b8103800c155029c12e03701ac0a004f01800bc01d5502c20ae037014006002f0100046400dc05001800bc05a0200088038017ac42fc11e04001fc0dc054010007c01dac42fc08003f81d80dc054027eb10bf027810007f03b01b809f8008003700dc06002f014808001db80bc05002780c005e00e006802eaa04b80dc03b01800bc05200e9e0480140060027010007c034011003e701b80bc05002780c005e009003ee028011c06002f010004400f0007f03701840b6050027808001d1e02f007c0340160074bc13c09002800c004001f00d004400f0007f03701840ae050027808001d55025c06e02580dc06002f00767024010007f038818409e02f0100046aa047c12006e02800c005e020008803a8011006002000a0041018006402200ec00480140078038018008002200e00655409701b80ce03001780b401d4006001f407003001053c0dc05e01800bc03e016005d5408f017803e01d00d0046aa04b80dc030017803801a009ee06e02b814009e01f00d003b701780a004f013808003e007dc04601800bc04c016007002000f0007f03701840bc05b0280134076020,0x1ad71a4a19d7193f18e618591802178f172916d2166c15a0152314b0145913e61373130012db126b123911d311a1114810d510480fe20f7c0f160e960e710df10d710cfe0cd90c590be60b690ae90a830a1d09ad093e08d8085b07eb0789071906cf065105e1057b04fe047e04000383031d02d3026f021601b0014e00ec007d0000) else (0x1600a7050023c0ff070030012208003700c005a00eaa814e07f83841820b404882100dc05e027803a5e080037019407803001680aaaa038419e0c10488212aa05382000e106f028012006e02f013c02000eaa812f080038412006e027807c02000ed6257f0bf038419e0c104201fc0dc05e02a010404201fc4655408f03fc1bc0cf06081780a802000f803b941820b505802a414dbc0c105b828013e08e043f0030016a0ac03f81bb381800b403f81b80c204e01800b68f0f0d2eb107f017c0a801fcbe5540a603c41c20d102a814009e04a0238047a1188c2000fd07a03c41c80dc06081fc0f6064e8469d0a702780fe06e03201780a004f026812401d0007e83c41c20df06803341880a0d3a14e06702780fe06e033814009200eaa814e03701ac0bc050027812403e00ed3a14e06702780fe06e028013401c00bd3a14e070837c0dc050025003aaa05200da068033814009a04900880340115501800b405082140dc02f00fd54060028410a08003700bc03fac42c011e07002000a002000f803b11869028012e06002000dc030017808001dc00ce05702000e206e030813c06002000fda62aa05041c00ce037014004001f00765e07f83bc1800b40480140072030010003aaa053013c090036017c0b605002680c004e02000f80475885f81c20d904001fc0dc05f02b015006fd08e2e12e07281ec0ee071037010405e00ed621410570278120072037014009e030010003b7785f81e20cd060828010007f03701800b604100feb10bf02000fe06e02f0150076037d6217e07883341820a004001fc0f207703701800bc054020e5e0a002b01000380180080038018d6255404f02000fe06e02a014009e02000fd540a081b80a00300178080023698aa80c004001b80a003701980c005e020008eb12d405f823c09004001fc0dc054020807c01d1103f81c80dc054028013c04001f0076232aa04781fe0ee06f03040bc054010007c01d7e04001fc0f406e02bf4235896980dc064028013c04001f0077f83bc1800b404f024010805001c80c004197825c0c105e02e016a0aa03700ec05e00ea0030010007101b80a40411e02f010405e01f00d00477705f810007f0370178076037bf03f80e60710370107111744aa812e074030416a0b004801b80a003701800bc040011fe07003380bf55023c05e025811c04001f0075a60b003f81f808003f01c80c205e028013c041bb80c205f027eee2d3058010006102f014009e04d01058012008003701840a002000f804001d69829e0e0040014009e02000f803ba11ac42fc14e07202000fe06402f01500a004f,0x1d9d1cf81c5e1bfa1bae1b141a9419e0194618fd18a7185e17ee17e717e017d817cf179016f6165c15b5154414c4144413c4135e12d1126b120511921105107b0ffb0f6e0eba0e2d0da00d060c5f0bec0b2b0ab80a2b09c5092b089108130779072f06af06250598054104ea0484043a036c033d02d7023d020b018b010d009a0000)) else (if page < 24 then (0x53c0f406e03601ac09402ab081d80dc068033811804d4f03b01b80d0067023009a5e07a03701b00d604a0155840f406e03601ac09402aee07202dc1600af0470213401680b0056828012208ee406f034019e0af0426082ec16e09f04882135883fc1ee0b70308166000b505802bc0fc0408003e41d00e506c02d7a01820b505682a4111dc0b005782a813e084ee06082ec15e0ad0477702c015e0a60430212e80f403e01d40c8034ce04f018409c021ff06082b813e091c4609e0480184043820ae0500214021820af05682a410bc20cf060821403dde0b6054029c1133201d00d8068033b005782a814c08ea804c0240112086c80540260120089ea05d02b015608acc056027011a08aee05802bc14c08eee05802bc1540a6e605b02a014e086b004f021401f5e0850308086880640240116d483f80fd8009e0480087941980c105a82c015a090cbc0ff07703941c20d006082bc15a0848003b81d00e506802bc15bfe0e407083381800beb105780b0021bb825e086037019c0be04f0178038010007e84703377155029c06e032017809e00e003cbc1fc0e006703040dc060010803b1101b806002f01680a8041d80e806683241680ac0528230110024c4411001a00c005a0110076230a0030010007901800b4041a7419c09004001fc0dc05401780b4055b806002f01680a8021fc06e01800bc05a02a00857f030808403f5fc1fe0e0048817f2f03fc19e0c104882138013c08502fd54097838019c09e037017806002f010003aaa04bc1fc0c104f02440fe06e030817809c03001780b403e010007622060818404201faa814e07f03801820ae04f82440fc06e00767830415c09f0488213f815c085aa812f07f838018009103700c005a00e,0x13d3137c132512ce1277122011ca1174112b10e21096104c10020fb90f700f270ede0e940e580e1c0ddd0da10d650d290ced0cb00c740c380bfc0bc00b840b480b0c0ad00aa10a720a420a1d09ee0998091808c10878084907bc072f06be066505e8058f052904a90461040b03d9039a034e031f029201b7017800eb00a200800000) else (0x8003fc1c80bb04fda029405a029bf82000dc06c03400c29e08003701b00d00309682000dc06c03400c25208003701b00d0030be82000dc06c03400c28208003701b00d00309782000dc06c03400c22208003701b00d00308f82000dc06c03400c29208003701b00d0030a682000dc06c03400c2c208003701b00d0030bc82000dc06c03400c3b51c0c0e5800b2c0019590102000cb111744168034a7033019006e02f013c01d1e05b017807602000f803b8013c090042eee32f053828011e05602000dc04f02080c004001f00765e2aa04b817c0bc05c02dc16a06e01800bc05200ed6255404001fc0f206e02a00dc04001f00769c2d3034412208003f81b80c204f010003ba11c0caa812e05a02940dc03001780b401d55015c08003f81b80b603c01d80c003ffc0f206e03401840bc04901c00df58955029c11e037015009e02000fce825c07a03700f0076030017802e9c07203701780a804f026812401ddc0ec07583781a00cf0668212000c105982c013e0910420106aa05fc0dc05e01800bc04001fd6217e03f81f40f206e02f0153401920c105a02c012208e04255409701b806e03001780b403fb20d006602c01580990488236000ff07e03b81ce0de06be9d097838019c07f037003ac011e070027812001000755409701b805e02d014803af015e0ad053829011e084ee06082dc15e0ad0470213b81960c705802bc11c084ee07202c015e0ad0470212000ff07c83b817c0b705aeb12d402d40f206102e8166000be05802b41400840204001f20be05802801080408003b81600af0500238081a00c105f02d016009f048c0017c0b005482801080408003fc1dc0de06082ec16fdc0e405b82c015e09f0426683241600a004882381097e05b01fc0fa079037017b77155023c04f010007c0337f03d01780b805b025006a9e046013005801c008003cbc0ec06e034019c08c026,0x158c154f152014d6148c144213f813ae1364131a12d01286123c11f211a8115e11391124110f10fa10e610b4105d10060fd70f230e7c0def0d620cd50c550be60b730b020a910a2e09ca096408fe089b083507d2077b072206cb0672061c05c60570051a04c3046a041303bc0365030f02b80261020b01b5015e010500ae00570000))) else (if page < 27 then (if page < 26 then (0x18881fc0ee05782a414e09e04802131183b819e0b005782a011c08404001fc05002000877033815e08403f8138040011cbc14008002d41600af055820006e0300148080031a70aa811007703181600af0470220108029010004401d888aa80fe07702c015e0a90538210040011c4455408802bc14e084024808002200ecf057827c1091002480a404001100655407f03981c20b0057804401588c2000c105f02dc1600a004201fc0f60408003841b00d606802834e83841800b0057827c10c08503f817f11850018008003d81dc060020c460c004f02140fe06e008e2306002d71115501fc0e605802bc02200ac440b00578278042011c440af01880471115501fc0e605802bc116030010004400fac422208003f81b80c2020b003a01cc0e5070034019c0c9044021810005e027008358853c10007f03701840419782000fe068033817c09f047017f1115501fc0e807283381600af018008003e011003eb12aa047810007f03701780a8030010007c02355019c06e02f013c06002000f804400fd80e5066832819208cea07283341920c60446ee311058010006102f0124068020ee068033415e0a00488213b81d00cf0668324122084cbc6220a003b81ae0cf066830415e08704001a009404901a00c004001f005f7034019a0c105a02bc122084ee072033c19a0ba0578238109dc0e4068033c15e0910477703901a00cf05802bc1099782000e105a82c008155028205e018008003e011cbc0af05380e406b6e0b502077038419e0b005782132f03841820be05802b408197815e0a702080e40339780c2021008e5e07082c01560a7048823b811a701980b504001840bc02000f803b3816a0b302700ceaa044009a049018008002200ec4617e070834019e0c104f823810007f03701535881fc0fa07903701780b005701c00d7f81fa0f9070834017e0b405802b8081fc0ce06002d01600ad04f023401f0006082d01660b004f82381080408003f81f20e8072838416c0b5ee074030416e0b005782a411f8882800c004000b4052020de05f027c12208e0468226000ee070834019e0a00474001fe0e406f030416fc80de068033c11c0848003fc1fa0e406f02fa800c004000d40410007f839016e09f,0x195d18ea184317e01739168515f81578154914ff1499140c13c2134212dc1283125e11f811ac117a10ed10940fe20f890f160e6f0dd50d550d0c0cc30c500bfa0ba40aaf0a4c09e90993093d08f108980859083707ee07950749071706be063e0602059c0502048204050395032402c0025d020401ae0157010d00c4007a003d0000) else (0x6b134e05f81900b0050024410808003f81b80da06a03301780ac04101800bc03e00ee8465f2fd1744aa80c805a02c014009104202000fe079037017809e030017803aaa05fc0bc04f01800bc01d88c16a040b404f8244108040aa806e02f013c06002f010007c01d978080035c4604001ad4828013e09104201000635fc1500340145fc0e406e02f015009e02000f803a000d005a02b41520a00488210081fe0b00568280108040ff05802a41400840206b131105f819c0c104001fc0f206e02f015004355010006c034017809e030017803b58955010006e030815009e04100ff703201600af048823810006e02781200834009103c81a74015a0a9050024411c084f8074032416c0b00548280122084dc06b01800bc05a010b00500214090010dde0c105002440f205902bdf02d41600a002076b06082bc0f207702bcb80dc067027812c08e030017f6b31183841ae0ce06082d415c09104701fc0f206e02a4001f00e106b03401900a004c76b067830416a07f0370043b5838019e0c105a82b812207f0377e83e41820b504001fc0dc06102f0082fc0fd07c830416a08003f81b80bd2e07d03d81820bb05c02dc16a0b203700c005f6a09e03081040437e0b0038017408003f81b8074020b5016105a81b80bc041017807fb5833c1820b505781fc0dc0108003f81f20ee072834019e0bc05c02d41600a704776b311838019e0c105a82bc12207f0376782c015e0a00488213b5988c1820b905a81fc0ef6a0900370043fc19e0c10578212bf858016a09f03081780b604101076b31195501820af04202000dc06102a008003e00ec460e4070033c18209f04702138416a09003700438419e0b00578042d41200400087b030417c0b705a82c814d4f07083041680a004f824010007b03b81b809e0200086f02d01660af050027c109fe0e104801b809e041010004001d2008103701040400100076230a7830010006e02080bc04000e9e04802000fe06e0278080021d08d6255407282000fe06e02f015009e0370077f83841820af054828411606e027807e000e105782a410807e02062307303841600af04f02400fe06e0278078015ac423e0e504f02000fe05e027803a000ee07403981c20cd05875039819e0ca05d02bc1580a9047023010800a,0x19eb18dc17da1781175c172016ad16881663160d15db156a14f914b0146713cd135a12e7125d122e11d81168112010e4108b104f10030f9f0eeb0e870e2e0dbb0d3e0ccd0c350bf90b880b220abc0a170997094e08f508c6088a08170770070a06ce06920663060d055b05050495043f03cc036902cf025201fb016100ee00970000)) else (if page < 28 then (0xa782000ca04d02480c2000ee06082d015e09104201030413c041018807b000c201eff077033c15e084b4c16004001840bc03d01c8083b81680b305782b4122084ee05a02cc1600af056823810988c2800c00428200060020afc090017803f1182cc0fe06102f010407a039019808003388c16607f030817808203d01c80cc04001dc4657f0a0030015808001c80831182cc06a033e405802bc15a08e0427f82dc1660b0057827c1095f829c110048017809e0300100047001680af04f8244109800b405802bc13e091042004311050419e0b404f80c0041bf5885801ac08003081700419781800b5cbc0ee072030015e0910427202ec15e0ab05382135896a02c00b504001f40c205e02a008003fdc0c105a02cc1600af0470210083c00ce02f807f2f83801820b4058024411c08404001e80bc05b02b012804001ad006082bc1560a7050024410910067030416204e018008001d0007e83ac1b80bc055c001fa0e506e02d6000fd07c83701b00bc05ae703041680b0048823810806102e816409d780b2030010007c0320110074001d80de5e0e004f024006002000700333c1820b4056824411c084b4054824411a08904267030416009e042008403e00f8002d01600af05002341120840206002d404397c2fe0e106002d014009e04881fc01fc20ce05a02b813c00fd005a02b414009104765e0600086800c004000d406188c16808003f81b80c205e027808003f88c2c214e07002c015e08e04202000fe06e02f015009e02000f802800dac42c011e04001840bc05d027808003e019007eb108f01840bc05d02c815004001f00ef032aa033816a08003f81b80c205e027807fb59a70ba417e0a505181c80c105a824410007f03701840bc05d02d01640ac04b023eee31102d40f6077037017809e01f00769d2aa03f819c0a104882100e401fd3855407f03381900b5050824410807200ff4232f05f819c0c105a82c015e08e04202000fe06e02f016c09c01fed669c067830414009104201fc0dc06db5055407f03381900a004882100e603000fe9c06782d01600a004882100dbfc0ce064028012208404001f80d0041018007fb501c80d40660325540a701b80bc04f02480ac03e00e,0x193018e618821846182417e81782172c16c91670163e15b1152414be148c144313ed137a133112ce1275126e121511f01197114e10c1105110220f540ef10e8d0e430e060daf0d250cc30ca20c3e0be80b9f0b3c0acb0aa90a2909e009970972093508b507cd073306b30626051704970424039702bc023c01af014900b200730000) else (0x2aa053c2000f107003381820b5058028013e09104201fc0e406e030817809e04101800bc03c0100074001a207f03080780210005a01fc0c201e0084001a00ce06082d013e0910470212400c201e0087f830416809f04702123c0c201efe06702b81200720308080023fc0ce05702400c2041008803b3816a0900308178080030017f4238b955025c10007f827c05e02b014809c01d6a0aa811005a80c0052020008803b3816a0ac054024010006102a010405e020008803b4e0330158011006ff83801920c105b02d015c0a804f823c1000540100047b01d40b005702b414809b046022bfc19c0c105a02b814009f02057e07f83801920c105702a413e08f0400150082020008e5e2aa04b81fe0e806082e016a0b004f824005e027010004400f5c0800308154040011e506082d4152088afe0b403080840230006082b814009004200c71102b012008a04200bc0400110077f838019e0c906082140230007f838019e0b304f82140d35e06100f6082bc13e08403f01380836a0af01880477c17409c04d8237041760af04f8246780c201e80830415e0a004882131195502000fe06703041680af050024410808003f81840a804f00753c1a00b405802bc14009e04880c003ddaccbe0e907281840b3daccbe0ed07281840bbdace8471708003f41f40e505e01fc0ee06ad625a80b002d410007d03081780a8020d6255405702000fe061018008002340057829c13c07902080f006002000f7f833c1820910420107fc1dc0ec06f03041760b005682a815355029e030017808002200e,0x11e2109f1055100b0f9a0f6b0f220f000e9d0e3a0dd70d3d0cca0c260be70b360ac60a6309af08e10898085c081d07c6075306fd06990677062105f205b6057a0558050e043303b50369031d02900210019d011f00d600590000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1836 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<2455 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000010002000100004002002100018002001080044002400080020001800040014000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<2456 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<2456 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<2456 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<2456 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<2456 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<2456 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<2456 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<2456 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<2456 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<2456 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<2456 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<2456 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<2456 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<2456 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<2456 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<2456 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<2456 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<2456 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<2456 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<2456 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<2456 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<2456 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<2456 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<2456 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<2456 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<2456 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<2456 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<2456 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 44, refAt (1792+i.val)<2456 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1836) : refAt i<2456 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_14 : i<896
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
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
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
    · by_cases he21_25 : i<1600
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
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<2456, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1836) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<2456, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1836
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21385b28084e04fa0b628031c2d9400c7027b05b14015616ce005585b28015616c6005586eb80156008a00558727801561c3200558711801561bf2005585ed801560336005585eb80156170a005581ba801560f3a005581c4801560a12005586308015607220055824f80156071e005582818015609fe005583968015609be0055824e8015605c6005585c38015601aa0055808280156161e005580ec801561c96005583bb80156131e005586bb8015606d2005581b28015602fe0055803a801561372005586ff8015614e60055853880156008e0055872880156029a005580288015600aa006384588018e00c60d8280a6c2d94029b04dd00a6c24fc08e1004785b18011e16ca004780ec8011e050e004781098304a008b0b630022c2d94008b0df90022c388c008b0e190022c393c008b019b0022c2f5c008b01d90022c011c008b02870022c0114029b0d7700a6c084c1825004585b18011616ca004585b380116008e004580b88011605c600458711801161c32004586fc801161c9e004585ed801160336004585eb80116170a004585878011603b2004583ce801160596004580a680116008a050f822e8143e0f3e050f831e8143e09be050f86bc8143e01fe050f80828143e093a050f83af82442008b0b650022c2d8c008b0dd70022c2d9c008b0df90022c3864008b0e4f0022c0764008b019b0022c388c008b0bd70022c2e14008b00470022c0b2c008b014d0022c0a8c008b02870022c05c4008b02e30022c2f6c008b0b0f0022c392c008b079d0022c01140a1f03e70287c0e3c0a1f05030287c13fc0a1f04fb0287c1cb40a1f04f50287c137c0a1f049d0287c2a740a1f094d0287c0e440a1f050f0288c16940a2305a30288c0e1c0a2308350288c03ac0a2300e104d840e1e070e05118283831820a1f0b630287c375c0a1f0b670287c2d940a1f079d0287c1cb40a1f04df0287c12740a1f0b0f0287c07640a1f00ff0287c04140a1f089d0287c1d7c122103e785b380f9e16ca03e780b880f9e0cb603e78285826fa008b0b630022c2d94008b0dd70022c37e4008b0e190022c393c008b01d90022c066c008b0e230022c2f5c008b0b850022c011c008b02cb0022c0534008b040d0022c1044008b02a70022c0a8c008b02e30022c2f6c008b0b0f0022c1e74008b08810022c2294008b04ff0022c35e4008b05030022c1d7c008b004501f3c0e3c07cf04df01f3c196c07cf049d01f3c318407cf0d7b01f3c141c07cf0c3502774053616ca014d82748053611ba014d82818053609fe08a48023c2d8c008f0b670023c2d94008f0dd70023c05c4008f02e30023c388c008f0e190023c37e4008f0e4f0023c2f6c008f019b0023c2f5c008f0b850023c2c3c008f01d90023c392c008f079d0023c394c008f02cb0023c222c008f075f0023c30e4008f0e550023c011c029b04e900a6c1fd4029b036b00a6c140c029b04ff00a6c2294029b0a5700a6c0f9c029b016700a6c2984029b02e900a6c05340a1f061f0287c23240a1f01410287c0dc40a1f07fd0287c21dc0a1f0bef0287c08240a1f0933068d4053616c6014d85b2805361bae014d80b88053605c6014d8711805361c32014d86fc805361c9e014d85ed805360336014d85eb80536170a014d8587805361ca6014d80ec805361116014d872a80536008e014d8274805360fea014d81b58053607ce014d80b38053614be014d85308053606de014d824f805360722014d8630805360596014d82818053609fe014d84528053602aa014d80a68143e0e22050f81b98143e17de050f86a08143e0ffa050f809d813ba07cf0b6501f3c2d9c07cf0b6301f3c140c07cf04ff01f3c13ec07cf04f501f3c201c07cf02cb01f3c229407cf0df901f3c393c07cf01d901f3c386407cf019b01f3c392c07cf057901f3c0b8c07cf0e2301f3c2f6c07cf0bd701f3c2e1407cf0b0f01f3c1e3407cf05a501f3c168c07cf07ff01f3c26c407cf087b01f3c03b40ecd004785b18011e16ca004785b38011e1bf20047870c8011e1c9e004780cd8011e03b2004787298011e1116004782068011e0822004780b88011e05c6004787118011e17b6004785eb8011e170a004785878011e1c96004781f38011e09be0047822e8011e0e5a0047827f8011e008a004780238143e02ce050f86938143e0b4a050f82d18143e1312050f843d8143e1816050f84018143e01da048a8023c2d8c008f0b670023c2d94008f0dd70023c394c008f04110023c1034008f0df90023c3864008f0e4f0023c066c008f01d90023c222c008f03e70023c137c008f00450023c1cb4008f04ff0023c140c008f038f0023c196c008f049f0023c0e44008f0c610023c1174008f01710023c0b8c008f0e230023c2f6c008f0bd70023c2e14008f0b0f0023c2984008f0a5f0023c34b4008f00470287c187c0a1f08c90287c12840a1f04ef0287c13940a1f0d410287c2fbc0a1f05070287c053c0a01004785b18011e0e5a0047827f8011e0a06004781c78011e0cb60047824f8011e0722004786308011e0336004780ec8011e02aa004780a68011e0962004782838011e040a07948022c011c008b0045040140f9e16c603e785b280f9e16ce03e786eb80f9e1c4603e786fc80f9e1c3203e7872780f9e033603e7872980f9e03b203e7844580f9e0ebe03e7816580f9e02e203e7817180f9e17b603e785eb80f9e170a03e7858780f9e0f3a03e7824e80f9e1af603e7858980f9e14c203e7852f80f9e1cae03e782dd80f9e0b6a03e7848880f9e07be03e781e780f9e07ce050f81eb8143e01fe050f84448143e1856050f831e8143e0722050f82818143e0a22050f8287836560dfe0d9586308365609fe0d9581728365609f60d9584528365609ea0d9582d2836561b2a05a2872bc2d941caf0dd7072bc2d8c1caf0e23072bc38641caf0df9072bc393c1caf0bdb072bc066c1caf01d9072bc394c1caf088b072bc0b8c1caf0bd7072bc2e141caf0b0f072bc1d7c1caf079d072bc12741caf0d7b072bc2c4c1cad) (ReplayFast.packedGroup 3 0xb628151c0a8c16c5029f814f82d8a054302a105b14093e049e0b62812cc096416c5025b812d82d8a052f029705b14072616c601c980e481e72039f01cf05b140bc6058e051a80bac05d416c9016f80b782d9202e7017305b2404ae16ca012b809582d8a02f3017905b2405de02ee0b6480b8c05c416c9012f85b2804be025e0b628099c2d8c0267013305b2405fe02fe0b6480eac075416c501cb83ce8072e03960b62813fc2d8c04ff02f505b2409f616c6027d817882d92025b0b630096c04b416c9017d80be82d920223011105b240436021a0b648089c044c16c9017b80bd82d9204a7025305b14095e04ae0b62813dc2d8c04f7027f05b2409e616ca0279813c82d8a04df0b650137c09bc16c5))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x79c80d6c06b40f390243812182d8a0a230bc303ce4143e17c2079c817ac2f040f39028d814682d8a036f01b703ce40a6e05360b628135c1e7404d7026b05b140a76053a) (ReplayFast.packedGroup 0 0x45585b38115204cb026505b14099e16c60267813381e72036301b103ce406ce0366))))
def a0 : List (Nat × Nat) := [(34,0x3f818403c010), (35,0x2020c105a027c122041), (42,0x5a018403c010), (49,0x2020ed), (134,0x1e40d2065), (136,0x1e40d2049), (137,0x1e40d2029), (149,0x10206d), (150,0xda031), (151,0x102069), (153,0x102031), (166,0xaa80fe07003441900c104f824411c084027810405e006), (183,0x2040fe079), (184,0x2040fe061), (185,0x2040fe041), (186,0x2040fa079), (187,0x2040fa061), (188,0x2040fa041), (189,0x2040f2061), (190,0x2040f2041), (191,0x2040c2041), (214,0x7382a414e02e), (216,0x7382dc14e02e), (217,0x73829c10e02e), (219,0x5d82b415602e), (228,0x2c415202e), (229,0x30416202e), (231,0x2c415a0a9), (234,0x3041620a9), (265,0x1da0d1), (289,0x3a41ce0a9), (295,0x3f41da0eb), (297,0x3f41da0e5), (299,0x3b41ca0ad), (300,0x3f41da0cd), (301,0x3f41da0ad), (306,0x3bc1ce0cf), (307,0x3bc1ce02e), (309,0x3fc1de02e), (311,0x1de0ed), (316,0x1da0e9), (317,0x1da0b1), (318,0x598294066025), (319,0x6082cc082033), (326,0x2000ee07603a01a00b0), (331,0x4041fe0fd), (333,0x4041fe0e1), (334,0x4041fe0c1), (335,0x4041fa0f9), (336,0x4041fa0e1), (337,0x4041fa0c1), (376,0xe605b029c10c02f), (378,0xee05802a814c02e), (451,0x1c0c1f807c), (499,0x358840418207f03081780a8020), (554,0x14c06601b00aa00c), (647,0x1dc0b0053021810802e), (648,0xee058029811c02e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82905b141a0e0d060b6285e6c375c1891068585b381a120d23069105b24209616ce0824834ec2d9c0d390b0785b382c1a160b0dd70582c2d9c1609068d834682d8a0d1f0b67034742c0e16ce0b028580c2d9c16010aff85b382bfe1bae0afe834fc2d9c0d3d0afb85b382bee1bae0afa8344c375c0d130b67034441a060d020b62857bc375c15ed065f832f82d9215eb0af505b24208e1046079c8335c19ac16c5067985b2819e60cf20b628410c208416c5063785b3818da15e70b670579419961bae066585b38199215e30b670578c375c15e10aef85b382bba0c730dd7031cc2d9c0c71067585b3819d61bae0674831ec2d9c0c79081f840f82d8a0cff067f05b1419460ca20b628339c2d940ce70b670339418be0c5e0b648316c18b416c9063b831d82d9217870dd7061a42bb61bae0aec840ec2d94103b081d05b1419ee16ce067a83b5c1dac16c5063585b3818d61bae06348575c0b1c15d70dd70575c2d9c15d5066785b38199e1bae0666840dc206c0f390819840c82d8a102f081705b142f061bae0c468408c0b1c1021080f85b18203e101e0b648336c19b416c50ae986eb82ba20cdf0dd70337c2d9c0cdd061d85b3818720c2b061505b242b9e1bae0ae785b382b9a15cb0dd705724186e0c360b64830cc0b1c0c31080b81638202a0c4b0b67031242b8e1bae0ae28570c375c15c10adf86eb82b7a0c47062305b242b6e1bae0ada8568c375c1811061385b38184a159f0dd705684183616ce060c8304c182416c905f98163817e2158f0dd7061842b0e1bae0ace82efc2d9c0bbd0ac185b382b1a15770dd7060042ae61bae0bfe855bc375c17f90ab586eb82fea0c1f0b670307417ee0bf60b6484ecc375c13b30b6704ec4182e16ce060b86eb8182a0bfb05fd05b242ace1bae0bf88558c2d9c15630dd7056142abe16ce0ac08556c375c17ed0aab85b382aae1bae0aba8554c0b1c15530dd70554c2d9c15710aa785b382a9e1bae0ab68552c375c15690aa386eb82aca153f0dd7055842a761bae0aae854dc375c15370b67055642a661bae0aaa82f5c17ac16c504c9826482d8a095b04ad05b241fc60fe20b6283f7c2d8c0fdf07ef05b2412d6096a0b6482ccc16640f39059782cb82d8a0b2b059505b142a5e17ea079c825fc12fc16c505f185b1817c616ce05f0854ac2d9c15510a9386eb82a4e16ce0aa68548c2d9c15230dd705524176e16ce05db86eb8176a151b0dd70546c2d9c15450a8985b382a7a0fd707eb05b14179e0bce0b648543c375c153507e383f181e720b27059305b141f860fc20b6282fbc375c0bed04af825781e72150b0a9905b242a0e16ce0a8386eb82a5a0fbf07df05b1416460b220b628260c130416c505ed85b2817b60bda0b628540c2d9c15290a7f85b382a4a0fb707db05b1417d61bae05f585b3817d20baf05d705b14175616ce05d4853cc375c1521049386eb8124e09260b648246c123416c50a7386eb82a32092f049705b14265616c6099584ca81e720fb307d903ce41f5e0fae079c83eac1f540f3905d382e981e7209370b61024d4128609420b6482e8c174416c907d385b281f4e0fa60b6282c7c163c16c5046d823682d8a14e30dd70544429b61bae0c3e83e8c1f4416c507cf83e782d8a0f9b07cd05b141f2e0f960b6283e4c2d8c0f9307c903ce429ae1922079c8530c2f8c0f3905cf82e782d8a08cf046705b24297e1bae0a5f85b382a1a137f0b6704dfc375c1509046385b38118e1bae0462849fc375c150505cb85b28172e0b960b6283e2c1f140f3905e382f182d8a12670dd7061e417860bc20b64846ec2d9c11bb0dd70540422c616c20a7e82e4c172416c5052781638149a0be70b6702f9c375c0be506f585b381bd61bae06f480c9c064c0f39019180c881e720f8707c303ce408e604720b628118c08c416c5022f811782d8a0457022b05b1406e60372079c82e1c2d9c0b85025d812e82d8a0453022905b1408d6046a0b628119c08cc16c50237811b82d8a045b022d05b1408ee04760b628039c01cc16c90249812482d8a0483024105b140936049a0b628141c2d8c0507028305b24094604a20b6280e0c07040f3901bb80dd81e7204c3026105b1409c616ca0271813882d8a04c7079d0131c098c16c50269813482d8a04db0b630136c09b40f3901c580e281e7204eb0b65013ac09d416c501ab80d581e72023b011d05b24045e022e0b6480b6c05b416c90107808382d920217010b05b2406be035e079c80d4c06a40f390255812a82d8a048f024705b14227616ca089d81638227614f20b62803ac01d416c901d980ec82d8a039b079d00e6c073416c501c785b18071e038e079c80e9c074c16c501d180e882d8a05170b630145c0a2c16c9028585b180a16050a0b64813bc2d8c04ef027705b24075e03ae0b62808cc046416c90123809182d9200fb007d05b240bce16c602f3817982d920103008105b2404c616c60131809882d9202530b650094c04a416c50077803b82d92047f023f05b14092e04960b628122c091416c502a5815282d8a054f02a705b140aa605520b62814cc0a6416c5028185b180a0605020b648144c2d8c0513028905b2409ce16ca0273813982d8a050f0b650143c0a1c16c5049985b28126609320b628440c375c14e5087b86eb829c20b770b6702ddc375c0b7505b985b3816e61bae05b8841ac375c14d905b785b3816de1bae05b682dac2d9c0b6b0dd702da416ce16ce05b2808fc047c16c9078d86eb829aa0b630b6702d841d9e179a079c82afc0b1c0abd05af85b3816ba0213010905b2416b616ce05ac82f7c2d9c0bdd010f808782d92022b011505b2416ae16ce05aa82d4c2d9c0b5105a785b38169a0237011b05b2401e600f20b648092c049416c90127809382d9200e3007105b2401ee00f60b648090c048416c901bf80df81e72037b01bd03ce4070e0386079c828fc0b1c0a3d075f86eb829820b4b0dd7052f4168e16ce05a482d0c2d9c0b45007f803f82d920b3f0b6702d04167616ce059e828dc2d9c0b39) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6dc836dc2d9c0db50bbb85dd81e7217af02c705eb41b4e058e06d386eb81b4e16ce06d28367c1b3c16c506cd836681e7216330b1905b241b2e0d96079c8364c1b240f390bd585ea81e720d830b67036041afe0d7e0b62835dc2d9c0d7506b785b181ade0d6e079c839ac2d9c0e6b073505b141ad60d6a079c8359c1acc16c50b1586eb82c520d5706ab05b142f8e181a079c8354c2d9c0d5106a785b081a9a17c30be503ce420c610620b628417c20bc16c50b1386eb82c4e16260b648588c375c16230b67058841a9616ca06a586eb81a92105b0b61041641a8e16ce06a2834cc2d9c0d330dd7034c42c2e16ce0b0a8345c2d9c0d15082b841582d920d370dd7034dc2d9c0d35069385b381a4a1053) (ReplayFast.packedGroup 2 0x1cce0e660b62839bc1e740e6f073705b141c8e0e460b6283c7c1e3c16c50b1f85b382c7e1bae0b1e83cac1e5416c50b1d85b382c720f330b6503ccc1e6416c50beb85f581e7217cb0dd706ba41c660e320b62858dc375c163506e985b381ba20dc706e305b141b7616ce))))
def a1 : List (Nat × Nat) := [(56,0xc405e02d), (57,0xc405e029), (58,0x10406202f), (59,0xc405e011), (60,0x10406202d), (61,0xc405a011), (62,0x104062029), (63,0xc4052011), (64,0x104062011), (131,0x1e40d2067), (132,0x1a40ce049), (133,0x1a40ce029), (135,0x1a40ca049), (138,0x1a4092029), (139,0x1f40da06b), (140,0x1b40d604d), (141,0x1b40d602d), (142,0x1f40da065), (143,0x1b40ca04d), (144,0x1b40ca02d), (145,0x1f40da04d), (146,0x1f40da02d), (147,0x1b409a02d), (148,0xda069), (152,0xd2031), (182,0x2040fe07d), (200,0x48823c10e02e), (201,0x67824411e02e), (212,0x5b82a414e02e), (213,0x54829c10e02e), (215,0x5b829c10e02e), (220,0x5682ac11602e), (221,0x7582b415602e), (222,0x5d82ac11602e), (223,0x7582ec15602e), (224,0x7582ac11602e), (225,0x55829c11e02e), (226,0x77829c11e02e), (227,0x2c415a02e), (230,0x2c412202e), (232,0x3041620ad), (233,0x2c415a091), (235,0x2c4152091), (236,0x304162091), (276,0x34419e0cd), (277,0x34419e0c9), (278,0x3841a20cf), (279,0x34419e091), (280,0x34419a0c9), (281,0x3841a20cd), (282,0x34419a091), (283,0x3841a20c9), (284,0x344192091), (285,0x3841a2091), (287,0x3e41d20e7), (288,0x3a41ce0c9), (290,0x3e41d20e5), (291,0x3a41ca0a9), (292,0x3e41d20c9), (293,0x3e41d20a9), (294,0x3a41920a9), (296,0x3b41d60ad), (298,0x3b41ca0cd), (302,0x3b419a0ad), (304,0x3bc1d60cf), (305,0x3bc1d602e), (308,0x3fc1de0cf), (310,0x3bc19e02e), (312,0x1de0e9), (313,0x2020ef), (314,0x1de0d1), (315,0x1de0b1), (320,0x2020e9), (321,0x1d20d1), (322,0x1d20b1), (323,0x2020d1), (324,0x2020b1), (325,0x1a20b1), (332,0x4041fe0f9), (338,0x4041f20e1), (339,0x4041f20c1), (340,0x4041c20c1), (377,0x608294082025), (561,0x29c05e027812403e007), (563,0x7e03e0102041), (566,0x688244098048), (582,0x70830410a010), (585,0x29c05e027812403e007), (587,0x8003f81f20f407302e016c0a9), (588,0x1ea075), (589,0x6230708284122084), (592,0x2fc07f02b813c082037), (598,0x7f0380180081), (599,0x3b81820bb058023811602e), (602,0x5602a0082031), (607,0x37783341820a003e01800b6041), (608,0x1f20b705802a414c088), (612,0x1fe0e106482d0122084), (653,0x220030010004401c00c), (655,0xce04f024011e02f), (659,0xea05d02ac11402f), (687,0x19c09e047822810c02f), (711,0xfd07083781b00cd), (712,0xc9054828012208e), (713,0xff07d03d81dc0e1), (714,0xff070833c17c08e), (715,0xff07b03b81c20be), (716,0x1c80b7055829c10802e), (718,0x29805c026812808800c), (719,0x29806c026812808800c), (720,0x2c008003081780b0020), (721,0x2c008003081780b8020), (722,0x17e04001fc0f405e), (723,0x29006802c012408c008), (724,0x2900680248118088008), (725,0x29006802c0124088008), (726,0x2900580248118088008), (727,0x29006802c012408c044), (728,0x220030010004401c008), (729,0x29806c02e0134094044), (730,0x14e02f013c09400e), (731,0x14e027812808c00e), (732,0x14e02f013c094046), (733,0x14e02f013c08c00e), (737,0x2200300088038018008), (740,0x1fa0e106b8334140091), (741,0xc105d02d0166041), (743,0x2000f907b03841920b8), (744,0x29006502c0134092046), (745,0x3b81820b7058023810e02e), (746,0x29c067027812804e00e), (747,0x1fe0e1067828011c060), (749,0x14e02f013c08c00b), (751,0x29806c02e013401e00b), (752,0x5f80fe07602f013c082037), (753,0x4001fe0f907a02dc152078), (755,0x53019805c026812805a011), (757,0x3a81ca0d0066832418c088), (758,0x3fc1fa0f406f02f81780bb), (759,0x14808801a00b00490180080022007), (760,0x3b585802020ff0308134092020), (761,0xce048017809e030010005c022007), (762,0x17f067017809e030010004401c00b), (763,0xaa808b02f013c09a04901b809803e008), (764,0xf705b029c11e02f), (765,0x1698220049018008002200e), (766,0x440092030014808002200e), (772,0x6f833c180081), (773,0x35884bc10006102a013c04000e), (774,0x2aa05380ce04f01780ac04e00e), (775,0x58010007d030816c04001f), (777,0x1698220030014808002200e), (778,0x7c0320150069), (780,0x6700bc03e00f), (781,0x6602b00fa06d), (782,0x2d3058010006102f0134092020), (785,0x53019805f02d813405a011), (786,0x2d4044009a030014808002200e), (790,0xfc06703300da04e), (791,0xfc06602400da010), (794,0x742358955029c0e502f015009e00e), (795,0xaa814c0a401b00d005c02c013409200f), (796,0x1d08d625540a703900da06402f015009e00e), (797,0x32f83f019806d), (798,0x16004001840bc055), (808,0x2000ff07583781ac0be), (815,0x7e03300da02d), (818,0x358955029c06702f015009e00e), (819,0x358955029c06b02f015009e00e), (821,0x8003fc1dc0e1068030417c0a0), (822,0x5a808003841bc0d00668104042011), (823,0x2aa05fc19c05e02780c0040011), (825,0x35883300d005f02a01340920300168080022008), (826,0x358955029c05e02a013c09200e), (828,0xc105d02d8166041), (829,0x2bf044012008702680c005e020), (831,0x1ca0dc06803341940c9), (832,0x3fc1dc0ec07403401820a9), (833,0x2000fd07c83d81ca0d8), (834,0x6802c012408c030010004401c008), (836,0x742358955029c06402a013c03e00e), (837,0x44009a02f016808002200e), (838,0x65f2d404401a2030014808002200e), (839,0x32f85801c00cc06402000bc020), (840,0xfe07c02a0102028), (841,0x29806c02f816c09a00c), (844,0x29c06b02f013c01c00b), (845,0x35885380f607702f015009e00e), (846,0x1ac42c0080030817004001f), (847,0x5a6088021009a041017808002200e), (849,0x298110066015409e049018004401c00c), (850,0x25c04101d80bc05a00e), (851,0x10005f02d4160040), (852,0x31115502200ec074030416a0b0018008002200e), (853,0xe106e035c182091), (857,0x1fe0fa06783041680b3), (858,0x7702c015a08e02000e806c02e), (859,0xe705802a410a02e), (861,0x29c0e0042813c09202f), (863,0x1fe0e1067830417c0a0), (864,0x55408801b409203001780b4056011), (868,0x67824410a02e), (869,0xe8054829810a02e), (870,0x29c0ef070821409202e), (871,0x1fe0fd077037817c0b7), (873,0x70834019e0c004282000d002f), (877,0xb003801a00c904282000bc020), (878,0x11e08802140fe05e018008003e011), (881,0xff07d03e01dc0e60708340182041), (884,0x2aa044009a030014808002200e), (890,0x14e03901780b4054027806c02e00e), (908,0xff07b03b818209f), (913,0x3241820b505802a414c088), (921,0x1ca0b805802b41520a6), (922,0x197c2c00d106782000bc020), (923,0xe405f02c015a0a9053029010802e), (943,0x17e04001fc0ec05e), (947,0xb0055029811c02e), (949,0x19e0c105a02a4122084), (966,0x12e01780a804c00e), (967,0x7403941900b805a82c0152090), (970,0x3f41820be05c02d41600a0), (972,0xe8469d2aa05381fe0ef07001780a800e), (993,0x48823c10802e), (994,0x1a00b0050024411802e), (996,0x3bc1c802e), (997,0x3fc1de0e4), (998,0x3bc1c80cf), (999,0x3b41cc0ad), (1000,0x3a81d20c9), (1001,0x2000ff07e83e416808403f01f00f0040), (1002,0x4f823c10802e), (1003,0x1a00c1050024411802e), (1004,0x67823c10802e), (1005,0x3b41cc0cd), (1007,0x6803241880b00548280122084), (1008,0x1fe0e407082f817607e), (1009,0x3401680ad050024410802e), (1013,0x33c1680ad050024411c084), (1015,0x1c20cf05a024410804e), (1016,0x1dc0e106782d013e084), (1029,0x4800bc03e00f), (1031,0x77834019e0cd0648244108048), (1032,0x48013c05e00f), (1035,0xd006683101600ad050024411e084), (1036,0x1dc0de067832411c084), (1037,0x3b81bc0d0067833410802e), (1038,0x3a01c20dc06c03401920b4050024410e010), (1039,0x1fe0e407082f81680b3), (1040,0x33c1680a9050024411c084), (1041,0x1fe0e4070830416e02e), (1042,0x5a60b0033010007d030817804001f), (1044,0xff07e83901bc0be), (1045,0x1a701900b6034010406002f014808002200e), (1046,0x65e08003fc1dc0e004f82440c001e), (1047,0x69c070834405a00d), (1048,0x69c068833c05a00d), (1050,0x17e04001fc0f4076), (1085,0x12e01800bc04c00e), (1088,0x12e01800bc05400e), (1102,0x88830007003001780a804000e), (1112,0x50018008001b80c0040017), (1134,0x4001fc0c205e02d8134076020), (1177,0xa701c80bc054027813409200e), (1183,0x2300c005e02600b0038010007), (1226,0x3b41a00cf066829c10802e), (1247,0xbc04f013808003e007), (1260,0x358858029c080030813c04000e), (1327,0xee057027807c03400e), (1328,0x1dc0c105d82b411c02e), (1333,0x7703a01820b705802a411e02e), (1334,0x9d04b80f403c01d80c005e00b), (1336,0x155025c030017803801a009), (1337,0x53c0bc030017807c02c00b), (1340,0x155025c06701800bc05a00e), (1343,0xc004800f0070030010004401c00c), (1344,0x1400880300100041018006402200e), (1345,0x2aa047c120030017808002200e), (1346,0xce04802000fe06102780bc040011), (1347,0x155025c04b01b80c005e00e), (1348,0x12f04f024006002000f8068022007), (1350,0x2000fe06102d813c04000e), (1352,0x8e0300178080022007), (1353,0x3380bc04f01800bc012007), (1354,0x9e04800c004e02000f8068022007), (1355,0x3b81c80b7058023810802e), (1356,0x155025c03b01800bc05200e), (1357,0x17809e030017803801a00b), (1358,0x60020006e03001780a404000e), (1359,0x1ac42fc09e04001fc0ec04f), (1361,0x1ac42fc08003f81d80a804f), (1362,0x6b10bf047810007f02a008003e00e), (1363,0x4800c005e02d010004401c00b), (1364,0xaa816101800bc040011), (1365,0x2aa053825c06b02780c005e00e), (1366,0x2c207a03601ac09402a), (1367,0x5a60a082000f206102f008003e00e), (1368,0x2aa017809e02b013808003e00e), (1369,0x25e07a03601ac09402a), (1370,0x29e076034019c08c026), (1371,0x2c2076034019c08c026), (1372,0x29e07a03601ac09402a), (1373,0x25e076034019c08c026), (1376,0x5a60a00440180080018008002200e), (1377,0xe847032aa04b81c806401800bc05200e), (1379,0x155025c03701800bc05a01f), (1383,0x358850410007f02a008003e00e), (1384,0x2fc0b603f81f40f205e), (1389,0x6002000fe07d02f00ec060020), (1391,0x358853c10007f02a008003e00e), (1392,0x358858410007f02a008003e00e), (1393,0x35884bc10007f02a008003e00e), (1394,0x2fc08003f81f40b601f), (1395,0x1ac42fc16004001fc0c2020), (1396,0x8003f817807a03b01980c005e00e), (1397,0x2000ee068033c1820ac054027812007f02080c005e01e), (1398,0x155025c030017806c02e00e), (1399,0x25e09e03f813c03c00e), (1400,0xd6214104001fc0c2020), (1401,0x2d304bc180080018008002200e), (1402,0x2800c004000ec05a020), (1403,0xe847030bf039010007f03c81b40c805e), (1405,0x2c208003901840bc054027808003e00e), (1407,0x6b104001c80c2054027808003e00e), (1408,0x1d08d6217e0a7039010007f03201780a804f), (1409,0x2d3053c1c0080027808003e00e), (1410,0xb00240100061010007c02000e), (1411,0x6ee2d3058010006102f013c09a020), (1413,0x16982c00fe07e02000fc072030817809e020), (1416,0xc445d12aa04b81d00c105a82c012003701800bc040011), (1417,0xbf03f80e6041), (1418,0x1bb82fc08003f8178076037), (1420,0x2800c004000dc052020), (1421,0xcbc12e06082f01700b505500ec05e00e), (1422,0x1fe0ef06002d013c09004200e4060020), (1423,0x3a11ac4b4c064027808003e00e), (1501,0x42818405c021), (1504,0xe847032aa04b81680a501800bc05a00e), (1505,0x1ac42fc07f03e81e40bc054), (1510,0xd385a6068824410007f030813c04000e), (1514,0xc105682a410a02e), (1515,0xc1050021405e010), (1520,0x1dc0b0055027c10802e), (1521,0x3b81c80b7058027c10802e), (1522,0x2aa017809e030017808003e00e), (1525,0x2000b505801f808002e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79d04a8c2d8c12a30b6104a8427560f3a09d584ea82d8a14330b63050cc2d841431089785b28225e112e0b628474c1e7411d308e905b1422ee058e08bb85b2822ee16c608bb86eb822ea129f079d04a7c253c16c5086d8163821b218470ddb03ce4271e16c609c785b28271e138e079c84ddc26ec16c9097184b882d8a14af0b67052bc375c14ad086185b38218211130dd70444c2d9c1111097985b1825e616ca097984bc81e7218430cc303ce4233e119e0b64860fc375c1ad50c1586eb8313a130f0b6104c3423fe16c208fe84b2c0b1c12c9088d85b3822361bae088c84f7c27bc16c509a385b38268a18270dd706214262613120b648475c23ac16c5086381638218e10c60b628519c0b1c14670a3305b1430361846079c842fc1e7410bf085f05b14260e1306079c851fc28fc0f390c0b861081e7214170b630505c282c0f3908c985b2823261bae08c985b382322108f084705b24211616ca084585b382112118b0dd70462c2d9c118b08c505b24239616c608e5847282d92110b0b650442c375c1109086f86eb821be16ce086e847bc2d9c11ed092586eb8249211f70b67047d4264e16c6099383ce8264e13260b648447c2d94111f0dd704474230616c608c1846081e7218130c1f03ce42fc617e2079c8509c284c16c50a5583ce8295616c20a5484a3c2d94128f0b6704a3428f6147a0b628500c1e7414030a0105b14240e16c60903848182d921073083903ce4294e14a60b6284e1c2d841385092d86eb824b212a7095303ce4234e16ca08d3846982d8a13a30b6104e8c274416c9094b83ce8252e12960b628511c288c16c509c584e282d8a11b308d905b14238616ce08e084dcc2d8c13730b6504dcc2d9c137108fd83ce823f616ce08fc8461c2d9c11870dd70461c230c16c909cb84e582d9211470dd70451c228c16c5083b841d82d8a11cf079d0473c239c16c509bd86eb826f616ce09bc846dc236c16c508df85b18237e11be0b6484f8c27c416c5092985b3824a612520b648514c28a416c50a2b86eb828ae058e0a2b851582d8a12c7096305b14224611220b628471c2d9411c708e305b1421061082079c842cc1e7410b3085905b24264616c6099184c881e7214930a4905b1422ae16ce08ab86eb822aa145f0a2f05b1427e613f20b628510c2d8c14430a2103ce4257612ba0b628453c229c16c50a4d85b282936149a0b6284d9c2d9c136709b305b24279613ca0b62852cc2d8c14b30a5905b24287616c60a1d850e82d92144f0b650513c289c16c508f3847982d8a142b0a1505b14280e1bae0a028477c23bc16c50a1b85b18286e16ca0a1b850d81e7213fb09fd05b1427b613da0b6284ffc2d8413fd0913848981e72149f0a4f05b1426b616c609ad84d681e72145b0b630516c28b416c9089f81638227a115f08af05b1424e61bae093985b2824e616ce0938842bc2d9c10ad0a0786eb8281e16c20a07850382d92133f0b6104cf4296e1bae0a5b85b38296a11db0dd70476c23b416c50c0186eb83006058e0c448528c294416c5097f85b3825fe1bae097e84b7c375c12df096f05b14214e16ce08528521c2d9414870a4305b1422ce1bae08b28491c2d9c1245098585b38261616c20984848cc375c12330b67048c424f61bae093d85b3824f2135f0b6504d7c375c135d089b85b28226e1bae089a84b5c25ac16c9089585b3822561bae089484c6c263416c9087185b3821c61bae0871843882d9211e30dd70478c23c416c509e185b3827861bae09e0847cc2d9c11f1087585b3821d2121f0b6704874221e16ce08868454c375c11530b670454422e6058e08b986eb822e611720b648488c2d9c1223091105b242ffe1bae0c4c8480c2d9c1203090105b24278e16ce09e386eb8278a10970b630425c2d9c10950b4186eb82d0616ce0b4084d3c2d9c134d094984a482d9210bb0dd7042ec2d9c10b90b4385b282d0e1bae0b43816382d0a12870b6704a14268616ce09a085fec375c186d098b85b08262a13cf0b6704f342fee1bae0c4084d5c2d9c135709ab05b2428c616ce0a3186eb828c2141b0dd70506c283416c509fb85b2827ee1bae09fa8468c2d9411a30dd704684291616ca0a45852282d8a12d3096905b24297616ce0a5c8433c2d9410cf0dd704334216e10b60b6484fac2d8413e907b983dc82d92167f0b67059f41d4e16ca075383a982d8a0f03078105b141ce60e72079c839ec2d840e79075583aa82d920f230b6703c842fe6058e0c98859ec2d9c1679074785b281d1e0e8e0b62838dc2d9c0e37071b05b141d3e0e9e0b62859dc375c167507bb83dd82d920f5302c703d441ece1bae07b385b381eca16730b65059cc375c1671073b85b081cea0e7f0dd7039f42476123a0b6483a0c1d0416c5079b83cd82d8a0e97074b05b141d5e16c2075683a2c1e740e8b0b6303a2c2d840e8907af816381eba166f02c7059bc2d9c166f0dd7059b41cc6058e073185b281cc60e620b628395c1cac16c5074383ce81d0e1bae074383a182d8a166b0b63059ac375c16690b3386eb82cca0ea30dd703a8c1d4416c9077d83be82d8a0e2f071705b141dde0eee0b6283b4c375c0ed3076905b241c7e16ce071e8397c2d940e5f02c7039741dee0ef60b6283dbc1edc16c90bf786eb832720f4307a105b141e4e0f260b648392c2d9c0e49077986eb81de60ef20b648390c1c8416c50bf5860a81e720f2f079705b141dce0ee60b6283acc1d6416c5077f85b381dfa0f0b0b6703c241d960eca0b6483b1c1d8c16c9074d83a682d8a0e930b6503a4c375c0e91075d85b181d760eba0b6485f7c375c18950b3185b182cc61bae0b3083d2c2d9c0f4b0dd703d2c1e9416c907a385b381e8a0eeb0b6703ba41c5616ce07148393c2d9c0e4d078985b381e220e3b071d05b242cb61bae0b2d85b382cb216570dd70595c2d9c1655076185b281d861bae07608594c2d9c16530dd7059441dc616ce077186eb81dc2164f0dd7059342c9616ce0b2586eb82c9216430dd7059041d6e0eb60b6483d6c1eb416c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb64849dc2d9c12770dd7049d421e610f20b6484dbc2d8c136f09b703ce4273e139e0b6484e9c1e7413a709d305b2422b616c608ad845682d92126b093505b2424be125e0b6484e6c2d94139b09cd05b1421261bae084985b38212616c20848848fc247c16c9086985b2821a6058e086986eb821a210ab085505b24213e16ce084e84d2c2d9c134b09a505b2425f612fa079c8426c2d9c1099085181638214616ca085185b382142117b0dd7045ec2d9c117909d785b28275e13ae079c8485c242c16c50a4785b38291e16c60a4786eb8291a124f0b670493421961bae086585b38219212b30b6704ac4259e12ce0b64847ac2d9c11e90a0986eb8282213ef0dd704fbc27dc16c50907848382d9212a3) (ReplayFast.packedGroup 2 0x45bc375c116f08b705b1428d61bae0a3585b3828d2184f0dd706134224e1bae0893844982d9214730dd7051cc28e416c508b5845a82d8a14830a4105b143096184a079c8618c375c19350a2585b28289616ce0a24851bc28dc16c90899844c82d92107f0b61041f4255612aa))))
def a2 : List (Nat × Nat) := [(906,0x16004001840aa020), (907,0x1fe0de0678334194087), (909,0x32f95f82200e106880c004000e), (910,0x5800c205e02b8124082020), (911,0xb505540880270130030016808002200e), (912,0x1c20c1058024411c088), (914,0x2aa0440060029010007402200e), (915,0x2e816c04f02080e8060029010007c02200e), (917,0x1fe0ee06783041760b7), (919,0x5602a006202f), (920,0x70830417e0bc050010006202f), (924,0xc105682a406202e), (925,0xed662306b82d4142081), (926,0x7f82fc16809f), (927,0x31103fc1800bf05a027807602b), (928,0x1f20e10678304168084), (929,0x76b31185f82000fc07c038417c0bd05c82d016608002f015005c01f), (930,0xc460ff070833c10802e), (931,0xc4608002f815006201f), (932,0x34e84441c00ce040015004000e), (933,0xe4068033c13e084), (934,0x1ca0bc05a82c015a08c), (935,0x1f20f607083241820b5), (936,0x29c05e02d813c09a00e), (937,0x7c03d41c80b4), (938,0x220049014808002200e), (939,0x31184001dc0d00678244108060), (940,0x1920c105a024411c084), (941,0xc105b02d0166041), (942,0x3841b80cf05a028013e084), (944,0x15502fe05e0278104040011), (945,0xd6216004001f40c205e02a0124082020), (946,0xd625a60b002000c2054024810404001f), (948,0x80026812407003501800b4052008), (952,0x62304001fc0c205e02a008003e00e), (953,0x2000ff068033c17c08e), (954,0xd6216007f83ec176080030815004001f), (955,0x3341680b0050024411c084), (956,0xd625540a701780a804f026812c08e00e), (957,0x3fc1fa0f906f03701ac0be), (958,0x2000ee07283341920b0), (959,0x65f0b003801820b4058028012208e04202000bc020), (960,0x65f08003f81ca0e006602d80ba059), (962,0x32f85801c00d104882000bc020), (964,0x2aa044006002d014808002200e), (968,0x5a82aa044016a049018008002200e), (969,0x4a00f204101800a404c008), (971,0x1fe0d0067830417c08e), (973,0x1fe0cf06082f8122084), (976,0x10007c03dc1dc0e506f034019e0c105c82d01660a1), (977,0x35885801fe0fb07b82d0166080030815004001f), (978,0x40019407003001680a4048008), (980,0x70830410a02f), (982,0xcf06082d01400910470210058028), (983,0x2140fe02f), (985,0x74238b85381ca07b03b817809e00e), (987,0x5e01820b905b82000f2055), (988,0x5f010007d03d018409a03c), (989,0x6082c010a049), (1052,0x7703041760b7058023810802e), (1053,0x8083040fc060), (1055,0x7e03e01ea0b4), (1056,0x3a01700b705802a414802e), (1058,0x2c007903081780ae020), (1059,0x1ac07603081780ae04f0248104040016), (1060,0xcbe57e07e03841a208003c80c004000e), (1061,0x1a70b4c16007f03b01d40e8072834019c08003f01840bc020), (1062,0xd625a608f830010006102a00c004001f), (1063,0x16981c00ce06002000a804e018008003e00e), (1064,0x1698aa80e0067030010005401800bc04001f), (1065,0x1ac42c00c004001840bc054018008003e019), (1066,0xd3a5a807003381800b404882100a804101d80c004001f), (1067,0x2d405801c009104282000bc020), (1068,0x3801800b705802b41520a104f024410802e), (1069,0x38019c0c00508244082036), (1070,0x358955010006102a013c04001f), (1071,0x7f830416e0b0056824410802e), (1072,0x35884bc10006102a008003e00e), (1073,0x3941780ba05a82c015a02f), (1074,0xaa8110067017809e030017808002200e), (1075,0x62206702400c205e02780c005e020), (1076,0x155019c09004001840bc04f01800bc040011), (1078,0x7f83801bc0b705a82b414209f048021008202f), (1079,0xc440e8072830416a0b004e026012003701800bc04000e), (1080,0xd38622072830416a0b004e026012004101b80bc04000e), (1082,0x31102000c205e02080ec06e030010007c02200e), (1084,0x31103381820b1030817809e020), (1090,0x155025c03701800bc05a00e), (1091,0x3110440068030016808002200e), (1092,0x1bb825e08003f817809e00e), (1094,0x4001fc0ce05e0278128092037), (1095,0xddc17e03f81f406e01f), (1096,0x8003f81ca0d006082dc1600a90500244108040), (1097,0xaa812e01d80bc05200e), (1098,0x742311053819806402f013c03e00e), (1099,0x80038419a0c105e82d01660b00500274122084), (1100,0x71707c03980d2049), (1101,0x5540a7038019c0cc030017809e00e), (1103,0x3f816a0b0050027808002f), (1105,0x2fc10107003040c005e), (1107,0x4001fa0f905a02cc1600ad05002100f8040), (1108,0x35884bc10007f02f015009e00e), (1109,0x155029c05e02780ac04e00e), (1110,0x1bbc1fe0c105a02cc1600a004202040f2040), (1111,0x100070833c17c0b40580280108040), (1113,0xc4412e09603401980c10560270132091036013404200e), (1114,0x1c20df0608274136091), (1115,0x311038019e0c1050027412208003000e006a030), (1116,0x34e95501c00ce04001fc0bc03b01980c005e00e), (1117,0x65f2fd1744aa80e006082d014009104201fc0bc03b01980c005e00e), (1118,0x6b12aa05fc10006102f013c09200e), (1120,0x3901820b7058023810802e), (1121,0x1f80f806402b00fe06803081780ac04101c00dc060020), (1122,0x1f00d606602e815007f03e81b00c205e02080e405a020), (1124,0x2000fe07903081780ae020), (1127,0x18882c20fa06082ec16e0b402f008003e016), (1128,0x35885840fe054020808003e00e), (1129,0x7f83f41c20c105f02ec168084), (1132,0x1f20d806082f81700a9053027c108041), (1133,0x3901820be05e82e016e0a60528224108041), (1135,0x2000e406082f81680b00540294140084), (1136,0xce04f02400bc05d02c8138068030), (1137,0x5c02c01520a6050024411c087), (1138,0xe806702ac11207f034013808203b01b80a403e00b), (1139,0x10007f834019a0c9060824410802e), (1140,0x2000fd06b034019a0c905e02d416002e), (1141,0x6803341920c10568280122084), (1142,0x25c0e1067030417c0bc05c02d416007e02700c005e00e), (1143,0xff070834019a0c905f02f01760b5055027813807e), (1144,0x1c20ce064830416a09e04001fc0a804e01d808003e00e), (1145,0xff07d03841a00cd06482f81780b50580284138090), (1146,0xa0833817409e04800c004000c), (1147,0x2aa03fc1dc0e1068030016809e048020009e037017808002200e), (1148,0x188823c11005a027806e034018008002200e), (1149,0x14107f83841800a104e00dc02200e), (1150,0x15fc2c00e404001f80bc02e010007c036017), (1151,0x15fc2800c004000c0040017), (1152,0x15fc2c0140077034018008002f00c004001f), (1153,0x2000ff07e83b81820bb), (1155,0x19782800c005d02b0100020), (1157,0x7f83b81c20b4059828013e084), (1159,0x55408f04400bc030010007c02200e), (1160,0x2aa053825c05e02780c005e00e), (1161,0x1fe0e1068030414002e), (1164,0x155029c0cc064017809e00e), (1166,0xff070834418209f), (1167,0x14e0688320090021), (1169,0x6220b002000c205e0268124068020), (1170,0x155025c03b01b80c005e00e), (1171,0xafc110048021009a04901800bc040011), (1172,0x18881fc0e807003781980c105f82c013e090047018009202f), (1174,0x32f155025c0ba05b00c005e00e), (1175,0x3f81c00d1067832018209f), (1178,0x1fc0e006883201820b704f82440fe041), (1180,0x554067017809e030017808002200e), (1181,0x1bb8aa814e02f013c09200e), (1182,0x155029c0cc064017809e02f), (1185,0x5540a783040bc041010007c02200e), (1187,0x6ef32f053c2000ee07603a01c00c102f013c09a049020808003e00e), (1188,0x65e0a782dc0c204f020808003e00e), (1189,0x3fc1820be050027c11c02e), (1191,0x1dc0c104f824410802e), (1192,0x65e077027c12202e), (1193,0x34e1978c440ee06002f816c0a004880b804001f), (1194,0xd6214104001840a8049020808003e007), (1196,0x311044015a08d04580c004000e), (1198,0x19781ca0c105680bc04e007), (1201,0xe505682a414c088), (1202,0x7603a81780ba05802b414802f), (1203,0x110064027812003000f0038018008), (1204,0x7f0380102041), (1205,0x74207f03e019c0cc0640278120041018007c02000e), (1207,0x35885f81c20d0067830416808404001fc0bc054), (1208,0x6082c403e00f), (1212,0x62206782d01660a7042010406202e), (1214,0x18882800e506002dc15009104000ec05c020), (1215,0x5f82c011e070035810007f02f0150076036019808003e00f), (1217,0x1c20b4048823005c00f), (1218,0x35883381800b405602000c205e02a013809a020), (1219,0x188cb4c140060020005a020), (1220,0x65f0b0038019005e02d0150082020), (1221,0x18882800c004000b4040018), (1222,0x69c311047c1fc0e0067033019008002f00d004000e), (1224,0x3941900b805a82a412002e), (1225,0x1d08d6217e070834019e08e04202000fe05e02a00dc05c01f), (1231,0xafe14008f030010005e01d80c004001f), (1232,0x2aa05040bc030010007c02200e), (1233,0x35898882c00c004001840a803d01a00c004001f), (1234,0x62206002d012006102f008003e00e), (1235,0x6b10b0047810006102f008003e00e), (1237,0x188c23e0c004f024010007f02f013c04000e), (1238,0x2000e1067828010802e), (1239,0x19c0cc06402b00bc055027813403e00c), (1241,0x7f033819009e024010404001f), (1243,0x4001fc0a0042017c05c01f), (1244,0x5801fc0e0058028012208e04202000fc05e0278124082020), (1245,0xddc0ce05b027810007f02f00ec04001f), (1246,0x358988813c08003f813c04001f), (1249,0x2000be05d02d8160040), (1250,0x2000e106f0370182091), (1251,0xe1060827c10802e), (1253,0x7f03f0102041), (1254,0x29c0ff07283801be0d104081800bc00e), (1255,0x7f03e0102041), (1256,0x70830417c0bb058021010207f), (1257,0x30410202e), (1258,0x32f03fc19e02e), (1259,0x10007f833c10802e), (1264,0x100072030815009e030010007c02200e), (1265,0x182080030815009e030010007c02200e), (1266,0x3b81ce0de0678324188084), (1267,0x2aa05840bc030010007c02200e), (1270,0xff0678334192084), (1271,0x311034019e0c105a013802200f), (1272,0x62207403801920c1033818005e027), (1274,0x32f038414209f), (1275,0xcbc554097039417c0bc05c02d416008401800bc05200e), (1276,0xe407083781ac0d00678334188084), (1277,0x74235895501ca08003f8150082030017808003e00e), (1278,0x62206803241600a0048823805e027), (1279,0x32f0384142091), (1280,0xee06803341920bb058024410802e), (1281,0x188825c0d006482c014009101800bc05a00e), (1283,0x65e06002d010007f02f00c005e01f), (1284,0x5f82000e1068033014009d04001fc0ee05e02a013006e01f), (1285,0x73034019e0ca064029c11c02e), (1286,0x35885f81c20d006683241820a004802000fe07702f010403e010), (1289,0x1dc0e50678334192084), (1290,0x3941c20df068033819a0c9), (1292,0x1fa0e1066830417c0bd0580280108040), (1293,0x34019e0cd064823810802e), (1294,0x1c20d00678334192084), (1296,0x1bc0d0067833410802e), (1297,0x1b80d0066832819008c), (1298,0x1ac410007f03e81e40d806802f015006002f), (1299,0x100070833c19a0c9), (1300,0x6b12e983941700b505801a805e027), (1301,0x35896a425c0e5070830416a0a1035010406002f), (1302,0x6b132f96a41c20cf06682000a8041), (1303,0x7203781ae0d00678334116084), (1304,0x62205602a012003401800bc04000e), (1305,0x1ca0c105d02d415a02f), (1306,0x2d41580a8048010407603001780a004000e), (1307,0x5000f204101e00c0052020), (1308,0x39418a0c105a82b015009001780a404000e), (1310,0xc440ee067830405e00f), (1311,0xee05802a811c02e), (1312,0x622077037c19e0ca06082440fc041), (1313,0x188819e0c103f81840bc056017807c01c007), (1314,0x38196a0afc0cf06082100fe06102f01580a8041017807c01c006), (1315,0xcbc11f06702c012207f03b81780b403301780a001c006), (1316,0x33c1820b40488210058028), (1318,0x1f20f6070830417a0b805a02a414c084), (1319,0x1c20b404f00bc03c00f), (1320,0x5f81f40e106082d014009e03f813c074030017807802000e), (1321,0x10007f83e81ec0cf), (1322,0x3a11ac41dc0c105a028013c08e04202000fe06102f015008002e), (1323,0xd6212f04001fc0c2020), (1324,0x80034019e0cd06482c0122084), (1325,0xaa817f01800bc040011), (1326,0xb5057e08802d412008402680c005e020), (1424,0x17e04001fc0f4057), (1426,0x8881fc0e4054027808003e00e), (1427,0x1ac4b5017e08f024010007f02a010403e00e), (1428,0xb4c554060020006e03301800bc040011), (1429,0xaa814101800bc040011), (1430,0x6b12aa027810007f02a013c04001f), (1432,0x6b10bf03341820a004001fc0f207703001780a8041), (1433,0x35885f810007f02f0150076037), (1434,0x1bbc2fc0cd060828010007f030016c08201f), (1435,0xd6214104f02400e404f01800bc04000e), (1436,0x74238b84b81ca07b03b810405e00e), (1437,0xd6217e070836410007f02f81580a8037), (1438,0x5540a6027812006c02f816c09a030013808003e011), (1439,0xcbc0ff077830016809001c80c004000e), (1440,0x2d315502820e0067008003e00e), (1441,0xe006702000c204f01800bc04001f), (1527,0xd6255404001fc0f205401b808003e00e), (1528,0x1c80de068033c10802e), (1530,0x4001dc0b0050023808002e), (1531,0x188c2fc0e1068033c18209f04702000fe054), (1532,0x1fc0fd07c83841a00bf05a02c008002f), (1533,0x358955029c11e02a013c04001f), (1534,0x15502fe05e01800bc04001f), (1535,0x32f155025c0be05e02e016e0b501800bc05200e), (1536,0x55404001fc0b603c01d80c005e01f), (1540,0x3b81c80b0056823810802e), (1541,0x3b81960c7058023810802e), (1542,0x3b81820b7056823810802e), (1545,0x3f81e40d006102f0124070037), (1546,0x6ee32f053828011e056020009e041018008003e00e), (1551,0xbf81c80bc054027808003e00e), (1552,0x3b81a00cd050024410802e), (1553,0x6002d016009f048821005c010), (1554,0x2f015a0a7052023c10802e), (1555,0xaa812e01780b405200e), (1560,0x6b103f81f40f205e02c015c070035)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d8725801361c32004d803a8013602fe004d817180136093a004d843280136009a00f1802a803c6041a00f185c2803c6009200f18434803c61c0200f18554803c61c9a00f1807881aee0d7606ef83da81bbe0dde030080c2c01d4030b017f00c2c0b8c030b004305a140136053a004d824e8013600ea004d80bf8013605c6004d82068013610f2004d85a18013610ce004d870c801361c96004d8170801361612004d843580136170a004d81c88013609c2004d81c9801361c02004d8554801361b2a004d84ec80136071e004d82818013609fe004d83308013600da004d843d80136057e004d80c2801360a9e004d8436801361c7e004d85e48013210db01d505b74153e18fe054f8640824b2030b007500c2c21ec030b088100c2c13fc030b087900c2c05fc030b0d9500c2c2e14030b020d00c2c104c030b040d00c2c0a74030b02e300c2c2454030b018502a7c12a40a9f0e3f02a7c2f2c0a9f0e4302a7c012c0a9f03fb02a7c142c0a9f034d02a7c21b40a9d018585c2806160826018580ea8061603de0185812680616030a0b6d871981372122b0075048ac21ec122b02bf048ac21e4122b017f048ac3654122b0b85048ac0b8c122b004d048ac38fc0e4701d503914013600ea004d843d80136057e004d844080136170a004d820980136053a004d82c6801360952004d8026824561c86091580258245609ba0915828582456069a0915843682db20cc305030330c13fc0cc304fb0330c13d40cc308070330c1984122b0805048ac0b2c122b0887048ac1e44122b05b1048ac3904122b04f3048ac1ffc122b02ad048ac12a4122b024d05f3421e605c60879869d821e6170a09208433c127410cf02e30433c2d0c10cf09390433c386410cf0b85072742196093a08658171821960a12086581c482196161e0865836c8219618c20865848a82196071e086581c8821960a060865827f8219610ca086781b28219e1b96086781658219e140a086784528219e1c32086787258219e10ce0879843c82dfe03360b7f85bf8373e04720dcf806a8373e13fa087a86e5c12741b9702e306e5c2ac41b970b4306e5c24e400a90ab1827f82ac617120ab186538015210cb04ff0432c127410cb093b0432c041410cb00cf0432c035410cb08810432c21ec10cb0dc50432c0b2c10cb08650558c2e2415630ca7002a42196093a0865843282ac61562005486e2c2294198906d9824f81b66072206d9832d83182075b03af01d6c0eb4094d037983cf80de609fe0379828180de6071e0379824f80de60722037981bc831820daf06d9018040bde0dae02f68163c0b1c1c910dad81638391a1b4f02c7071d4367e058e0e3886cec0b1c1c6d0d978163838d21b2b02c707184364e058e0e2a83cec388c0f390d8d871081e721b170e1f03ce4360e1c36079c86c0c385c0f390d7f870a81e721afb0e1303ce435d6058e0e0886b5c381c0f390d6386fe81e721abf0df703ce435761be6079c86aac37c40f390d4d86f181e721a970de103ce435261bba079c86a2c37440f390d4386e781e721a830dcb03ce434fe1b8a079c869ec36b40f390d3981638369a1a6f0dd706cf434d60f3a0d3586eb836721a630dd706cb434be1bae0d928695c1e741a570dd706c6434a61bae0d8a8692c375c1b010d2186eb835fa1a3f0dd706be4346e1bae0d62868cc375c1abd0d1786eb8345e1aba079c868ac375c1aa90d1386a681e721a230dd706a54343e058e0d0f86eb835221a1b0dd706a24342e058e0d0b86eb8350a1a130dd706a04341e1bae0d3e8680c375c1a790cff86eb834e219fb0dd7069b433ee1bae0cfb869a81e7219f3079d067cc375c1a610cf7869781e7219eb0dd70695433ce1a52079c8678c1e7419e30dd70692433b61bae0d208673c375c1a310ce3868b81e7219bf0dd7068a433761bae0d12866dc375c1a210cd986eb8343a19af0dd706864334e1bae0cd3868581e72199f0d0903ce433361bae0ccd868381e7219970d0103ce4330e19fe079c865fc33f40f390cbd867d81e7219770cf903ce432e619ee079c865bc33d40f390cb1867981e72195b0cf103ce432a619da079c864ec339c0f390c9b86eb8338a19330cdf03ce4324619ba079c863dc336c0f390c79866c81e7218ef0dd7066b431d61bae0cd28639c333c0f390c7186eb8333218df0dd70665431b6197e079c8635c32f40f390c69865d81e7218cf0cb903ce43196196e079c8631c32c40f390c55865681e72189f0ca903ce431361bae0c7a8625c375c18f10c4986eb831da188f0dd7063a431161bae0c728621c375c18e10c4186eb831ba187f0dd70636430f61bae0c6a861bc375c18d10c3586eb8319a18570dd7063242f6e1bae0c6285d8c375c18a90baf85d881e7217570baf03ce42ea61a3e079c85d3c2eac0f390ba586eb82ea217470dd705d342e6e1bae0ba485ccc375c17450b9786eb82e6a171b0dd705cb42e2e1bae0b9885c3c375c17190b85816382f6a17070dd7061542e061bae0b8a85bfc0b1c16ff0dd705c342df6058e0b8485bdc0b1c17050b7786eb82e0216eb0dd705bf42dce1bae0b7c85b5c375c16f50b6986eb82dda16cf0dd705ba42d961bae0b7285b1c375c16d50b6186eb82da216bb0b6305aec2d9c16b90b5b85ad82d8a16b30b6705acc375c16b10b5785ab82d8a16ab0dd705aac2d9c16a90b5385b382d4e1bae0b5285a8c2d9c16a30dd705a842d3e16ce0b4f86eb82d3a169b0b6705a642d2e1bae0b4a85a4c375c16910b4785b382d1a168b0b6105a2c375c168908d585b2823561bae08d484efc2d9c13bf0dd704ef4245616ca091585b382452133b0b6504cec267416c5091b85b38246e12360b648482c2d9c1209094185b38250211430b650450c375c114108cb86eb8232e11960b64849bc2d8c126f093705b24235e16c208d7846b81e7213530b6504d4c26a40f3909c184e081e7212eb079d04bac25d416c509c985b082722129b0dd704a6c2d9c1299087385b3821ce1bae087284eec2d9413bb0b6704eec277416c5) (ReplayFast.packedGroup 3 0x4b10078c139401e3074d0078c025c01e3018f0078c185c01e308c70078c0e1c01e300ad0078c03ac01e30a750078c04040d39004d80bf8013605c6004d803a80136030a004d870c801361c96004d8026803c609be00f1822e803c6097600f18396803c609fe00f18281803c6071e00f1836c803c60a1200f185c2803c61c9a00f183fb803c6102200f18490803c60c1600f183a4803c6110200f1843d803c60b6200f18161803c6057e00f18156803c601e2025f84368097e1c7e025f80e88097e03fe025f85d98097e04be049d80d3814ba01e302bf0078c113401e308070078c0a7401e3072d0078c31fc01e30c810078c12c401e304e50078c017401e3004b0078c13dc01e3058d027140136030a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5784638015e0c76005781c38015e0162005780758015e0d3a0057807e8015e0202005786158015e0b820057802b829d201e301cb0078c09ac01e302b30078c28fc01e3079d0078c203401e3072d0078c13fc01e305030078c0e3c01e3049f0078c0e4401e304130078c0a7401e300430078c05fc01e302e30078c06dc01e3085f0078c07fc01e3) (ReplayFast.packedGroup 0 0x5782818015e071e0057824f8015e0722005780218015e02fe005781718015e0c2e))))
def a3 : List (Nat × Nat) := [(38,0x33818207e030813c08202f), (43,0xcbe10007283381980b5030810406002d01500a403e00f), (120,0x57f07f839419c0c105a82b40c204101800b805200f), (194,0x19c061027810405e01f), (355,0x7f033812007203080bc040011), (379,0x24010a031), (444,0xed4055), (470,0xb4c035), (679,0xcbc55409704001fe0e404f80c005e00e), (816,0x69c2aa04401820b5018008002200e), (875,0x32010a068), (876,0xed46b1), (913,0x1920c105a82a414c088), (974,0x18405c01e), (1074,0xaa80fe067030410007e030813c06002f), (1078,0xe506082d41520a6), (1081,0x311033817408003080e804001f), (1084,0x3fc1820b5030810405e021), (1104,0x3a11c5cddc5540a703941c00ce02f013c09200e), (1125,0x8003a01ca0e006602e81700b504001fc0f805e), (1130,0x155025c041017806c02e00e), (1131,0x7f83381820b702700b804001b), (1154,0x1ac42c010007d03b01ae0bc04001840bc020), (1165,0x22002d010004401c00b), (1179,0x4001ec0c105f02e81700b70580298140041), (1184,0x311053c1ca09e048017804000e), (1190,0x1bb810007f030813c04000e), (1210,0x3f41a00cf066030417c0b0054023810802e), (1230,0x1c80b405982b014a033), (1236,0xe846b10bf03b81bc0d0067821010007f02f015007602e), (1248,0x17e02e), (1252,0x10007e830417c0b70580280108040), (1262,0x67024010006102a808003e00e), (1263,0x2aa047c0bc04f018008002200e), (1368,0x65e06082d00c2021), (1442,0x6230a004b818008001800bc04000e), (1443,0x358858023c0e0040008003e00e), (1444,0x15501800a1042820005e01f), (1445,0x15501800b4050821405e01f), (1446,0xaa814803681a00ce04d024804401a008), (1447,0xd3a14e070837c09400e), (1448,0x34e853819c09e03f813401c00b), (1449,0x2aa05380d605e027812403e00e), (1450,0x34e853819c09e03f819c09200e), (1451,0x8003f41c20df06803341880a0), (1452,0x1d08d3a14e04f01fc0c805e027813409200e), (1453,0x1d08c4610007e83d01c80dc06081fc0f6064), (1454,0xcbe5540a603841a2055027812808e011), (1456,0x67030016807f030813806002d), (1457,0xe006002d415807f), (1458,0x6b12bf85f81c20cf06082100fe05e02a010404201f), (1459,0x55409784001c2090027807c02000e), (1460,0x155029c100070837814009002f013c02000e), (1461,0x4bc10006501e00c005a02a), (1465,0x155029c0ff0708304168091042017809e00e), (1466,0xb0053828011e07f838018009104000c005a00e), (1467,0x55409783fc1c00c004880c005a00e), (1469,0x3f810a02f), (1470,0x19e0c104f824410802f), (1472,0x2aa04bc1fc0c104f02440fe06102f013806002f016807c02000e), (1473,0xd3a12f07003380fe00e), (1474,0xff060827c12202f), (1475,0xaa812f070033813c05e01800bc04000e), (1477,0x3001780b4054010), (1478,0x1fc03001780b4054010), (1483,0x69d067024010007f02a00bc05a02a), (1484,0xc4403001780b4054020), (1485,0x9783f81c00ce060818004200e), (1489,0xe84703377155029c06402f013c01c007), (1490,0xddc12f043019c0be04f0178038010007), (1491,0x5880b8058010), (1492,0xe106782c005c010), (1493,0x4001dc0e8072834015a02e), (1495,0xcbc0ff07703941c20d006082b410802e), (1496,0x29c0cc064017809e00e), (1517,0x17904001b00d0030), (1557,0x16104001b00d0030), (1562,0x14d04001b00d0030), (1563,0x14904001b00d0030), (1566,0x11f04001b00d0030), (1567,0x11104001b00d0030), (1568,0x12f04001b00d0030), (1569,0x14104001b00d0030), (1570,0x17d04001b00d0030), (1571,0x12904001b00d0030), (1572,0x12d04001b00d0030), (1573,0x14f04001b00d0030), (1574,0x17f04001b00d0030), (1575,0xcbc0a702080e405c019), (1578,0x1dc0e106782c010802e), (1585,0x65e05380e406a02e), (1586,0x3b81c80d006782c010802e), (1587,0x3b81c80d0067824411c02e), (1588,0x77039019e0cd05d023810802e), (1589,0x77034019a0c105a024410802e), (1590,0x1978c44140077035c19e0cd060821c1000680250124068030017008003e00b), (1591,0x554067017809e030010007c022007), (1592,0x1ac4aa811e04001fc0bc054018008003e011), (1593,0x6222aa03f81d00e506702c006002e010007c022007), (1594,0xd6214f04001fc0c2020), (1595,0xd6211104001fc0c2020), (1596,0x1888aa80fe07302c01160300170080022007), (1597,0x31100c405c011), (1608,0xc440b004f00b8042011), (1612,0x31115501fc0e605800b802200a), (1613,0xc460c004f02140fe011), (1614,0xd3a0e106002c013e08604281fc0be02e), (1620,0x2aa03f81cc0e105800b802200a), (1622,0x67827c10802e), (1624,0xc44554088029c108049017008002200e), (1627,0x1888aa80fe07702c01520a704200b8040011), (1628,0xd3855408803b818c0b0047022010802e014808002200e), (1629,0x65e0a0040016a0b0055820006e03001700a4040018), (1630,0x77033810807f02700b8040011), (1631,0x623077033c1600a8047021010007f01700a0040010), (1633,0x62207f03b81520a704f024010802e), (1637,0x75039819e0ca05d02b015208e046021005c00a), (1638,0x188c1cc0e1058027812007f02780b803c00a), (1639,0x4001c20a904201f808002e), (1641,0xff07083041520a1045813c05c01f), (1643,0x1d08d6255407282000fe05e02a013c06e00e), (1644,0x27812008003f813c040010), (1645,0x311853c18008002080bc04000e), (1646,0x120081020808002000e), (1647,0x7f838412004f020808002000e), (1649,0x3781680b3050027c10802e), (1651,0x14f07083041680a004f824010007b03b813c040010), (1654,0x7082d4120010), (1656,0x3b5988caa80c104202000c2054017008003e00e), (1657,0xff067830410802e), (1658,0x2d4120010), (1659,0x19e0b0050024410802e), (1660,0x76b311838019e0c105a82440fe02e), (1661,0x1dac19e0c105a81fc05c010), (1662,0x16a02c20b502f010405e01f), (1663,0xbf05801c00ba04001fc074020), (1664,0x4b81f40f606082ec1700b705a82c806002f), (1667,0xbf03f41f20c105a82000fe05e), (1668,0xfd07c830416a08003f81840bc020), (1669,0x3b5838019e0c105a82440fe02f), (1670,0xed60cf06082d40fe010), (1671,0x76b31183841ae0ce06082d412208e03f81e40a802f), (1672,0x4b80ce04f025811c06002f), (1673,0xed60c103c81dc0ae02e), (1674,0x6b01800bc05a010), (1675,0x1dc0c8058024411c080027812008202e), (1676,0x358955010006102a013c08201f), (1677,0x1ac4c4417e067030410007f03c81780a8021), (1679,0x1d08cbe5fa2e895501900b4058028012208404001fc0f205e02780c005e00e), (1680,0x3589a702fc0c8058028012208404001fc0da06a03301780ac04101800bc03e00e), (1682,0x2aa05380bc04f02480ac03e00e), (1684,0x76b34e033c1820a004882100fe06d), (1685,0x3a119782fc0ce06082d416008e04202000fe05e02d813805c01f), (1687,0x6ee31102d40f607702f013c03e00e), (1688,0xe0655406702d410007f030817809e01f), (1690,0x6230b085381c00b0047021010007f02f015009e02e010007c014006), (1691,0x62305a02000fe06102f013c04001f), (1692,0x1c20ce05a027805e00f), (1694,0x10005a02c014008d044821008002e), (1695,0x6803041560a7050024410802e), (1696,0xee06082d01660b0047021008202e), (1697,0x1c80bb055829c10802e), (1698,0x19781dc0e4060024410802e), (1700,0x1800b404f824410802e), (1701,0x3fc16e0b3058027c10802e), (1702,0x1c80b0056823810802e), (1706,0x7702d01660b0056823810802e), (1710,0x3b81680b3056824410802e), (1711,0xff077033c10802e), (1713,0x8003b81820b4048821008002e), (1717,0x2800a704f01e408203c01800b804001e), (1722,0x6b12aa02000fe06101800bc040011), (1726,0x29e0d005a02c014009e04880c005c01e), (1727,0x6232aa04001fc0ce06082d014009104202000fe06102a013c05c00e), (1728,0x2020c1050024410802e), (1729,0xc105d827c12202e), (1733,0x5a80c405c011), (1734,0x30413e08403f013808202e), (1737,0x4001820a0048021006202f), (1738,0x10006102a80bc040011), (1739,0xafc0ff07003241820a904f823c10005402080bc040011), (1742,0x7f83381820b4050027c08002f), (1743,0xec07502c015a0a404d823011402f), (1747,0x1fe0e0064830416c0b4054027c11e08002a00bc040011), (1750,0x7f033812006102080bc02200e), (1762,0x37718882c00800308178092034)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b827f8016e106e005b83e18016e08f6005b851f8016e0a22005b83ac8016e0eee005b869f8016e1a2e005b84008016e1762005b81098016e0506005b838e8016e01ca005b84a382b7200af026b002bc1e7400af09db002bc010c00af01cb002bc05fc00af0413002bc015c00b704df002dc039c00b707c3002dc033400b70a3f002dc1c5400b7085d002d40336092200cd807d80336020a00cd82da80336161a05ba802dc09ac00b70057002dc072c00b70413002dc05fc00b7079d002dc010c00b700e7002dc1f0c00b70511002dc037400b702bf002dc137c00b70491002dc0a7400b709db002dc0aec00b709c1002dc0e3c00b70503002dc13fc00b704a9002dc033400b704dd002dc1f0400b701bd002dc06e400b70711002dc26d400b70599002dc307400b70949002dc0b9400b705b5002dc16ec00b70493002dc2c3400b7039d002dc1ffc00b7005b0070c1e4c01c3077d0070c0e1401c3050b044a403360a0600cd813580336039600cd8209803360f8600cd8288803360f3a00cd824880336053a00cd80218033602fe00cd80d7803360ffa00cd806680386020a00e180688038601b200e182d08038614ca00e181db832ea019b05030066c09ac019b01cb0066c104c019b07c30066c1444019b01af0066c1ff4019b03f30066c136c019b079d0066c1244019b029d0066c010c019b017f0066c16d4019b05bb0066c033401c30b0d0070c200401c300fb0070c02dc01c302350070c239c01c305a10070c32ec01c300e1068b4039e09be00e782488039e09c200e784ee8278a01bb079d006ec137c01bb0491006ec104c01bb09db006ec010c01bb01cb006ec05fc01bb01c3006ec06ac01bb01ad006ec06a401bb04dd006ec1f0401bb0c6f006ec06f401bb01c1006ec138401bb07bf006ec38bc01bb0187006ec345c01bb0463006ec041401bb00d1006ec1c5413d5005781658015e0826005781358015e0f3a005784ed8015e0086005780e58015e02fe0057822e8015e0e5a005782268015e09fe005784038015e0a06005781c78015e0cb60057857f8015e0566005784068015e00360057800f8015e147e005782888015e0e16005783818015e0586005780788015e01ba0057807e8015e01ce0057830b8015e01da0057802b806c6058201b180d5806c60f8201b180de806c6037201b180e0806c6096201b1827b806c60f7e01b18054806c6024e01b18172806c6034a01b182b58170200af026b002bc072c00af02b3002bc144400af0a3f002bc113400af0807002bc1cb400af02cb002bc104c00af079d002bc010c00af017f002bc35b400af005700d8c2a5c03630c0900d8c350c036304e500d8c13dc036304b100d8c025c036300a9053a403b60a2200ed851f803b6089a00ed8403803b60e5a00ed8165803b6082600ed8218803b6036200ed80d6803b6181200ed86a1803b609ca00ed86b6803b609ee00ed8258803b6012e00ed8054829d201cf079d0073c276c01cf00430073c1cb401cf04ff0073c140c01cf038f0073c196c01cf017f0073c117401cf0aff0073c203401cf01cb0073c09ac01cf02b30073c28fc01cf05110073c037401cf001b0073c007c01cf07090073c1c2c01cf04130073c0a7401cf09c10073c08d401cf08e70073c139c01cf00e70076c13ac01db07bd0076c112401db00ed00d9c06cc04bf01ad03f6403b60f3a00ed8406803b6046a00ed814e803b604d600ed80e5803b60fb600ed83df803b6051a00ed81238015a01cf02d70073c041401cf02db0073c030401cf064b0073c195401cf05b90073c110c01cf05650073c1f6c01cf03e50073c0a3401cf02e706154008e04d6002380e58008e0f3a002380218008e0e5a0023827f8008e0a06002381c78008e0cb6002380bf8008e08ba0023857f8008e0566002382888008e147e002384068008e0db2002382098008e081a002382088008e053a002384e08008e05be002380768008e046a002386108008e11ce002380118039e042e00e780738097e1006025f816d8097e01de025f832a8097e0a0e025f82218097e1b7e025f86e081efa01db02df0076c09ac01db01cb0076c0acc01db05110076c28fc01db05030076c0e3c01db06d90076c0a7401db079d0076c270401db02e30076c185c01db06870076c03ac01db02db0076c141c01db06550076c080401db08c70076c370401db044303df4008e0f3a002380218008e0e5a0023827f8008e0a06002381c78008e0cb6002380bf8008e08ba0023857f8008e101a002382098008e053a002381358008e13b6002384e08008e046a002384738008e09ce002380738008e05b600238011803b60caa00ed81748211a01cf02350073c0b7c01cf06d90073c187c01cf04eb0073c039c01db07bd0076c141c01db02590076c36fc01db04d10338403760e5a00dd827f80376082600dd820680376082200dd814e803760f3a00dd802180376039600dd80bf8037605c600dd82d1803760b4200dd83c2803761a7e00dd810b8037601da00dd84018037601ba025f80708097e0d0e025f84738135201db079d0076c010c01db017f0076c168c01db072d0076c13fc01db05030076c0e3c01db06d90076c117401db02e30076c03a401db00ef0076c03b404bf0657012fc262404bf0507012fc23a4091500f18396803c609fe00f18281803c6071e00f1832d803c608ba00f1857f803c6081a00f18208803c6020200f1805b803c60b4600f182d0803c61b3600f186cc8200a00af02cb002bc35b400af01cb002bc09ac00af02b3002bc28fc00af02c3002bc144400af079d002bc203400af072d002bc13fc00af0503002bc0e3c00af06d9002bc113400af0807002bc104c00af029d002bc276c00af0043002bc05fc00af02e5002bc03c400af04f7002bc015c04bf0235012fc1df404bf0255012fc0a3404bf07ed012fc0b9c04bf0e11012fc091404bf0435012fc06bc04bf05a1012fc13bc04bf04e5012fc052404bf0101012fc30ac04bf009b012fc166c04bf0a37012fc055c17bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc380168030e05b600c3806d8030e018200c3832a8030e0ba200c382dc8030e05d200c380658030e147600c3808482ada005b01cb0016c1cb4005b04ff0016c12ec005b047b0016c1dfc005b01050016c1ddc005b07590016c1354005b026b0016c28fc005b02c30016c1444005b05030016c0e3c005b049f0016c0e44005b03930016c196c005b050b0016c1174005b029d0016c2704005b061f0016c13ac005b00c90016c1ef4005b05b90016c0bac005b00c30016c371c005b002d006ec12c401bb0d43006ec240c01bb04a3006ec18ec1559005b83ce8016e0086005b80e58016e02fe005b81718016e0922005b80668016e0e2a005b82d18016e10ba005b84f18016e071e005b85828016e0a06) (ReplayFast.packedGroup 2 0x5783ce8015e13b6005780218015e0396005784e08015e02fe005781718015e04d60057814e8015e00ae00c3802d8030e09be00c3822e8030e097600c383968030e09fe00c382818030e071e00c3832d8030e15fe00c381598030e101a00c382888030e0eb200c3823d8030e057e00c3826a8030e0eee00c383bf8030e0c2e00c380818030e020a))))
def a4 : List (Nat × Nat) := [(17,0xafe0ff067030416a06102e813c08202e), (22,0x15fc1fe0e006082d012208e04001780ac04f02680b804001f), (43,0x7f8338182061027810406002e), (45,0x15502000ee06082d00c205e027810406002e), (102,0xaa816102f013c04001f), (115,0xafc0ce060824010006102780c004001f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f9002bc128c00af0963002bc013c06710029853c800a61a2a04a28012c276c004b05a10012c1864004b07f50012c0dac004b08610012c2204004b02c30012c0a74004b04d30012c137c004b00290012c081c004b07750012c009400af0555002bc0d0400af0bed002bc2b1c068d0029843d800a6057e0029814e800a609d200298281800a609a60029826f800a60fea002981aa800a6125a00298449800a60416002985f6800a60672002982a9800a60caa002980f5800a6085e054c8012c0a74004b02070012c1dd4004b01f90012c1614004b07bd0012c19340b05002180118008609d2002182818008609fe002181ba80086053a002182698008609be002181818008602fe002183ce800860396002186c68008604d6002180218008613b60021801680086004a0021819c8008600ae0021801480086004200ab826e802ae05ea00ab8288802ae032200ab8159802ae09c200ab8060802ae13ce00ab80db802ae0b4600ab82d0802ae06aa00ab8470802ae013a00ab8053829d200af09db002bc13a400af0503002bc13fc00af04fb002bc13d400af0807002bc134c00af04df002bc1fd400af036b002bc0c0c00af0101002bc02dc00af0cb3002bc168c00af05a1002bc269c00af0317002bc0b7c00af02dd002bc0acc00af0dbb002bc382c00af0c1b002bc0dcc00af0371002bc08041b790021814e8008604d60021801280086067200218274800860a060021827f80086005a002183ce800860086002182698008609be002181818008602fe002180148008608e20021826e80086035e0021820080086068e0021804b8008614ea002180108015e0682005780548015e0162005781aa8015e120603728010c13a4004305030010c13fc0043002d0010c1e74004309db0010c010c004301cb0010c0c0c0043017f0010c298400430c090010c0d54004300a70010c00ac004300ab0010c02b4004307290010c0dcc00430021002bc298c00af00fb002bc168c00af05a1002bc0b7c00af08e1002bc36fc1b750029814e800a604d600298012800a6067200298274800a60a060029827f800a6005a002983ce800a613b600298021800a6039600298269800a609be002983fa800a60606002980bf800a605c6002981ca800a609b6002980148015e03720057851f8015e0566005783e18015e09c2005784f38015e0002005785a38015e006205b08014c0a740053026b0014c0094005303390014c13a4005305030014c13fc0053002d0014c1e74005300430014c072c005309c10014c0c0c0053017f0014c0d04005300c10014c1f0c005304af0014c0d54005300a90014c28dc00530a750014c0dc4005302cf0014c025c005303470014c3074005302930014c3504005305530014c115c0ca900258274800960a060025827f80096005a002583ce8009613b600258021800960396002582698009609be002581818009602fe0025802b80096068200258060800960f860025851f800960a22002580d580096035a002580d48009609ba002583e080096068e00258012800a6037a002980e0800a606aa002983df800a601520029805f800a601860029853a800a6189e00298394800a6005200cb85318032e01f600cb82d18032e0b4200cb816f8032e01de00cb86dd8032e1b7e03728061c091c018703030061c134c018704df0061c1374018709db0061c010c018707f50061c0dac0187017f0061c0b8c018701010061c2554018703610061c08e401870187066a402fe057e00bf8631802fe010600bf853a802fe017e0a6e8060c0d040183079d0060c276c018304e90060c140c018304d30060c137c018307f50060c0c0c018302e30060c13840183099b0060c32cc018309e70060c168c018305a10060c2d1c018308e10060c36e4018300310060c0ebc01830b2f0060c246c01830c630060c11c4018302ab02874015e09d2005782818015e09fe005780168015e0f3a005784ed8015e0086005780e58015e09a60057826f8015e0fea005781818015e02fe005781718015e009a005781598015e0f86005782708015e1966005784f38015e0b46005782d08015e168e005784708015e00620057828d8015e0b62005781588015e055a0057802b8030605ea00c184b180306037600c180db803060f7e00c181aa80306048600c1843a8030614d60346802bc070c00af01ad002bc318c00af07cf002bc29d400af02d102b140136147e004d8288801360372004d80d581f02005b00790016c01f401b9002380bf8008e009a002383ce8008e0086002384ed8008e00ae0023803c8008e00fa002380618008e0046002d822e800b60c7a002d826f80332004700790011c01f4004700dd0011c13fc004705030011c0e3c0047065b0011c04c4004706ed0011c1e74004700430011c05fc00470aff0011c2174004704df0011c008c005b002d0060c0b2c0183044d0060c35b4018308070060c1ce409ed002d8082800b60206002d8135800b60396002d8159800b60a22002d815f800b60f3a002d8406800b6053a002d8376800b613b6002d84e0800b605c6002d823d800b60eb2002d83bb800b609aa002d830b800b6005a00c1816d8030601b600c180608032e0caa00cb82e88032e0b7200cb81748032e019600e1855b828ea0047026b0011c072c0047079d0011c010c004705030011c0e3c0047065b0011c05fc00470aff0011c0acc004705110011c28fc0047085d0011c137c0047080d0011c276c004702e30011c168c004707850011c008c01c3047b069f40376107a00dd839c812a2018703450061c1ce4067d005780268015e0f3a005784ed8015e00860057815d8015e0396005780bf8015e05c60057802b8030e061600c381be8030e0a1200c381c48030e0db200c386308030e071e00c384c08030e072200c382818030e13c600c3857d8030e09fe00c385828030e0b4600c382d08030e0f8600c3806180376140a00dd8068803760b6a00dd82dd8037607a600dd81e582b720187030b0061c11ec018707590061c26e406c9) (ReplayFast.packedGroup 3 0x2582858009606d6002580bf800960c32002584ed8009610c20025843d8009601560025807d800960062002582d1800960b4200258012802fe0f9600bf805f8030608e200c181cd8030612ba00c182d88030600520340805fc370c017f087b005fc0afc017f0881005fc1fd4017f049f005fc0e44017f0393005fc0dbc017f050b005fc0c0c017f03a3005fc0194017f051b005fc128c017f0317005fc015c017f004f005fc36ec017f0b6f019c402ae14ca00ab846a829a200af087b002bc0afc00af0881002bc1fd400af049f002bc0e4400af0393002bc13a400af0503002bc134c00af04df002bc0dbc00af050b002bc0c0c00af0029002bc0d0400af095d002bc11c400af04dd002bc019400af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4e90012c140c004b04d30012c137c004b036f0012c142c004b03030012c0094017f0e19005fc392c017f0e4d005fc2e14017f04e1005fc37b4017f0661005fc01b4017f0881005fc21ec017f054f005fc0afc017f0e43005fc21b406710025803a800960fea0025824f800960722002581c98009609d2002582818009609a60025826f8009606de) (ReplayFast.packedGroup 0 0x4b00750012c1fd4004b049f0012c0e44004b03930012c0a74004b))))
def a5 : List (Nat × Nat) := [(16,0x19c0c103f018408202e), (17,0x19c0c103f018409e041), (18,0x7f8338182061027010405e020), (20,0xe847172aa04b81ca03001780b402000e), (22,0x622060810406202e), (38,0x3b81600ad054823810802e), (43,0x25c0e5067030411e04e01800bc02000e), (85,0x55409704780bc041017808003e00e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24303df401ae002e006b8036801ae0b62006b8171801ae0576006b815a801ae1b6a006b804a801ae04d2006b807a801ae01e6006b81cd801ae1512006b84ad801ae0d62006b8388801ae0a26006b8395801ae092a034c8001c140c000704ff0001c1cb4000704df0001c0ad4000702c50001c2a9c00070e3d0001c11c4000709ed0001c000c0ffd0069800b801a6056a0069803a801a6150600698055801a600da090e802ec008400bb0023002ec05fc00bb0049002ec365400bb0005002ec005c00bb000f002ec01d400bb02e3002ec127c00bb06d9002ec218400bb0007002ec18cc00bb0391002ec142400bb0881002ec21ec00bb051b002ec16c400bb03a3002ec29c400bb039b002ec1c1c00bb04df002ec1cb400bb04ff002ec017400d3069d0034c2d1c00d305a10034c0f0400d300690035c122c00d7056f0035c27b400d7006b0046c139c011b00c7061e401a605c60069816b801a601d60069838981a3a00bb039b002ec0e8c00bb0707002ec0b0c00bb029d002ec09a400bb0483002ec008c00bb017f002ec365400bb0017002ec03ec00bb0101002ec056400bb0b17002ec299400bb02b9002ec0eec00bb03b3002ec117c00bb0701002ec201c00bb005d0034c13dc00d3056f0034c01a4011b020b0046c1b3c011b05850046c0e1c011b02eb0046c02bc0f71006983ad801a618a600698258801a6040e006980fc812da00bb072d002ec09a400bb0075002ec017400d300690046c12c4011b0a750046c1cac011b008d027240126001e00498002801260042004980118012602fe004980248032e071e00cb836c8032e0a1200cb82418032e1c0a00cb81348032e101600cb85828032e063200cb84098032e0fee00cb807d8032e0c660b228024c01d4009305030024c13fc0093072d0024c204c009304df0024c1f74009301d90024c36cc0093022f0024c38140093047b0024c30cc009308210024c1314009303450024c361c009303650024c0cfc009301150024c3104184d000f80028003e00ea000f80108003e0046000f80bf8003e05c6000f81658003e001e00498284801260712004985db8012612f60049836c8012618c2004982268012619fa004981c78012607220049826f801260a06004982628012609fe0049865180126140a004986e2801260452004980188012606ca004983308012613d20049827080126101e0cc08007c0b2c001f040d0007c1044001f02bb0007c01d4001f00230007c05fc001f02e30007c120c001f0e050007c09a4001f029d0007c33d4001f080b0007c14ec001f0d950007c003c00930c890024c00940093038f0024c2184009300070024c21ec0093051b0024c16c4009302bf0024c0ab400930a710024c137c0093072d0024c11cc009304e50024c201c0093004b0024c35b4009301d50024c1634009301ef0024c13dc009304650024c1a9409610025814e800960a060025827f800960ffa002583968009609be002583308009600da002584408009610f60025849680096158e00258161800960096002584818009612ae0025841e800960952002586168009603a2002583e78380a001f080b0007c33d4001f02cb0007c003c004b038f0012c140c004b04ff0012c1cb4004b04df0012c1984004b006d0012c2204004b087b0012c0b0c004b02bf0012c21b4004b0a310012c0744004b01ff0012c095c004b01a702974003e1b2a000f814e8003e0596000f81718003e093e000f832d8003e10c2000f81c88003e0a16000f84408003e10f6000f81c98003e057e000f84368003e000e000f828d8003e0b62000f85388003e0736000f826f8003e0e5a000f86b68003e0096000f80278003e09ca000f82518003e181e06968003c03e4000f003105a34001600ea00058010800160046000580bf8001605c60005870c800161c960005824280016004a0005815a800161b2a0005802480016000a000782088001e081a000781658001e0196000781348001e053a000781068001e1032000785088001e0d5a000782e38001e1012000781458001e0506000781148001e0432000782188001e1766000784638001e0f1e000780038003e147a000f86f68003e09fe000f82398003e1ada000f826a8003e0916000f82818003e0c76000f84038003e0012000f808a8003e071e000f827b8003e1856000f833981cd2000f02b50003c28c4000f04ff0003c140c000f04e70003c1414000f063b0003c0e3c000f06d90003c141c000f00eb0003c036c000f051b0003c16c4000f09270003c003c000f000704014036e093e00db81c88036e072600db807c8036e187e00db86ea8036e052208988065c0b2c0197040d0065c1044019702b50065c01d4019705090065c2edc019700bf0065c1b640197044d0065c1d2c01970a110065c0e3c019704df0065c37b4019702770065c140c019706610065c13fc0197006d0065c21c40197087b0065c0d4c019702bf0065c0824019701e90065c2dbc0197033f0065c28c4019701ff04fb4001600920005815a8001600ea00058726800160ede00058413800160a1200058102800160422000583c38001606a60005836c8001606be000581c7800160a060005827f800160e5a000586ec8001609be000586f680016125a00058036800160a36000582d880016055a0005805f800160e96000585088001604de00058138800160182000581b28001601860005819f80016012e0005839280016000a00cb853a8032e014e07288061c0ac4018704510061c0bcc018701a30061c2e841c7900c1815a803060e5a00c186f6803060b6200c181568030609be00c182fe80306000600c182548030608e200c1822880306055e00c180d1838a2017f022b0497401260826004985bd801260e7a004983cb801261c4e00498145801260f7603008012c3864004b0e4f0012c0154004b041305be4008e057a002380218008e00920023870c8008e0f3a002387278008e17ae0b7c8010c008c004304e90010c0dd4004305030010c0084004b0025005fc21e41561) (ReplayFast.packedGroup 3 0x4710025c0abc009700610025c38a4009707110025c07440097072b0025c081c009709030025c255c009701f90025c1d6c009707fd0025c161400970c2d0025c12dc0097004b0035c0a5400d707bf0035c1f3c00d706490035c367c00d701a3025440146053a0051827f80146056a0051815d80146152a00518028801ae0ffa006b8644801ae12c2006b84ae820f20017029d0005c09a4001704830005c140c001704ff0005c1cb4001704df0005c005c001702b50005c0aec001702e30005c01b400170db50005c16c4001700030005c20f4001701d10005c01ac001704710005c002c011b08010046c27b4011b02290046c0974011b07ff0046c30ec011b028d0046c0024011b04a90046c091c011b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x230007c0b8c001f000f000bc0124002f005d000bc0e3c002f0503000bc13fc002f072d000bc137c002f0069000bc25ec002f0023000bc140c002f04ff000bc1cb4002f04df000bc01a4002f017f000bc3654002f00170025c0ad4009702bb0025c01d4009704830025c09a40097029d0025c002c009708810025c21ec009702c30025c01440097) (ReplayFast.packedGroup 0 0x1f00050007c0084001f))))
def a6 : List (Nat × Nat) := [(1,0x34e03fc19e08401800bc05a020008803801a009), (2,0x18207e030810405e01e), (3,0x1ac42220e0040008003e00e), (5,0xd3812f07f833c182084030817c0a8030017808003e011), (7,0x18208403f018408202f), (16,0xce06081f80c2041), (17,0xcf0608184082021), (18,0x69c07f83b81bc0c105b02d406002f010007c02200e), (40,0x65e07f837818206102f80c005e027010007c022007), (95,0x1fc0e0068833c18209f), (96,0x31104401d00e505c02c010804901800bc040011), (97,0xd380ec07403941920c105c02d01600a9044010402200d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a50035c023400d700950035c28ec00d703e10035c042400d703df0035c21ec00d705a70035c006400d7001d0035c0f2400d50095808780256023e0c2a8046c11ec011b07dd0046c0ad4011b03e30046c3454011b0c2b0046c04540f59006b837b801ae1476006b81ed801ae0212006b81ef801ae14c6006b82d3801ae076e06f88034c055400d30153037b4017601ee005d827f801760a06005d81c78017600ea005d80bf801761016005d800b8017608ba07708004c008c001300050004c0b8c0013079d0004c0aec0013000f0004c002400bb04ff002ec140c00bb038f002ec008400bb005d0034c138400d30081000b401760012005d827f801760a06005d81c78017605c6005d83ce801760576005d8007801760fb2005d80028017601ee005d8136801760396005d80118017602fe005d822e8017607ce005d80258017602ce005d83af801760b4a005d802c8017605ca005d85078017609ca005d841c801760962005d80aa8017602a6005d830f80176027a0a3a802cc117400b304ff002cc140c00b3038f002cc144400b30a3f002cc2a5c00b30d43002cc139400b30b3302584012e0a06004b81c78012e0db2004b81718012e0f3a004b815d8012e001e004b81368012e0d3a004b839a8012e0b42004b86328012e1c1e004b870880a32002f00f7000bc05fc002f04df000bc266c002f04e1000bc005c009709e7031e4008609fe0021828180086071e0021836c8008603960021867b8008619f2047a8004c00840013038f0004c140c001100218016800860f3e002183968008605c6002183ce800860576002180078008603960021801180086000a0021836c80086002e0021815a8008619ee0021867d811ea002f017f000bc31dc002f04df000bc03dc002f099b000bc1384002f08d1000bc243c002f015d057340026005a0009813680026039600098171800260f3a0009815d80026001e000983ec800260a220009851f80026000a0009807b800260046000981768002602fe00098010800260ffe000980048005e18ca0017800b8012e0862004b85058012e1816004b82058012e12e6004b83e08012e132a004b80d58012e0ba6004b82548012e0ffa004b808a8012e012e004b86098012e09de004b81538012e048a028c8004c1cb4001304df0004c0afc001302e30004c1e74001302bb0004c003c0013026d0004c08a40013022f0004c20040013099b0004c138400130cc30004c327c001309e70004c12a4001300590004c248c001301150004c002400970c6302e24005e0042001781368005e0396001781718005e0f3a0017815d8005e001e001783ec8005e0a220017851f8005e18ca001782188005e1416001786058005e12e6001784ca8005e002e004b81538012e048a028c800bc0b8c002f079d000bc0aec002f000f000bc1f64002f026d000bc072c002f0a3f000bc1444002f0021000bc3194002f0431000bc282c002f040b000bc1f04002f05d3000bc1ff4002f0005000bc03dc002f07ff000bc06ac002f04a9000bc0454002f0097000bc304c002f072d000bc137c002f002d000bc008c002f017f000bc0e14002f0c61000bc0e44002f004b000bc266c002f001702704012e04da004b80e58012e05c6004b83ce8012e0576004b80078012e0fb2004b82888012e18ca004b82188012e1416004b851f8012e1816004b84b98012e0c8a004b816d8012e0816004b83e08012e07fa004b80028012e01ee004b80118012e19ee004b82ac8012e18d6004b810d8012e031e004b81128012e1b7e08c28010c1cb4004304df0010c00b40043026d0010c072c004302e30010c1e74004302bb0010c003c004307d90010c144400430a3f0010c0014004300f70010c008c004302ed0010c05fc0043022b0010c206400430a1b0010c3194004308010010c25cc004304310010c10cc004304ab0010c101400430c0b0010c10b4004307c10010c1374004302af0010c06e4004304090010c12bc00430c790010c332c0043083d0010c1c44004308130010c18ac004301270010c02a400430cf70010c1d64004301e90010c085c0043021b0010c34cc004308cb0010c2314004300eb0010c053c143d00058171800160042000580028012e0f3a004b815d8012e001e004b86798012e0a12004b836c8012e071e004b82818012e09fe004b83968012e09be004b80028012e0042004b81718012e0f3a004b815d8012e001e004b86798012e0a12004b836c8012e071e004b82818012e09fe004b80168012e04da004b80e58012e0fb2004b82888012e147e004b80118012e02fe004b80248012e19ee004b81178012e08f6004b810b8012e0432004b810d8012e18ca004b86998012e0716004b8025801760fce005d852c801761482005d83298190a009702e30025c1e74009702bb0025c003c009701cb0025c09b4009700490025c08bc00970c650025c10c400970cf70025c11ec009702cb0025c33cc009705090025c1b640097038f0025c140c009704ff0025c0e2400970c610025c0e440097097b0025c1f64009705110025c28fc009703650025c282c009701110025c3714009702d50025c302c0097040b0025c0404009709730025c1f04009704db0025c31b40c8900498171801260f3a0049815d80126001e00498679801260a120049836c80126071e004982818012609fe0049839680126071200498630801260722004984bd8012604da004980e5801260fb200498288801261382004984cd801260642004986618012613ce0049819f801260b460049800b8012606ca00498115801261436004981b48012612ea0049807580e32002f079d000bc279c002f04ff000bc0afc002f0cb1000bc0024002f0115000bc3714002f0059000bc318c0b89000f836483142000b00210002c008c000b017f0002c0b8c000b00050007c0aec001f000f000bc0c14002f04bb000bc20dc002f0b7b000bc2e3c002f0c51000bc137c002f0483000bc0764002f022f000bc1314002f0b71000bc1eec002f00fb000bc1b6c0601) (ReplayFast.packedGroup 3 0x2dd000ac187c002b0657000ac2114002b04ef000ac2fa4002b076f000ac209c002b0211000ac14940949001381758004e05ca0013827f8004e0a06001381c78004e093e001381c88004e07260013832d8004e0a160013803a8004e0f5e001381748004e141e0013859c8004e09ca0013800980056002a00698413801a603d200698034801ae0962006b80ed8340200bb0005002ec05fc00bb0023002ec13fc00bb0503002ec0e3c00bb0a57002ec1b6400bb0009002ec01d400bb07af002ec0b8c00bb00f7002ec017400d707dd0035c076400d7022f0035c342c00d7047b0035c1d6400d705790035c1dfc00d707770035c139c00d702ad0035c03ec00d701030035c059c00d705050035c1d7c00d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe190009c0014002700090009c1ebc002702e30009c0bb4002700bf0009c2844002702710009c09cc002704ff0009c140c0027038f0009c008c0027017f0009c011400270d950009c1884002700750009c35d4002704df0009c392c00270d230009c10c400270a570009c1b6400270013000ac1d7c002b0167000ac168c002b05a1000ac0f54002b) (ReplayFast.packedGroup 0 0x9c01740027))))
def a7 : List (Nat × Nat) := [(2,0x6081f80c2041), (4,0xcf060818408202e), (7,0xe0067827810a02e), (9,0xc460cf06081ec0c2041), (11,0x6b12bf02400fe06102080c004001f), (16,0x311838019e0c104882100fe02e), (36,0xaa80cf060824010007e03080c005c020), (37,0xcbe160080033c160080030817805c020), (44,0x31195fc2fc0ee07202c011c08404001fc0bc02e), (46,0xc460cf060818408201f), (74,0x2c20800328134092030)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83d0009c12a400270a470009c35a4002709170009c0a040027018703084002608f6000986c0800260f920d628002c03dc000b02bb0002c05c4000b080d0002c008c000b07710002c2784000b0a85063d4000602fe000180028000600020009825e800260012001383ce8004e0576001380218004e002a001384068004e13ba001380118004e0ee2001380098014e0102005383968014e01ce07f4800ac0014002b0001000ac0024002b079d000ac010c002b02bb000ac072c002b04bd000ac05fc002b02e3000ac005400a704df0029c117400a704bb0029c1cb400a704d30029c1f0c00a70d370029c1dc400a704110029c103400a7001b0029c007c00a709810029c31d400a70d350029c168c00a705a10029c2b9c00a7015d0029c366400a70d9b040140056000a00158000800560012001583ce8005600860015825e8005602fe0015800a8014e0c7a0053806680daa00470cd9018b40056000a00158000800560012001583ce8005600860015815d8005603960015825e8005605da001580bf80056002a002381c78008e1302002383fa8008e129a002383b88008e019a002381c88008e09f60023841b8008e005a002382d18008e0b42002386988008e09ea002383e18008e05ba0023823d8008e0eb2002384038008e0eee002386c48008e1b02002384d98008e10020023860f8008e18c20023802d8008e01be002380758008e0ebe002383e48008e09de002382838008e05d20682800ac0014002b0001000ac0024002b079d000ac010c002b02bb000ac072c002b04bd000ac0bb4002b017f000ac3464002b0303000ac13a4002b07c3000ac140c002b04ff000ac00b4002b0013000ac0054004700fb0011c059c0047075f0011c1694004702eb0011c008c00a7047b0029c1d6400a707770029c26cc00a706170029c025400a70053002ec017400bf0a3b002fc054400bf0153002fc187c00bf0355002fc050400bf03d1002fc233c068d005d8002801760002005d8004801760f3a005d802180176097a005d81f3801760396005d80bf80176027e005d809e80176026e005d81a3801760c3e005d81b88017603da005d846e80176128a03548029c0dcc00a7062d0029c052c00a70c2b0029c04241475002380028008e02fe002380008008e097a002382d28008e05d6002383af8008e09d2002382818008e09fe0023827d8008e09ea002381818008e0cb6002382858008e0012002383ce8008e0086002380e58008e1a560023830f8008e0cae002384648008e0282002381e88008e06e2002381a38008e1a12002384668008e06e6002380a780d52002b0001000ac13a4002b0503000ac13fc002b04fb000ac13d4002b0807000ac0014002b0009000ac0c0c002b07c3000ac1e74002b0043000ac072c002b04bd000ac05fc002b05a3000ac1684002b0dbb000ac3734002b0c1b000ac0dcc002b0d0901b84004e0086001380bf8004e05c6001384688004e168e001380ae82b9a001302ed0004c0024002700450009c010c002701850009c0dac002704d30009c1fd4002704df000a40026056a0009840a836b2000300050000c0bb4000302e30000c008c000300090000c1ebc000300750000c004c000304fb0000c1cb40003079f0000c13d4000304df0000c201c000300150000c0e3c000305030000c0174000300f70000c2b5400030e190000c0114000303910000c02fc000304790000c296c000303930000c1d2c00030a110000c2c4c000304330000c09bc000302770000c09c40003050b0000c013c0003006d0000c19840003051b0000c16c40003076f0000c0ab4000302110000c0304000307ff0000c030c000304a90000c1894000300010029c200400a704dd0029c0884198d004f83968013e09be004f84408013e10f6004f80278014e0946005380328014e00be005382388014e12ba083c8027c0afc009f00530027c013c00d307fd0034c12a400d3086d0413401760026005d83968017609be005d80048017600ea005d801180176000a005d802e801a601f60069807f801a6155200698022801a6098a00aa802ec001400bb0023002ec002400bb0013002ec1e7c00bb072d002ec137c00bb0015002ec0e3c00bb0503002ec01d400bb07af002ec0bb400bb017f002ec0b8c00bb05a3002ec168400bb02df002ec017400d30e190034c011400d30e4b0034c121400d300bf0034c11e400d30a5b0034c321c00d30a110034c1d7c00d305a50034c2c4c00d3026f0034c09cc00d303cd0034c0bac00d303d50034c142c00d30add0034c0e4400d303930034c318400d30b390034c01b400d306610034c1dbc00d3020f0034c081400d305430034c1c4400d3014f02834017602fe005d8011801760b42005d82d1801760026005d827d8017609ea005d8403801760e5a005d826f801760f3e005d80048017600ea005d8002801760f5e005d82628017617fa005d83af801760b4a005d81e68017607aa005d85218017615ba005d852280e42002b0075000ac05fc002b0621000ac35d4002b0045000ac1314002b0bfd000ac234415cd001380048004e00ea001380028004e0f5e001380118004e05da001380bf8004e05c60013827f8004e0a06001381c78004e0db20013802e8004e1c32001380228004e1c960013805f8004e1a46001386ba8004e1b2a001385088004e09be001383108004e04e6001381388004e0026001582d28005602ce001582d08005605ba0015800a801a61a4e006985f4801a60c3e00698422813ba002b0023000ac13fc002b0503000ac0e3c002b0005000ac0024002b017f000ac0174002b0045000ac3654002b0621000ac004c002b05a5000ac059c002b05a3000ac0b7c002b05a1000ac3864002b07af000ac0b8c002b02ed000ac02fc002b0a11000ac09cc002b026f000ac01d4002b0d75000ac137c002b0e4b000ac348c002b0433000ac1b64002b076f000ac209c002b020f000ac0814002b0781000ac1e0c002b0507000ac1474002b0763000ac2414002b04d5000ac19140cfd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x50b0009c0acc002706190009c2954002702750009c156c00270d3d02bc4001601ee0005815d8001602e200058000800160cba000580028004e03b200138009800560c32001584c0800561382001581f380056137a00158353834da002700010009c1974002700050009c0764002700f70009c05c40027050b0009c3164002702e30009c1dc400270afb0009c307c00270aff0009c2a340027094d0009c20dc0027072d0009c16840027075f0009c16940027038f0009c0e44002704df0009c0b74002705030009c0e4c00270d310009c35cc0027047b0009c315c002708050009c2f3400270b030009c16d4002705bb0009c1ecc002702d30009c2c34002700090009c2f94002700710009c01cc0027) (ReplayFast.packedGroup 2 0xb00f70002c0004000b0c5b0002c3164000b00050009c0c0c002707f50009c3284002703e70009c00540027001304064005602e2001581718005615c2001585a38005602ba0ae68009c11ec002701d90009c03dc002702bb0009c05c4002700010009c19740027))))
def a8 : List (Nat × Nat) := [(0,0x3040c2041), (2,0x33818207f030815004001f), (4,0x3901820b4048821008002e), (10,0x1ac40fe06102a008003e00e), (17,0x33813c09004001fc040010), (39,0x74238b9978c4412e072833c18209f04200c005e00e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1001ec1974007b02e3001ec1424007b0b0f001ec0b1c007b0c61001ec391410fd00378000800de057600378725800de002600378010800de1422003783ce800de000a00378177800de053a00378284800de06ea0037836c800de071e00378281800de09fe00378396800de09be00378432800de00e60037803b800de095200378190800de03360d6e8010c316c004302870010c0a2c0011000580008001605c60005817680016000a0021870c80086008a00218725800860f3a0021815a800860f5e002180098008600420037840a800de017e0a108010c0004004300050010c386400430e4b0010c1e74004307af0010c004c004300450010c01dc004302b50010c0bb400430c5b0010c1974004302e30010c0084006f0009001bc0a2c006f01d1001bc0754006f0a11001bc12f4006f02c7001bc3914006f0ca7001bc24ac006f0e2d001bc131c006f052b001bc140c006f0d71001bc137c006f0805001bc2e0c006f04fd001bc309c09f10021800080086000a0021870c800861c96002183ce800860f5e0021800980086008a0021803b80086056a002180b88008605da0021862c800860cba0021817180086050e0021815180086054e0021850880086097a00218163800861c8a0021865380086125600218716800860a060021826f80086071e002182748008611720021836c800861af600218280800860a0e002182778008610660ad08009c316c002702730009c09dc00130c950004c1a9c0013019904454001605da000580008001605760005807b80016000a000983d5800261712000985ca800260966000985ec8002609fe000986bc800261ae20009826f80026100a000982818002609fa00098009800260042000983d780026001200378274800de0ed6003783ee800de09f2003786d9800de00e600378279800de17020c268004c0084001307af0004c001400130b890004c0aec00130bd90004c2e54001304df0004c004c001300010004c35c40013003d0004c00dc00130009002dc143400b704ff002dc140c00b7038f002dc35e400b704fd002dc12cc00b70805002dc0af400b700f7002dc05c400b70c59002dc197400b7005b002fc1d7c00bf05a5002fc012c00bf069b002fc145c00bf00d1002fc0f6c00bf0155002fc2a8400bf009305e74016e0a06005b81c78016e02ca005b86bd8016e117a005b82da8016e0b76005b80388016e09ce005b83bc8016e09e6005b811c8016e11d605048025c0f3c009701410025c297c009705bb0025c2f3c009701650025c02940b49002180028008617120021815d8008617b2002185ca8008609be00218009800860012002180ec800860002002186bc80086057a002180b88008605da002185dd800861b020021867b800861afe0bdc8009c0764002702bd0009c0aec002706c70009c36bc002704c5067b40026000a000985c4800260576000985ec8002603b20009815e80026078a000981e380026060a000980048004e0e1e00138386833da001301710004c03dc0013063d0004c059c001305a50004c1d7c001301050004c03fc001300fb0004c0c14001300050004c2e24001304ff0004c140c0013038f0004c127c001303910004c0e4c001302bb0004c2f64001301d90004c12cc001308050004c2e54001304df0004c000400130d790004c00dc001302bd0004c19740013050b0004c0b8c001300130004c002400430cf70010c1ecc17b9001381828004e1ae2001386bc8004e09fa001380ec8004e09fe0013862d8004e18b200138009800861542002180498008609ca002180f08008606ae00218449800861176002180a78008609f2002180388008606f6002185258008603d600218151814da002703c70009c316c00270c590009c0294002703570009c0784002703490009c02440027087b0009c1e34002700710009c0fa4002703a90009c16240027006703794001601ee000580b88001600020005817180016000a001381828004e08ba001383cf8004e0c7a0013826f8004e1af20013807d8004e01fe001380b38004e019a001383af8004e0b4a001381b58004e0096001383ee8004e0042001380098016e0ed6005b86d98016e0e5e005b85328016e15da0a688025c18f40097045d0025c137c009700cd0025c0dac009703b10025c00040097079f0025c35e4009704fd0025c03ec009700f90025c17fc009708050025c0c1400970c590025c2664009703190025c299400970a690025c36540097090f0025c024c009700a50025c072c0097026d0025c1f640097007b0025c1ad409e50005807b800160576000580b88001600020005862c8001605c6000580028012e00b6004b86288012e00be004b81598012e1016004b84cd8012e12ee004b84b88012e04da004b827f8012e0a06004b81c78012e07ce004b80258019601f6006580b3801960ebe006582d28019600b2006585078019609ca0065841c801960962006580aa80196014a0065830f8019607a20a62802fc03dc00bf0171002fc1dc400bf0015002fc1cb400bf0813002fc0e3c00bf04df002fc140c00bf0d73002fc017400bf0c7b002fc279c00bf05a3002fc168400bf0db9002fc1ca400bf03bf002fc0f0400bf0a8b002fc00c40a35005d803b801761506005d85328017614d2005d84878017600da0aec802dc001400b702d9002dc03dc00b702bb002dc05c400b702ed002dc000400b702e3002dc0ad400b701d9002dc014c00b70013002dc1dc400b70837002dc1cb400b707dd002dc1dac00b7047b002dc137c00b70db3002dc12a400b70cf7002dc20f400b70073002dc2e04184d0053862d8014e18b2005386578014e1a1a005380ef8014e0db2005381c78014e0a06005383fe8014e1b6e07108009c0764002706c70009c0acc0027076b0009c36cc0027047b0009c1d6400270cf70009c1ddc002704c50009c1cbc002704df0009c13c40027072d0009c13540027048b0009c2014002704ff0009c35c40027077f0009c13f400270d6d0009c13cc002701150009c049c1855) (ReplayFast.packedGroup 3 0x3d8403800f60472003d8373800f60aba003d815e800f610ae003d82b3800f605ba003d811e800f605a6003d837281baa006f0001001bc316c006f02e3001bc0aec006f079d001bc00dc007b0413001ec12ec007b0837001ec1bb4007b0b7b001ec0154007b04df001ec13fc007b012f001ec04c4007b029d001ec3894007b0479001ec1ae4007b0503001ec0c0c007b0aa9001ec3804007b09d901c7400de0576003783ce800de1c9600378000800de18b600378009800de004200378508800de006e003d8004800f60592003d80e8800f603aa003d80ec800f61c9e003d840a800f6007a00458106801161c9a004582e3801160596004586bc80116057a0a30801ec0764007b02c9001ec0014007b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x55870c80156007a0055818c801560fee005583198015619e2005585328015615da0a688022c11ec008b0d5b0022c305c09dd003d862d800f60826003d81fa800f607ee003d841b800f60dda003d85c7800f618a2003d8185800f61ae2003d8097800f605ce003d815a800f603b2003d827e800f60f76003d8363800f609ea003d8180800f61aa6) (ReplayFast.packedGroup 1 0x55807f8015601f60055827f801560a06005581c7801560db2005581718015600020055800280156006e))))
def a9 : List (Nat × Nat) := [(2,0x3040fe061), (4,0x8003041660b004f8238108040), (9,0x1de0c104f8238108040), (16,0x1a20c104f8238108040), (27,0x30413e061), (30,0x38018209e04281f808001f), (34,0xed610006082f81680b004882100d2040), (37,0x4c810007f03b81780ae04f01a00cc03e00e), (41,0x19e0c105a81fc080010), (42,0xc461610608240100061018008002000e), (46,0x2aa02400bc02f010007c02200e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49839680126114a0049826f801260082004980288012613a60049802a801260642004984bb8012618f6004984f180126009207f4802ac274c00ab01cb002ac0e3c00ab0503002ac13fc00ab0c57002ac201400ab08a5002ac25ec00ab047b002ac1f0c00ab0cf7002ac1d6400ab0777002ac260400ab098d056940146000a00518003801460a120051836c80146071e005182818014609fe00518000801461ae6005180208014618ae00518402801460e5a0051826f80146114a0051832e8014618c2005181c88014605c60051801b801461c32005184bd80146007a005182628014600160051823d80146005e005181ba8014615a6005180668014617ca00518068801460266005180388014600e60051849d8014616160051858380146107a0051825480146054600518236835a200830c5b0020c316400830caf0020c077c008303530020c36dc06bd002f83ee800be0e5a002f826f800be098a002f8452800be18ae002f83b5800be1b66002f8402800be0952002f841e800be15a6002f80378309a001705090005c1b640017038f0005c140c001704ff0005c1cb4001704df0005c13140017005d01904001e05c6000780008001e000a0007801b8001e1c320007801e8001e18b60007862c8001e053a000780178001e056a000780208001e00be000780228001e0a52000780058001e09fe000786b88001e0a060007827e8001e071e0007827a8001e0db2000784038001e00b6000780038014600a2005582418015604d2005583598015619e6005582a9801561b2a0055803b801560c6600558430801560f46005582d8801560a360055843d8015611020055807d801560736005581d18015615fa00558532801560e0a0055804782f3a00a302e30028c000400a300370028c0a7400a3002f0028c0ad400a30e190028c010400a300050028c00f400a3005f0028c011400a3000b0028c13fc00a305030028c0e3c00a306d90028c016c00a3065d0028c277400a30aff02744002e006e000b870c8002e05c6000b80008002e000a000b801e8002e005e000b815a8002e00be000b80208002e053a000b83968002e0f3e000b826f8002e0016005184e98014613ae0051863d8014613c6005184ed8014613ce00518274801460b46005182d0801460a06005186b9823820017072d0005c137c0017079f0005c00dc00170e190005c0b8c001700010005c00140017003d0005c00bc001702b50005c017c001700410005c31640017065d0005c01dc0017005d0005c2a0c001702e10005c276c001706330005c19f40017038f0005c140c0017000b0028c35cc00a3087b0028c220400a30051002ac11c400ab0061002ac0ea400ab0bcf002ac023c14cd0045862d80116082200458206801160596004586bc8011608420045820f801160a760045829a801161116004584e0801160592004580e88011603aa0a308017c0a74005f02e30017c0004005f00050017c00dc005f0e190017c00f4005f0c5b0017c3164005f002f0022c0b2c008b0d790022c32bc008b0d1d0022c077c008b04fb0022c1cb4008b079f0022c2294008b01d90022c13d4008b04df0022c2fac008b08070022c1314008b0045002ac1f7400ab0483002ac09a400ab022f002ac2e4400ab0c87002ac1f9400ab0503002ac231c00ab038f002ac1b6400ab0633002ac141c00ab09eb002ac05dc00ab00fb070540116006e0045870c801160002004586bc801160e5a0045826f80116098a0045816580116114a004583cf8011618b20045862d8011603be004586578011613b6004586508011613d6004580668011617ca00458068801160266004582da801160b7600458439801160b46004582d08011607a6004586db801160796048e8017c0a74005f02e30017c0004005f00050017c00dc005f0e190017c00f4005f065d0017c142c005f0c5b0017c14a4005f00650017c0154005f02bd0017c00bc008b0b890022c2e54008b04b30022c2f64008b0ab10022c35c4008b04df0022c2014008b01d90022c1e6c008b05030022c13f4008b0d670022c3594008b05710022c305c008b0bdd0022c0e3c008b04f30022c13e4008b02cf0022c1b64008b04690022c016c008b00450033c13bc00cf00670034c309c00d30d610034c050c00d300d50034c048400d3045303444019e053a006781358358a00ab0001002ac00dc00ab0e19002ac0b8c00ab0005002ac00f400ab0065002ac316c00ab0529002ac0a7400ab00550033c1cb400cf08130033c137c00cf01d90033c11ec00cf079b0033c359c00cf0d650033c276c00cf083d0033c12a400cf00670034c09ac1ac5006782348019e170e0c26802ac000400ab0037002ac386400ab02e3002ac001400ab003d002ac019400ab04ff002ac015400cf05030033c016c00cf06d901c74019618b60065829480196053a0065802f801960f360065830c8019604d60d62802fc203400bf080b06794016e053a005b81718016e0002005b80028016e006e005b870c8016e007a005b80bb8016e02f6005b82838016e0fa604ee802ac13fc00ab0503002ac0e3c00ab0001002ac316c00ab0529002ac0b8c00ab0005002ac00dc00ab0e19002ac00f400ab065d002ac015400b70715002dc2c1400b70aff002dc1e6c09d10055827f801560a06005580008015618b60055829480156053a005580a48015600aa005b802f8016e03b2005a802fc041400bf00fb002fc13fc00bf0503002fc0e3c00bf0037002fc386400bf0001002fc197400bf050b002fc0b8c00bf0319002fc138400bf07f7002fc18cc00bf0aff002fc1e6400bf04d3002fc120c1645005b81c78016e0db2005b80008016e18b6005b82948016e053a005b81718016e000a005b801b8016e1c32005b801e8016e0cba005b823d8016e0f36005b82b88016e182e005b82748016e059e005b82778016e08a60afe802ac13fc00ab0503002ac0e3c00ab06d9002ac0b8c00ab0001002ac001400ab0037002ac386400ab003d002ac04c400ab0055002dc07640089) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x97b001ec1334007b0043001ec05fc007b0c5f001ec3174007b04ff001ec3794007b0ce1001ec140c007b04fd001ec0e3c007b06d9001ec1424007b0d37001ec2bc4007b04e9001ec37bc007b0a77001ec29ec007b07dd001ec08bc007b026d001ec0b44007b0de9001ec37ac007b0c65001ec3574007b0a3f001ec129c007b0805001ec13cc007b0b9d001ec2bd4007b00b1001ec13bc007b0501001ec141c007b029f001ec07d4006f025303574001e05c6000780008001e1bf2000784bd8001e099a000780218001e0576000780bf8001e18be0007862e8001e18a2000780028001e09fe000786f28001e19c2000782818001e09fa000781c78001e09ea0007836c8001e100e000782848001e1a6e000785788001e09d2000783ec8001e04da00078003800de0ee2003784cd800de09e200378402800de002e0037853b800de14f6003786f4800de1bd6045e800bc317c002f04cd000bc0b24002f0079000bc355409e5000780008001e099a000786fc8001e00860007822e8001e0632000780408005a000b00010002c1334000b0df90002c010c000b017f0002c1cb4000b079f0002c204c000b09770002c137c000b00810002c2694000b09a10002c279c000b02cb0002c374c000b0a770002c140c000b09a301c74000605c600018000800160cba000580028001e006e0007870c8001e007a000780038012606fa00498284801260db20049863080126071e004981c8801260a060049827f801261ae6) (ReplayFast.packedGroup 0 0x1ec001c007b01cd001ec0b8c007b0001001ec37e4007b))))
def a10 : List (Nat × Nat) := [(0,0x182061), (2,0x31102400c205e), (3,0x7f02400c202e), (5,0x3f812007e02f00bc04001f), (11,0x5fa2e883b81800b4047021006202e), (23,0x1bb8c440cf06082d012208402f00d005e01f), (27,0x2000fd07d03e41ca0bc), (30,0x62307f018406002e), (32,0x7f02d40fc040), (34,0x100070030416a09e048010004000e), (42,0x3771ac01fc0e006082d013c09104200d005c01f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6182d080186079a00618030801960a12006581c5801960db2006586308019601c6006581c7801960722006582818019615ba006584418019601d207288030c000400c304cd0030c37e400c300430030c05fc00c301010030c168400c303cd0030c168c00c30c5d0030c0fb400c3050b0030c169400c30af10030c0f5400c3038f0030c2b7400c305150030c140c00c303910030c220c00c303930030c318400c304ef0030c04ec00c301370030c2f3c00c3015302514014605c600518000801461bf2005184bd80146007a0051802f80146106e0051802d8014605ca005183cf80146099a005180218014602fe0051802880186071a006181c3801860b4a006183af80186072200618030801960202006582d1801960b42006581ea80196079a0adc8028c0b8c00a300010028c37e400a3097b0028c00f400a3005f0028c20dc00a3005b0028c0b9400a3079f0028c133400a300430028c05fc00a30c5f0028c317400a300510032c019400cf05a50033c1d7c00cf0adb0033c2b9400cf00610033c040400cf05a10033c33fc00cf03cd0033c0784091d0065802880196000e006580e680196007a0065841b801960f86006580248019604e60065828880196147e006581438019600c60065802d80196086600658171801960002006586fc8019612f600658266801960086006580bf8019618be0065862e8019606a6006580ee8019603c2006580d480196035e006586ae801960a32006585e38019606be006583f6801960812006584be80196099e006586648019602020065862b80196100a08248028c001c00a3003d0028c20dc00a307c30028c073400a300490028c09cc00a30a3f0028c0b0c00a305110028c0a1c00a302e30028c000400a30df90028c25ec00a3005f0028c1e7c00a304cd0028c010c00a3017f0028c317c00a30c5d0028c021c00a300850028c014400cb075f0032c0d7c00cb01df0032c06dc00cb01bd0032c315c00cb083d0032c1f0400cb08050032c02c400cb0acb0032c049400cb03fd0032c02ec00cb05590032c0ac40b79005180008014618be0051862e80146010e00518266801461bf2005180218014607da005180bf8014601160051804980146151e0051808080146016e005182d1801460b42005183078014614c6005185328014601de005181e680146074a0051828981622009302e30024c000400930df90024c25ec0093003d0024c017c009308370024c016c009302e50024c1e7c009304cd0024c010c00930c5d0024c0fb40093017f0024c012400a300510032c169400cb075f0032c018400cb01010032c2bc400cb05a30032c168400cb038f0032c0f5400cb03cd0032c140c00cb0add0032c145400cb08830032c0e4400cb03870032c2b6c00cb014b0032c2f3c00cb013f037f40186000200618266801861bf2006180218018618ba006181f68018602fe006186418018614ee0061853d8018601460061804580186179e006180308019615ca006580a5801960a2a0065809e81bf200c30c5f0030c317400c303510030c078406b90051802480146007a005183968014609be0051841b80146000e005180e68014605c600518000801461bf2005184bd80146099a00518021801460576005180bf801460a12005181c6801460db2005181c7801460a0600518441801461ba60051862b80146100a00518028801860202006180668018614ee00618566801861592006181ba801860162006181a98018609520061867b8018610b2083c8028c000400a305090028c1b6400a3038f0028c140c00a308830028c374c00a30c570028c201400a30c5d0028c0fb400a30c610028c0e4400a3038d0028c20dc00a300070028c073400a302e30028c37e400a3097b0028c133400a300430028c05fc00a30b0b0028c331400a308250028c0dd400a303650028c08a414b100498171801260002004986fc8012612f60049801e8012600be0049841b8012600b60049800380126099a004980218012605760049862e8012607da004980bf8012604a6004980288012605d6004982d2801260a120049836c8012618c2004981c780126072200498281801261106004986e98012618ae004984028012600c20049808080126016e004986628012615a6004981b2801261302004982558012200c3003d0030c000400c302e30030c37e400c3097b0030c133400c3017f0030c0bac00c3005f0030c169400c305090030c1b6400c3038f0030c140c00c308830030c374c00c30c570030c201400c3072d0030c137c00c300070030c20dc00c307c30030c073400c300430030c317c00c30a770030c29ec00c30df50030c033400c303750030c09b400c30d5d0030c28fc00c301f504834017e0002005f82668017e1bf2005f80218017e02fe005f80b38017e02c2005f82d18017e0b42005f86418017e14ee005f853d8017e0786005f81dc81ca200a3003d0028c20dc00a3005b0028c094c00a302e50028c001c00a302e30028c000400a30df90028c25ec00a304cd0028c010c00a3017f0028c014400bf02d1002fc29dc00bf0101002fc036400bf05a3002fc0b7c00bf053d002fc10f400bf0435002fc012400bf005f0030c0dd400c30af103fa4017e0e5a005f826f8017e0002005f862e8017e07da005f82858017e1bf2005f82488017e112a005f82da8017e046a005f816a815b200b70007002dc1f0c00b701cd002dc000400b70c5f002dc0b8c00b70d4d002dc1f2400b70a97002dc28fc00b70511002dc351400b70d43002dc140c00b704d9002dc0e3c00b70b63002dc14240db10051801e801460e5a0051826f801460f3e0051800380146039a00518171801460002005186fc8014612f6005182668014600860051815d8014602fe0051862f8014604a6005182a1801460a7e0051816f80146087e0051821180146086a005182d1801460202005180668014619060051862b80146100a005180248014606ea005184278014616c20051841e80146192e05308024c07340093022f0024c09b40519) (ReplayFast.packedGroup 3 0x7928030c012400c300510030c0a7c00c300070030c073400c3003d0030c20dc00c307c30030c09cc00c305110030c0b8c00c300010030c37e400c3097b0030c017c00c3005b0030c0b9400c3079f0030c133400c300430030c05fc00c30c5f0030c317400c300610033c320c00cf0a770033c29ec00cf008b0033c019400cf05a50033c028c00cf0bcf0033c019c00d3034f0034c078406b5006780008019e099a006786fc8019e00860067862e8019e07da006780bf8019e11920067809b8019e0a2a006780a881bf200cb038b0032c0d4c00cb009f0032c06a40951006183cf8018605c600618000801861bf2006184bd80186099a006180218018618ba006181f68018602fe00618080801860b46))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x658284801960db2006581c7801960a0600658441801961ba60065862b80196100a006580248019600a20065814f8019607160065800380196039a0065841b801960f8600658139801960a220065815f801960e5a0065826f801960086006580328019e06a60067853d8019e0352006780d78019e0172006785578019e09520067826e8019e072e) (ReplayFast.packedGroup 1 0x65801e80196000200658171801961bf2006584bd8019600be006582668019602fe00658030801960ebe))))
def a11 : List (Nat × Nat) := [(36,0x10007f018406002e), (40,0xfe07e018406002e), (45,0xfe07202100c202e), (47,0x6220bf81840bc030), (48,0xfe03b818406002e), (50,0xfe03080d806002e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ff0002c220c000b0dd30002c20dc000b079f0002c315c000b08050002c00f4000b06330002c0014002b0049000ac005400a30af90028c09ac00a301cd0028c1f0c00a3084d0028c355400a30079041e401260a060049827f801260f3e00498000801261bf20049801e801260c660049800280126099a004983968012609be004980bf801261a3200498441801261ba60049862b80126100a0049841b80126000e004980218012618be00498171801260566004982628012604d6004984ea80126039a004986aa80126107a004984c28012600f200498400801260eee0049811a8012610b6004981668012615960049826c80126020200498500801260eca0360801ec140c007b04ff001ec1cb4007b04df001ec001c007b0001001ec37e4007b02bb001ec00f4009304c50024c27541301003d8281800f609fe003d8000800f61106003d86e9800f618ae003d8402800f60e5a003d826f800f60f3e003d841b800f6000e003d8266800f61bf2003d8021800f618ba003d81f6800f602fe003d862f800f605c6003d800a800f604d6003d84ea800f613b6003d83fa800f61682003d8002800f615f6003d8581800f61aba003d82d1800f60b42003d82da800f60b76003d841e800f607a6003d81e5800f600f2003d857a800f61596003d828a82f3a002b0503000ac13fc002b0001000ac220c002b0dd3000ac315c002b0805000ac1cb4002b04df000ac1e7c002b0837000ac001c002b04cd000ac37e4002b0043000ac0aec002b0c5d000ac0fb4002b017f000ac0b8c002b0075000ac2144002b0483000ac09a4002b0015001ec2b64007b0391001ec3184007b003d0024c03fc0093006f0024c02f4009300d50024c2bcc00930c290024c2dd400930a770024c08bc009307dd0024c1f9c0093083d0024c0b4400930c870024c1f940093058b0024c15a4009307ff0024c074c009302570024c10cc009308010024c1964009305f10024c18fc009307730024c0a3400930a530024c0914009301e70314400f60002003d862e800f607da003d86fc800f60a06003d827f800f60f3e003d800a800f60cfa003d8266800f600ea003d8441800f610f6003d8440800f6007a00498080801260a060049827f801260e5a0049826f801260002004982668012600ea004986fc801260086004984418012618ba004981f6801260f3e0049800a801260cfa0049843d8012611020049801e8012616560049805b8012615b2004981c88012618c2004980038012602fe00498171801261ba60049862b80126100a004984288012604d20049824180126106e0049815d80126185200498117801260fba004983f380126190e004983f2801260ffe004984af8012610020049841e801260be2004980e98012604ae004983b980126051a0049839f80126048e004985e780126153a04a8801ec0004007b04cd001ec37e4007b0043001ec05fc007b0c5d001ec29dc007b0a7b001ec0284007b008905e740056000e0015800080056099a001580bf800560a060015827f800560e5a0015826f800561bf2001580218005605c60015803a800561106001586e98005618ae00158402800560f3e001584288005604d20015824180056106e0015800280056157e00158117800560fba001583f3800560156001583f2800560ffe0015807d800560c3a08008003c0004000f04cd0003c37e4000f00430003c05fc000f02e30003c25ec000f0007000ac01d4002b003d000ac1cb4002b04df000ac1314002b00150024c0e3c009305030024c220c00930dd30024c315c009308050024c2afc009300ab0024c03ec009300b70024c29dc00930df5053d400560002001586fc80056000e0015801e800560e5a0015826f80056098a001583cf80056099a00158021800560db20015800a81422007b0001001ec1334007b0007001ec01d4007b02e3001ec37e4007b097b001ec010c007b017f001ec317c007b0c5d001ec13fc007b0de5001ec3384007b0503001ec13f4007b038f001ec13d4007b06d9001ec201c007b0509001ec2bc4007b0a57001ec29dc007b0a7b001ec2d14007b0de9001ec37ac007b04c5001ec117c09bd000781718001e0002000786fc8001e12f6000782668001e00860007815d8001e02fe0007862f8001e000e003d815a800f6039a003d801e8012600fa004980248014600a2005b827f8016e19c2005b82818016e1a6e005b82748016e001e005b80c98016e04da005b851f8016e0a22005b865f8016e0352005b80d58016e09b2005b80de81f0200a300010028c133400a3003d0028c01f400a300790028c001c00a301cd0028c317400a303ed0028c37e400a30c5f0028c0b8c00a308370028c1cb400a3083d0028c12a400a307c30028c016c00a304df0028c095c00a3004d0028c068c00a302750028c09b400a30d590028c364400a3085b0028c140c00a300870028c1c4400a301b70028c1d9c00a305870028c06ac00a3018b03e04012600020049826680126007a0049803e8012600f20049800380126039a00498171801261bf2004984bd8012600860049815d8012618ba004981f68012602fe004981858012606fa0049828480126068a0049819f801260f860049802d801260db20049812b80126009a00498123801260866004981c78012604ea00498136801260a06004983fa8012613020049827f801261106004986e98012615f60049862b80126100a084a801ec001c007b01cd001ec0b8c007b0001001ec37e4007b097b001ec1334007b0043001ec3174007b03ed001ec05fc007b0c5f001ec00f4009308370024c1f0c0093005b0024c10cc0093005f0024c012400a300630028c0a1c00a302730028c0a0400a30a3f0028c014400c3029f0030c018400cb075f0032c142400cb038b0032c1b6400cb0c610032c0e3c00cb03910032c140c00cb08830032c374c00cb0d5d0032c315c00cb083d0032c201400cb00650033c2b2c00cf01010033c211400cf0cc50033c212c00cf0ac50033c0d9400cf0a130033c087c12e5) (ReplayFast.packedGroup 3 0x518080801460156005185328014611fe04de8024c0004009304cd0024c00f40093000f0024c01d400930df90024c010c0093017f0024c1e7c009307150024c03fc0093010105a2400f6000a003d81c7800f60002003d8266800f61bf2003d8021800f618ba003d81f6800f602fe003d84ed800f609d2003d857f800f608ba003d831e800f609be00cc8007c001c001f026b0007c0004001f0df90007c0aec001f02e30007c003c1abd001580038005604d60015800280056071e0015800080056099a001580bf800561bf20015841b800560e5a001583cf800561abe0015826f800561a3204e88002c001c000b00010002c1334000b0df90002c010c000b017f0002c317c000b02e30002c140c000b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x38f001ec0004007b04cd001ec37e4007b0043001ec05fc007b02e3001ec00f40093000f0024c01d4009300490028c218400a30051002dc2d1c00b700b7002dc320c00b70b45002dc268c14ed0051800080146099a005180bf801461bf20051802180146000a005181c780146009200518430801460c660051801e80146001e0051803a8014601f6) (ReplayFast.packedGroup 0 0x1ec0014007b))))
def a12 : List (Nat × Nat) := [(2,0xd38061), (3,0x1fc061), (7,0x33c0c202e), (10,0x18880c202e), (30,0xc200e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca1000dc13a400370c57000dc11bc00370bf3000dc140c00370805000dc20f400370907000dc2b2c003701e103fe4006619c20019800c8006e08de001b84cd8006e101a001b86f38006e04da001b80e383152003302b3000cc00640037026d000dc08b400370c55000dc0a2419150019827f800660a0600198670800660566001984068006609d2001980e6800660476001982488006617e6001986f38137a002f0001000bc317c002f0015000bc13fc002f0ce1000bc37bc002f0503000bc0e3c002f049f000bc13b4002f0017000cc121c0033047506714005e00020017800a8005e00220017827f8005e0a06001781c78005e093e001782768005e1906001786708005e09fa0017827a8005e0566001783fd8005e1086001784c38005e039a0017824d8005e0476001785f980c8a002300010008c13fc002305030008c0e3c0023049f0008c13b400230c830008c3384002304fd0008c13d40023026d0008c315400230cad0008c071c002307fb0008c261c0645000580008001618be0005862e8001605660005805a80016000a0011800a8004609fe001186f28004619c2001182818004609fa001181c780046093e0011827680046002e0011816c8004604da0011824480046045a0011800c800460fde0011862a80046195a0011840c800461036001180e3800460392001183fc80046061a00118193800460652001181918004609f200118008833ba00330001000cc0e3c003306d9000cc127c003304ed000cc270400330595000cc14240033022d000cc12240033026d000cc15a40033058b000cc058400330145000cc1334003303f5000cc0fdc003302f9000cc00640037027b000dc0a14003701c7000dc0724003702fd000dc0bec003707a7000dc310c003706d7000dc1af4003702dd02ae400660002001981f88006607de0019820780066060a001981c780066093e001982768006618be0019862e8006613820019851f800660a220019864e80066089600198222800660b4a001983af800660f7e001985078006605fe001980f08006603c6001982a8800660c8e064e800bc0004002f04ff000bc140c002f038f000bc127c002f04ed000bc13a4002f0017000cc12ec003306c503184005e00020017827f8005e0a06001781c78005e093e001782768005e002e0019842180066090e0019823a8338a002f0001000bc13fc002f0503000bc0e3c002f049f000bc13b4002f02b3000bc0734002f049b000bc22fc002f0983000bc08ec002f0777000bc263c002f0bf3000bc15e4002f07f9000bc0ca4002f0327000bc0c8c002f0db1000bc049c002f04f9000bc045418850015800080056106e00158396800560cc60015865680056001e001581b68005609da0015831880056093e001586a480056071e001582818374a001f0cad0007c317c001f0c5d0007c121c001f08bf0007c18c4001f0ca10007c11d419c5000580008001618be0005862e800160566000580028003e106e000f83968003e0f3e000f84bb8003e09be000f80e68003e0922000f8007800561942001581b68005608de001584c1800560476001583bb80056131e001585f9800560af20015830b8005606c20015841e800561b62001580938005609520015808a8310a001f00010007c0734001f01610007c3174001f03ed0007c317c001f02b30007c09b4001f0d5f0007c3154001f022f0007c319c001f0a3f0007c0e0c001f097b0007c13b4001f0abd0007c1694001f075f0007c127c001f0c610007c0bac001f038f0007c140c001f0dd30007c003c002b02cd000ac223c002b013b000ac1364002b0507000ac0e04002b01f3000ac0a7c006d000f80008003e04da000f862f8003e039a000f862a8003e09da000f824f8003e071e000f82818003e1ba6000f86ae8003e1abe000f84bd8003e0706000f81598003e0a22000f851f8003e045e000f80b08003e016e000f862e8003e0696000f80f08003e0352000f80d78003e0a32000f867f8003e0fda000f82358003e043e097e8002c0004000b01610002c317c000b0c5d0002c0acc000b04ff0002c3794000b0ce10002c140c000b038f0002c127c000b04ed0002c0014001f02d90007c001c001f099b0007c1b140fdd000780008001e09fe000782818001e071e0007836c8001e093e000782768001e1382000782ca8001e0a12000781168001e0912000781368001e18ba000781f68001e0a160007862f8001e08ba0007825d8001e16be000784c98001e1352000782728001e03c204b08002c0004000b04ff0002c140c000b038f0002c127c000b04ed0002c13f4000b02b30002c2034000b04e90002c260c000b01cd0002c08ec000b06c50002c1244000b049b0002c137c000b07770002c263c000b0bf30002c15e4000b04f10002c185c000b04e70002c36c4000b08050002c35b4000b04f30002c0454000b012706214000605c60001800080016099a0005862e8001618be000586fc8001602fe0005802180016000e000580028003e071e000f801e8003e0566000f800c8003e04d6000f800a8003e001e001786f28005e19c2001784ed8005e101a001783878005e09d20017827e8005e039a0017868c8005e00360017800f8005e09ea0017851f8005e0a22001783638005e09be001783828005e100e001782788005e100a0017800b8007610aa001d825880076179e001d80de800760f82001d80d5800761ada001d858c800760202001d805b800760b46001d82d08007610a6001d86cc8117a0033003d000cc0acc00330007000cc0004003304cd000cc37e400330043000cc05fc00330c5f000cc3174003302e3000cc01d4003304c5000cc202c00330619000cc0064003b001d0024c137c0093022f0024c120c009302690024c1c14009304bb0024c1cb400930b930024c1fa4009307e50024c13fc00930de50024c33840093068f0024c13f4009300fb0024c0404009304f50024c29dc00930a7b0024c23fc0093099f0024c201c00930a630024c2f3c009303bd0024c026408bd) (ReplayFast.packedGroup 4 0xfc0004003f01cb000fc0acc003f09c1000fc13b4003f0307000fc0dfc003f0abd000fc127c003f0c61000fc0e3c003f0503000fc13fc003f072d000fc137c003f001d000fc0cbc003f0cad000fc0db4003f0631000fc360c003f019b000fc253c003f0711000fc252c003f0d81000fc09d4003f0271000fc004c003f0383000fc3344003f0c39000fc3944003f07d7000fc15e4003f0411000fc0ab4003f0c8d000fc3874003f044f000fc1fcc003f03fb000fc24c4003f07c1000fc1374003f0795000fc0874003f0409000fc0e7c003f0507000fc10ac003f0429000fc1d9c003f014f000fc2104003f01e5000fc1694003f033d000fc1514003f015f000fc1e4c0701001d80008007609da001d824f80076071e001d82818007609fe001d83968007609be001d81bf80076157a001d863080076060e001d80e5800761382001d815d8007612ee001d823b800761302001d83cd8007619ee001d81c1800761a1a047a8002c0004000b02b30002c1334000b0c5f0002c0014003b0a7b000ec005c003b02bb000ec006c003b0019000ec13b4003b049f000ec0e3c003b0981000ec140c003b026d000ec13fc003b0dd3000ec25dc003b01cd000ec3574003b0511000ec0d0c003b0c4f04c54006e1bde0836800cc005c00330a7b000cc320c00330c5f000cc3174003302b3000cc00640037072d000dc25dc003704df000dc0ad4003701cd000dc08ec00370491000dc2ea40037))
def a13 : List (Nat × Nat) := [(0,0x61), (2,0x58018008001800b804000f), (3,0x6232bf85f819e0c0047020005c01f), (7,0x15f81c20c004f821005c00f), (8,0x6230a0033c18008404000b804001e), (10,0x62206000b803c00f), (11,0xa00300100030017008003c00f), (12,0x140070830010808001800b804000f), (13,0x2800c00428200060020), (14,0xe006080b803e00f), (15,0x1c00c104000c005c00f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x698409801a604760da48033c317c00cf0c5d0033c338400cf0ca10033c1cb400cf00150033c137c0921006580328019e05ee0067823a8210a00cb06c502374010e0002004381598010e09da004381838010e06860043819e8010e06360043824f8010e009a004381c78010e04ea004381368010e0a06004386ac8010e1302004386e98132a003b0001000ec04c4003b02c9000ec2704003b06ed000ec010c003b04ed000ec007400cb049f0032c0cbc00cb038f0032c32b400cb05030032c0db400cb04ff0032c1cb400cb002d0032c18c400cb0d770032c066c1a9d004380988010e0dda004381648010e0566004384e08010e05520043802f8010e138e004381658010e1b16004383538010e0086006586fd8019619ea006585d48019600f20065803e8019609fe006580d080196047600658390801960a06006583eb8019609d2006582488019609be006583e380196089a006580c58019609ee08068002c001400cb01cb0032c007c00cb005f0032c104c00cb09c70032c012400cb01a10032c210c00cb026d062a40126003e0049802f801260826004984e3801260092006586bc80196081a0065827f801960a06006581c7801960db200658154801960396006581598019613820065803080196135a0065811d801960e4200658274801960fae0065848980196056200658284801961212006580328019e0f2a0067810e8019e0a0e006781688019e0842006780fb8019e0a02006780a78019e0b4a006780b08019e14ea00678033801a608b20069869f801a6007a0a3e8033c0aa400cf04130033c26b400cf04ff0033c140c00cf09c70033c0e3c00cf06d90033c08ec00cf09130033c142400cf09090033c072c00cf09c10033c1e5400cf05070033c087400cf01f70033c140400cf014f0033c169400cf016b0033c07fc00cf042b0033c0b4400cf07210033c35e400cf04e50033c025c00cf009b0033c13bc00cf00670034c313400d305bf0034c0b9c00d302df0034c324c00d305450034c118400d307c90034c149400d3044302884019e0a06006781c78019e0db2006782838019e0476006782098019e0c76006780928019e18420067819b8019e0f920067801e821b200cb00010032c08ec00cb0d790032c0b2c00cb04ff0032c140c00cb038f0032c196c00cb050b0032c127c00cb03910032c1b6400cb02a90032c0b3c00cb01e90032c34b400cb08770032c109c00cb04e50032c1d7c00cb04ef0032c05a400cb01630032c058400cb0d5b0032c265c00cb05e50032c29d400cb04530032c313400cb02dd0032c354400cb03dd0032c055c00cb05490032c187c00cb04bf0032c2f7c00cb02df0032c141400cb01350032c046400cb00c90032c1db400cb059d0032c22341771005f81548017e0396005f81598017e1382005f80328017e00be006780308019e0d8a0067811d8019e0e42006784c18019e0eb2006785f98019e1a7a006786d88019e082e006782908019e00b60067810a8019e08fe006781f98019e07fa006783ad8019e0a5a0067820d8019e0ece006782888019e0bb2006782308019e088e006783c582f1a00cb019d0032c2ef408f9005f802f8018600c20065825d801960daa0065831880c0a00c302a90030c271c00c309ad04214017e0396005f84e08017e0552005f82b88017e043a005f81598017e0d8a005f811d8017e0e42005f84c18017e0eee005f85f98017e1b62005f820c8017e08fe005f85e28017e082a005f86178017e0302005f82048017e0bd2005f86748017e0ece005f851f8017e03fa005f822d8017e0882005f85df8017e0b96057c8024c007c009302a90024c072c009302b30024c2704009308370024c1cb40093079f0024c271c009304df0024c198c009309770024c1244009301a10024c08ec009307210024c2de4009309130024c1f5c009309810024c13a40093096d0024c0dd4009306d90024c140c00930049002fc09bc00bf0271002fc1f2400bf0043002fc1d6400bf0bf3002fc1ddc00bf0d3d002fc36c400bf0361002fc20f400bf0617002fc19dc00bf04a9002fc045400bf0c7d002fc049c00bf0539002fc310c00bf0c4d002fc169400bf075f002fc283c00bf07fd002fc016c00bf021d002fc014400bf02d1002fc106400bf0581002fc28dc00bf028f02774016e0476005b80d08016e0552005b80f68016e082e005b86a38016e08fe005b820d81aaa00a3023b0028c068400a302a90028c087400a309450028c07ec00a305e90028c30bc08fd004381598010e03960043841b8010e138e004383318010e12ee004383968010e09be004382488010e16f2004382748010e0a06004380248010e0342004381548010e1382004380218014608420051820f8087200930a3f0024c32940a21004380e58010e0e5a0043826f8010e106e004384e38010e0cc6004382488010e12ee004385bc8010e09d2004382818010e05520043865a8010e1302004380d08010e0476004383eb8010e1226004381598010e0e42004383cf8010e1382004381388010e0f920043801e8010e0ece004384368010e0812004382548010e0f820043826d8010e07f6004380c18010e074e004381d28010e0086004980f4815fa008703610021c04540087040d0021c13a4008705030021c1b64008703750021c25b40087023b0021c0684008702a90021c1ff400870c930021c2394008704ef0021c351c008707110021c04ec008706570021c1aac008706490021c07dc0087075f0021c0b7c0087057b0021c0bac1809003d8133800f60f92003d8138800f6081a003d8208800f60342003d811d800f60fae003d8489800f60552003d80e5800f61382003d81fe800f60f82003d80c6800f6007a004386498010e177e004386ab8010e03de004386a38010e0f2a0043832081aaa007b03fd001ec1f24007b0271001ec09bc007b040d001ec1044007b02a9001ec072c007b09c1001ec07a4007b01a9001ec1e54007b021d001ec1484007b05e9001ec10ac007b0429001ec088c0a71) (ReplayFast.packedGroup 3 0x1780e58005e003e001780248005e00be001780ce8005e0342001782098005e10860017813683152000b00010002c0074000b0005000bc0404002f02b3000bc1334002f0c5f000bc29ec002f0017000cc006c003302bb000cc0064008704ed0021c127c0087038f0021c2604008705030021c09b4008704ff0021c374c008709770021c073400870d5d0021c1444008703430021c313c1315001d816480076003a004382668010e18be0043803c8010e00fa004380408010e0086006585d48019600ce00658032801ae00d6006d817b801b61086006d82438338a00d702c90035c020400d70ba90035c019400d702b30035c1b1400d7023b0035c260c00d70da50035c15e400d70db1025a401a6107a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4090021c1f04008701830021c0064008701a70021c07fc0087018f0021c0874008706770021c109c0a710019820480066081a001982088006604760019815480066178a001985e38006603ee001982e680066043a0019864980066084a00198213800661a8e0019829c80066044e06aa800bc072c002f0a3f000bc34fc0a210005800e80016000a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1f0021c0184008702a90021c017c008706c50021c08ec008707210021c244c008707d70021c005c0087026f0021c09c4008707c90021c098c0087003d0021c1d9c0087) (ReplayFast.packedGroup 0 0x3b0005000ec0af4003b001d000fc0acc003f09c1000fc072c003f))))))
def a14 : List (Nat × Nat) := [(2,0x4000b804000f), (11,0x7703401820a0048823810802e), (12,0x7f03b01d40e807283841900c105f02d41600ac055828012208d), (14,0x60820005c00f), (30,0xef070830416a0a7048822410802e), (40,0xe1066030417c0bb05c02dc1680b0056024411a084), (45,0x1c20c806082e416e0b40488234112084), (52,0x18881c20b40500238058010)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36d0015c3724005702350015c2254005700d10015c0364005701650015c035c005700350015c229400570a170015c0034005703430015c303400570a610015c00ac0093034b0024c1c4400930b1501c1400360002000d818380036003e000d86c0800361382000d83e1800360a22000d827680036093e000d81c7800360a06000d84a880036065e000d85fa8003619ee000d81b6800361b92000d80688003601b2000d801a80036142e000d806980036002e000d811c8003606c6000d811a8003606ce000d827f80036005a000d815f80036147e000d8161800360e5a000d826f80036024e000d8625800360b7a000d808a800360562000d800680126067a004982b08012609b6004980d480126055a004982fb80d2a005700010015c0c1c005707c30015c28fc005702c30015c13b40057049f0015c0e3c005705030015c25440057032f0015c13fc0057072d0015c137c0057085f0015c2984005701b90015c0d2c005707110015c136c005700830015c00ac14f900358000800d609da0035824f800d6071e00358281800d609fe00358016800d60e5a0035826f800d6000a00358603800d615ae00358394800d618c60035853a800d6165e00358053800d614c20358800fc0004003f02b5000fc0014003f09c1000fc3174003f0c5f000fc00d4003f001f0024c13b4009303070024c127c009307c30024c0e3c009305030024c13fc009308830024c374c0093072d0024c315c00930c230024c137c009308050024c1fe40093004b0024c017c0093026b0024c357c009300490030c254c00c30d550030c2d0400c301e104834017e0002005f82768017e093e005f81c78017e0a06005f86e98017e1106005f827f8017e18ae005f84028017e157a005f81c98017e060e005f862e8017e07da005f82858017e18be005f82668017e000a005f81c18017e12f6005f85698017e016e005f80688017e02ba005f82d28017e0ebe005f83d98017e06da005f81368017e0a22005f86aa8017e12f2005f81a18017e14f6005f86278262a009707c906a24012600020049800f80126060e0049815a8012609da0049824f80126071e00498281801261ba6004986118012611060049827f8012618ae004983fc80126100a004983968012609be004983e180126006a0049862f80126099a004980028012604d6004986af801261aaa004985a08012610b6004981a18012600f20aca800fc00d4003f0c5d000fc0fb4003f050b000fc0ad4003f0005000fc2704003f08bf000fc2ea4003f003b000fc007c0093046f0024c27fc009303050024c12ec009308370024c0c0c009302f90024c140c009304df0024c0e3c00930b2d0024c18140093030b0024c033400930bad0024c1bc4009306350024c04c4009300d906f7400ee18be003b862e800ee1ba6003b8670800ee1942003b8281800ee121a003b8331800ee071e003b836c800ee137a0508800fc08ec003f02b5000fc12e4003f07c3000fc15e4003f07c5000fc2ea4003f08bf000fc1334003f07e3000fc263c003f0db1000fc12d4003f001f001dc09ac0077003b0024c0d94009303350024c0cfc0093011506c2400ee0476003b83e2800ee056a003b825c800ee0fc6003b83e1800ee131e003b83bb800ee0af2003b86d8800ee003e003b8139800ee0086003b8170800ee1752003b845f800ee006a003b8002800ee0076004985d88012606d6004981958012609d2004983fa8012606820049819c80126159e004982818012609fe0c8e801dc08ec007707c5001dc0ad4007704b9001dc1f8c007707c3001dc263c00770777001dc15e400770db1001dc007c00770273001dc010c007702e1001dc1334007704b5001dc22fc00770035001dc0014007700d1001dc036400770165001dc35f400770a65001dc29a400770c83001dc29dc00770a7b001dc16940077075f001dc0ed4007703bd001dc33940e5100358000800d618ba003581f6800d60a1600358266800d6056a00358002800d6057a003586d1800d61b5600358281800d6071e0035824f800d60db200358276800d6117e0035811d800d617520035825c800d60f8a00358274800d60f86003583f1800d60562003584c7800d60eee003582bc800d609ce00358282800d61b620035825a800d6003e00358135800d60f9200358284800d605ca00358484800d616b20035806c800d602ca003586be800d61b42003582d2800d60ebe0035801a800ee0076004984d780126141e0049828680126179e004980258012602aa061e8021c0ad40087023b0021c12e4008706010021c1504008705470021c180c0087041b0021c190400870c2f06a34007e0f86001f851f8007e0a22001f81fe81fb2000b0005000fc0074003f0043000fc0734003d004380008010e1b46004382818010e071e0043824f8010e09da004386d58010e18be0043815e8010e176a004382438010e19c60043825d8010e0da20043831880c0a003f0001000fc0014003f001d000fc368c003f0503000fc0e3c003f049f000fc13b4003f0dab000fc0af4003f02b3000fc1b14003f023b000fc260c003f098f000fc15e4003f0db1000fc007c00870a3f0021c1444008703fd03f64007e0002001f80028007e003a001f86d18007e0a06001f81c78007e093e001f82768007e0d8a001f86d58007e1306001f815e8007e0566001f811d8007e0af2001f86d88007e1b4a001f83bb8007e131e001f867b8007e117e001f81c88007e0726001f836c8007e18ba001f81f68007e0a16001f862f8007e04de001f81398007e04d6001f83e48007e04c6001f82848007e05ca001f84848007e1b52001f82d28007e0ebe001f81758007e003e004383b38010e17a2004380d78010e03c2004383e08010e0a42004383138010e0312004386178010e02a6004382ba8010e1c1a05e8800fc0bac003f03ed000fc142c003f0409000fc2f14003f0bc7000fc106c003f0419000fc0784003f0461000fc150c003f064b000fc141c003f014b000fc1db4003f013f000fc04f4091d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5f80588017e18860a748024c10cc009304310024c1c4400930bc70024c36dc009303f30024c086c009302170024c0864009306790024c2efc00930e2f0024c091c009301a50024c065c009305730024c10e4051900358000800d6060e0035823d800d609da0035824f800d6071e00358281800d60f8600358606800d604ae00358530800d6034e003580ff800d6069600358388800d60a62003586db800d6032a0035810d800d604320035833c800d617560035821a815ca005700010015c13b40057049f0015c0e3c005705030015c25440057032f0015c0c1c005707c30015c1444005704ff0015c0dfc0057050b0015c007c005700050015c270400570cf70015c360400570bf50015c005c0057) (ReplayFast.packedGroup 2 0x30c000400c304ed0030c127c00c3038f0030c140c00c304ff0030c1cb400c304df0030c08bc00c302350030c08e400c3036d0030c372400c309190030c03441409005f82ac8017e178a005f812a8017e051a005f81738017e086a005f821b8017e0ae6005f80fa8017e0a7e005f82838017e024a))))
def a15 : List (Nat × Nat) := [(2,0x20005c00f), (6,0x14f07703801600a0048820005c02d), (15,0xc0058024410002e), (21,0x7703801600a004882000c802e), (26,0xee07283801820b0056828412202e), (29,0x38419c0c005a8278100020), (33,0x4001c20de06603201680b0056028012208d), (36,0xcbc0ee07283041740b605a82c01580ab0538284122037), (37,0xcbc0e4060024410802e), (47,0x1dac2000ee07283401780bb05c02d41600ac055827012208e045022010004101c00c005a020), (48,0x1c00d105a824403e00e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9df0586400f60f92003d8172800f604d6003d8002800f603da003d80f5800f6007a005582818015609fe00558396801560f3e0055840980156005a005582548015609be0055801f801561282005580248015606ea005584ef801560b6a00558586816ea009304df0024c01440093004903af4014602ba005180ad8243a009304df0024c0fac009300430024c1fd4009303710024c31c4009301130024c04dc0093015d0024c30f400930a3b0024c0f8c0b49004385928377a007b07c9001ec0b94007b026b001ec0014007b038f001ec13a4007b06d9001ec1424007b003d0021c16940087003503af400f603da003d836c800f609de003d832d800f60a16003d80b4800f602ca003d83db800f60d12003d860f800f6007e07f6801ac127c006b0391001ac0e4c006b01ed001ac1b64006b04ef001ac196c006b050b001ac0b94006b0005001ac1ecc006b0d13001ac04dc006b0147001ac28ec006b07b7001ac05440c3d002b83e4800ae05ca002b8135800ae0552002b84d6800ae138e002b8006800ae000a002b84e0800ae0662002b8331800ae065a002b8334800ae0656002b819a800ae0032002b8285800ae09fe002b826f800ae072a002b8281800ae09ba002b81c7800ae1212002b836c800ae0c6a002b866b800ae02ca002b8192800ae0b4a002b83af800ae035e002b8675800ae05d2002b83b3800ae003e002b80f6800ae0666002b8689800ae026e002b830f800ae02a20a3a800fc0874003f0937000fc07cc0aed001981338006604d6001983318006606560019866680cd2002f03d9000bc0eac0df5000d84e080036056a000d800f80036001a001781548005e0476001782468005e0342001783e18005e002e001983eb800660af200198131800660032002b8619800ae0fc6002b83bb800ae1a7a002b86d8800ae0086002b8015800d60ece003585e8800d607fa0035802d800d60a4200358028800d6185e003582e5800d608ae0ce88015c1a84005701a10015c0ad40057048d0015c08ec005702a90015c102400570bc50015c2f1c0057041b0015c10640057087d0015c08740057057b0015c016c0057027f026b40066056a00198246800660f860019811d8006603420019800b8006604c6001983e48006604e200198137800660af2001983eb800661226001981548006613820019801e800660ece00198204800660f82001980c1800660032002b80d3800ae03fe002b80c7800ae043a002b833b800ae084e05388006c0004001b001f0006c0014001b03770006c13b4001b03070006c0dfc001b049f0006c0e3c001b05030006c13fc001b000d0015c09ac0057026d0015c0e0c0057036d0015c2c3c0057002b001ac0af4006b047b001ac066c006b032f001ac307c006b05a5001ac34bc0ebd002b8000800ae001a002b83e4800ae05ca002b8135800ae04da002b8587800ae06da002b813a800ae04e6002b8276800ae093e002b81c7800ae0a06002b827f800ae0e5a002b826f800ae06fe002b8285800ae060e002b83e1800ae157a002b800f800ae000a002b84e0800ae0fae002b82bc800ae055a002b8015800d6065e003586c1800d61ca200358646800d608220035870e800d6089e0035815b800d6085e003581fd800d6158a003583e0800d609ba00358062800d60812003585d1800d618060035815f81d9a005700010015c00340057026b0015c09b400570b0f0015c0db4005707c90015c09d4005704ed0015c127c0057038f0015c140c005704ff0015c1cb4005704df0015c2af4005703930015c0dfc0057050b0015c0c1c005707c30015c00140057002b001ac0b5c006b0777001ac26c4006b0a05001ac03441141002b8000800ae0576002b8006800ae04ea002b8183800ae0f86002b82bc800ae055a002b800f800ae0fae002b83e4800ae05ca002b8135800ae04da002b8587800ae06da002b8139800ae09da002b824f800ae071e002b8281800ae09fe002b81bf800ae0a16002b8002800ae06ce002b844a800ae01a2002b8502800ae1866002b83f1800ae00aa002b869e800ae1b62002b81b1800ae0686002b8016800ae067a002b804e81da2001b00010006c13b4001b049f0006c0e3c001b05030006c13fc001b072d0006c137c001b03070006c1f0c001b001f0006c0014001b09510006c0cbc001b002b0006c3534001b03430006c00d4001b0cf70006c005c001b000d0024c0db400930dc90024c08d4113500358000800d6060e003583e1800d600560035854b800d6069600358276800d6093e003581c7800d60a0600358288800d6147e003586a1800d60e22003586db800d612a200358197800d609fe00358396800d609be0035800f800d6000a0035815e800d608f60035810d800d600c200358632800d606da003586e4800d6140a003584dd800d601a2003581c1800d611360035849d800d611ce03628015c0004005704ed0015c127c0057038f0015c140c005709510015c0cbc005703070015c1f0c005705110015c28fc005704ff0015c007c005700050015c0b940057002b001ac0af4006b047b001ac00d4009303430024c018400930049002fc32bc00bf01e9002fc06a400bf0839002fc174c00bf002d002fc086c00bf0217002fc0cf400bf0711002fc1fb400bf00a9002fc12ac00bf077d002fc0a3400bf08c7002fc197c00bf043b002fc10e400bf0573002fc177400bf0381002fc044c00bf0c43051b401260002004980028012609da0049824f80126071e004982818012612a20049819780126060e0049800f8012605ca004980158012608f60049803080126006a004981a180126033e004983e1801260a220049851f8012609fe004983968012609be004981bf80126157a0049863080126056a004984e0801260696004980248017e095e005f83e08017e0356005f81fe8017e067a005f82ac8017e178a005f85008017e00be0065814e8019604360065841d8019600a60d8e802fc11a400bf01f7002fc067c00bf02bd002fc1a9c00bf0219002fc025c00bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2780138016e1026005b818c8016e0fee005b818e8016e062e005b81898016e09fe005b82858016e0a06005b866b80e3a004f00550013c00fc004f00810013c010c004f04ff0013c1394004f05030013c0e3c004f04e90013c3414004f0a690013c2994004f0c530013c0ae4004f05f30013c009c00b70501002dc005c00b7057b002dc16d400b702eb002dc05940b49004380408010e007e0043802a8010e0e5a004383cf8010e12820043826f8010e00a2004385898010e0b4a004383af8010e0086005b83fa8016e141e0346802ac142400ab0bb7002ac0dd400ab0321002ac1b6400ab0607002ac020400ab038f002ac140c00ab04ff002ac1cb400ab0941002ac137c00ab05b5002ac16ec00ab) (ReplayFast.packedGroup 2 0xfc1f24003f0271000fc0bb4003f000d000fc0014003f09c1000fc1cb4003f0813000fc198c003f002d000fc010c003f0c91000fc137c003f003d000fc31cc003f0051000fc1374003f075f000fc06bc003f02e9000fc1534003f001f002ac0ffc0ecd002783e48009e04d6002780028009e13820027810a8009e007a002783ad8009e00aa))))
def a16 : List (Nat × Nat) := [(6,0x58024410002e), (11,0x2b012c036006), (12,0xef070833816009e04800b803c00a), (15,0xc4410007783381820b0050027810808003f817808202e), (19,0x7783381820b905a027812008002f010405c01f), (21,0x1de0e106082c014008e042020005c01e), (26,0x35883941820b905b82000fe07b03b817809e02e), (36,0x2bf05381f00ce04802000fe06402f0150060029010007c02200e), (40,0x2aa05fc0bc030010007c02200e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f001cc1fe400730c19001cc13cc0073007b0186400ce0396003381f7800ce07ea003381fb800ce0dda003383dd800ce05ce003383d3800ce06020033817d800ce046e003382b3800ce0d2a0033835b8148a003f02d9000fc0aa4003f01cb000fc2704003f06a7000fc35c4003f04fd000fc00ac003f0027000fc1974003f050b000fc0014003f09c7000fc11f4003f001f0019c1fe4006706690019c304400670c170019c3064006704f30019c13e4006704df0019c0ccc006701130019c00cc00730165001cc313400730121031c400ce182e00338199800ce0b4a003383af800ce19d60033809d80c92005700010015c1334005701cb0015c00340057065d0015c142c005700050015c2704005703b10015c0f14005703c70015c0c14005705ff0015c1e7c005703790015c0ddc005703190015c2b74005708050015c13fc00570d790015c0aa4005703910015c140c0057047d0015c13f4005705710015c26b400570c110015c305c00570c190015c13cc005704f90015c0b3c005704e90015c13bc0057007b0015c044c005704530015c051c005701690015c2f6c005705bb0015c16940057075f0015c0f8c005701210015c0f7c0ed9002780008009e099a002780e58009e001a002780028009e138200278013800ae09be002b8019800ae0e5a002b8276800ae09fe002b824f800ae071e05028013c0004004f04cd0013c072c004f000d0013c1974004f00050013c009c005700390015c13b40057031b0015c127c0057038f0015c140c005704ff0015c27cc00570c7b0015c2c94005709df04874009e0002002782668009e0396002780068009e18b6002781768009e000a002784e08009e008600278013800ae09da002b8183800ae06da002b824f800ae0fb2002b8136800ae071e002b8288800ae0a06002b827f800ae1ae6002b84f9800ae18f6002b865b800ae00a2002b819e800ae1146002b8353800ae1aaa002b862b800ae0686002b8402800ae0f12002b801882b4a004f04cd0013c072c004f000d0013c010c004f00050013c009c0057026d0015c3154005708370015c1eec005702f70015c1b0c005704ff0015c0c04005700510015c140c005706df0015c1b840057075f0015c0e3c005704eb0015c04e40611002782668009e0396002784e08009e0552002783538009e001a002780218009e05760027832e8009e000a00278013800ae09d2002b823e800ae1822002b860b800ae0a06002b80158012613e6004983e4832f2008700010021c0c6c00870ba9018b400e6138200398002800e6039600398006800e600660039832e800e60a1600398154800e60d4e0039816c800e6004e0039823e800e618220039860b800e6183200398021800e6102600398187800e6063e00398188800e609fe00398234800e6022600398281800e60072004981c78012602ca0049862580126093e004982d2801260ebe004981f1801260242004981c880126026e076c8021c0aa4008701cb0021c2704008706a70021c00140087000d0021c1974008702d90021c009c0087047d0021c3064008700330021c0aec008700430024c2cb400930b250024c0e3c009305030024c13fc00930d730024c31ec00930b9f041e4010e0552004380e58010e1382004383538010e000a004380068010e0cba0043816c8010e004e0043823e8010e18320043860b8010e1822004380198010e0576004382858010e0986004384f98010e1922004384028010e0a06004386b88010e071e0043827e8010e093e0043836c8010e09e60043827c8010e0722004382778010e00f6004380898010e0072004380b28010e1896004382d28010e0ebe004381f18010e02420043809b81db200730503001cc0e3c007306d9001cc0aa4007301cb001cc2704007306a7001cc11f400730533001cc15c400730c17001cc19740073050b001cc316c00730005001cc16d4007305bb001cc1a2400730779001cc048400730505001cc313400730a1903a1400ce055200338353800ce0cba0033826f800ce0fee0033825d800ce09e200338396800ce08fa00338608800ce183200338457800ce100a0033827f800ce1ae200338269800ce0a060033827e800ce1ada003381c7800ce09ea00338279800ce00fe00338403800ce007a0033801c800ce0066045e801ec2b7c007b0b25001ec307c007b05b5001ec16ec007b091b001ec16c4007b05a5001ec1d7c007b03d7001ec0f3c007b039d037d400ae05ca002b8269800ae09d2002b819c800ae0a06002b803f800ae09fe002b84f9800ae128200488013c0c14004f04bb0013c1234004f03030013c0bdc004f04df0013c1b0c004f0b250013c277c0db9001f832e8007e0a16001f83538007e0cc6001f81968007e0cd2001f817c8007e0656001f827f8007e09be001f823e8007e0a06001f81c78007e0c6a001f866b8007e02ca001f81928007e19d605a4800cc1f24003302a9000cc26b4003309c7000cc003400330005000cc27040033001f000cc13fc00330503000cc0e3c003304e9000cc196c0033050b000cc009c0033032d000cc19a4003300190015c00ac007b04df001ec0e54007b01c5001ec18d4007b0cd7001ec1374007b0165001ec0c94007b03ff001ec1694007b075f001ec00d4007b02e902a64009e00020027827f8009e0a06002781c78009e0cb6002782858009e000a002782748009e0f92002786828009e093e002781728009e04ce0027813a8009e0552002780068009e13820027801e8009e19ea0027818c8009e0fee002780138010e0d120043810e8010e02ca004382d28010e0ebe004380218015609d60055830f8015608c20055859a8015602aa0055820e801560c82005580fe81402008702e90021c1b64008707c90021c0b94008702710021c344c0087013d0021c13bc00870a3b0021c15140087014b0021c0a3c0a0d003d832d800f605da003d8002800f6007e003d8534800f6007a0043826f8010e08ba0043860f82a92007b003f001ec32a4007b0943001ec0eac0b69) (ReplayFast.packedGroup 3 0x3b30024c0ac4009303bb0024c0e840093045d0024c12ec0093072d0024c117c009307010024c13fc009308070024c0b2c009305030024c13dc0093047d0024c0e3c009306d90024c2a94009305090024c23f40093026b0024c244c009302570024c08dc009304e70024c17f4009304e30024c0134009309630024c068c009301c302c3400ae035a002b8121800ae0a1e002b8288800ae08060556800fc00ac003f0027000fc00e4003f0033000fc271c003f0663000fc0cac003f04ff000fc007c0093038f0281400e6039600398136800e617a60c54800fc0aa4003f01cb000fc2704003f06a7000fc35c4003f04fd000fc00ac003f0027000fc0034003f02d9000fc00cc003f09c7000fc11f4003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2cb002dc113400b70807002dc13dc00b70d6d002dc11f400b7026b002dc072c00b70cd3002dc1f0400b701ab002dc144400b703f902c64015604660055811b82ec20093003f0024c274c0093001d0024c072c009301050024c0344009300cf0024c0594009309430024c29a400930a650024c16c40093051b0024c137c009302ad0024c0e640093) (ReplayFast.packedGroup 1 0x2dc1cb400b704bb002dc274c00b7001d002dc1d1400b704d3002dc015400b70913002dc11f400b7))))
def a17 : List (Nat × Nat) := [(12,0x3bc1c20c1058028010808003f817808202e), (15,0x38418208003f817808002e), (19,0x2000fe05e02a010005c01f), (21,0x3d81dc0e705802a410802e), (25,0xe1067030410a02e), (28,0xe1067830405c01e), (30,0x6b104001fc0e405e02a013c06002d010007c02200e), (33,0xb0048013805c010), (36,0x29e0e1060817808203001700b003e011), (42,0x29c0e1068817809e00e), (45,0xafe14e07f838418205e01700b005001f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x2a90035c274c00d709c10035c1f8400d708230035c321400d707110035c1ff400d705070035c025c00d700ad053a4016e05da005b81548016e0396005b86b38016e17d6047c802cc00c400b3002d002cc0aa400b309d3002cc072c00b3000d002cc270400b3030f002cc138c00b30807002cc016400b7005b0035c020400d70d8b0035c11f41acd005b819d8016e0396005b80188016e00ca005b819c8016e0952005b827f8016e0a06005b81c78016e0c0a005b84e98016e001a005b81878016e005a005b81358016e0902005b800e8016e007e005b826f8016e00b6006b86b6801ae00920d70802cc0af400b30607060c400fe09fe003f8281800fe071e003f8302800fe13be0b228018c1bb4006302fd0018c1e9c00630bd5017d400b613a6002d80e5800b6001a002d802c800b609c2002d826f800b6003a002d84e0800b600ca002d84b6800b60062002d8284800b606ea002d81a2800b60db2002d81c7800b60a06002d827f800b61956002d84f9800b6005a003f84a18019a006301cb0018c0194006309d30018c0034006304e10018c137c0063001d0018c007c006300810018c00fc006300490018c0144006300670018c0dac006304e90018c1fd400630cbd0018c2a94006300190018c00c400d70661023e4019e13be006782da8019e161a05ba802cc0aec00b302a9002cc274c00b301cb002cc003400b3001d002cc270400b3045d002cc12ec00b3072d002cc13fc00b30503002cc0e3c00b3065b002cc1b6400b30b5f002cc142c00b30509002cc009c00b30065002cc134c00b3005f002cc0af400b300b3002cc00fc00b30019002cc33d400b307f7002cc0c4400b30067002cc059400b305a5002cc1d7c00b302e9002cc01b400b3021d002cc016400d7006f0035c01ac010702330041c08dc0107096b0041c07c4010701ed0041c237c01070cd70189401ae0396006b80358020e0056008380da8020e0f9e028c802cc274c00b3075f002cc169400b3072d002cc13fc00b30503002cc0e3c00b304bb002cc072c00b300590041c303401070a6103d8401be13a6006f82d2801be00da006f83af801be05d2006f827f801be0a06006f81c7801be0396006f84e0801be184a006f8287801be05ea006f81ff801be036e006f8280801be0b96006f8599801be0a9604e48036c13fc00db05030036c0e3c00db06d90036c080c00db01f90036c141c00db014f0280401ae0396006b84e0801ae11be006b821b82eaa00cf09d30033c072c00cf000d0033c1fdc00cf0cf50033c12ec00cf00650033c134c00cf072d0033c13fc00cf05030033c0e3c00cf065b0033c142c00cf045d0033c0aa400cf001d0033c270400cf05b50033c16ec00cf00550033c19d400cf06350033c1de400cf03150033c353400cf048b0033c097400cf028d0033c093400cf07d10033c237c00cf01bb0033c0bd400cf05870033c100400cf040703e04019604da0c54802fc2b7c00bf065b002fc307c00bf05a5002fc1a6c0ebd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7fd0041c0e1c010700970041c02b414e9006f8135801be0552006f84e9801be0396006f8006801be0862006f85d7801be1766006f81418340a00d704810035c0bb400d7) (ReplayFast.packedGroup 0 0x41c1c440107))))
def a18 : List (Nat × Nat) := [(22,0x3f81c20c104200b805801f), (24,0xe1060821405c02c), (31,0x6232aa03fc1dc0de060815009e030010007c02200e), (44,0x70830415a0a801700b005001f), (45,0x3fc1c20c1056821008002e), (47,0x6b104001fc0bc054027808003e00e), (50,0xe106782c010802e), (51,0x5540a7017809e030010007c02200e), (53,0x3b599782800ff072038418204101800b8052020), (54,0xc460c105e82b40fe07b), (55,0x65e07f83941c20c105a82b410802e), (65,0x1c0ccbc14007e02e816c08002080c0052020)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s19 := by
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
  exact h19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1836 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1836 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1836 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1836 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1836 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1836 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1836 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1836 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1836 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1836 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1836 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1836 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1836 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1836 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1836 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1836 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1836 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1836 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1836 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1836 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1836 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1836 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1836 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1836 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1836 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1836 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1836 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1836 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1836 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 20, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1836 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<1876) : outRef i%2≠0 → outRef i/2<1836 ∧ newAt (outRef i/2)=i := by
  by_cases he0_15 : i<960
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
  · by_cases he15_22 : i<1408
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
      · by_cases he18_20 : i<1280
        · by_cases he18_19 : i<1216
          · have h := routePg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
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
    · by_cases he22_26 : i<1664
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
          · have h := routePg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<1876 → wantedMask (newAt (0+i.val))=get4 s19 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<1876 → wantedMask (newAt (64+i.val))=get4 s19 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<1876 → wantedMask (newAt (128+i.val))=get4 s19 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<1876 → wantedMask (newAt (192+i.val))=get4 s19 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<1876 → wantedMask (newAt (256+i.val))=get4 s19 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<1876 → wantedMask (newAt (320+i.val))=get4 s19 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<1876 → wantedMask (newAt (384+i.val))=get4 s19 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<1876 → wantedMask (newAt (448+i.val))=get4 s19 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<1876 → wantedMask (newAt (512+i.val))=get4 s19 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<1876 → wantedMask (newAt (576+i.val))=get4 s19 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<1876 → wantedMask (newAt (640+i.val))=get4 s19 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<1876 → wantedMask (newAt (704+i.val))=get4 s19 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<1876 → wantedMask (newAt (768+i.val))=get4 s19 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<1876 → wantedMask (newAt (832+i.val))=get4 s19 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<1876 → wantedMask (newAt (896+i.val))=get4 s19 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<1876 → wantedMask (newAt (960+i.val))=get4 s19 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<1876 → wantedMask (newAt (1024+i.val))=get4 s19 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<1876 → wantedMask (newAt (1088+i.val))=get4 s19 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<1876 → wantedMask (newAt (1152+i.val))=get4 s19 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<1876 → wantedMask (newAt (1216+i.val))=get4 s19 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<1876 → wantedMask (newAt (1280+i.val))=get4 s19 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<1876 → wantedMask (newAt (1344+i.val))=get4 s19 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<1876 → wantedMask (newAt (1408+i.val))=get4 s19 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<1876 → wantedMask (newAt (1472+i.val))=get4 s19 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<1876 → wantedMask (newAt (1536+i.val))=get4 s19 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<1876 → wantedMask (newAt (1600+i.val))=get4 s19 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<1876 → wantedMask (newAt (1664+i.val))=get4 s19 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<1876 → wantedMask (newAt (1728+i.val))=get4 s19 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 44, newAt (1792+i.val)<1876 → wantedMask (newAt (1792+i.val))=get4 s19 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1836) : newAt i<1876 → wantedMask (newAt i)=get4 s19 i := by
  by_cases he0_14 : i<896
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
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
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
    · by_cases he21_25 : i<1600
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
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
