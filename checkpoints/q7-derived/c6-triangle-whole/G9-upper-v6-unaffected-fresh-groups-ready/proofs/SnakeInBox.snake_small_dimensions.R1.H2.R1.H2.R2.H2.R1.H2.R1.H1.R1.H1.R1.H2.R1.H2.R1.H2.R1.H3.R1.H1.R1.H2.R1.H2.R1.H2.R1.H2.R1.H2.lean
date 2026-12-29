import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x1a2459d0e486d7166c6983d78688156c6853d1c3260c8462a0c7c594164c5e31788f5d3d2c63b18a45503d70f4a16ec5bc16e00fd16dcf49155006d153806b153052514843090b5c2df10a82f30e303ce3d203af0d380a3028826b04d013103780dd03700aa02a00a7029804000fc03e else 0x3d90f520f783d920a83dc23203a10e707f90e7c8b61fdc3380cc07f50ccc8220cb83360cd48442080f893df8f713d8cf51052c1490424f4f02e807701d87b93e18f6012346f81d2c4ef1be472810ec63310e063610e463118e443a1b806321c5063517cc3d41c445ef1a74f5f1a3068a) else (if page < 3 then 0x1d44fc23efcfb93d5471b1c708ce1c748d03f04fbe3ee0f8c3e04f541bac6ee22f49311a94fbd3edcf803dccf53197867019c886f24f494d24ec67421c493c252c642190464e217485924b885b25185f617ec5f824685fa251059f16907fe1fe8917168c7fb24acfb63ec4fab3dfcf72 else (if page < 4 then 0x3670c843850d9738b8c873664e113194c683600e0731986913800c3730b0d9430bcdc53634b982d68ad72b50d5c14e8d553544c263380c1031eccc12facbec2fb8c5c2d50c9f2b38c622b2cc552c28b092e30b892c58b122c44aad1e2c8fc23f478d1e4c8fe1e6897b3f00fba3e38f68 else 0x3c8cf2c3488ed53238ebd323cebb3124c423ae8c453b40eb7311ceb93b38ea72e78b642d80b2e2cb0b2b2b7cade2b70ada3a8cea23a5cd0a1e9079f1e80d1d1e847a6347c7ab1e887a51e9ccfb38d4cf53970cf738c0cce3730cc83860dc7395cccb3720e1632b8db332c0e0c32b0c89))) else (if page < 8 then (if page < 6 then 0xda03400a6814c042c0bb3a1ce8b3a30f1b3cfce8d3c70f403d04f173cf4f0f3994e643998f3b3cd4e3c38f8e3b38f4e3f3c00e1e3874e1f37bc97625bc97026409942668991265c998266c99326649a0267099e3b80edd3cbcedf3ce4dcf374ced83b58f263b5cf37367cda43b00da1 else (if page < 7 then 0x100840110003ff0ff43f60fc83e90f9c3e60afc2b70abc2ae0aac2a127549bf22a88161fa06d2185c5d916244080b1468d14ccdf819f4d4b14689df27509cb26d4960254494a24fc90723a88d923148be21fc80d20047d31ef87551cbc71e1bfc6ef1aa467917fc5c5158450d11e43c6 else 0x14b46831a083d804f40af1a8c3db0e7838803f00f303c40ee03880e0037c0db015c0540144047010c04100f40483f90fe33f7cfde3f3c9cc26f49ac23cc839205470a1c247081c1c7061c0c7021b446d01b386cd1b2c6c61b106be1854614183c60a181c60617605c9171858715b4563)) else (if page < 9 then 0x3a74d68359ce9b3c94f2231a8eac31b0efa3aacc6b3be0ef63864e153584e043808e013290ca331fcc592a28cca29e8c8629e4b582d34b4c2d2cb442d04b3e2ce8ad82b3cac62b0cac02accab12ab8aaa2a2ca8029c4a6f2ad4a7029b868f14d05380f0c8070d9c7cf22e43651f34684 else (if page < 10 then 0x8f0a1f340ce743b6cd023404d1010b0edc3c54a3f2908a5828cc2640984a4300846f42f78e282bd4d3c34a06f03508d403424d051ec0af4023cd142c648ae35b0e6a2bf4df73278d41366c6aa385cab42b20af7064cbaf27b0e330d8ce202560db636e4ec9360ceaf3610ead3598d69 else 0x3cf897823ec89221007ec1b546230b3c2d03a1089e3f3802e0334df93a581371e0ca232898a0a0c3c26f34d075231bc9f1176816f0b1c2652a542c83948c931c34ebe1634e4316889233f804052dfc285287459525e4d3f1888bb738886372934a1a2888a592684a6a3f94e6e3264214)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x2bb8d183910e4539acee13464b6f39f0e6f39b076f2ffcd4a1df47821df0b753520c7333c083d37f4b352a84e2938a8c7831d4a9e2a58aa42f88aa216c0515145834a0d2c11326949a6243c9db0f283cc0e143871fb481d3f6c6d41c38fda18046973f60696162cfd71774fd63f40fd2 else 0x1330866132c11f047810e01f4121143808e02406f239f4c923b50ae238e4e5f2adce9f2f84b392c18b7339ecc9732e0c4d3144c9a2ba4ae635bcd491decaf602f4b7c3a44b022f80b012d7c67e2aa0bb62a6409a2c10b7b2e00b7e2da0ae516c8e4235c4e7e39e8c4c2ec4bb33140afb) else (if page < 14 then 0x27f81832658b471a38b0528aca542924a132a709c80b286e72cbc6e50414a3d29a47bf29807723900d081e5cbc232bcbbe024807c1bd46f31bd8491126048f046851004707241c987252368346089853e084811d085424709387b30e9c19f020407a1ec409602541940d0473f1d08745 else (if page < 15 then 0x22c01d4113827e15d05c83a1493e1d006b709ec27a25dc4bd05c04f22f1c1a60670112088456715887211dd02a7083887a2444420082c208082884d26e86c50cec17f193c45e29549ae295884612584fb19b08af06109d2271448b1d6808207e40680b741a3129c05a0bf4203080821e else 0x3964e771734db4344ccb32d548d22d5cca632c8eec3bb8c9c2cc8b373b08ec732f0cbd393cec83bc0e6239845072538251227089913981d00958dfb0a246bf11a4bc6130441e08342940a1028b0fe474c114074d1144e2636a016e120846a17c84ac0be44ab075c8261c888910730201))) else (if page < 19 then (if page < 17 then 0x1af46b51aec75c1ae86b10dd44a310f06513a548ad2f60e032768431092808d0210a12351cd9119403fb39e048508247b22800bdb1ce09ff0b0840f28541a7343441134c81f80fc041008a84aa094c22f247c252088c5e439682e11048f0b2974a3738906ac1d789af0eac8c62258ca7 else (if page < 18 then 0xc903f53848b512824fc72bf018501c07810b4489d1aace2123a484f2d20f4507704d105f846313101b406084bf34e4b0305d44d006041cd1d586b605ec257173063c116816222dc1b834c41723ca476e05d81f222c8f0238e0e9e39c0af2260ceb30b386b31920a18114c6b429387e0 else 0x3f4473c2cc01ca1c3c40b39502fe2dac1c034cc61d3510d43103040e0db0004092493424d420705b4a852a24a902a50a8d0cf024211604cf1ff02c629f4869142828638d095018fc4802f0050512cc43d29dc287092cd0c18e830a0218a8e0954a7f0bbcdfe1e149a31b00b812eb0e2f)) else (if page < 20 then 0x11481730be843618842622654060184c4e0135860b3870b78262849a12183e01b64a5007ec1ae130c407083c60d29043010ca8d652a489e433cc8ff1348d6a19a8676299c8773f4c5c738c8376056438a05e40e632584ae1360ad92b40cff3ad0f0113144c63f74fdc3f64fd5351404a else (if page < 21 then 0x1c7c231186c61908c061a18487671d4c29212ec610013424828081a418782f706400a0255c163059041f22501cf2f641e710dc98c293060e183090e1354a3a13004e70dec378187c956029427812b400107e876828c0cfa07b0e86196841819a404b0748a0828bca03181060318803e1 else 0x3fa461c)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3f2cfcb377cfcb1c94beb10783e51290fcb26d45fa3f2cfcb3f2cfcb3f2cad3000048d123094f065418e132816e15704c10c0078618188420130948067404d3ecc1f412f09df122c9fb142830f1068d080c1c2702e2c9ba17f0a05283c9cf2b900ef288030629b05ff16789fe29a8726 else 0x3f2cfcb0468fcb2274fcb3f2cfcb33cca463f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2c71b3f2cfcb3f2cfcb1ce408602a8fcb029cdfb3f2c6b90850fcb3f2c8753f2cfcb295c8693f2cfcb0834fcb3f2cfcb11ecfcb3f2c7453f2cfcb128cfcb17d8fcb10600983f2c4a51334cd82220fcb) else (if page < 3 then 0x3f2cfcb00a8fcb3f2c1c03f2cfcb2fd8fcb3f2cfcb3f2cfcb1c6417a3f2cfcb3f2cfcb05d48963f2c0930268fcb3f2c0973f2cfcb3f2cfcb3f2c73d07b471a0858fcb3f2cfcb2e90df93314fcb31e0fcb3f2c73a3f2cfcb0388fcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb28744413f2c262 else (if page < 4 then 0x3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb2efcfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb0634fcb3f2c1da3f2cfcb07ecfcb1434fcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb else 0x3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2c4383f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb))) else (if page < 8 then (if page < 6 then 0x3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2c96f3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb1350fcb3f2cfcb3f2cfcb else (if page < 7 then 0x3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb else 0x3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb017cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb)) else (if page < 9 then 0x3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb132cfcb3f2cfcb3f2cfcb3f2cfcb else (if page < 10 then 0x3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2ce383f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb else 0x3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb1278fcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb else 0x3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb) else (if page < 14 then 0x3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb0bdcfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb else (if page < 15 then 0x3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb else 0x3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb))) else (if page < 19 then (if page < 17 then 0x3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb else (if page < 18 then 0x3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb else 0x3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb)) else (if page < 20 then 0x3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb else (if page < 21 then 0x3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb3f2cfcb else 0xfcb3f2cfcb)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x1f80f4076033f204101c80a6080e4052019f204101c80de080e406e0298203901b80d66e11fee03f01b80cff01c80dc04ff80e406e03399843788104062011e203101780478810406202f820310178047880c405e0298203101780a7880c405e02d8203101780b65e11f978447f81bc07e02f8203f01880bff01780ac04f2d08fcb4223f80ec05e02bd603b01780af580bc05a02bbc05a02b005f602f01680ae52111fc06e02f013ee02f013801f380dc052027bc052027003ee02f014809e940ca029012e501680a404b84082021008e101080640238404201d008e1020808403f8404201f008e1010807c0338404201f00ec7c223d807c03a01bdc03e01900bc20110068026200f0068027f017807c01f3405a011006cd00e804401b3402200d005da011006802fa011006802e8812402200992029008802648064022009a4032011004c9008802400f48044012007c8044012007,0xaa90a7c0a4e0a2009f209c4099609800952092508f808e208b408860858082a07fc07ce07a00772075c0746071806ea06bd06a7069106640636060805db05ae0598056b053e051004e304b604870459042b03fd03cf03a1037303450317030102d402a7027a024e022101f301c50197016a013e011000e200b400870059002c0000) else (0xb0847ec2111fa06102e80770817409a01dfa06102e8137081740b601dfa06102e816fc81840b2019c20590248067c81840b2049c205902b8067c81840b2057c205902b8127881840a2011c20510248047881840a2049c20510268047881840a204da204d02480478814409e011c20510278047881840a204fe205102781369e12fa784b69e129a7847e9e111da05d0268036e813409600db604f025802e92111d205902480273813c08e007ae04f023801f28134092045a084be8211fa0020008203e01e00e0060020c102080f40738208102080ff0408203f010e0810407e039c102080fc07bfc07e02f00fff01f80dc05ff80dc05e01ffe03f01d80bff01d80bc03ff80ec06e02ffe04101f80be080fc05e01ffe04101f80de080fc06e02ffe04101f80ee080fc07602ffa04101e80b6080f405a01dfa04101e80ee080f407602d8203d01d80d67611ff603f01d80cfd80f4076033,0xab00a9a0a840a560a2809fa09cc099e09700942091408e608b8088a085c082e080007d207a407760748071a06ec06be06a80692067c06660650062205f405c605b005820554052604f804e204cc04680439040a03db03ac037d034f032102f402c60299026c023e021001e201b401860158012a00fc00ce00a00072005c002e0000)) else (if page < 3 then (0xfe07b03b80fefa171be8586fa14fbe8447f81ec0b603bfe07b03580eff81ec0d605bfe07d03d80eff81f40f605bbc85c6f2161bc853ef212fbc84b6f2111fe07702b80dff81e40ee037fe07903b815ff81e40ee067fa07503280d6e2161b8853ee212db884a6e2111b802000e206e03601a00a0030f10388144063e207103480c7c40e2069028f882040e2069f104081c40dbe207103681a7c40e206f018f881c40de051f103881bc0d3e207103781b7f81bc09e02fe206f02780bff81c40de02ffe071037813f881bc0ce04ffe071037819f881bc0d604ffe07103781af881b409a02dfa07103680b7881b40ca02dfa0710368197881b40d602dfa07103681af881a4092029f207103480a7c81c40d2049e20690328127c81c40d2065e206903380a7881a40ce049f2071034819ec214fb08536c2149b084b6c2129,0x9e009b2099c09860970095a092c08fe08d008a20874085e08480832081c080607f007c2079407660738070a06f406de06c806b2069c0638060905da05ab057c054d051e04ef04c0049104620434040603d803aa037c034e032002f202c402960268023a020c01de01b001820154012600f800ca009c006e00580042002c00160000) else (if page < 4 then (0xf906082e4153820b90548267e41820b905ae082e416a0a9f906082e416f820b905b8267041720b7054e082e416e0b5f705b829c12fee0b7059825fdc16e0b3053fb82e416e0b3b905b82cc12f6e0b505980ceec16e0b5059f88304162091f105882a4123e20c105882a7c41620ad048f883041620adf105882b4153620ad0528236ec15a0ab045f382dc14e087b7054829c10fca0b50568296d41520a5012f282d41520a5b505682a414bc20c10508247841820a104fe0828413e091c1050827c133820a104f82767c136097047d0827c12e08fa104f826c11f4209f04d825eec13e09b045dd827c13a09bd705b825c10fae0b704f825edc13e097043db827c132097a104882341132208f04682273415a091046e6827412208dc90548244113920990488226a4132091044e48244112087810388184083020790388186040fa071030c081fc0c20418103f81c40830207f0388186040fe079020c081fc0f2071bf8586fe14fbf84befe11f,0xb5c0b2d0afe0acf0aa00a710a420a1309e409b509860957092808f908ca089b086c083d080e07df07b007810752072306f406c5069606670638060905da05ab057c054d051e04ef04c0049104620433040403d503a603770348031902ea02bb028c025d022e01ff01d001a101720143011400e500b6008700580042002c00160000) else (0x3e41e20e9072fc83c41d20e7e106e8364143fa0e106e8337e41b20c904cfc83841b20c9e106c835c133c20d906b8327c41c20d1048f88344192091f10708344193e20d10668247c41c20d1066f8834419a0c9f1068833c123e20d10678327c41a20cf066ef833c1960c7dd066831411bd60cf065822f3c19a0cb045f48364192089e9064831c113b20c906382279c1ae0c7043f3833c18e087e7064831c10f9e0c9063821f9c19e0c9063eb833c1920c7e5066832418b0006082f81780b80580282020c10508107041620a1020e082e4142041c105c82c4143820bd05081070417a0b9020e082f41720a180830417e041c105f8284083820bf05881070417e0b9020ff830417e09fff06082fc16f820bf05b827ffc1820bf05de082fc17609fc105f82ec16ffa0c105e8277f41820bd056e082f415a09dfd06082f416b820bd05a82b7f41820bd05de082f417609dc105e82ec15b820bd05d82d7ec1760b304dfd82ec1660abfb05e82ec137f60bd05d82cef41760b304dfc8304172099,0xbea0bbb0b8c0b5d0b2e0aff0ad00aa10a720a430a1409e509b609870958092908fa08cb089c086d083e080f07e007b107820753072406f506c606970668063905e205b205830554052504f604c7049804680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0x4b805e440231e00f8d006c5802e240130107883841830107c83c41830107e83c41830107e83c41c30107e83e41e30107f83c41830107f83c41c30107f83e41e30107f83f41e3fe0fb07b837ffc1f60f7077fe83d41da0ddff07d83ac177fa0fb07582effc1fa0fb05dff83f41f60ebf907b83d41d3fe0f706b82dffc1ee0e705bfc83dc1ae0b7f907b839c16ffe0f907b82dffc1f20f706bfe83d41ca0b5f907a839416bfa0f907a82d6000f107703b01d00d00584001e20ee07603a01a0070f107703b01d00d005801c2000f107603a01a00b00387883441620718083c41620718083c41a2071f107482c40e3e20e906881c7c41da0d1038f883b41d2071f107782c40e3e20ef06881c6020f107781c7c41de0e9038f883bc1da071ff07883bc19fe20ef073833ffc1e20ef073f883bc1d60cfff07883bc1d7e20ed06682b7f41e20ed056fe83c41da0cdf1076839419bfa0f10768397c41da0eb066fe83c41da0ebf10748324153f20f107482a7e41e20e9064f883a41ca0a9,0xbcf0bba0ba50b900b7b0b660b510b210af10ac10a910a610a310a0109d109a109720943091408e508b608870858082907fa07cb079c076d073e070f06e006b10682062b05d4057e052704f804c804980469043a040b03dc03ad037e034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 7 then (0x7e02780f801ef804f01e003d3c07300f7002780c001e9e02a807b3813c04e00f64027809001eae04f00b803d5809e016007aa013c02800f7f02400fc0109002a8042e812003a0085b024006c010ae04800b80213c09000f0043f810a07ef804281e2140ab980850266402140916c08501b57021405d580850165402140513c08500f480214021e20c105981c4082033f106082940e2041012ecc165b3019694149a50127f81fff40fbf607bf703bf781bfb40dbd606be9034f081877c0bfba05dd902ceb815f440a39604bc9024e3811f1408b7e03fbd01edd80eee40736e037b501ad880c6b405b5602ba7013d080867c03f3601b,0x7a707780749072706f806d606a706780649061a05eb05bc059a056b053c050d04de04bc049a048504630441041f03fd03db03b903970375032c02e302cd02b702a1028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x6a033012fa035019f2035019dd01e8076e807401b64032009aa035aa01daa019e80665806c0172c01e00bac01e00bd803c0172c01a00bac01a00bd8034017e00d005c7007801e7007801ee00f003c7004801e7004801ee009003f802400f6007e2c703e046efd886b1d6069dafc56bfe07e01f80f9fc0f803f01e3f80fc073fe07001f80c1fc0ce03f013bf819807e0267f02e80fc03afc05d01f0075f00ba03c00eae80e603ae005d01800757405501d6702e809c03afe05b01f806df80b603e00dbe016c07801b5b01cc06dc00b603000dad80aa036ce05b013806d740b601d00dbf815c07e0175701cc05d5c0550176702b809c02ecc057013005d900ae02400bbf815807e0165b02b006c02cae05600b8059fc0a803f00a2b815002e0145602a0058028,0x92b090b08eb08cb08aa0889086808540840082c081a07f907d807b80799077807580739071b06fa06da06bb069a067a065b063d062c061405fc05e405cc05b4058505560534050504d604a704780449041a03f803c903a703780349031a02eb02c9029a02780249021a01eb01c901a701780149011a00eb00bc008d005e002f0000))) else (if page < 9 then (0x3d41ca0c5ed0728297a41ca0a5e90728317ac1cbce0e5d7063825fdc1ae0c7df06b825fdc1be0d7df06b831f641ae097f706c835f7c1b20d7f505e82d7d41720b5b905a8297d416a0b3bd05a82cee416a0b3dd04e826ef413a09bb90508266e4132097b5042da82767410b6a09999042e5826c1179608f045d5823c1173608f045e582341175608d045cd82341171e08d045e3829c10f8e097043e3823c10f4e08f043cb823c10f8e089043d3822410f2e089043c7822410f8a085a5042c682162410b160878b042c38217980cf2811404bd40ca025ba05b00ddd02d812fb815c02fdc0ae047ee05f02bd902b805ec815c08fd406a033,0x7b20790076e074c072a0715070006de06bc069a067806560634061205f005ce05ac058a056805460524050204e004be049c04870472045d04480433041103ef03cd03ab0389036703450323030102df02bd029b027902570235021301f101dc01c701b2019d01880173015e014a0129010800e700c600a500840063004200210000) else (if page < 10 then (0xa701c40c205e027811805e00ecf051027c11e084ff06f827e000ff07703781960c705f70837c19fc20df04fef833c13f00070837819a0c90505a804e026008202100fff837c19ffe0e106fda0270130084c105a028413e084e106082d0142084c105a0284122084aa802f008803eaa007c02200fe105a028413e084aa800a0035e010007903b01d00b0038ee068033c1940c60477c03dc1cc0d605b7402c01520a60520223c41d40e9064828bc41da0e6056828af008003c81d80d006102480e3fc1e20ef072028bc41de0e4067828a000ff06082ec1700b50580282000ff06082f016e0b005482834a0c1020f883241600a905302901112803400c00520260120022000e106e035c1a00a0d604f025c1135fc0abe20e505c02d41600a90534001fa0f40760370179d00e505c02d41600a90446f835c17c0b805b82cb2c13c09c04df503981c80a28003e41e80f106c02e0153a501aecc1760b5ee068033c194089043e8033c1600a9050024410fd00b805802a41480888f017804001f00d005801d7c0a004f826812c08ea20450218109b305d82df901980b4054024011c02fa505af4238b83a81cc07f03881bfac1960abfb07582afb41d60cbe7063829fdc1ce0c7e9073829fa41ce0c7e50628297d41ca0a5,0xea00e3c0e000dde0d870d650d430d210cd70c8b0c690c470c180bdc0ba00b640b320b000ac40a9f0a4809ff09c3097a093e0902089e0862082607c2075e073b06e5068e0644061505fd05a7055d050704be048f0460040903f303d00387033102e802910248021901f601a1018b0132011000ee00cc00aa00880066004400220000) else (0xd203c348070dde0e00306b106b01580a9a7419c04ecbe0c802462305b00dafd82b805d5a8aaa09000857e0480043641a40606c434d8152bf1556aa0218108006aa808a042002ae816c0b4059f2032018bfc0cc05601f802200dc00206802f816c0b0051028013e0970488212d014209f04882138417c0bb05a028813e08e0425a6030808402355005e01f007c001fe0ee072037817c0b70514f824411e08403f80ff4a09c04c6c03401980c90630220109d80bc05802140591007882f016008502800c0052020008803bc41920b0050021402155009e011007d7f042e802c01400850087e03ec1d40dd05d5f02f01760b2055026abf82e8075d20e5064e2205400a2000f907b03a01b00b8d2065014f4238b83940d4066ddc6b19e040807bf41d80e1068033418808caa804f017803f3c1440910478212e008003881b80d804d02480c0053ea0f103a81c7c41da0e6066828abf82b805dfe0c1050027c13408ec461b305ae9014009901f80ec05f0007083401820be05a027c1094409f048823c109bc0be051028013e09604882134a0f107483241580a20426941e2071e106e836419a0b4042740381c001fa0fa07a03b0179f40be05e02ec16409a9701ac09e03001780b404c00e,0xe440e2e0e180df30dc10d9c0d770d520d2d0cfb0cd60cb30c8e0c760c440c120be30bc10b780b630ae60aaa0a470a1509e3097f0936091308bd088107f607ad077b0763072706eb06a2067d065b063605ec05cb058c0574055204fc04ca048e041d03ee03b2038d0344031f02d50271023501d2017b0158010f00f700ad00640000))))) else (if page < 16 then (if page < 13 then (if page < 12 then (0x6c02e014009904b0222000e106f03601a00a08003e41ec0f406c02e2000f907b03d01d00b88003f41f40ec06e02f2000e106f03701b00d08003841bc0dc0680283701780a004e82681190007f83e81ec0de05f4001fa0fa07a03b01790007e83e81e80dc05e40017c0b80580274081c00a104f0270130090f407603a01ca0c405240017c0bc05c02800810005f02f01700b002040017c0bc0580280081d80bc05802b414808cec05e02c015a0aa0527c02e416c0b405402630417e0b4059827f381740b6059813bfc1820bf05a02cfa81740ae055822b9815c0a8053821be01ee0e606b02dbf81ee0e606b02dbe01c00d906b0263801b20d606402635813c09804b821b20150098044821b981ac0c8063821b3815c09e048023f9816c0ae053821afe0ea03d01b80d806b02500aae207403601a00ca0440125e40e806c0340194088024a783580ec05e02c015c08c016b083580ec05e02c015c08c0168882700b803c010007403400ced474103974303974238183981c806603276b07f01fad515ac13801cb4c09c00e5aa2b58260031698130018d3867306401232f8330099a70cbf978c420b601b62305d00eb2f188efc82d015c0340175fb05a00d31117ef1117e4168034bf45d105400a2fd174efd174415802cbf05d1b5056bb4c57f,0xef30eaa0e600e160dcc0d820d380cee0ca50c5b0c110bc70b7d0b340aeb0aa10a570a0d09c4097b093208f608ba087e0842080607ca078e0752071606da069e0662062605ea0586052f04d80474041003ac0387036f032302fe02cc02a702750250021e01f901e101af018a01720133010e00f600c40092007a0048003000180000) else (0x58010006102f01700a0020b002000c205e02e01600a16004001840bc05802800829806c02801340940440065300b8050026812808800c88014006002000880380191002800c004001100600229806c02e014009a0440064a00d003801800a404c0249400e006002901300900112803400e00600290120022f008003c81d00d005801c7f83d81e20ee07082fbdc1ae0be050027c135fa0f107083781b00cdd0058028012208b0447f83e81f20de06082dffc1fa0f606f0304177a00b00500244118087ee06f034019e0ca0637703781a00cf065023b2815409a0470230117d00d8068032418c088ec05802b41540a40464001fe0fa077037817df40be05e02ec15409afc05e82e81680ac04e5f02e016e0b2053025bd817c0b805b82c812df40be05e02ec16409ad0058028012208e0446802c01400910460223d817c0b805b82c814de80bc05c02d41640a48002f81700b00500103a01700a905302901110c02600b003800d00576034019a0ca0620233b01b80d00668328189d00d80648318188088ee06f034019e0c60477403401920c60620223b81bc0d006783181173203900e806c034019e3029812c08e044021f7817c0a004f826811d9c0ae048023c114086c804c02401120860047403601a00c90620223701a00cd0650310119d80dc068033419408cec06e034019a0c40466802c01400910470233401600910470230111d40ae05602ac11402a8003e41e80e806c02e3d81dc0e8073831814d0007f83e81ec0ee05f4001fe0f6077037817dbc0be050027c134096de05f027c1340960476f02f814009f04b023bd817c0b805b829812dd00b805802a414c088,0x12ef1298124111ea1193113c10e5108e10370fe00f890f320edb0e920e490e000db70d6e0d250cdc0c930c4a0c010bb80b6f0b250adc0a930a4a0a0109b8096f092608dd0894084a080107b7076e072506dc0693064a060105b7056e052504dc0493044a040103b8036f032602dd0294024a020101b7016d012400db009200490000)) else (if page < 14 then (0x78833c1680ad051028012208e0425a62aa04400a0049018008002200eff07e83d01e20de05f02f0176071f7077033c1900be055827c11c08bf107202d01660a805282100e2033f107503941a00cd0648318111bc0be05b82d014409f0488212000e106f03401920b40500213b81a00cf05f02d814409f0427703781a00cf066828811c084de06b028013e09a04c023810df40f505f02ec16e09a03e81e7401600a2050027c12208c0085e010007903b01a00b004101bf603a81a00ce066831011808abf01fc0ec07102f013c082037a701b80bc0500278118017c20be05a027c1340960427c83841bc0d006082d01094803881940b004d024811bc41c80c105a02c414a0848003fc16e0b005482800810007c83d81e20e106482e2000c105d82dc16a0b00507883041740b405981c40830007083401820be04f823a000ff077037817c0b704dc001fe0ee05f028013e08e9401a007003001480980111002800c002200e0060022f008003c81d80e805801c5e010007903b01a00b0038bc02000f207603a01a007140060020007c0380180082800c004000f807803001050018008001e00e00600209600f006002d01500900192c03600f006002d01500925806c01e00c005a0240065f010007d03d01b00b803cbe02000fa07a03a01b00797c04001f40f407402e00f2fc08003f81e80ec06e02f4d80ec03e01c00dc0640169701b807c03001780a801d2e03700f806002f015009a5c06e01800bc0540260074b00d803c01800b405400c9701b807c030017809801d4e03701780a004f023003a9c06e02f014009e04a0075300d805c02801340940449d01e807c03c01d80c80351e02f00f804001f00d003a20050018008002200e0044400600200088038018008a401a00b005002481180894803401600a0049022002290068028012408c0440044780bc02000f806802c00e8f017807c02000f806802d7e04001fc0ec06e02f00fafc08003f81e80dc05e01f5f810007f03d01d80bc03e,0x16c3165315e0157015001490142d13ca1366130312a0123d11da1177111310b0104c0ff50f9f0f490ef20e9c0e450dee0d970d410cea0c930c3c0be50b8e0b370ae00a890a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (if page < 15 then (0xddc6c502d015b5884bc10007f037015007c02000f803afc08003f81f40dc05b01f007f3815c01f007ecc15003a01b00a3660ac01d00d8059a507e83841bc0d0060fc0320150071034df816c08003f81f40f206e02f00fb660fc03e00e806d5a815c09000f803eaa02b812001f007f801c3771b142c008003081600a004f0105a60880140060029010004401d6980c2041010c001fe0e406f034019e0a20476ee362844410006e03081780a004f010007401dbb8d8a11104001b80c205e028013c0400190074e02000c205e02e014007802000e8068019b30d284b81c806e01f00c005e0290075d10d280b0051a502a80b00517c04001f40d805f02d80f2000ff06082ec1600ad05001034a09001600a0021a742e20ce04001b80c2054028008001da741c00ce0388147a11c0c1c807f03881bc0c96004001f40c205b028008003fac42e208003701840a8050027808001dac425e08003701840a8050027808001dac42c014e04001b80c2054028013c04000ed6206102f815009fd042020e103e01e38019c0b6038814406dc00ce038814402369828011006002000a003e018008002200efe06701c40de02fd6205f02a013c03f0007c83841bc0d005a0280109a5039c001fa0e106f03401680a00424001c20de05a0280108071028813ed3050018008003c80f80760300106941c009e0208086b815807102080c6d30156d304400e2049018008002200ee820fc03e74107c01e2d3050018008003e80f806e0300104001fe0fd07c83c41680a204201f80f8078038810304150090034014008203f014809802200e0044441e20c005701c407c03801800bc05402000752023c06802f01600a004901f008003e007aa816104801c40c205e02780bc04001d008e702000dc06102f016c0a004f010006c01d0007f03701840bc05b028013407c03b0106702400dc05e028013c06002000b804400f5502c20ae037014007c03001780800230007f03701840b605002780f804000e8003f81b80c2057028013c07c02000755409701b807c03b01800bc05200e,0x178c175a16da16761647160a15cd1583154714d61499145a141b14061393132d12fb129711fd116310d9105b10290ff90fa20f3e0f010e810e420de90d850d050c850bf80bb90b7a0b310af50a680a2c09ed09890973090f089e082b07ee07b2079a0734070f06ea067705d2053b04a30418038b0301027701ed016d00f000730000) else (0x1b307f83e01dc0e606f035817c0bb8003fc1ec0ee06b02fb841ac0ac04c820408202cd7066032c1570007d83841ac0d00506f8358137ac09f04d822f580b7ac0bb04d822f5817609f04dee8358137be0dd06b7d83741adf40de06e035819409ad704f027013608aea06b833019608ad60678334197be0d6065f003741ae0cc04e7e03741ae0cc04e7f03ec1d40d705d7d8358197f60df06b7f83ec1ac0bbfd07d8358177698120061010e5f07e03300e206de846b12aa05381c806e03681900bc054028013c01da7419c07f02f81535883f80e406102f8153c004188caa81b308f01780a803e010007c01dd08d625540a703940dc05e02a014009e00e8003fc1f20ee06f02f81680b3ad40ce04800bc01f88c36603a01b6b1030817c0a801f8003fc1c80cf05f028811dac4b4c16004001e40c205e02a0140041ac4b4c16004001f40c2054028008003fac42c014e07002000dc054028013c04000ead40ae048013c01f5a812004f017803f381740ae048010407e00fce04f02400e205100f5b02b813c04101fdb02b808203f00fdd02b813c04101fdd02b808203f00ffc03dc18e0b6cb05702b01576a022005002680c0052020008803ad3044012005001800bc05a020d6207f02f815003f7c04001fc0fa06c030813407602dd6217104001fc0dc06102800f8041ac4b4c55404001b80c2054028013c06002d01000475885f82c008003f81b80c205001f008358858410007f037015007c02000f803b5896980c205d02c815009b7c04001fc0fa06c030816c079ac40b405602a6942fe08003081780a003e010007c01dac410007f03701840a805002780f804000e,0x12e11270122611d011a111571135110610f110c210931071104f102d0fe40fa80f6c0f3d0f1b0edf0ea30e670e450e230df40dc50d930d540cad0c6e0c220c0d0b8d0b000a9c0a5d0a2b09ec099509150895080807c9078a073406eb06af0673063705fb05cc059d052a04c40485041403a102fa027a01fa01a1013d010b008d0000)))) else (if page < 19 then (if page < 17 then (0x3660b501d00db660e003000e806d0007f83b81c80a204f80e806de20be05c02d01600ad05482441080710206cc10a03a01b6cc19c04e01d00db11030006801c00c6230d984bc18008003f81b80bc03001065e310869007e02f00ff1707f01c40de02fcc0640316d402d40abfc0f907b83b81a00cf05b023a000f907b03801ac0b5059ecc1fc0ba05b01fad40270130061010807f58955029c06e02f01500a004f024803b58858029008003401840be05802a01400920200046b106601c40d005f02a014009a04901800b40400110047883b81bc0cf064828811c0848003e41e80f107403801900c105482931186901f20e5064031c16a0b0054f4238b83940e206f017ff82d013c091028807a000ff07d03b81ba0bea0030010007101f00ec05a020d6214104001b80c2054028013c04000ea601b00c205b02801340940448003e01e20e406f835c19e0cc05802881400910470213b81d80df068033c19a0ca062023b5885f810007f03e81e40dc05e02a00fb4019a0c905802881400910470213401920c105a02c01440910470210021c80b104f007bb81c80de068033c14408e0425a608802c413c09002800bc04001e0074001fe0f107703841a00c105f0282bf827803dfe0f1072038417c0b4059828b11955036612e06002000dc03e01800bc0520200075a02c415c09e030813c08001ed2827803dd08e0655409702d014a08403700f806002f016803b58850410007f03701840a003e0106b12aa05380dc06b02f01500a004f007742358955029c0b405282100dc05e02a014009e02d0075d10d2819758955029c06e03381780a8050027803b5896981c009004001b80c2054028013c05e029007742381869410807f03780bc05bb308003fc1f00ee07583981be0be05dcf018404201e008e2204f007bfc1fa0fa07a03c41d80dcf1077037819e0cd0648288109dc0de06783241440910425a605ae230d980d7981035881cec20d703d01780b805b025006b771b141ae05ad620d702d0152000e106b034014009b,0x172216f216b5165115c71597155a151b149b144f141013ee13c91366130f12d212861206115f10ab10480fca0f570f0b0ec20e780e140d940d300c7e0c0e0b8e0b1e0aa10a720a0f098f091e08f9089607ef078c076906c2064f05cf051b04f6047603cf036902eb02af028a023401d1017b0163013e012a011200ae007c004a0000) else (if page < 18 then (0x29c071037017809e04a0178047b81a00cf060828813e084027007a000f907403941b00b805aef02f81780bb059027c12c08bc105d82dc1680a204f8238109b20d2f4030416a0b005682a4111888aa811007603a01820b50580140060020008803b1103c41ca0b805a82c005e027003e902000be05a82c0081888120010d620fe070017c0a9978c421b301ae5e31086cc16bb141fc0e0067017f5883800be054027c001fe0ee06f02ec13e08e045e941ffac4b4c11e03080f804001f00765f2d305801c00cc04001780a0020b4c110042014009a041017808002200ed8a0e002f813c03f6003081780aa0500106b10d9869423c09003081780a0030010007c01d74434a1100280124060020008803b5896982c008003e81840a004f0107f83f41e20e406f02f8145d00e106b83401920c404469423e06e032014406002f016808002200ecbe160070033019008002f0140041a508801500a004d02480c00400110076b108f01780ba05902a00f804001f00769407fb307c01e0074036b4c554088014008202d010004401dd08d6217107202000fe06e03201500a004f0077f02e815c0ac01f80b31186cc0fe03f017ecc1fc0ae01f807ed305840bc050018008003e01100774107b03d01e20e806081840b2057d625a80a082000c205e02800f807602000f803a000ff07703901bc0be05a02cc14597cb501100788344060029010004401d74434a0e58002f81780b004c81022005002680bc05a020008803ba11ac4aa814e03701900a8050027807c01d97c1c00cc02e815a000fd07c83d81e20e506c4001fe0ee06f035c1820b7e506c034019a0c90636c83480bf05ef883a015a0a905302901110007883b819e0cd06482c014408e04201c7c41ca0dc06803341940c9c440a204800434a05101d00db8183f81c8072037819005fdc0ed074039c1a00cf0648238109fc0ae02080fc03fb302880e806d0007083401920b404f8213c41de0d006783341920a204882100e2048,0x1696163215c2156b150814a5148f14391392131f12d512b01271123f120d11ce118f112b111510af103c0fbc0f7d0f330e990e260db30d5d0d070c7c0c090b8b0b0b0af50ab80a4509ab0962092308e608730800076606f506750650060605a2051504d6047f042803df03af035902ce02780246021601bd014d011100e1008a0000) else (0x31115aefc08003f81e80dc05701f66027012008d0456b1088838010007f02a014007c02000f803b2f02e80750007e83e81d80be05e02ec16a09e04e007a000ff07e83b81d80be05e02eeaa05040dc05001f00c005e020008e802c01440a004f8244119ac410007203701840a805002780f804001f00756b05a028b1102b814402eba45a90515d02d3828ae9169c14409e00f5d0051027803dc80d4066032015006801c00c7903901c40d406900c002400d4e06701c80dc05e02a013c09a04900770835c10a07f0346082140d1a40b005380c205e02b814009e04a010003aaa04400a004d01800a40400110077c83a01820b00548217fc1f00e006803241820b3042fc8384192085fc07c03d410bc20d7067832410b00070832410a051008d841fc0e0064830410a03e00762303f80fc03f60070034019208504001780a0020850340127fc1820ae0500214021fe0ee070830417c09f042f0834019e0c0057021410006e03401433c180085010e7828010a02f007ff83f41e20ee06f02f816fc20dd06b02140db4f067030010a05002480be800c004001c407c0370148082000ff07703981bc0be05a02cc13e08ec004281840436a02c008504001840bc05002480831180fc05e01fe1067827c122085e104280bc01f4e06702140fe0490077f83c41c20cf06082f8141b3042810407e02fb5008502080840235502c206802c01400920300100044011f00e80700340192085cbe5540a703a01a00c404401b80bc054028013c01d888144085d626232aa06cc10007f03701840bc054028008003e011ff07d03c419e0c105a02cf64040b520fe03f01cb2f06cc074036ff07e83e81e20dc06683281190007f83c41dc0de06782f812208e8003fc1dc0de06082f81760b7,0x141613fe13a7136b12de12b9122e11ca115711011067104210100feb0fc60f870f550ef30e910e130dd70db50d2a0cb70c6e0c0b0bdc0bad0b710b270ac30a910a2009fe09b5095f08e208b30877082107e5078e072a06ac067d060a05d8059c056d052304cd0490045103d1038802e102bc020801b2019c016a013800d500640000))) else (if page < 20 then (0xff07883b819e0c1057010407e01f8801c4092029010004401de20e907282b810006102f014009202e0100047480ee07603901be0d006783341960c405702a014c079034012405c01fbf21b305700bbc41c80d005700b802200ff807a83c41c80b4038ca00d004101b80c0052011003d701c005da50a004001fa0f907883bc1c80e106b834019c0cd064830016208403e018004197c2c00fe078839019e09f04202000a8020ae03f81bc09e02e8003f41f20f6074030416be20e505e02d41600ad0467883bc19e0bc05a82c015a08c038e230d985f82800c004001fc0dc05e01f00c00411106782b813e08003f81b80a002e0104441de0cf05702000e206e02800b804001ed6217e04001fc0dc05e02a00f8076037f1072034019e09f0424441fc0ae04001c40de02e010003b4811107f033c15c08002800c005c02000f803b2f85801fc0d106782000a80500107f83c419e0b4059827c10801ed3a1110700338100071037015004000ef1077037819e0ae04801c40a202eee068033c14009f04265f0d2847c1c80c105802100c205e02a014405e020008d70154062011cc0628297d01d80e807282177783fc180084040e901fe0bf05a027fb59d041e20b404202040e2061cbe160078834419e08002f0140041e20e505c02c015a0a90536082f015c0a003881040635c0ac05401c40630007e83b01c20df06e03401820bc05982132f95f82000f107003401820b003881471115ff1102b006802cff07883b819e0c105d82df1100d0038018aa811002800c005202000e804401d6004001840ae050010007c0336a0aa811004e02600a0030016808002200e88014006002d010004401c00bfa06082ec16e0b5055026ac007103081780ae0490208083a0997c2c010007f83e81ee0e405e02e016806f03081780ae020f107403241820b7054821e000ff077037817c0a004f826810ffe0f607883b818209ff1072837019a0ca064ff83f01f20f107383901b16004001840aa05001058010006102e015c0a0020d359cb105aba3d005001c00dc060029010004401c007,0x17b0174016e91652156c153a14e4149b1437141513151288124c11f5119f112f109510170f8c0f0c0ec30e520dba0d470ce40c640bf40bab0af70ac80aa60a6a0a2b09ee0988091508bf0869082d07a20722070a06d80682065005dd057904ec0488043203ce030002aa023901f001a70151010700b000a5009a008f0084007c0000) else (if page < 21 then (0x35885f02f010007f83b817c0b704001f40f206c03401940c205401e47816c0ae04f017808202e0074781fa0be05a02c015c0a001758017c0b405802b812202eb004001f80e405d02d015c09e03601940bc04101800b801d7c0b405802b813e02ebe05a02c015c06e0174001f20c105f02ec1680b00500210081e20c906082d013e09104201fc07f5f81e20cd06082d0160084027803fa1197caa80e0066032010007103701580a80500278082000ff06f033817c0ae02e81640ae02ed6211e06702000dc06102f01500a004f023808003e00e003eb12aa05380e206e02f015009e04d025811c01de20cd05a02c01400910470212c011e08003fc1cc0b4057017807e02e00f807001d9e0be05a02c015c02efe072033c1680b005701bc05c01f008c402000ee072037c1b80d8068033c1600ae02800c005c01100755408f017807c02000f803801a009e84717078837819e09104201fc0e206f8803b81c80de06782d01600ae01f00c005c01f008803ac010007f83b81bc0be05a02b80bc037017007c02200ed6216007f83ec17608003081500a002000feb107f83dc16e06102c815311955023c10007f83b81bc0c105f01780a803e010007c01d0007f83c41a00cf05f023b1182000fe06e03081780a8050010007c01da20cf05a02b80fe06e02f00b803fe20de067832818c08e038e7830417c0b404f8212d015c0510174041680b0057014005dd08e0606a0330193a11ac410007f03e81e40e206f03081780a8020f106783041680a9048821358858010007d03c81840bc0540280082b805c021b500b500e0062d403c41920c1048823811208400e00630015c02ee8471706f034019e08e04201fc0e206fb4c16004001840bc0500100034013fe0f106f032415c08400f803f58858010007d03881840bc0540248104041c20ae0174781740ae04f017808202e010003a000dd06c82f81680b005002100810007083401820be04f8244109fe0ee07303841820be04feb12aa04781fe0c105f81780a802000f803b1186cc2000ff0720378183d08d6217e0b802000fe07903b81c40dc05e02a014009a04901f00c358955013c08003f81b80a805002780f804001fc105a82b814007102080c6200e806082d41600ae02800b8040011007001f5896a0aa811e04f027013008003f81b80a803e010007c01d820bd05c82dc1680b3050027c11c084d0064030417c0b4058027c122084f106483041680910470213480ae04802000fe061028013c07c02ed202b813e08f04001fc0c205002780f805de20eb074839019e0cd05700bbc41d20cf05700b804001e,0x1d921cb71c531bef1b981ad91a901a4719c9195918e6183217b416f3165915f615511508148b13bf134c12cc121a116810db10820fc10f6a0edd0e6d0e170dce0d9f0d550d160c7c0c260ba60b840b520ad20ab00a3009bd095a08cd08ab083a07c90765070f06820629054e04b4045e03c603050288021801c2014400b900560000) else (0xd6269d0b002f81680b005702800a804001758417c0b405802b814002e,0xe400570000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1346 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4073 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x200002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000401140010000000000000000001000010000400000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4074 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4074 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4074 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4074 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4074 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4074 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4074 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4074 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4074 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4074 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4074 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4074 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4074 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4074 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4074 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4074 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4074 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4074 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4074 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<4074 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<4074 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 2, refAt (1344+i.val)<4074 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1346) : refAt i<4074 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_11 : i<704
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
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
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
      · by_cases he8_9 : i<576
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
  · by_cases he11_16 : i<1024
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
        · by_cases he14_15 : i<960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
    · by_cases he16_19 : i<1216
      · by_cases he16_17 : i<1088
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
      · by_cases he19_20 : i<1280
        · have h := seedPg19 ⟨i-1216,by omega⟩
          rw [show 1216+(i-1216)=i by omega] at h
          exact h
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<4074, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1346) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4074, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1346
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98300abc27dc02af058500abc259402af008500abc28bc02af034500abc175c02af037100abc0e5c02af00c500abc290402af0a3500abc1f0c02af09ef00abc0d4c02af096900abc165402af059b00abc0f1402af052b00abc289402af057b00abc0f2402af050700abc0e5402af05af00abc26f402af05ad00abc0e4c02af012f00abc04dc02af013900abc1d1c02af039100abc297402af036300abc148c02af026300abc282402af0a6300abc190c02af061700abc15d402af059d00abc236402af02f500abc0be402af00b900abc041402af010700abc1a3402af0789033840316130600c5804280316063200c5852080316147e00c5851a803160f8600c584f78031606a600c584b4803160b2a00c582cd80316078a00c5829580316144a00c582bd80316079200c5828380316072a00c582d780316137a00c5828580316145e00c581e5803160b5a00c5828d803160ace00c581c98031609ce00c581178031609c600c581b880316121600c581b1803160ed200c583db80316068a00c584fb803160f8200c582e9803160b0a00c5807f80316004600c580c080316072e00c584b2803160cf600c5833f803160f1a00c5809380316140e00c5846c80316064e00c5819480316066a00c5809580316027a00c5829680316072200c5812f8031614b60a548042c260c010b0a410042c28fc010b0a350042c1f0c010b09ef0042c0d4c010b09690042c1654010b059b0042c0f14010b052b0042c2894010b057b0042c0f24010b05070042c0e54010b05af0042c26f4010b0a2f0042c0f2c010b05ad0042c146c010b05670042c0e4c010b0a5f0042c15dc010b08e10042c29cc010b03350042c04bc010b012d0042c04a4010b013d0042c04dc010b01390042c16a4010b052d0042c28f4010b0a750042c0dc4010b07790042c0214018b04e30062c0d8c018b00c500abc05a402af00fd00abc03fc02af017b00abc22c402af069300abc19d402af096500abc296402af058500abc27dc02af059300abc242c02af023700abc288c02af0a7d00abc02a402af02e100abc1c7402af01570207c29fc081f06af0207c1c6c081f03390207c0b240c1902e1816b80b86109e02e1830680b860bd602e18164827ca018b09830062c0214018b0a5f0062c29d4018b03710062c1de4018b03950062c16b4018b09690062c1654018b059b0062c0f14018b052b0062c0f24018b05770062c27bc018b0a730062c04b4018b01290062c28f4018b03cb0062c14b4018b05070062c16bc018b012f0062c16a4018b03930062c2894018b08e10062c2904018b0a3f0062c28d4018b07c30062c0d4c018b057b0062c26f4018b0a850062c1c6c018b00c50170c242c05c309f70170c161405c309650170c1ec405c30717038e40316130600c5851a803160f8600c584f78031606a600c584b4803160b2a00c582cd80316078a00c5829580316144a00c582bd80316079200c5828380316072a00c582d780316137a00c58520803160cf600c5819380316066a00c5851780316072600c5811d80316046e00c5806280b860e3a02e1846580b86051602e1830680b860a6202e1816a80b8604fa04ac8145c166c051703c50145c14ac051703c90145c141c0517046d0145c0b840517099b02bc40316130600c581b88031613de00c5851a803160f8600c5809b80316027a00c5819a80316148200c581a98031612d200c582ca803160b3600c581e2803160a5600c58512803160af600c581e4803160a0e00c581ca803160b5e00c584de80316072600c5819d803160e8a00c5853b80316100600c583c28031614a200c584cd81ff2010b09830042c25a4010b05950042c166c010b03c50042c14ac010b03c90042c0f2c010b0a5f0042c15dc010b09ef0042c29cc010b012d0042c0e54010b05ad0042c04a4010b052d0042c141c010b05af0042c04bc010b05a90042c0cd4010b03930042c2894010b08e10042c2904010b0a3f0042c28d4010b07c30042c0d4c010b057b0042c26f4010b0a810042c19ec010b067f0042c0c9c010b0a830042c2a14010b071b0042c0214018b071d0062c2644018b0a270062c03dc018b04ad0062c0e34018b038f0062c0a2c018b02830062c0994057d008584c1802161506008585408021614f2008581b18021612d2008582ca802160b36008581e2802160726008585128021614be008582bb8021611c20085852080216146a008583e18021613de008581a9802160a56008582bd8021607920085828380216072a008582d780216137a0085833f8021606520085853a8021606e2008583bc8021607960085853980216025a008582d68021602520085829680216025e008582d480216027a0085819a80216147e008582858021611960085853d8021600460085804280316016a00c58065803160d2600c5833a8031605f200c585158031612ca00c582c2803160b2600c582078031608da00c58170803160af200c583ee8031612aa00c5848280316018a059c8207c260c081f03710207c2904081f0a350207c1f0c081f09ef0207c0d4c081f09690207c1654081f059b0207c0f14081f052b0207c2894081f057b0207c0f24081f05070207c0e54081f05af0207c26f4081f03930207c1ff4081f060d0207c200c081f03390207c2944081f040f034bc165c0d2f07a1034bc021c0d2f00b3034bc0fec0d2d0a8584c182a1612d20a8582ca82a160b360a8581e282a1607260a85851282a1614be0a8582bb82a1611c20a85852082a16146a0a8583e182a1613de0a8581a982a160a560a8582bd82a1607920a85828382a16072a0a8582d782a16137a0a85833f82a160cf60a8581e582a1614e60a85809682a160b5a0a85809482a160a5a0a85809782a160b520a85819a82a16147e0a85851b82a1601d20a85807682a160e3a0a8582bc82a16113e0a8581c682a1611960a85823682a1604ca0a85814882a160c1a0a85815f82a1605aa04d08541c260c15070a810541c25a4150705950541c166c150703c50541c0e4c1505) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x40f85318231202af098300abc0e5c02af09ef00abc25a402af059500abc166c02af03c500abc14ac02af03c900abc0f2c02af039500abc16b402af040f00abc04ac02af012700abc14b402ad040f84c18103e010a040f85178103e068a040f82eb8103e06e2040f80628103e0632040f85208103e146a040f83e18103e13de040f81a98103e12d2040f82ca8103e0b36040f81e28103e0a56040f85128103e0af6040f81e48103e0a0e040f81ca8103e0b5e040f84de8103e0a36040f82b38103e0726040f850a8103e121e040f85248103e0f22040f81c88103e06c6040f817d8103e1472040f837f8103e1412040f85318103e0706040f84da8103e070e040f82ba8103e0b3a040f80928148202af) (ReplayFast.packedGroup 2 0x12d608ee04b582fb812d6096a05cb83eb8172e0faa05cb823f818ca01ef0327007bc11d401ef059b007bc0f1401ef052b007bc15ec01ef03c9007bc141c01ef059d007bc227c01ef00f702e5c0c940b9700e902e5c1c740b9705cb0338c22740e35040f83e18103e1412))))
def a0 : List (Nat × Nat) := [(66,0xbe05a02c015c02e), (98,0xb405802b814202e), (123,0xcbe10007f03c41ca0e006602d80ba059), (171,0x6cc1fc0b405802b80bc02e), (325,0x197c2c010007f83dc1c80df05e02e016806f03081780a8020), (368,0x8003fc1fa0f1077039017c0bc05d82dc168071), (519,0xcbe16007003041680b0050024411c08404001780a0020), (602,0x2000fe07e83b01ca0dc06803341780ba)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x758113801d60446007581b8801d6068a007582cb801d612160075844b801d60456007584db801d600ea019d80ce8068601fe01a1850d8068605f601a183bc80686053e01a182768068604c601a1832b806860c5e01a18321806860c2e01a1821e806860856049a80cec260c033b07c300cec166c033b03c500cec14ac033b057b00cec0f24033b050700cec16bc033b09bd00cec0f2c033b05ad00cec19ec033b040f00cec0c9c033b02fb00cec148c033b057700cec25b4033b012d00cec04a4033b052d00cec021c033b019d00d0c06940343043700d0c126c0343042d00d0c10c4034305ff00d0c13a4034301a10147c15241189019d84c180676010e019d82cd80676078a019d8295806760af6019d833f806760652019d8320806760cb6019d824d806760886019d821f806760be2019d827480676033a028f82af80a3e0c3a08c48043c1f0c010f02690043c09b41189007584c1801d612d2007582b9801d606e200758520801d6146a007583e1801d613de007581a9801d60b2a007582cd801d6078a00758295801d6144a007582bd801d6079200758283801d6072a007582d7801d6137a007582b8801d60b12007584b3801d60a36007582b3801d606c6007583b4801d614fa00758456801d601fe00758011801d60d260075833a801d61456007584b2801d60b0a007582c9801d600ea00878043802ca02af098300abc031402af008500abc290402af0a3500abc1f0c02af09ef00abc0d4c02af096900abc165402af059b00abc0f1402af052b00abc289402af057b00abc0f2402af050700abc0e5402af05af00abc26f402af050b00abc28bc02af05ad00abc146c02af056700abc0e4c02af039700abc055c051f090b0147c225c051f09b70147c0a3c09bf04df0338c0cd40ce3012f0338c04dc0ce301390338c1d1c0ce303910338c19c40d1703630345c29740d1703710345c272c0d1709eb0345c097c0d1702610345c03f40d1701050345c041c0d17059d0345c15d40d1700b90345c0f6c0d1704db0345c004c0d1706750345c0fa40cf103db800280f6e0d2603db81ed81a2a0d2f07c3034bc22a40d2f09f1034bc002c0d2f04db034bc0f740ce5067184c1819c613de067181cb819c609be06718097819c60722067181ca819c60b5a06718147819c612d2067182ca819c60b36067181e2819c60a56067181e4819c60e8e0671851a819c60f860671809c819c6026e06718062819c6145e067180ab819c6121606718285819c6010a0671844b819c6136e06718520819c606a606718512819c60af606718283819c60b5e067184de819c6147206718291819c60dfe06718131819c6081e067181c1819c6070e06718321819c60c2e06718080819c6020606718019819c605ea0671817c819c60cd60671805881aca09bf0983026fc27bc09bf00c5026fc28bc09bf0157026fc242c09bf0a35026fc1f0c09bf050b026fc021409bf0897026fc26dc09bf0397026fc0c6409bf0a41026fc0d4c09bf0969026fc165409bf059b026fc0f1409bf052b026fc289409bf057b026fc0f2409bf0507026fc0e5409bf05af026fc26f409bf051b026fc159c09bf03c3026fc0e4c09bf0791026fc19c409bf0371026fc285409bf0a49026fc0e4409bf02fb026fc137c0d2f076b034bc291c0d2f083f034bc28e40d2f06ff034bc298c0d2f0575034bc0e0c0d2f0387034bc16740d2f01250290419c6130606718147819c6072e06718062819c6010a0671818c819c614820671851a819c60f86067184f7819c606a6067184b4819c60b2a067182cd819c6078a06718295819c6144a067182bd819c6079206718283819c6072a067182d7819c6137a06718285819c6145e067181c9819c6044a06718110819c60ae6067182cb819c613b6067180c3819c613d6067182bb819c6140e067185028103a051f09830147c0e5c051f00850147c0c64051f0a410147c28fc051f0a350147c1f0c051f09ef0147c0d4c051f09690147c1654051f059b0147c0f14051f052b0147c2894051f057b0147c0f24051f05070147c0e54051f05af0147c26f4051f0a2f0147c0f2c051f05ad0147c0e4c051f04750147c11dc051f04930147c0a3c0ce30671034bc08940d2f0221034bc15cc0d2f0597034bc276c0d2f0187034bc19ec0d2f00f7033f419c61306067184b4819c60b2a06718147819c60b3a06718520819c60b36067181e2819c60a5606718512819c60af60671851a819c60f86067184f7819c606a6067181e4819c60a0e067181ca819c60b5e067184de819c6072e06718042819c606320671823a819c60796067182d6819c608ee06718249819c60f2206718062819c6145e067180ab819c6121606718285819c6112e067184db819c60a36067182b3819c60786067181c9819c606e20671850a819c61492067181c8819c605f60671826f819c60ed606718523819c6107e0671851c819c60dfe067182ba819c60706067181c3819c6024a05208147c260c051f09ef0147c11d4051f09690147c1654051f059b0147c0f14051f052b0147c0f24051f03cb0147c0e54051f05ad0147c0e5c051f04770147c124c051f00c50147c2904051f0a350147c1f0c051f03530147c2894051f057b0147c141c051f05af0147c26f4051f051b0147c0f0c051f03930147c0a3c0ce303710338c29240ce302fb0338c298c0ed5028f84c180a3e06a6028f828d80a3e0726028f84b480a3e0b2a028f82cd80a3e078a028f829580a3e144a028f82bd80a3e145e028f851a80a3e0f86028f84f780a3e0792028f828380a3e072a028f82d780a3e137a028f852080a3e010a028f818c80a3e072e028f823a80a3e0796028f82d680a3e08ee028f824980a3e0b96028f81c880a3e051e06718285819c602ae0671844b819c612160671851f819c6044a06718110819c60ae6067182cb819c613b6067180c3819c60cfe06718194819c613760671825a819c60e3a06718513819c601e6067181c6819c61006067183ef8264a0b9707c302e5c29b40f01) (ReplayFast.packedGroup 3 0x67f0062c29a4018b05790062c1e14018b089f0062c0b1c018b06650062c11c4018b00f30062c1c6c018b043f0062c1c74018b00ed0062c126c018b08cb0062c0b54018b038d0062c10940de900858116802160bae008581a28242a00eb0983003ac27bc00eb0a35003ac1f0c00eb050b003ac25a400eb0595003ac166c00eb03c5003ac14ac00eb0a25003ac15ec00eb0395003ac0e4c00eb0085003ac01d4018b07b70062c1f14018b09bf01b8401d6130600758062801d6010a0075818c801d61482007584f7801d6146a007583e1801d60a1600758517801d6144a007584b4801d60b2a007582cd801d6078a0075828d801d60ace007581ca801d60726007581a9801d602ae007584df801d60ba6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7c30062c27bc018b00750062c0aa4018b02b50062c28bc018b00850062c13ec018b064f0062c2654018b03530062c139c018b06c90062c25a4018b05950062c166c018b03c50062c0e4c018b0a250062c0adc018b09cb0062c15dc018b08e10062c2904018b052b0062c15ec018b03c90062c141c018b03950062c16bc018b09bd0062c19ec018b) (ReplayFast.packedGroup 0 0x18b09830062c28d4018b))))
def a1 : List (Nat × Nat) := [(58,0x5a02c015c02e), (66,0xc105f82d016209f), (67,0x65f0b003801a209104001780a0020), (98,0x2c00ff05a02b813e02e), (493,0x29011003401400920440180080022007), (741,0x35895f819a0c105a02c010808003f81b80c2054028013c07c020), (843,0x197cb5055409404401a2068028012408203701800a4040011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2f000fc0bbc003f0303000fc01bc003f0969000fc04ec003f0573000fc007c0497024b0147c1fa4051f07d30147c01ec051f045d02f54092e1306024b84b48092e145e024b80378092e0276024b82b98092e146a024b83e18092e05de024b828b8092e1216024b82268092e13de024b82ca8092e0b36024b81e28092e0a56024b81e48092e0a0e024b82368092e08d6024b82328092e051e024b812580b5608ba02d5822c80b56069202d582fd80b560d5202d580ae81c6a051f07e30147c1114051f043f026b4092e0c8a024b829c8092e05b2024b81848092e0f36024b83098092e088204d6809dc07c4027701e3009dc12c400f707d3003dc1fd40c89003384c1800ce12d2003382ca800ce0b36003381e2800ce0a5600338512800ce0af6003384f7800ce00de0033828b800ce1216003380cb800ce146a003383e1800ce145e003381e4800ce0a0e003382b8800ce0b12003384b3800ce072a003382d6800ce07260033828d800ce01660033803d800ce00fa00338519800ce0e3600338178800ce0066013b8524804ee01ca013b84d8804ee03c203628019c1f0c0067012b0019c04ec006701370019c049c0067067f0019c28f4006703f70019c00cc0d65022784c18089e0606022784b48089e00de0227828b8089e12160227851a8089e145e022785118089e14fa0227834a8089e041a022780f18089e043e022780f88089e0602022782588089e0fa605028111c260c044709690111c01bc044705170111c242c044708870111c0c0c044703970111c16540447059b0111c0f140447052b0111c28940447057b0111c27bc044701970111c11240447044d0111c28d4044705710111c1624044709670111c146c044705670111c0e4c044700230111c275c141d01a184c180686072601a185128068612d201a182ca806860b3601a181e28068611d201a18295806860af601a184f78068600de01a1828b80686121601a180cb80686146a01a183e1806860a1601a181118068613aa01a08111c260c04470a350111c1f0c044709690111c16540447059b0111c0f140447052b0111c28940447057b0111c27bc044703530111c0384044709cd0111c2044071901a584c180696072201a5803a8069612d201a58037806960a2e01a5848580696146a01a583e180696145e01a582ca806960b3601a581e2806960a5601a58512806960af601a584f7806960a3601a582b380696072601a5817480696053e01a5827680696018a01a583db8069613fe01a580ce80696004601a580d080696136201a580f0827320343098300d0c01d40343096900d0c16540343059b00d0c0f140343052b00d0c28940343057b00d0c27bc0343006f00d0c145c0343090b00d0c065c03430a3500d0c146c0343056700d0c0d4c0343015700d0c0d8c0343081100d0c148c034306ed0462406760f86019d8174806760b2a019d82cd80676078a019d850d82932018b09830062c0e44018b0a2f0062c0d4c018b08fd01b8401d61306007584b4801d60b2a007582cd801d6078a00758295801d6144a007582bd801d613de00758037801d60a2e00758485801d6032e0075851a801d60f86007581c9801d60646007584dd801d604be00758130801d604c6007582ce801d60aea007581b1801d60232007580058216a00df09830037c28d400df07c30037c28bc00df09690037c165400df059b0037c0f1400df052b0037c289400df057b0037c27bc00df03950037c0f2400df05070037c16bc00df051b0037c159c00df03930037c0d4c00df09bd0037c290400df00750037c0c3400df02b50037c0aa400df01d90037c077400df01e10037c0e1c00df03830037c0d8c00df00c50037c0dc400df07b70037c1da400df01570037c03f400df00230037c19ec00df067f0037c230400df03190037c250c00df05a90037c01bc033b039100cec13b4033b0a5300cec182c033b0a4f02b9401be1306006f81ca801be12d2006f82ca801be0b36006f81e2801be0a56006f81e4801be0a0e006f82d7801be018a006f81b8801be144a006f82bd801be0726006f83db801be1482006f851a801be0f86006f84f7801be06a6006f84de801be0a36006f82b3801be00ea006f8186801be145e006f80ec801be070e006f80ee801be0706006f80f0801be06c6006f83b4801be02ae006f807e801be0cfe006f8011801be0cf6006f8460801be1286006f82d4801be0632006f8064801be0082006f8154801be056a006f81e5801be0b5a006f83d7801be025a006f8094801be0272006f8296801be147a006f8019801be033a006f825f801be0cd6006f8183801be00de01a18189806860ae601a182a780686149e01a183018068608de07fc80cec260c033b0a3500cec1f0c033b0a2f00cec01d4033b01d900cec0e1c033b01dd00cec0e0c033b039500cec16b4033b096900cec1654033b059b00cec0f14033b052b00cec0f24033b09ef00cec2894033b039300cec0784033b051b00cec159c033b00c500cec0dc4033b076900cec2904033b030d00cec0d8c033b015700cec0324033b035300cec15ec033b050700cec16bc033b09bd00cec03f4033b07af00cec04b4033b012900cec28f4033b003300cec04dc033b07b700cec19fc033b002300cec19ec033b08c100cec250c033b05a900cec0c9c033b004d00cec0adc033b02b100cec0ad4033b02f500cec002c033b000300cec0e34033b04db00cec1594033b065300cec0044033b024b00cec1acc033b03f9053040316130600c5851a803160f8600c585178031600ea00c580f08031606c600c580ee80316070600c580ec80316070e00c584f780316056e00c5815480316061a00c585208031606a600c584b4803160b2a00c582cd80316078a00c5829580316144a00c582bd80316079200c5828380316072a00c582d780316137a00c5828d803160ace00c581e180316072600c5827380316139600c582bb803160f5a00c580ab8031601fa00c584e780316018a09d680abc1a4c02af09a100abc000c09b5) (ReplayFast.packedGroup 4 0x1f84c18007e0722001f84b48007e0b2a001f82cd8007e078a001f82958007e144a001f82bd8007e13de001f80378007e0a2e001f84858007e032e001f851a8007e0f86001f85178007e0a36001f82b38007e0726001f81a98007e00ea001f80d28007e072e001f84748007e003e0033819a800ce054a00338154800ce136200338524800ce06e2003384ee800ce09e60033827e800ce02ae003381b1800ce038200338373800ce0c86003380198013e0a1e004f83128013e084e004f821c8126a006705950019c166c006703c50019c0c64006702250019c0884006708290019c15cc006705970019c01dc0067008900594007e1306001f81c98007e144a001f84b48007e0b2a001f82cd8007e078a001f80d28007e11d2001f81cb8007e0722001f803a8007e0616001f82958007e0af6001f84f78007e00de001f828b8007e1216001f80cb8007e146a001f83e18007e145e001f81e48007e0a0e001f82b88007e0b12001f84b38007e0a36001f82b38007e06a6001f80628007e110e001f80d08007e0446001f81138007e009e001f80398007e016a001f80198007e062e001f80588007e0112001f80478007e011a001f82cb8007e0e3a001f85198007e05de001f800f808b6045a024b84d88092e0cf6024b833f8092e02ae024b84d28092e01de024b844f8092e06c6024b81c68092e0a460892800fc260c003f0a35000fc1f0c003f))
def a2 : List (Nat × Nat) := [(15,0xb002b809c03001700b405200e), (55,0x2d015c02e), (61,0x1be0d605f02f01760b2), (98,0x1dc0d0057013805c01e), (157,0x37c1820be05e02ec16e0b5), (171,0x554088014006002d014808002200e), (206,0x6232aa04781fe0ee06f03040bc05401f008003e00e), (275,0x8f037c15c05e01f00b803e00e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1804781c72016709830059c25a4016705950059c166c016703c50059c14ac01670a250059c15ec016709ef0059c01bc016705170059c242c016701970059c28d4016707c30059c28bc016703c90059c141c016705710059c1624016709670059c0e4c016708e10059c03540167067b0059c19fc016700890059c0c9c0167038d0059c00cc016700b10059c1c6c016701fb0059c0a0c016706110059c0b040167071d0059c03ec016700f30059c28cc016700eb03c2402c601d200b18078802c60f0a00b1807a828ca011f07450047c03ec011f07850047c26941465003383e1800ce0a56003381e4800ce0a0e00338178800ce05de0033838d800ce146e071c800fc260c003f0969000fc1654003f059b000fc0f14003f052b000fc2894003f057b000fc27bc003f006f000fc145c003f090b000fc065c003f0449000fc1134003f0a35000fc1f0c003f0a2f000fc0f24003f0507000fc15c4003f0589000fc259c003f0395000fc16b4003f051b000fc159c003f0393000fc0e44003f001f0019c0e0c006700330047c0c0c011f07b70047c023c016302f10058c0bbc016302e90058c1c6c0163071d0058c0e5c016308870058c28ec016308430058c0604141d008f84c18023e12d2008f82ca8023e0b36008f81e28023e0a56008f85128023e0af6008f81c98023e0f6e008f803a8023e146a008f83e18023e145e008f80ee8023e00de008f80fc8023e13de008f828b8023e1216008f80cb8023e0792008f82838023e0ae2008f82c48023e12ce008f828d8023e1362008f833d8023e0cfe008f81938023e00e6008f80448023e071a008f81438023e011e00b18519802c6134a00b18078802c60f0a00b1838d802c601e600b18255802c60582071c8047c260c011f03290047c14ac011f03c90047c141c011f00f50047c03ec011f08030047c1c74011f07df0047c0a44011f09930047c1324057d008980cb802260cfe0089833d80226133a00898077802260f0a0089807a828ca006709830019c0e440067001f0019c0e0c006700750019c28d4006707c30019c28bc006701dd0019c01bc006701f90019c25a4006705950019c166c006703c50019c14ac00670a250019c15ec006709ef0019c145c0067090b0019c065c006704490019c1134006705710019c1624006709670019c146c006705670019c0d4c006703710019c2804006700c50019c2764006704f30019c13f4006703350019c0a7c006702a50019c0a74006700330044c12dc011304b30044c0e5c011309b10044c0e1c011304290044c277c0113049b0044c16f4011309a30044c0894011303630044c0704011306e70044c10e40c49007584c1801d6146a007583e1801d6145e007580ee801d600de007580fc801d612d2007582ca801d60b36007581e2801d60a5600758512801d60af6007584f7801d60a2e00758485801d6032e00758224801d60726007581a9801d6064600758157801d60566007584dd801d604c200758131801d613a6007583db801d606e20075827e801d60452007583da801d6096e00758259801d605ea0075821481882003f0983000fc0e44003f0969000fc1654003f059b000fc0f14003f052b000fc2894003f057b000fc27bc003f006f000fc145c003f090b000fc065c003f0a35000fc1f0c003f0a2f000fc0f24003f0507000fc15c4003f0589000fc259c003f0393000fc0d4c003f001f003ac0e1c00eb0033003ac01d4011303230044c0abc011302ad0044c0acc011309bb0044c097c011302610044c098c011309d30044c1edc0113086b0044c15d4011303630044c0dc4011301190044c002c011308a90044c13f4011302290044c0304011307b50044c2174011301cd0044c1794011300ed0044c0b0c0e35007584c1801d6146a007583e1801d6145e007580ec801d60722007584b4801d60b2a007582cd801d6078a00758295801d6144a007582bd801d613de00758037801d60a2e00758485801d6032e007582b8801d60b12007584b3801d60a36007582b3801d60726007581a9801d6018a007583db801d600ea008981748022609da008984ff802261362008980ce802260cfe008980118022600e60089837680226102600898291802260aea008984fe80d8a00eb0983003ac25a400eb0595003ac166c00eb03c5003ac14ac00eb0a25003ac15ec00eb0393003ac1edc00eb0303003ac27bc00eb006f003ac145c00eb090b003ac065c00eb0449003ac113400eb0a35003ac1f0c00eb0a2f003ac0f2400eb0507003ac15c400eb0589003ac259c00eb0395003ac16b400eb051b003ac159c00eb0397003ac221c00eb00750044c0bc4011302ef0044c1c6c0113071d0044c28ec011308430044c0604141d007584c1801d612d2007582ca801d60b36007581e2801d60a5600758512801d60af6007581c9801d60f6e0075851a801d60f8600758517801d603b2007584f7801d600de0075828b801d61216007580cb801d6079200758283801d60796007582b8801d60b12007584b3801d6072a007582d6801d60a36007584d8801d60cf60075833f801d6149200758095801d6024e00758296801d600e60075814a801d6057e00758501801d6092600758268801d604fa007582ba801d601da071a8039c166c00e703c50039c14ac00e7057b0039c167400e7089f0039c03e400e709a505194013e0b36004f81e28013e0a56004f82bd8013e0cf6004f81938013e0346004f80d38013e118a004f812481522006709830019c01bc00670a2f0019c085400670a350019c1f0c006701d90019c25a4006705950019c166c006703c50019c14ac00670a250019c15ec006709ef0019c145c0067090b0019c065c006703930019c146c006703350019c0a7c006702a10019c0a94006702a70019c1324006702990019c278c006703970019c23a4006709b10019c0734006702f90019c19ec0067067f0019c2924006705db0019c0dc4006709dd0019c10ec006706750019c1744006703630019c0704006701a30019c1b4401ed) (ReplayFast.packedGroup 4 0x7e1306001f80598007e0722001f84b48007e00de001f828b8007e1216001f82268007e146a001f83e18007e145e001f82ca8007e0b36001f81e28007e0a56001f85128007e0af6001f84f78007e072a001f81c98007e06a6001f800f801d605f6007580d0801d6018200758195801d60f6e007583e2801d606e200758174801d6053e00758114801d6132a00758364801d6018a0075842c801d61206007583da801d6047a0075811b801d6055a0075812f801d600ea01a382ba8068e06c601a382ce8068e070601a3808c8068e001601a3842d8068e070e01a380e68068e0bb601a382ee8068e0df2097a80d0c260c0343096900d0c01bc0343051700d0c242c03430a3500d0c1f0c03430a2f00d0c16540343059b00d0c0f140343052b00d0c28940343057b00d0c27bc0343051b00d0c0d4c0343032300d0c0374034300e100d0c03940343038f00d0c0e340343036300d0c07840343084100d0c08fc136100c184c180306016600c181c88030612d200c182ca803060b3600c181e2803060a5600c18512803060af600c184f78030600de00c1828b80306121600c180cb80306146a00c183e180306145e00c181e4803060a0e00c182b8803060b1200c184b380306072600c1833d803060cfe00c1804480306006600c184dd80306064e00c1805880306071a00c1838d8030603f600c181418030611f600c1830880306099200c1816080306018a))
def a3 : List (Nat × Nat) := [(15,0xb002b806002e), (25,0xd62160080830410006102f01500a0020), (39,0x197c2c00e0068033c15a0a1048823410e08404001780a0020), (57,0x197cb50160070033016a08002e814004001f), (68,0x35896a02c00b503881840bc0540280124082020), (71,0x35896a02c00b504001f40c205d02a014004001f), (88,0x35896a016a07903081740b2054), (96,0x16005701780a002e), (208,0x5702380a202e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d826d80236070e008d80e580236011a01c781f38071e024a06b48077c01bc01df0a2f0077c0be401df00170077c0e1c01df02150077c071c0bb9001384c18004e146a001383e18004e13de0013815b8004e12d2001380378004e0a2e001384858004e06c6001380348004e0b2a001382cd8004e078a001382958004e144a001382bd8004e01ca0013800f8004e01fa0013828d8004e0ace001381e18004e04c2001381328004e0aee001382ce8004e0f5a0013833a8004e0446001380098136a018309830060c25a40183006f0060c145c0183090b0060c27bc018303630060c01a4018305950060c166c018303c50060c14ac01830a250060c15ec018300e50060c007c018300fd0060c11240183044d0060c28d4018307c30060c28bc018305710060c1624018309670060c146c018303c30060c08fc0183023d0060c08ec018302370060c179c018300c10077c069401df02ad0077c098401df02650077c15dc01df059d0077c1eb401df07990077c19d401df00ef01c140696130601a581818069612d201a58037806960a2e01a584858069613de01a58034806960b2a01a582cd80696078a01a5829580696144a01a582bd8069601ca01a5805980696003e01a580848069601fa01a5822480696089a01a5851a806960f8601a582b8806960b1201a584b3806960a3601a582b38069606a601a580d2808b60d26022d84d1808b60cea022d81c3808b605f2022d84f2808b613b2022d82bb808b60446022d826d808b60026022d81f1808b6001e022d81c7808b60d36022d8519808b6052a022d819a808b6000e022d815f808b6050e03828111c260c044709690111c01bc044705170111c242c044709ef0111c01a404470a350111c16540447059b0111c0f140447052b0111c28940447057b0111c03940447001f0111c03f4044706930111c1f0c04470a2f0111c2844044700030111c0a1c070501a584c18069612d201a58037806960a2e01a584858069613de01a58034806960b2a01a582cd80696078a01a5829580696144a01a582bd8069601ca01a5800f8069601fa01a5851a806960f8601a5828d806960ace01a581a9806960a8201a584fa80696072201a5806280696054201a580a4806960ce601a5817c8069607ba01a584f1806960ac601a581c380696002e01a581c780696048601a5812b818d20293098300a4c28d4029307c300a4c27d40293053500a4c11dc0293051b00a4c159c0293054100a4c0e44029309ef00a4c25a40293059500a4c166c029303c500a4c14ac02930a2500a4c15ec029300e500a4c007c0293010700a4c01bc0293057100a4c16240293096700a4c0d4c029302f500a4c006c029303cf00a4c12cc029304db00a4c15940293038300a4c0fa40293024900a4c001c029306f500a4c18b402930a3300a4c16740293031b00a4c03e40ced00c184c18030612d200c18037803060a2e00c184858030613de00c181b18030600d200c182ca803060b3600c181e2803060a5600c18512803060af600c1807280306016600c1800f8030601fa00c180cb80306146a00c183e1803060ae200c182c48030612ce00c1828d803060ace00c182ba80306029200c180d18030613ea00c184fd803020347069300d1c19d40347000900d1c001403470a3300d1c003c09b5014984c180526145e014984b48052600de0149828b8052612160149811e8052613de014981b18052600d2014982ca805260b36014981e2805260a5601498512805260af60149807280526003e0149807e8052608920149822680526146a014983e1805260ae2014982c48052612ce0149828d805260ace014981e180526055e014980a48068e071e01a3812f8068e0aee01a383d68068e115201a383498068e134601a381c18068e05ea01a3847980e1a0293098300a4c28d4029307c300a4c27bc029302ad00a4c0abc02930a2f00a4c25a40293006f00a4c145c0293090b00a4c08f40293006900a4c16540293059b00a4c0f140293052b00a4c28940293057b00a4c0394029300b300a4c007c029300fd00a4c065c0293044d00a4c15c40293058900a4c259c0293051b00a4c159c0293001500a4c0e0c029300ef00a4c19cc0293067500a4c0bd4029303cf00a4c0024029308f300a4c136c02930a3300a4c0e1c029303e500a4c0234029300f903ac403be130600ef84b4803be00de00ef828b803be121600ef8517803be046e00ef811e803be05f200ef800b803be070e00ef80e381772002b00e5000ac03f4002b0119000ac002c002b0917000ac19cc002b00ef000ac0054146500c184c18030612d200c182ca803060aea00c185178030600de00c1828b80306121600c1811d80306047a00c1811f8030613de00c181b18030600d200c182cd80306078a00c1829580306144a00c182bd8030601ca00c1800f80306146a00c183e180306079200c18283803060a3600c182b38030600ea00c181c180306023200c1800580306122e00c181938030601da00c1847d81c6a016709830059c007c016701010059c03f4016709690059c01bc016705170059c242c01670a350059c1f0c01670a2f0059c16540167059b0059c0f140167052b0059c28940167057b0059c27bc016705710059c1624016709670059c146c016705670059c0e54016703930059c0d4c0167032b0059c1edc016707c50059c1cf4016703710059c0ba4016702290059c0e44016704fd0059c28040167029f0059c068401670a4b0059c1ed4016706c90059c21640167060b0059c240c016702b70059c08ec016705750059c0d8c016700690059c01d4016703830059c04640167000b0059c1a5c016709170059c293c0ae500758224801d6096e00758259801d605ea0075821481882003f0983000fc25a4003f006f000fc145c003f090b000fc28d4003f07c3000fc28bc003f0595000fc166c003f03c5000fc14ac003f0a25000fc15ec003f09ef000fc0e4c003f001f003ac052400eb0a13003ac01a400eb00c1003ac0d8c00eb07b7003ac070406e1) (ReplayFast.packedGroup 3 0x15823b8005605ee001585008005609e6001580098005607060015800580056071a001580a4800560492001580fd80056148a0015837a800560a92001583f081722002701f90259400261306000984b48002600de0009828b800261216000984f78002606c600098034800260b2a000982cd80026078a0009829580026144a000982bd8002601ca0009800f8002602060009807e80026146a000983e180026145e000982b8800260b12000984b3800260a36000982b380026055e0009815680026056e00098009800260aea000980d1800260a82000981c88002604be000982ce80026002a000981c18002603f200098077800260ce60009817a800260012008d80028023611e6008d8250802361466))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1584f78005606c600158034800560b2a001582cd80056078a0015829580056144a001582bd8005601ca0015800f8005601fa0015822480056146a001583e180056145e0015828d800560ace001581e18005606a600158339800560cea0015817a80056079e0015817d800560a82001583b58005613ea0015826d800560aca001581c88005606e2) (ReplayFast.packedGroup 0 0x1584c1800560012001584b48005600de0015828b800561216))))
def a4 : List (Nat × Nat) := [(4,0x6882b812002e), (9,0x3a01ca0c105a82c0152088), (10,0xb0057024005c00c), (15,0x58015c02e), (58,0xf107403941900b805a82c0152090), (89,0x2b80be02e), (96,0x57028412002e), (119,0x7602c015c0a902680b802200d), (209,0xb5055408802d40a0049018008002200e), (210,0x2000d006482f01700b0057027c05c011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cb82fc8072e08ca01cb812a8171a034b098300d2c28d4034b07c300d2c28bc034b000900d2c0784034b001f00d2c05a4034b096900d2c1654034b059b00d2c0f14034b052b00d2c2894034b057b00d2c27bc034b006f00d2c145c034b090b00d2c065c034b03c900d2c141c034b039300d2c0d4c034b071b00d2c0574034b007900d2c1b94034b04cd00d2c03a4034b038d00d2c15e4034b08930423400ee1306003b8004800ee146a003b83e1800ee145e003b80f0800ee0c86003b817a800ee13de003b84b4800ee00de003b828b800ee1216003b8509800ee0036003b8181800ee0166003b800f800ee030e003b80bd800ee0202003b80b4800ee0b2a003b82cd800ee078a003b8295800ee144a003b82bd800ee032e003b81e4800ee0a0e003b81ca800ee0b5a003b81c9800ee038e003b81cb800ee110e003b80d2800ee0ae6003b80e5800ee0e3a003b8077800ee0626003b80fc800ee03f6003b81c1800ee0e36003b808b800ee0292003b80ae800ee0d7e003b8335800ee0076021783428085e082202178093828f20397052b00e5c15ec039701cb010bc1f0c042f01c7010bc1124042f03c9010bc141c042f0215010bc0cd4042f0137010bc28ec042f071b010bc07ec042f0867010bc0904042f0317010bc118c042f0787010bc17ec042f05f9010bc200c042f025502e3408560d0a021583bd8085602be078480e5c1f0c0397052b00e5c0f240397050700e5c0bc4039702ef00e5c1c6c0397071d00e5c28ec0edd01a582ca806960b3601a581e2806960a5601a582bd806960a2e01a5848580696032e01a583e180696079201a582838069603e201a58077806960e3a01a580d28072e05e201cb838d8072e1476084280d2c1654034b059b00d2c0f14034b052b00d2c0f24034b050700d2c1f0c034b01f100d2c03bc034b071d00d2c15ec034b051700d2c242c034b019700d2c0904034b06d100d2c0c5c034b01a502cb4071e05d20a4a80d2c07c4034b07c300d2c14ac034b057b00d2c0f24034b050700d2c05bc034b068100d2c1a0c034b033700d2c04dc034b0a3b00d2c1e1c034b071b00d2c200c034b02f100d2c2194034b04bb03234006e1306001b851a8006e0f86001b85178006e0012001b80f08006e05fa001b80598006e003e001b80c38006e12d2001b82ca8006e0b36001b81e28006e0a56001b85128006e0af6001b84f78006e00de001b828b8006e1216001b80cb8006e0792001b82838006e0726001b81a98006e06e2001b80e08006e0dce001b83218006e003601a5803480696002a01a5827d80696072e01a584f480696018201a582b98069603e201a58062806960b2e01a5807780696012601a5838e8069602de06828077c0bbc01df0217012040316041a013a8060c145c0183090b0060c16540183059b0060c0f140183052b0060c0f24018305070060c025c018309db0060c1b84018305970060c05740183020d0060c1c6c018302f10060c07ec0481006984c1801a601660069800f801a6030e006984b4801a60b2a006982cd801a6078a00698295801a6144a006982bd801a613de00698037801a60a2e00698485801a6032e00698517801a607260069818c801a6045200698112801a60442006981cb801a60ae6006982cb801a613d209da800dc260c00370009000dc28d4003707c3000dc28bc003701e1000dc0dc4003701c1000dc190c003702fd000dc1b9c003700b3000dc007c00370187000dc25a400370595000dc166c003703c5000dc14ac00370a25000dc15ec003709ef000dc01bc00370517000dc242c00370197000dc0e4c00370353000dc0e44003700c5000dc13cc00370335000dc0a7c00370397000dc005400370319000dc089400370221000dc15cc003709db02cb40056130600158287800560c4a00158213800560872049a8004c260c0013001f0004c03f4001309690004c01bc001305170004c242c001304490004c113400130a350004c1f0c00130a2f0004c16540013059b0004c0f140013052b0004c28940013057b0004c27bc001305710004c1624001309670004c146c001305670004c0f0c001303630004c0394001300690004c0024002b0015000dc0aa4003701d9000dc0e1c003709a3000dc15040037076b0062400560012001581b18005600de0015851a800560f86001585178005613de0015828d800560ace001581e180056002a001b800d80306070600c180fc80306018200ef82a0803be0ed600ef84fa803be018a00ef81b8803be039200ef8140803be054200ef8152803be00ea00ef807780696034a01c781c78071e08c601c7812181792018309830060c25a40183006f0060c145c0183090b0060c27bc018300690060c16540183059b0060c0f140183052b0060c28940183057b0060c03940183001f0060c03f4018304490060c113401830a350060c1f0c01830a2f0060c15c4018305890060c259c0183051b0060c159c018306930060c268c018301a30060c0bd4018303870060c0e340183028704794006e1306001b84b48006e00de001b828b8006e1216001b84f78006e06c6001b80348006e0b2a001b82cd8006e078a001b82958006e144a001b82bd8006e01ca001b800f8006e01fa001b851a8006e0ae2001b82c48006e12ce001b828d8006e0ace001b800d803060d2600c184d380306000e0a32800dc260c00370009000dc030400370969000dc01bc00370517000dc242c003709ef000dc0d8c00370069000dc007c00370101000dc112400370a35000dc1f0c00370a2f000dc16540037059b000dc0f140037052b000dc0f2400370507000dc146c00370567000dc0f0c00370353000dc0bec00370541000dc1dac003709f5000dc0f740037001b00e3c0e44038f00c500e3c0dc4038f056300e3c136c038f0a0100e3c13cc038f02a500e3c106c038f03d900e3c0234038f014900e3c1c6c038f08fb00e3c0b0c038f05f900e3c119c038f07f303754052600fa0149808b81b1a011b03130046c07ec011b06c70046c045c0e35) (ReplayFast.packedGroup 3 0x90b00d2c28bc034b023100d2c0c64034b00b300d2c007c034b018700d2c1654034b059b00d2c0f14034b052b00d2c2894034b057b00d2c065c034b03c900d2c141c034b01a500e5c1a0c0397068500e5c0ce40397033700e5c05740397071b00e5c0b04039709e700e5c0aac0a0901a584c18069612d201a582b980696067a01a58037806960a2e01a5848580696145e01a5801d80696045601a5811880696001201a5851a806960f8601a580f0806960c8601a5822480696144a01a584f7806960b2a01a582cd80696078a01a5829580696079201a581e580696072a01a582d68069606a601a5819a80696025601a5809c80696024e01a58516806960a5a01a580d28072e058201cb84338072e0bf6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x778037801de0a2e00778485801de08920077851a801de0f86007782ca801de050a00778141801de04fa007781c1801de0b8600778256801de00ee01cb83358072e094a01cb85018072e082601cb81908072e0cf2059c80d2c260c034b096900d2c15cc034b09ef00d2c28d4034b07c300d2c142c034b006f00d2c145c034b003b00d2c225c034b) (ReplayFast.packedGroup 0 0x7784c1801de05ea0077800f801de020e00778080801de12d2))))
def a5 : List (Nat × Nat) := [(4,0x2b812002e), (10,0xde05f028013e0910470234112084), (13,0xd0057023805c01e), (29,0x34019e0be057028011c02e), (52,0xbf057027c09e02e), (59,0x7c83b81d20e4068033c15c08903601a00ca05001b80c005c00c), (70,0xe8212806082e416a07101800a404c008), (96,0x31185f81e20c105f02d41600a004001fc0e206e02f015009e037), (98,0x1be0c105f02ec16e0b5), (119,0x7e83c41820be05c02d41600a0), (164,0x9401e40e204101800a404c008), (210,0xfd068033c16c0ae05002380fe02e), (227,0x3fc1e20d0067830417c08e), (266,0x1ac42fc08003f81f40dc05e02a00f806e01f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f8385805be0c9a059680aac0cdc02ab059500aac166c02ab03c500aac11ac02ab057900aac170402ab015f00aac10d402ab043300aac180c0ae5007784c1801de003e007780c3801de05f60077800d801de12d200778037801de0a2e00778485801de146a007783e1801de145e0077801d801de045e007783bc801de047e00778525801de110e007782ca801de0b36007781e2801de0a5600778512801de0af6007784f7801de032e007781cb801de01660077823a801de0792007781e5801de072a007782d6801de08ee00778249801de0d0a007780d0801de0012007780f0801de01fe0077828d801de0ace007781c9801de06a600778376801de0cae00778317801de0b3a0077803b805560c2a0155821e805560ac6015583f08055607ca015582bc8055608160686803bc260c00ef001f003bc061c00ef0969003bc165400ef059b003bc0f1400ef052b003bc289400ef057b003bc27bc00ef006f003bc145c00ef090b003bc065c00ef00b3003bc11d400ef03c9003bc0f2c00ef0395003bc16b400ef0477003bc124c00ef0685003bc15d400ef0a2f003bc08dc00ef0a35003bc1f0c00ef0009003bc078400ef0155003bc112400ef050b003bc141c00ef0393003bc069c00ef042b003bc279400ef05c3003bc1c8c00ef0855003bc285c0e35003b84c1800ee05f6003b800d800ee0ef2003b851a800ee0f86003b8517800ee0012003b80f0800ee12d2003b8037800ee0a2e003b8485800ee072a003b82ca800ee0b36003b81e2800ee0a56003b81e4800ee0a0e003b82d7800ee06a6003b830b800ee0c86003b801d801de04620077803b805be0b52016f8276805be1452016f814f805be0ebe016f8376805be0cae016f8317805be08ea016f823b805be087a016f8215805be0fc205c0803bc260c00ef09ef003bc28d400ef07c3003bc142c00ef0969003bc01bc00ef0517003bc00ec00ef0897003bc242c00ef0a2f003bc08c400ef0319003bc02cc00ef001f003bc061c00ef0595003bc166c00ef03c5003bc14ac00ef0a25003bc15ec00ef0197003bc0f2400ef0507003bc0e4c00ef007700b7c087c02df059700b7c05ec02df068300b7c1a1402df033900b7c05bc034b017500d2c0cdc034b071d00d2c1e14034b015b00d2c1c6c034b02c100d2c279c034b02ab0282405ee1306017b84b4805ee0076017b8517805ee00ee017b810f805ee0b2e017b8037805ee0a2e017b8485805ee0462017b8004805ee146a017b83e1805ee03c2017b8321805ee05ea017b80d0805ee0166017b800f805ee020a017b82ca805ee0b36017b81e2805ee0a56017b8512805ee0af6017b84f7805ee032e017b81e4805ee0a0e017b81e5805ee072a017b82d6805ee0726017b81a9805ee066a017b8095805ee0272017b8093805ee145a017b8296805ee147a017b80bd806960e3601a5851d806960e3a01a580e580696057e01a580d28085e0522021782ba8085e0b3a021780768085e0172068c80e5c260c0397003b00e5c0c640397000900e5c28d4039707c300e5c28bc039701e100e5c190c0397001b00e5c0684039709ef00e5c0d4c039702ab00e5c072c042f0199010bc094c042f04d1010bc126c042f0259026b4072e130601cb817a8072e146a01cb83e18072e145e01cb80048072e03c201cb80598072e003e01cb80828072e01fe01cb84f78072e0a1601cb84b48072e0b2a01cb82cd8072e078a01cb82958072e144a01cb82bd8072e0a3601cb82b38072e06a601cb82ba8072e0abe01cb80768072e0e2201cb83468072e0aca01cb805c8072e094601cb82148072e094a01cb84fc80e3a02f7098300bdc0e5402f705ad00bdc25a402f7059500bdc166c02f703c500bdc14ac02f703c900bdc27bc02f7012b00bdc049c02f70a3d00bdc0f2c02f7052d00bdc28d402f707c300bdc04dc02f7033500bdc01dc02f7003b00bdc28bc02f7000900bdc078402f7061700bdc0be402f7064300bdc068402f7001f00bdc041c02f7006f00bdc112402f7017b00e5c0a140397028300e5c09f4039705c300e5c15d4039704ad00e5c129403970a0300e5c0c840397059d00e5c02e40cf1017b84c1805ee12d2017b82ca805ee0b36017b81e2805ee0a56017b81e4805ee0796017b84f7805ee0256017b81ca805ee0b5a017b8093805ee0a5a017b851a805ee0f86017b809b805ee066a017b8517805ee043e017b82cb805ee00de017b828b805ee1216017b8115805ee0462017b818c805ee0012017b80f0805ee0166017b800f805ee030e017b80bd8072e144a01cb82bd8072e032e01cb82248072e0a0e01cb81c98072e057e01cb80d28072e03960217838e8085e13ce021781448085e059604ac80e5c14ac0397057b00e5c022c0397016f00e5c1e1c0397068100e5c200c0397033700e5c171c0a6101a584c180696146a01a583e180696145e01a580048069603c201a5819a80696057e01a584b4806960b2a01a582cd80696078a01a5829580696079201a581e58069613de01a5809580696072a01a582d680696024e01a5829680696026e01a5800f8069602f601a58512806960af601a58037806960a2e01a5848580696032e01a582838069606a601a5844980696111201a582ce80696095a01a5826780696051201a581c3806960f26071c803bc260c00ef033d003bc25a400ef006f003bc145c00ef090b003bc28bc00ef003b003bc08ac00ef0231003bc0c6400ef0a35003bc1f0c00ef0009003bc078400ef0617003bc0be400ef0643003bc27bc00ef0a13003bc006c00ef01a1003bc02cc00ef001f003bc061c00ef0595003bc166c00ef03c5003bc14ac00ef0a25003bc15ec00ef0197003bc112400ef03c9003bc141c00ef03cb003bc0e5400ef05ad003bc0e4c00ef0353003bc15cc00ef01a5003bc1c7400ef0215003bc0cd400ef012b003bc04dc00ef0139003bc049c00ef0a2d003bc28ec00ef052d003bc28f400ef071b003bc219c00ef007700e5c14c40397046500e5c1f74039705c700e5c094409ad) (ReplayFast.packedGroup 3 0x16f83bd805be0672016f80ba805be0e3a016f80b7805ee0b2e017b8148805ee0c8a017b822e817b200ef0983003bc0bec00ef001b003bc25a400ef006f003bc145c00ef090b003bc28d400ef07c3003bc28bc00ef003b003bc08bc00ef0779003bc08fc00ef0a4b003bc221c00ef0397003bc08dc00ef023b003bc02cc00ef001f003bc061c00ef0595003bc166c00ef03c5003bc14ac00ef0a25003bc15ec00ef09ef003bc065c00ef03c9003bc141c00ef03cb003bc0e5400ef05ad003bc0e4c00ef0475003bc11dc00ef0493003bc1a0c00ef0685003bc0ce400ef007700bdc055402f704d700bdc1f7402f7080300bdc05b402f7071d00bdc0b1402f7028d02f6405be0b2a016f82ce805be0ff2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x98300bac01bc02eb0a3500bac1f0c02eb096900bac165402eb059b00bac0f1402eb052b00bac0f2402eb050700bac0ce402eb016d00bac05d402f7071d00bdc165c02f7064500bdc193402f7045d00bdc1e6c02f702930282405be0606016f8226805be095e016f83e1805be0b2a016f82cd805be078a016f8295805be0792016f8283805be0d06) (ReplayFast.packedGroup 0 0x2eb))))
def a6 : List (Nat × Nat) := [(29,0xd0057028005c00f), (59,0x3b81ca0d006402b805c00f), (170,0xc460e606f832018e0be05c01fc0ee054), (183,0xc4617e080035c1960be05e02d410007f03701840bc05b02800f804001f), (186,0x2000cb05f02f015c09a03f81ec0b602e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x983003bc002400ef0a35003bc1f0c00ef09ef003bc25a400ef0353003bc250c00ef0077004bc0dc4012f02b3004bc15340035009384c18024e0076009380048024e01660093800f8024e01fe009384b48024e0b2a009382cd8024e078a009382958024e144a009382bd8024e13de009380378024e0a2e009384858024e032e0093851a8024e0f86009381e48024e0796009381ca8024e0b5a009381c98024e06a6009380498025e0f16009781138025e025e0097852b80e42012709830049c00ec012700090049c25a4012705950049c166c012703c50049c14ac01270a250049c15ec012709ef0049c01bc012705170049c242c012701970049c28d4012707c30049c0d4c012703710049c1444012701a10049c006c012702630049c15dc012709e90381401de13060077851a801de0f8600778517801de0012007780f0801de12d200778037801de0a2e00778485801de12860077804b801de0126007781b8801de0ae6007782cb801de038206d0801dc260c00770a35001dc1f0c00770a2f001dc0024007701e1001dc02cc0077001f001dc061c00770969001dc16540077059b001dc0f140077052b001dc28940077057b001dc27bc0077006f001dc145c0077090b001dc065c00770449001dc0e54007705ad001dc146c00770567001dc0e4c007702fb001dc06840077003b003bc0a9c00ef02af003bc0acc00ef0263003bc09a400ef026d003bc15dc00ef0779003bc0dc400ef01c1003bc01a400ef06c9003bc0e5c00ef09e9003bc030400ef0a6b003bc15cc00ef0325003bc07c400ef06d1003bc02e400ef0597003bc024c0d09003b84c1800ee05f6003b80d0800ee146a003b83e1800ee145e003b8004800ee03c2003b8059800ee003e003b80c3800ee020e003b8080800ee12d2003b82ca800ee0b36003b81e2800ee0a56003b8512800ee0af6003b84f7800ee00de003b828b800ee1216003b80cb800ee0792003b82b8800ee0b12003b84b3800ee072a003b82d6800ee0a36003b82b3800ee0726003b81a9800ee0036003b83bc800ee00760077811f801de045e0077811d801de046e00778525801de072e00778443801de00ee012780828049e1022012784498049e0b3a012780108049e064a012784018049e048a012782328049e113e0127826b8049e0a92012781908049e02de0127817a8049e033e012780cc8049e02560127809e8049e026e0127809c8049e024e017581c1805d60aca0175834c805d6147a017581ec805d6082604be8010c0c0c004302fb0010c03fc004304490010c1f0c004305950010c166c004303c50010c14ac0043057b0010c0f24004305070010c15e4004307d30010c1fd4004307dd0010c135c0043031d0010c0924004305650010c1714004303d70010c1a1c004301550010c16cc004303270010c03ac004300e90010c28cc0043071b0010c008402eb028300bac184402eb059700bac11740c89015582ca805560b36015581e2805560a56015581e4805560a0e0155819b8055602b6015580af805560e36015582b98055610ca06468082c260c020b031f0082c1134020b052b0082c0f24020b05070082c0cd4020b02a10082c0a8c020b04c90082c2204020b06830082c1a14020b03390082c0cdc020b010500aac15e402ab015b00aac1c6c02ab02c302fc404160a56010581e4804160a0e01058401804160fb6010583bd804160bee071c803bc260c00ef02fb003bc006c00ef0969003bc01bc00ef0517003bc242c00ef0a35003bc1f0c00ef0a2f003bc00ec00ef022f003bc1de400ef023f003bc292c00ef0887003bc0e5c00ef0237003bc08ec00ef00b3003bc007c00ef0187003bc165400ef059b003bc0f1400ef052b003bc289400ef057b003bc27bc00ef0197003bc112400ef03c9003bc141c00ef0393003bc01dc020b03350082c0a84020b02a30082c1324020b06830082c1a14020b03390082c02e4020b08030082c1dec020b071d0082c0b140bd900b9819b802e60a5600b981e4802e60a0e00b982bc802e60b8e00b980ad802e60a62071a803bc260c00ef0969003bc165400ef0575003bc0bec00ef001b003bc01bc00ef0517003bc242c00ef0a35003bc1f0c00ef0a2f003bc00ec00ef022f003bc1de400ef023f003bc292c00ef0887003bc0e5c00ef0237003bc08ec00ef00b3003bc007c00ef0187003bc041400ef059b003bc0f1400ef052b003bc289400ef057b003bc27bc00ef0197003bc112400ef03c9003bc0e5400ef05ad003bc146c00ef0567003bc0e4c00ef0353003bc01dc0173083b005cc157c017300b900aac0c7402ab046b00aac097402ab057900aac171c02ab00e700aac055402eb068500bac16cc02eb074700bac0f5c02eb06d900bac159402eb038f00bac093402eb051d0422405560b2a015582cd80556078a01558235805560af2015582958055607920155828380556066e015580aa805d602b601758242805d60a62071a805cc260c01730353005cc20ec0173001b005cc25a40173006f005cc145c0173090b005cc28d4017307c3005cc292c01730887005cc0e5c01730303005cc068401730a2f005cc0024017301e1005cc02cc0173001f005cc061c01730107005cc0414017300ff005cc16540173059b005cc0f140173052b005cc28940173057b005cc27bc01730197005cc1134017303c9005cc0e54017305ad005cc146c01730567005cc0e4c017304d7005cc0c84017304af005cc1f7401730803005cc11b401730465005cc11bc0173016f005cc04dc01730139005cc1d1c01730175005cc1a040173017b005cc0afc017301a5005cc12b401730a03005cc1674017300b90424406960b2a01a582cd80696078a01a5829580696079201a582838069604fa01a58243806960e3601a583018069602ba057280bdc260c02f707c300bdc165402f7059b00bdc0f1402f7052b00bdc0f2402f7050700bdc0aac02f7048d00bdc14c402f704ad00bdc1c6c02f7060f00bdc057402f700ed00bdc15cc02f7071100bdc07440ac9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x77800f801de01fe0077851a801de0f86007784f7801de12d2007782ca801de0b36007781e2801de0a56007781e4801de0796007781ca801de0b5a007781a9801de00ee0093804980406025e010181c8804060a46010181318040614ae010181138006a012709830049c0e4c012709690049c16540127059b0049c0f14012700770049c024c020307850080c00ec020300090080c007c0203052b0080c28940203057b0080c27bc0203006f0080c145c0203090b0080c065c02030a350080c1f0c020303530080c1e2c020303710080c1444020301a10080c006c020307050080c098c0721009783e18025e0a56009781e48025e0a0e009781788025e05de0097838d8025e0e3a0097851d8210a00ef) (ReplayFast.packedGroup 2 0x12709830049c0e54012709690049c16540127059b0049c0f140127052b0049c0f24012705070049c16bc012700770049c16a40127003b0049c02cc0127001f0049c03fc01270a350049c28bc0127051b0049c159c012703930049c089c0339007784c1801de007600778004801de0166))))
def a7 : List (Nat × Nat) := [(16,0x31196a0aa816108003b81c00df06b034019e0c905f02f01700b504201fc0bc05401f008003e00f), (29,0x2b805c00f), (59,0x2b80fe02e), (73,0xee05700f805c01f), (75,0x74235885f82020c104001fc0e206102f015007c020), (92,0x1ac42000e807003581900b804c01fc0ee054), (130,0x6b10bf04001e20ef070034019e0c905e02e016a09104202000fe07102f015007c01f), (170,0x188c2000e006b02f81700b504b01fc0ee057)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb38488802ce089e00b3827d802ce068a00b3850c802ce08ea092a8041c260c010709110041c16540107059b0041c0f140107052b0041c0f24010705070041c255c0107044f0041c22fc0107057f0041c0ba40107057d0041c0c64010700830059c242c016703450059c1ef40167071b0059c0454016703570059c0984129d0083845f8020e0afe008380488020e012a008382cb8020e13560572801dc0bf40077003b0041c0d34010701c1049e400ee1306003b845f800ee0afe003b80f0800ee05d2003b82be800ee0632003b8004800ee020e003b8059800ee05f6003b8288800ee0a52003b81ba800ee06ee003b81bd800ee102e003b841a800ee0076008380998020e0b5a008382ca8020e0ace008380378020e00ee008382cd8020e10a2008381bc8020e078a008382958020e11c2008381e48020e0a0e008380418046e015a011b80298046e0f4a011b83d08046e0e86011b80938046e0482011b82628046e03ee011b81b68046e0e36011b808b8046e0296011b81998046e12e6011b838e8046e023e011b851b8046e023601298084804a610420a3c8093c260c024f05110093c2144024f03790093c0bec024f08170093c1654024f059b0093c0f14024f05290093c0ddc024f07430093c14ac024f03c90093c141c024f08e10093c20d4024f05670093c0dec024f05ad0093c08d4024f02130093c0844024f020f0093c1c74024f04e90093c0dbc024f01230093c052c024f032f0093c049c0253036d0094c066c025304a10094c1804025308250094c10bc025301090094c126c0253008703304049e065e0127840b8049e0b2a012782cd8049e078a012782958049e0792012782838049e022e0127808c8049e0e36012781b98049e04ee01278164814c2010709830041c205c010705950041c166c010703c50041c14ac010703c90041c141c010703770041c14a4010709610041c22fc0107057f0041c0ba40107057d0041c0c640107090b0041c18ec010705df0041c0d0c010703450041c2034010703130041c1644010700830093c0c54024f074f0093c29c4024f02130093c0844024f02050093c1ee4024f036f0093c1c6c024f071d0093c13a4024f064f0093c1834024f00710093c0174024f01230093c07f4024f046d0093c162c024f05790093c045c024f00e90093c1b04024f016b00a54020e13060083840b8020e1216008384068020e0b220083845f8020e0afe008381748020e0632008382ef8020e062e008381a28020e06860083831d8020e0b2a008382cd8020e078a008382958020e0792008382838020e06ee008382948020e12c2008382be8020e0b2e008382b08020e0a2a008380418049e03ee0127836a8049e03d2012782748049e0e36012782c58049e0ffa0127810c8049e043a012780308049e022e012784018049e06de0127838e8049e0246012780798049e0296012780be81ac2016709830059c22fc0167057f0059c0c64016701070059c0784016702e90059c15f4016700090059c007c016709610059c14a4016708170059c20d4016705950059c00ec0167006f0059c214401670a090059c298c016705750059c1674016700770059c0dd40167059b0059c04cc0167037b0059c0ddc016705670059c0f14016708e10059c14940167095b0059c0424016701530059c103c016700ad0059c242c016705df0059c0d140167080d0059c1644016700b30093c165c024f05610093c1454024f06d50093c13a4024f058b0093c0874024f00610093c1f2c0a4100b3845f802ce0afe00b38174802ce063200b382ef802ce102e00b382ca802ce0b3600b381e2802ce0a5600b381e4802ce0a0e00b38294802ce0afa00b383a7802ce14e200b38109802ce06de00b3838d802ce0f9600b3802e802ce022a014a803bc22fc00ef057f003bc0ba400ef0319003bc09bc106d006f845f801be0632006f8476801be0f4a006f836881e82007708bf001dc15fc007701e1001dc0ba400770319001dc138c007708ed001dc1e94007707a1001dc08dc0077013b04804007e038206c88004c260c001303530004c146c001303930004c25a4001303950004c159c001305950004c16b40013059b0004c0f140013052b0004c0f24001305070004c16bc001309ef0004c289400130a2f0004c28d4001307c30004c007c001301090004c02cc00130009001dc00ec00df00770037c16a400df02e90037c040400df00930037c0c6400df006f0093c0dc4024f05110093c07040d91006f84c1801be12d2006f82ca801be0b36006f81e2801be0a56006f81e4801be0796006f81a9801be145e006f851a801be0f86006f8004801be072a006f8283801be0b5e006f803b801be0b52006f81c9801be0a36006f82b3801be0b5a006f84f7801be144a006f800f801be0212006f8059801be0076006f8080801be0126006f818c801be020e006f800d801be0aee006f8094801be025a006f8296801be05d2006f80378049e0a2e012784858049e0f46012783cf8049e0a9e01278106804ea020f09830083c148c020f026300e34006e1306001b81c98006e0a36001b82b38006e072a001b82d68006e12d2001b82ca8006e0b36001b84f78006e144a001b851a8006e0f86001b800f8006e0212001b80598006e0076001b81e28006e0a56001b81e48006e0a0e001b82d78006e00ee001b82d48006e0202001b80498006e0632001b85178006e05d2001b80048006e00de001b828b8006e1216001b82bb8006e0e92001b842f8006e0f7e001b81c68006e04da001b800d8041e0f46010783cf8041e0a9e01078106804ea00370983000dc002400370353000dc0dc400370511000d404061306010181e280406066a0101814f804060996010182bb804060e9207be8049c260c01270a2f0049c28d4012707c30049c0e54012709690049c16540127059b0049c0f140127052b0049c0f24012705070049c16bc012700770049c16a4012702e90049c0024012703530049c024c020303710080c1444020301c10080c08a40d91) (ReplayFast.packedGroup 3 0x3c90097c15ec025f01330097c2384025f00c90097c141c025f09cf0097c1efc025f01930097c232c0e39012d8485804b6068a012d8095804b608b6012d822c8178a025709830095c13ec0257064f0095c22ac025707bd0095c1584025704750095c082c024d012981a2804a609f601298327804a60a2e0129850c804a609ce012983de804a608ea01298093804a60d960129810581582024f06090093c1994024f01ed02e64020e13060083827d8020e117e008382bf8020e05d20083818c8020e00120083820b8020e0832008384888020e1276008380418049e0236012783118049e0166090a808dc22fc0237057f008dc0ba402370319008dc024402370095008dc165c0237090102b9402ce1306))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5890096c259c025b09af0096c159c025b04e10096c15f4025b00670096c0d14025b080b0096c16b4025b04fb0096c04b4025f03050097c070c025f04e70097c06f4025f01bf0097c0c3c025f08e50097c129c025f08690097c23b4025f059b0097c0adc025f01d90097c0f14025f06ef0097c26b4025f052b0097c1d24025f05d50097c268c025f) (ReplayFast.packedGroup 1 0x25b09870096c260c025b03190096c22fc025b057f0096c0ba4025b09950096c242c025b01290096c163c025b))))
def a8 : List (Nat × Nat) := [(4,0x15c02e), (13,0x6702b80dc02e), (15,0x8003fc1dc0c105f027c12208e), (29,0x3fc1dc0c1057024407e01e), (55,0x80030416a0b0057028013c03f), (59,0x3fc1dc0e1060828012203f), (65,0x7f83b81820ae04f824010a03f), (73,0x7702b807c02e), (89,0x1b308003fc1dc0c105f027c11c085), (128,0x3a11a74aa814e07f83c41de0e003881780a800e), (131,0x3fc1e20cf06082f8122084), (141,0x31183fc1dc0de060810407e02f), (147,0xf807b83981bc0be059828013e09a), (148,0xc461b308003fc1ee0ee06082f813e084), (149,0x2000ff07b83b817c0b605a02cc14009f), (150,0x1fe0ee06082d813e08402000fc05e011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfb8485803ee0a2e00fb8406803ee0b2200fb82c4803ee12c600fb8294803ee0afe00fb818c803ee0bc200fb82f4803ee0c9600fb82d2803ee137200fb807d804ee06da013b84c6804ee01fa0762809cc242c02730345009cc22fc0273057f009cc0ba40273057d009cc0c6402730667009cc1394027301e9009cc20dc027302b7031d404b61306012d82be804b60012012d840b804b60b2a012d82cd804b60aee012d8099804b60f4e012d8485804b60a2e012d8406804b60b22012d82c4804b612c6012d81e2804b606c2012d841a804b60ace012d8270804b600ce012d81bb804b60a52012d82bf804b6065a012d8417804b6103e012d83a0804b6139e012d81b6804b60d46012d8349804b60dfa012d80f9804b6060e012d817a804b606e6012d81438180200e300010038c020c00e308170038c165400e3059b0038c0f1400e300090038c00ec00e303610038c20d400e305670038c138400e308bf0038c15f400e300670038c0ddc00e305290038c15fc00e302e90038c0c6400e304990038c26ac00e309010038c242c00e305770038c1e9c00e305bf0038c0cac00e304eb0038c02b400e300ab0038c04cc00e303790038c273c00e306930038c19d400e3011b0038c1ff400e3060d0038c11bc00e308030038c0ce400e302d70038c01c4025b070d0096c0dfc025b06470096c03cc025b01f30096c19fc025b08070096c0db4025b03e30096c000c09b5011b840b8046e0b2a011b82cd8046e078a011b82958046e0792011b841a8046e0ace011b81bd8046e0b5a011b81bb8046e0a52011b819b8046e059e011b81648046e149e011b81be8046e0cf6011b80b48046e0212011b83608046e0f7e011b84108046e022205aa8038c0be400e304eb0038c0de400e3032b0038c205c00e305950038c166c00e305770038c0f1400e308350038c159c00e3034d0038c0ddc00e305290038c0ce400e307d30038c0b5c00e3020b0038c082400e308030038c0dfc00e300f30038c1c3400e3067f0038c201c00e303210038c0f8c00e3065502b14000601060001840b800060b2a000182cd80006078a0001829580006069a0001801d8000606c20001845f800060afe00018174800060afa0001818c800060012000182b9800060f4a0001804e800061216000182cb80006068a0001828b800060002007182bd801c609d600718272801c60c9e0071841b801c6040a0071815b8177a000309830000c205c0003090b0000c145c0003080d0000c1644000305890000c258c000303450000c15cc0003009d0000c165c0003003f0000c16540003059b0000c0f14000308350000c159c000304e10000c22fc0003057d0000c019c000303770000c14a40003057f0000c0ba4000303190000c0cb4000300e50000c2064000300710000c22ac0003083d0000c13b4000305770000c04cc000307410000c1e3c000309cf0000c1a8c0003036f0000c1a4c000306750000c0f840003020f0000c136c000308a50000c00040b41007184c1801c610320071845f801c60afa00718072801c6065a0071840b801c60a2e00718406801c60b22007182c4801c612c6007181a2801c60ae60071804e801c60b2e007182ca801c60b36007181e2801c60a56007181e4801c607960071841a801c60ace00718270801c606f6007182d6801c600ce007181bb801c60a520071818c801c610a6007180388046e0f7a011b81958046e09da011b82bb8046e139e011b83df8046e0d26011b833a8046e02120a2a8038c260c00e308190038c22fc00e3057d0038c039400e3032d0038c205c00e305170038c203400e305910038c162400e309630038c15cc00e303430038c01b400e30071008dc16540237059b008dc0f1402370835008dc159c0237037b008dc16b402370377008dc14a40237037d008dc046c025b03730096c04a4025b05770096c2384025b07bf0096c04240f650129823b804a608ea0129845f804a60afe0129818c804a609da01298305804a60ffe012983ce804a608ce01298130804a611320129832c804a60c5607e0808dc1c7c02370115008dc05840999008384c38020e13060083801d8020e117e008382bf8020e05d2008382be8020e0632008380048020e09f6008384ca8020e0c9e008380418046e0252011b80568046e0122011b804a8046e015e011b808d804b610f6012d84d7804b611d6012d823a804b608ee012d82b3804b609c2012d850e804b6025a013981cc804e60742013982cc804e6073a013981cf804e60fa20139816b804e60b5a013982cd804e601ca01398163804e608e2013981d2804e6078a013981d1804e60a56013981e4804e6079601398429804e6026e013982bb804e611fa0139827e804e6148a0139812f804e611be07e0809bc2384026f07bf009bc0424146d012d84c1804b60632012d8094804b60122012d845f804b60afe012d8174804b6012a012d843d804b608ea012d850e804b609f6012d808d804b6135e012d82b3804b611d6012d8270804b6015e012d8056804b6132a012d819b804b60afa012d844d804b60d96012d8480804b61266012d8164804b6075e012d84bb804b60766012d81d5804b6075a012d81d8804b60b5a012d82cd804b601ca012d81e2804b60a56012d8527804b60792012d81e5804b610a6012d8096804de09ce0137811d804de047a01378097804de0c0e0137827e804de0aee01378470804de0f7e01378084828da025f09af0097c159c025f08eb0097c1384025f08bf0097c15f4025f057f0097c06ac025f01ef0097c1594025f04b70097c23bc025f05330097c045c025f0003038a404b61306012d83f8804b6078a012d83c2804b609f6012d845f804b60afa012d818c804b60d92012d84cb804b60c12012d827e804b60aca012d817f804b60aee012d805d804b611c2012d82da813fa025308bf0094c15fc025309950094c13ec025302e90094c0c640253090b0094c0d0c025303450094c04a4025b08eb0096c04b4025f01e50097c1b2c025f01ed0097c139c0c11) (ReplayFast.packedGroup 4 0x1dc260c00770009001dc0c4400770817001dc242c007707b9001dc012c007708bf001dc15fc007702e9001dc15f400770001001dc0aa400770319001dc23b400770595001dc166c007703c5001dc20d400770567001dc0a7c00770375001dc14940077037b001dc16b40077034d001dc0ddc00770529001dc132c00770335001dc03540077073d001dc1efc00770153001dc00ec00e305150038c18ec00e305df0038c1b5400e304e90038c07dc00e3036d0038c086400e3021d0038c0df400e300610038c045c00e3036f0038c0dfc00e3012300a5400ee069a003b8182800ee09c6012c8000c260c000308bf0000c15fc000302e90000c15f4000303190000c00240003003b0000c020c000303610000c14a4000303770000c0dec000308170000c20d40003034d0000c019c000305ad0000c1654000305670000c166c000304e10000c0f140003052b0000c0f24000303cb0000c000400e30071007dc165c01f707a1007dc012c01f7090b007dc0d1401f70517007dc203401f70591007dc162401f70963007dc04e401f70379007dc206401f7012d007dc039401f704ed007dc182c01f70a19007dc1ef401f7089b007dc24cc01f701eb007dc07a401f70853007dc0df401f70579007dc0dfc01f700fb009dc0764027701dd009dc20e40277036f009dc0db40277014d009dc048c0277011700a5403ee130600fb81bf803ee117e00fb82be803ee01ca00fb840c803ee102e))
def a9 : List (Nat × Nat) := [(0,0x1fe0ee06082b807e01e), (29,0xff06082dc15c09e030810007e01e), (141,0x1fe0f705b82780e206e03081780a004f01c008003c00e), (148,0x6cc2000ff07c03b81ca0cf06482ec16c03f), (151,0x62207b83941820b805b82d416009f04b8240108079028010407e02f), (155,0x1d08d62554072838010007d03c81b80c2054028013c04000e), (156,0xff07703841820b705a021008003f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab8154802ae063200ab80558036612de00d9828880366002a06428055c260c015700090055c22fc0157057f0055c0ba40157057d0055c0004015702a90055c0c64015708ed0055c0254015700910055c014c015700830055c132c015702a30055c0a840157029f0055c0cd4015700ab006cc1eec01b307a9006cc25fc01b306d102b9402ae130e00ab845f802ae0afe00ab8174802ae063200ab8476802ae015e00ab8056802ae0afa00ab8055803660ae600d981b2803660b3200d981ce803660e7200d984d7803660b3600d982b380366139e08f08055c22fc0157057f0055c0ba4015703190055c23b4015700af0055c02b4015701f10055c1b440157012d0055c03bc015703670055c14dc015703af0055c25dc015703b30055c0eac015703ad0055c0ea4015703b10055c035c015705670055c16b40157059b0055c04dc0789008384c18020e00760083827d8020e117e008382bf8020e0002008382658020e0afa008381518020e054e008381548020e05420083814b8020e053e0083819a8020e05d20083818c8020e0012008383668020e03860083817d8020e0be6008382fe8020e064e0083804e8020e0a260083850f8020e11da008385098020e01220083804a8020e010600ab80f8802ae0da200ab8096802ae01de00ab82cb802ae06ce00ab81d4802ae0a7600ab81d8802ae01b200ab82f7802ae05a200ab8097802ae0fd606088041c260c010709870041c22fc0107057f0041c0ba4010703190041c23b4010700ab0041c02a4010700af0041c203c010709650041c15f4010705730041c0e6c010703650041c0e64010703a10041c16640107039d0041c163c010709af0041c03640107020d0041c131c010705ad0041c166c010705670041c07e40107045f0041c1184010701fb0041c0f14010705330041c1794010706fb0041c0e8c010701170041c0e9401070083007dc048c01f707cb007dc161c01f7025b04f240276082e009d820c80276083a009d820f802760c820622801dc260c007708bf001dc15fc00770001001dc132c0077057d001dc0a9c007702a9001dc0a7c00770335001dc0ba400770319001dc002400770817001dc0d340077003b004ec15cc013b07a5004ec027401f7003f007dc23b401f70597007dc03ec023704eb008dc1394023705f3008dc28840bf900fb84c1803ee117e00fb82bf803ee05d200fb818c803ee11da00fb840b803ee121600fb8406803ee0b2200fb82c4803ee12c600fb82ca803ee0b3600fb81e2803ee0a5600fb81e4803ee079600fb841a803ee0ace00fb81ba803ee0a4a00fb81bd803ee0b5a00fb81a6803ee06ee00fb8294803ee0afa00fb81bc803ee0e9200fb8470803ee0f7e00fb8084803ee01a200fb80a9803ee00de00fb8182803ee14e200fb83a7803ee0bbe00fb81be803ee06de00fb8109803ee00ba00fb8280803ee06fe00fb8296803ee024600fb80858052a00df09830037c14ac00df03c90037c141c00df033d0037c15f400df057f0037c1ecc00df08cd0037c1c6c00df0717038e400ee1306003b840b800ee0b2a003b82cd800ee078a003b8295800ee0792003b8283800ee106a003b82b3800ee0012003b845f800ee0afe003b8000800ee053e003b81ba800ee0a4a003b81bd800ee0b5a003b81bb800ee0a52003b8265800ee0afa003b8151800ee054e003b819a800ee05d2003b801d801be015a006f8055801be0f42006f8037803ee06f200fb83a4803ee11c200fb83df803ee023600fb8084803ee0cf600fb8193803ee01f6013b838d804ee03ee0530807dc14a401f70379007dc19ec01f70327007dc19fc01f70817007dc165401f7059b007dc0f1401f7052b007dc0f2401f70507007dc0ddc01f70a37007dc03b401f700e9007dc1c7401f70373007dc15e401f7089f007dc197401f7046b044c401be1306006f801d801be0f42006f8055801be0152006f8004801be00a6006f8056801be106a006f82b3801be117e006f82bf801be0002006f814f801be06ea006f8292801be0996006f82be801be0546006f8153801be0552006f8150801be0536006f819a801be05d2006f818c801be09d6006f8038801be089a006f8037803ee03c600fb80f8803ee041a00fb80e2803ee0f4e00fb807d804ee0bea013b809d804f6027a0161816f805860fa201618323805860c7e016183ec80586035e01618239805860b9e0161844c801d2027b05ef009ec1914027b02d103f5404ee089a013b816b825d201f708bf007dc15fc01f702e9007dc07c401f7012d007dc0df401f701c5007dc0d8401f7020d007dc205c01f70595007dc166c01f703c5007dc14ac01f703c9007dc141c01f7027b007dc03ec0277071d009dc0b5c0bed012d8164804b6058605f8807dc260c01f70327007dc083401f701f1007dc078c01f7034d007dc22fc01f7057d007dc15fc01f70319007dc03ec025b01170096c0454025b036d0096c0dcc025b01c90096c2664025b02710096c18f4025b049b0096c1f44025b07ef0374403ee102e00fb82ca803ee0b3600fb81e2803ee106a00fb82b3803ee06f600fb82d6803ee06ee00fb8294803ee0afa00fb82bf803ee010600fb8091803ee06de00fb84f2803ee039a00fb817c803ee0c7a00fb833a803ee0a3e00fb80b0819a20107014b0041c05ac0107017d0041c054c010706c10041c1efc010704070041c1d440f0900718275801c6102e007182ca801c6069a00718294801c6117e007182bf801c605d2007182be801c6063200718272801c60db6007182f9801c60bfa00718394801c60e5600718378801c606fa00718194801c6064e00718284801c606fe007182ba801c60f960071808a801c60296007180b5801c602fa00718360801c60d620071819b801c6067205ee801dc205c00770595001dc166c007703c5001dc14ac0077034d001dc22fc0077057d001dc15fc00770001001dc0a9c007702a9001dc0ba400770319001dc23b40077003b0038c15ec00e304eb0038c139400e305f30038c28840bf9) (ReplayFast.packedGroup 3 0x13d83d4804f612ee013d81d5804f60e6e013d82b3804f60b36013d84e7823c202770987009dc15cc0277039b009dc0d9402770599009dc0e7402770739009dc25fc027709af009dc1eac0277059b009dc159c027709cf0478404be03c6012f8097804ee036a013b80d6804ee0fa206448097c13ec025f06470097c181c025f02d103f64046e0012011b80488046e00a6011b845f8046e0afa011b81b38046e12ee011b81d58046e0b36011b83d4803ee0e6e00fb84e7819d201b30987006cc15cc01b3039b006cc0d9401b30599006cc0e7401b30739006cc25fc01b307ab006cc19d401b309cf02cd402ae130600ab8227802ae007600ab827d802ae117e00ab82be802ae0afe00ab8000802ae054e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x29f0055c0cd4015702e90055c0c64015700090055c23b4015700ad0055c014c015700950055c02bc015700ab009dc07040277023b009dc08dc0277013b009ec04f402c3012f00b0c078c02c301b700b0c06e402c3064500b0c0b7c0c8d013d8057804f60012013d8048804f600a6013d8056804f6117e013d82be804f60b2e013d81b3804f60a6e) (ReplayFast.packedGroup 1 0x55c020c0157003b0055c22fc0157057f0055c15f4015700010055c0a8c015702a90055c0a840157))))
def a10 : List (Nat × Nat) := [(29,0x1fe0c1057027807e01e), (55,0x358969834816008003fc16808404001840bc054028013c080020), (56,0xff07083401820b404f01b809e03f01e00e006001e), (65,0x1fe0e106082b807e01e), (78,0x34019c0b0057028011e085), (85,0x1fe0c105a82b807e01e), (108,0x70033816c09004001c40dc03601800bc04000c), (125,0x34e838019c08003881b80a8030010004401c00c), (141,0x38019c0ba057024010006e02080fc04000c), (150,0x8003fc1f20e807282e016e0b5), (151,0x1fe0be05e02ec1700b705a828413e08e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x875001dc04cc0077059b001dc0f1400770885001dc00ec010704990041c0eac010709cf0041c03ec010707bf0041c1a4c010702f90041c0424010702f50041c19fc0107067b0041c0ca4010703270041c02fc010701610041c15d4010707770041c187c010701f30041c120c0941003b8004800ee0afa003b8033800ee10fa003b843a800ee0266003b82cd800ee078a003b8442800ee0afe003b81ce800ee01b2003b84e7800ee0f7e003b817c800ee0d26003b8084800ee05ea003b833f800ee0cf6003b8194800ee064e003b805f800ee02c2003b82ba800ee0eee003b8329800ee0c3e003b8241800ee0982003b821a816f2000308bf0000c15fc000302e90000c15f4000303190000c00040077029f001dc0a6c007702a9001dc0a9c0077003b0041c02ac0107013b0041c0274010703050041c139c010709570041c050c010701470041c07040105009d848580276068a009d827d802760c76009d82ef80276027a009d82b080276040a009d8101802760bde009d828c80276024e009d804e829c2010709830041c22fc0107057f0041c00040107029f0041c0024010700ab0041c25ac010707bb0041c04ec0107090b0041c0d140107008300bac00ec02eb04fb00bac15f402eb02a300bac0a9c02eb02a900bac0a8402eb029700bac0a6c02eb033500bac0ba402eb031900bac05d402f7031100bdc158402f7017b00c9c139c03270a7100c9c177c0327020500c9c080c0327012702f7405ee1306017b82be805ee0afe017b81ad805ee0842017b820b805ee0832017b820e805ee083e017b8211805ee0a7e017b8488805ee12ae017b81a5805ee0b7a017b8371805ee0ace017b82ca805ee028a017b8269805ee0b3a017b82cd805ee069e017b84e78254a02eb098300bac22fc02eb057f00bac000402eb029f00bac002402eb00ab00bac25ac02eb07bb00bac04ec02eb090b00bac020c02eb003b00bac15f402eb02a700bac0aa402eb02a100bac0a5c02eb029b00bac0cd402eb02e900bac0c6402eb017500bdc139c02f7035b00bdc108402f7041900bdc107c02f7042300bdc244402f7095700bdc0d5402f7034b00bdc1b8c02f7059500bdc051402f7049900bdc167402f7059b00bdc174402f709cf00bdc194402f708a301a8405d61216017581a2805d609f60175831d805d60bbe0175809e805d60ac2017581aa805d614e201758102805d6040601758093817ba027b01e7009ec07d4027b0609009ec1814027b0455009ec027409d1013b84c1804ee0156013b84b5804ee0106013b801d804ee117e013b82bf804ee0002013b8265804ee0afa013b8151804ee054e013b8154804ee0542013b814b804ee053e013b819a804ee0632013b8004804ee015a013b8029804ee0122013b804a804ee015e013b809d804f602de013d83dd804f6027a017582cb805d606ce0175829b805d6075e017584bb805d60756017581d6805d60732017581d4805d6023601758367805d60b1e0175839b805d60ace017582d6805d60b360175817c805d60b12017581e2805d6139e017584b3805d60a5601758470805d60d26017581e4805d60f7e0175817a805d60a0e01758084805d60cfe0175833d805d6065201758527805d602c201758299805d603e601758250805d60c8e01758240805d6035a01758457815e2027b0983009ec0c64027b08bf009ec15fc027b057d009ec0004027b02a9009ec0a9c027b003b009ec02ac027b0009009ec0cd4027b029f009ec0a5c027b02a1009ec020c027b00ad009ec014c027b00af009ec04ec027b016f009ec0254027b04fb009ec132c027b02a3009ec0a6c027b02e9009ec04f402eb023500bac084c02eb021100bac083c02eb017500bdc270c02f7035500bdc027402f7094b00bdc146402f70207032f405d61306017584c3805d60012017584b5805d60f760175845f805d60afa0175818c805d609d2017580ba805ee0ae6017b81b2805ee0b32017b81ce805ee0e72017b806c805ee0712017b84d7805ee0b36017b8008805ee0ace017b84e7805ee0ac6017b8349805ee02ae017b820d805ee05ea017b8299805ee0b7a060080bac13ec02eb01a900bac182402eb020700bac1fb402eb02d102f7405be1306016f817e805be0a7a016f8505805be0a22083e809ec260c027b0319009ec22fc027b057f009ec0ba4027b0241009ec05bc027b096b009ec1eec0279016f84c3805be1306016f827d805be0b2a016f82cc805be1222016f80fa805be09d2016f80d8805be0c12016f80d6805be03ce016f83e881912027b0983009ec22fc027b057f009ec0ba4027b0319009ec0904027b096b009ec13ec027b057d009ec166c027b03c5009ec15dc027b0749009ec14ac027b0809009ec0f24027b057b009ec16b4027b0507009ec04f402df056f00b7c0da402df036500b7c238402df01f700b7c1efc02df071b00b7c042402df013700b7c19ec02df071d00b7c293c0cb9013d82cd804f6078a013d8295804f60af6013d845f804f60afa013d83a4804f602de013d84c7804f6073a013d807e804f202df098300b7c166c02df03c500b7c202402df05ad00b7c14ac02df057b00b7c22fc02df057d00b7c1d2402df057700b7c15fc02df02e900b7c0c6402df024100b7c03ec02df09cf00b7c238402df02f900b7c1a4c02df013d00b7c15cc02df035500b7c163c02df09af00b7c162402df056700b7c259c02df07bf00b7c042402df067f00b7c28ac02df032900b7c259402df016100b7c162c02df01fd00b7c13a402df01b102f8405860f32016184fe805860b3a016182ba8058604860618809ec22fc027b057f009ec0ba4027b0319009ec0904027b04fb009ec1314027b01f5009ec04f402c304e900b0c06c402c3060900b0c06b402c301e700b0c1f440c89013d82a280d3a02770983009dc25ac027704e7009dc070402770237009dc0d6c02770419009dc107c02770423009dc244402770547009dc0d2c027707bb009dc1b8c02770595009dc16740277059b009dc005c01f5) (ReplayFast.packedGroup 3 0x875001dc04cc0077059b001dc0f1400770885001dc15fc007702e9001dc0a84007702a3001dc132c0077003b0041c020c0157039d0055c0364015709cf0055c1d2c015707bf0055c0be40157014b0055c04240157067f0055c19ec015703290055c031c015701610055c1674015707770055c1864015704830055c11fc015702430055c15d4015708570055c03b407450083843e8020e10ea008382cd8020e078a008384428020e0932008381d58020e139e0083807d8020e0e96008383df8020e0d260083817c8020e0296008380848020e05ea0083833f8020e0652008380638020e02c2008382ce8020e0eee0083830c8020e03e6008382418128200770009001dc15f400770067001dc21f40077))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x830055c0ccc015703450055c22fc0157057d0055c15fc015703190055c22ac015704ad0055c0b6c0157081b0055c213c0157060d0055c1864015702d30055c20540f95008384c18020e068a0083845f8020e0afe0083818c8020e08f2008384558020e095a008382af8020e0506081a801dc260c00770009001dc15f400770067001dc21f40077) (ReplayFast.packedGroup 0 0x41c260c0107))))
def a11 : List (Nat × Nat) := [(0,0xff06082b807e01e), (29,0x1d08cbe5a82aa06cc3480ff07783981c00d006703041600ae04802000bc03a01b008002200e), (65,0xcbe1b308003fc1dc0e907303901a00bb05a02300da03f), (78,0x10007f83981a00ce06082f81680b0057028013e040), (176,0x197cb5011007603941b80d004601c40a0030014808002200e), (183,0x68030417c0b4058028013e091)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2782ef8009e0c76002781538009e10de002782cd8009e078a0027804f8009e1216002780518009e10ea002784928009e0106002783988009e0266002784058009e0a56002781e48009e0a0e002782d78009e0b1e002782c48009e12ce0027843f8009e135e002782b38009e110a002784888009e00320027803b8009e04d2002781368009e10fa002782ce8009e0aea002784de8009e10be002780ba8009e02a6002780cc8009e0336002783ba8009e0a66002784da8009e024a05208012c261c004b09830012c22fc004b057d0012c0024004b00010012c027c004b00990012c242c004b00a30012c21d4004b01330012c202c004b086f0012c166c004b03c50012c14ac004b03c90012c141c004b05af0012c2494004b058f0012c1624004b09670012c21fc004b03430012c16b4004b08850012c2444004b00190012c15fc004b02e90012c0c64004b003b0012c0364004b087d0012c26f4004b01750012c009c004b00290012c0094033f09a900cfc223c033f03fb00cfc0ff4033f03ff00cfc0784033f063b00cfc177c033f019900cfc1dd4033f019b00cfc0174033f019702994066e1216019b81a28066e0daa019b80fe8066e0ac2019b8108821820333090b00ccc0d140333074f00ccc08640333056100ccc07d410c1019780998065e0106019784d78065e0ace019780c98065e1142019782978065e0242019780a58065e029e019780a88065e0cd6019783378065e07a6017a80c9c260c032709af00c9c159c0327091100c9c0334032700cf00c9c05ec032703cd00c9c00e40327056300c9c19b4032702f50330405ee1306017b84d7805ee0ace017b8488805ee0aca017b826d805ee0cb6017b8022805ee05f206b680bac260c02eb090b00bac21f402eb03c500bac21d402eb008300bac1cc402eb09af00bac159c02eb088500bac202c02eb091100bac22fc02eb057d00bac15fc02eb031900bac273c02eb013b00bac04f402eb063b00bac03b40bbd013d84d7804f60ace013d8442804f6061a013d80ec804f603ba013d80f0804f60eea013d8299804f602ae08ea809dc1cc4027700ff009dc04240277085f009dc1a740277069b009dc208402770a67009dc136c027700c3009dc0fac027704970344403b610fe00ed81a2803b6110a00ed8076804ee09d2013b810e804ee0422013b83b6804ee0ac2013b851b804ee03ee08bc8076c21fc01db03450076c221401db01f50076c080401db05610076c22f401db02130076c28dc0ed900d9845f803660afe00d98174803660afa00d9818c8036609d600d9841b803660be600d982fe8036605520a20801dc260c00770987001dc22fc0077057d001dc002400770001001dc027c00770099001dc242c007700a3001dc21d400770133001dc249400770083001dc202c0077086f001dc166c007703c5001dc14ac007703c9001dc141c007705af001dc0f1c0077087f001dc26bc00770567001dc221400770911001dc006400770303001dc15fc00770305001dc1394007704e3001dc21f4007708d5001dc16fc007708eb001dc26f400770067001dc273c007700fb001dc1d0400770693001dc0bd4007700d9001dc1cfc0077067b001dc032c007700ed001dc1594007704db001dc0f84007703df001dc2684007706a3001dc1a2400770775001dc0c1c007702ff001dc1014007701d9001dc189c00770579001dc093c007500ed84c1803b6130e00ed8000803b6001200ed804f803b6013200ed8485803b6014600ed843a803b6117e00ed8437803b60b3600ed81e2803b6078e00ed843f803b6124a00ed8488803b609ca00ed846a803b60afe00ed82be803b6101600ed8295803b6079200ed8283803b60b5e00ed843e803b6137a00ed8442803b6060a00ed800c803b6135e00ed82b3803b6010600ed8099803b609c600ed8475803b600ce00ed807d803b601b200ed833d803b6064e00ed839f803b6019600ed84e7803b60d2600ed817a803b605d200ed818c803b607a200ed8001803b6000a00ed824f803b60eee00ed82ba803b60e1a00ed80ee803b6050e00ed8329803b6100600ed801d803b6091200ed814d81ff201b300ff006cc042401b3069d006cc1a6c01b30a67006cc0f8c09b500c78458828aa010703ef0041c0fc4010703f304d4400ee130e003b84c1800ee0012003b845f800ee0afa003b8000800ee124a003b8051800ee013e003b804c800ee1216003b843f800ee1222003b8271800ee11d6003b8033800ee0afe003b8405800ee10de003b82cd800ee078a003b8295800ee0792003b8283800ee0b5e003b8272800ee10fa003b84de800ee10ea003b81e3800ee11aa003b8182800ee0266003b82c7800ee0b12003b84b3800ee0b5a003b84d7800ee0ace003b8442800ee0032003b8174800ee0076008380418031e065e00c7815f8031e0a3a00c782678031e0b3a00c783ba8031e002e00c784518031e01f600c7807e8263a010709830041c22fc0107057d0041c23ac010700670041c21f4010708750041c04cc0107059b0041c0f140107087f0041c26bc010705670041c22140107057f0041c020c018f04990063c0eac018f09cf0063c03ec018f074b0063c0be4018f014b0063c0ccc018f02bf0063c02ac018f04ad0063c031c01b30287006cc0a1401b30575006cc02fc117900c784c18031e10fe00c781a28031e068600c784d78031e0ace00c784428031e122200c7845f8031e0afa00c782bf8031e063200c782998031e0dee00c784a98031e02ae00c782ce8031e0eea00c783288031e091e00c782488031e109e061a805fc03b4017f085f005fc04240cf500ab82cd802ae078a00ab8442802ae0f7e00ab829a802ae04fe00ab8084802ae0aea00ab845e802ae01da067a8041c22fc0107057d0041c04cc0107059b0041c0f14010703450041c15fc0107039d0041c0364010705610041c1d2c010702f90041c052c010703330041c0afc010700830055c1efc015705350055c09fc015701090055c15d4015703a30055c03b40cf5) (ReplayFast.packedGroup 4 0x161306000584c380016117e00058437800160b36000581e280016013e0005804c800161216000580518001610ea0005849280016010600058398800160afe000582be80016122200058405800160a56000581e4800160a0e000582d78001610fe000584de80016110a0005800c80016135e000582b38001602660005809d800160cf600058193800160e7e000580658001605ea0005817c8001611d600058033800160e820005815b80016055e000581538001606320005830080016094200058183800160d46000581848001607c2000582b18001609b60005838480016000a003b824f800ee0aea003b8180800ee0e1a003b8132800ee0caa003b8401800ee138a003b83ee800ee09f206308013c260c004f09870013c22fc004f057f0013c15f4004f00250013c0adc004f02a70013c0024004f00010013c027c004f00990013c242c004f00a30013c21d4004f01330013c202c004f086f0013c166c004f03c50013c14ac004f03c90013c141c004f05af0013c21fc004f09250013c2444004f00190013c0ba4004f03190013c177c004f0027001dc23ac007700d9001dc21f4007709bd001d40366121600d981a280366117e00d982bf8036605d200d9818c8036609d600d9809c803660c9e00d98102815820077032d001dc00a402e9002784c18009e130e0027845f8009e0afe002781748009e0632002780048009e00020027804c8009e0afa002780128009e056e))
def a12 : List (Nat × Nat) := [(2,0x4001fe0d106702e0152090047018407e02f010007c01a009), (18,0x1fe0d0067030415c03f), (19,0x1fe0ce06082b814003f), (65,0xc44055), (85,0x74232f95503660f1074839410006e03081780a804f01d00d804000e), (95,0x6b12aa02000f206e03081780a8050027812404000e), (99,0x2d302000c205e02800c004001f008803801a009), (108,0xff07703841820bd05a021008003f), (118,0xd621b30b0030417a0b904202000c205e02a00e806c020), (157,0xd625540b0833810007203701840a8050027808003e00e), (158,0xc441b308803c41820b101d00d804000e), (186,0x34e98882000e00670304140080037010007e03a01b008003e00e), (189,0x31104b01a00b0050024407803001780b4048006), (201,0x6220a783401600a004880f007003001780b4052024), (203,0x3a11ac4c440d00580280122080038814009e03c01c00c005e02d014809003e00e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8bb0065c28ac019708d70065c04240197070f0065c1a6c019703e3031b4028e07f600a381fe81ae2000b09830002c0024000b00010002c156c000b00950002c22fc000b056b0002c0244000b09070002c166c000b03c50002c14ac000b00990002c1ee4000b08170002c13ec000b087f0002c246c000b03450002c15f4000b057f0002c0c64000b00050051c15ec014702e70051c20cc014704750051c046c014700a30065c1584019700cb0094c1b74025301270094c06b4025306670094c17bc025302a703fb4032e117e00cb82bf8032e05ce00cb82be8032e063200cb83658032e054e00cb83958032e0be600cb82fe8032e100200cb822b8032e0a1207d88051c260c014704fb0051c046c014708bf0051c15fc014703190051c20cc014704750051c1554014700cb0051c028c0db9011b845f8046e0afe011b81738046e0afa011b818c8046e0e5e011b815381ef2019708bf0065c15fc019702e70065c13ec0197057d0065c0c64019701b10065c1fb40197020b0065c13a4019702730065c193c019702a702fe4028e117e00a382bf8028e05ce00a3827d8028e0afa00a3818c8028e037600a380938028e0cce00a382f78028e054e00a383e88028e08d205fc804fc260c013f0511004fc1bcc013f055502b04001613060005845f800160002000582b5800160012000582ad8001601220005804a800160f72000584d7800160ace0005848d800160afe0005804c80016068a0005843f80016102e000584e88001610ea00058292800160afa0005809980016120e000582cd80016078a000582958001613820005827d800160106000584428001600a60005818c80016000a009f81598027e056a009f81728027e05c6009f845e8027e0eda009f801d8027e111e009f83798027e0ab2050e801dc0f140077073d001dc0cb400770031001dc03ec007709cf001dc28dc00770693001dc04240077069d001dc1a6c007703d5001dc0f8c09b5001984c1800660ab2050e8002c260c000b00090002c0004000b055b0002c0264000b08bf0002c15ac000b00910002c0254000b07b90002c205c000b04fb0002c21fc000b091b0002c15f4000b057f0002c0c64000b0005000cc00c40033088f000cc1444003306f3000cc143c003306c9000cc0aa4003302a702ac40016130600058004800160002000582ad80016012a0005845f800160ad60005804880016120e000582cd80016078a0005848d800160afe0005804c80016068a0005843f800160f720005840b8001613a20005843a8001601060005839e80016065a000584d7800160ace00058292800160afa00058099800160a56000584e08001609f6000581a180016082a000582d680016110a00058029800160632000584e780016109600058002800660c16001982f780066020200198084800660cfe0019833d800660032003b82b0800ee0de6003b8475800ee0236003b8349800ee07ee003b81fa800ee10e6003b81fd800ee07fa06b8800cc241c0033059b000cc0f14003307b9000cc020c003307d1000cc0b5c00330803000cc03cc0ed9000584c180016120e000582cd80016078a000583dc8001601060005839e80016065a0005827d80016135e000582b38001606860005820a800160b5a000584428001610fe000581a280016117e000582be800160afe0005818c80016000a0019814d800660542001982658006602020019816f8006602120019833f800660cf60019819480066149e001982b0800660032003b8163800ee0fda003b83f2800ee0c4a003b8304800ee0886003b82168126a0033032d000cc241c0033059b000cc0f140033052b000cc0f2400330507000cc1ee4003309af000cc159c00330343000cc1054003305ad000cc020c00330885000cc0d14003308bd000cc049c00330137000cc080c003305f7038e4001613060005827d8001610f6000583de8001602560005823a800160d9601268000c261c000309830000c22fc0003057d0000c15fc000303190000c0024000302e90000c0004000b09250002c0264000b086f0002c027c000b00a30002c0064000b09110002c202c000b090b0002c166c000b08850002c0d14000b087f0002c0f14000b052b0002c0f24000b05070002c16bc000b00830002c0014007704ed001dc0a7c00770107001dc24340077060b001dc23ac00770067001dc00ec0197091d0065c21f4019709bd0065c00a4019700270065c03f40197013d0065c18ec019705df0065c07a40197020502b0400ee1306003b818c800ee10fe003b845f800ee0afe003b8174800ee068a003b814f800ee09da003b83de800ee117a003b8305800ee066e003b8488800ee020e003b8475800ee1156003b8486800ee0106003b82cd800ee078a003b8295800ee0792003b8283800ee0686003b8442800ee0afa003b8182800ee09ca003b843e800ee0f6e003b84de800ee004e003b80b4800ee1162003b84b2800ee0b0a003b82c6800ee07f6003b8200800ee0d7e003b826c800ee022a003b8527800ee0aea003b809481582004f07b70013c19ec004f0a510013c293c0ac1002584c18009608ee0025823a800960472002582298009603d2002582ec800960f3a0025826a80096050200258315800960cb20025815f800960a3a07e08002c260c000b09870002c0024000b00010002c2494000b00830002c0264000b080b0002c22fc000b086f0002c166c000b03c50002c14ac000b03c90002c141c000b05af0002c163c000b05890002c259c000b00a30002c027c000b090b0002c21fc000b03450002c26bc000b05670002c2214000b09110002c0064000b03030002c15fc000b02e90002c15f4000b03190002c21d4000b01330002c1cc4000b00250002c0a9c000b02ad0002c009c000b03050002c1394000b04e30002c21f4000b05bf0002c23ac000b09bd0002c019c000b00fb0002c273c000b013b0002c22a4000b06930002c1ddc000b0005001dc08cc007701ff001dc07cc007708bd001dc158400770a37001dc25cc0e39) (ReplayFast.packedGroup 3 0x58000800160012000581a18001611660005820a800160b5e000582d4800160136000580528001601420005845a800160ab60005843f8001609ce08168000c260c000308bf0000c15f40003057f0000c0024000300010002c156c000b056b0002c014c000b00990002c0244000b00950002c0d0c000b03450002c246c000b087f0002c241c000b08850002c1ee4000b04150002c166c000b09af0002c205c000b00830002c0f14000b05670002c2744000b052b0002c21d4000b09c10002c04cc000b05250002c001400d703050035c137400d705570035c273c00d7087d0035c238400d708eb0035c1a4c00d706750035c212c00d700a30035c18a400d7058d0035c01ac019705850065c25940197))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9980c680266065a009982bf80266139e0099809e80266013200ed8475803b601f600ed8349803b6019600ed8084803b6006600ed831d803b601da05de8065c1a740197069b0065c0f54019703e3026d402661306009982cd80266078a0099845f802660afe0099828880266081e009985378026602120099842f815d200d705a90035c0ef40b5d) (ReplayFast.packedGroup 1 0x99848580266120e009982cd80266078a009982ad8026606320099843f8026614860099843a802660f72009984d7802660ace0099804180266110a0099845f802660afa))))
def a13 : List (Nat × Nat) := [(0,0x3fc15c03f), (2,0xe821b3057028410803f), (12,0xde06802f816c0b0050027c122084), (18,0x2000f807b83c41dc0e506f034019e0c105c82d01660a1), (19,0x6b10b003fc1f60f705a02cc10006102a014004001f), (29,0x34e955019c08003e81e40e206e03081500a004f02080c002200e), (53,0x1d041fc07e), (76,0x14009f04201fc0dc06102f010007e03a01b00c004000e), (79,0x70837817c0b4059827c122084), (81,0x50018008001a80cc060020), (101,0x5540a701b80bc050027803801a009)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x384c58000e1306000381968000e00020003845f8000e0afa000382bf8000e0632000380048000e0796000382838000e10da000380358000e0136000380528000e0142000380538000e0ab6000384858000e0f720003843f8000e000a0003840b8000e0106000385218000e0ad2000384718000e0006001781868005e00ce001780308005e111e001783bb8005e02de001781598033a000709830001c026c0007090b0001c0284000700a50001c1ee4000709af0001c159c000700a70001c205c0007055b0001c0c640007087f0001c290c000708750001c1494000709070001c166c000703c50001c020c000708850001c22fc0007057d0001c06340007057f0001c000c002f088f000bc0784002f016f000bc29bc002f0163000bc0acc002f0269000bc15d4002f08bd000bc0484002f059d000bc217c002f0115000bc1dd4002f0125000bc054c02950003804d8000e014a000380508000e014e000384858000e0f720003840b8000e135e000382b38000e0ab60003818c8000e10fe000385218000e10ea000382928000e0132000384838000e0b36000381e28000e0106000381a18000e110a0003845f8000e0afa000380c68000e0afe000380178000e005a000384d48000e07f6000381fe8000e0802000381ff8000e002e0003800e8000e000600e98094803a60d3a00e9834d803a602d200e98081803a607aa00e9826d803a6018600e9808d803a60f0a00e983ba803a6081200e98201803a603b200e98361803a602c608bc800bc026c002f090b000bc0d0c002f00a5000bc0284002f00a7000bc1ee4002f0817000bc26bc002f0567000bc156c002f0319000bc21fc002f0a43000bc21d4002f0525000bc0264002f002f000bc00b4002f09a9000bc0ffc002f0401000bc0ff4002f03fb000bc241c002f059b000bc0f14002f0083000bc202c002f05ad000bc2214002f08bf000bc15f4002f018d000bc053c002f0163000bc22f4002f00170074c1dd401d3011d0074c1db401d301210074c03a4023f0821008fc209c023f0a3d008fc047c026701110099c22fc0267057d0099c06340267014b0099c05ac0267017d0099c04cc0d7d0121848580486068a012182ad804860c76012182ef80486041e0121810c804860ac2012180fa813a2023b055b008ec22fc023b057f008ec0c64023b02ef008ec086c0bbd00cf84858033e068a00cf82ad8033e0c7600cf80768177a002f009b000bc242c002f00a1000bc0294002f07b9000bc26bc002f0567000bc1494002f0907000bc166c002f03c5000bc020c002f080b000bc16b4002f0885000bc22fc002f057d000bc0634002f0507000bc033c002f0017008ec04740243012100a6c28f4029b015900a6c2084029b0167035f4005e0b36001781e28005e117e001782be8005e031a001782bf8005e0296001780b58005e029a001780be8005e02a60017835f8005e0d8a001783df8005e10be0017834d8005e02660017817c8005e002e016d845c805b60aea016d8190805b60e3a016d82ce805b60b72016d8148805b604ca016d818d818d2019f057d0067c15fc019f013f0067c042c019f00cf00b6c0444147900cf82928033e104e00cf80238033e019e06b480b1c156c02c708bf00b1c15fc02c7031900b1c0bc40279014f81a18053e07fe014f81fe8053e07f6014f83dc8053e135e014f82b38053e0a4a014f84838053e0b36014f81e28053e0106014f84428053e0afa014f82bf8053e03b2014f80ee8053e0eea014f82998053e02a2014f80668053e027e014f80878053e147a014f84138053e008e014f806781ad2019b066b0066c053c019b00cd00b1c052c02c707bf03e440546024201518297805460cd6015180a78052a0253009b0094c242c025303430094c0294025300a10094c029c025307b90094c205c025309af0094c159c0253055b0094c0c640253087f0094c290c025308750094c1494025300990094c00bc0253002d0094c26a4025303ff0094c1004025303fd0094c0fec025309070094c166c025303c50094c020c0253080b0094c16b4025308850094c22fc0253057d0094c06340253057f0094c0074025300030094c217c0253069d0094c1a6c025308210094c209c025305750094c0f54025303210094c299402530a3d0094c136c0253059d0094c030c025302650094c1e14025304090094c100c0253067d0094c0ca40253012900a8c058c02a3015100b6c136402db08bd00b6c0bc402db013d00b6c076402db01dd00b6c1dd402db053300b6c048402db052f00a5404f61216013d81a2804f60ab6013d831d804f614e2013d80fb815820253090b0094c1ee4025309af0094c159c025304db0094c202c0253055b0094c22fc0253057d0094c15fc025303190094c046c025307750094c0764025302950094c04a4027b0633009ec0bc4027b02ef009ec0c6c027b08bd009ec1db4027b095d009ec1b0c027b011f02db4000e0136000380528000e0142000380538000e1216000383dc8000e102e000384d78000e0ace000382ad8000e06320003843f8000e14860003843a8000e0a4a0003804c8000e003a000381a18000e005e000380168000e1352000381ff8000e07fa0003845f8000e0afe000380678000e01d2000380948000e03b2000380ee8000e0eea000382998000e0236000380018136a01d301850074c05e401d301670074c0d0c01d304010074c0ff401d303fb0074c241c01d3059b0074c0f1401d307b90074c020c01d308bf0074c15f401d3018d0074c15fc01d302f10074c0bbc01d308bd0074c1db401d301330074c1aac01d306c30074c05b401d300e903c2404ce117e013382be804ce031a013380bf804ce02b601338356804ce01e607848094c242c025307b90094c26bc025305670094c0d140253087f0094c156c0253063b0094c177c025300ed0094c14cc025300030094c136c0253011b0094c1dd40253020f0094c0864025305610094c07d409d1011b802281ada01db01f30076c07f401db05610076c084409d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x581e4800160a56000581e2800160b36000582ca8001611ca00058473800160b1a000582c28001612ca000581a1800160106000582b480016135e000582b38001600120005845f8001610de0005840b80016065a00058000800160afa000582bf800160632000582cc80016120e0005824c800160122000580508001600960005803f800160ab6000582738001614860005828a800160772000583998001611c6000582d0800160a4a0005806a80016000a0017800b8007603b2001d80ee8007603c2001d845b80076070a001d81b5800760f9a001d83cb80076009a001d802b800760eb6001d8351800760282001d801c800760d42001d80088136a002f0983000bc262c002f0987000bc22fc002f057d000bc14ac002f03c5000bc166c002f08e5000bc0c64002f055b000bc290c002f03b9000bc0354002f032d000bc1654002f0083000bc15a4002f08e3000bc139c002f08e7000bc1634002f0585000bc2594002f0345000bc26bc002f0567000bc058c002f03bf000bc0654002f00f1000bc005c003b036b000ec1f34003b075b000ec19ec003b0693000ec19d4003b010900654005e1306001782ad8005e09ce0017845f8005e0afa001782bf8005e0632001780b78005e0a22001781598005e0c76001785068177a000b09830002c156c000b00010002c22fc000b057d0002c15fc000b03190002c0024000b030d0002c019c000b00610002c0174000b088f0002c14cc000b08b70002c07cc10f1) (ReplayFast.packedGroup 0 0x584c5800161306000584c3800160006))))
def a14 : List (Nat × Nat) := [(1,0x70305702100c203f), (2,0x3660ae042018407e036), (102,0xe846b12aa02000e206e03401900bc054028013c070030014809001c008), (103,0x8002f81680b00548280108040), (118,0x30417a0b905a02cc152084), (141,0x9600f006002f016809001800b), (144,0x8002f81680b00568280108040), (158,0x8003e417c0b40580280108040), (167,0x3a11c0c3661a406082c410006e02f013c07403601a80c005e008), (168,0x2000e206e032814007003001680a4048008), (177,0x3e41680b0050021008003f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57d0003c15fc000f03190003c0bcc000f01c30003c001c0017090b0005c0d14001708e50005c290c0017009f0005c144c001707bb0005c0dac001703230005c0adc0017026b0005c099c001700670005c18ec001705df0005c058c001700cf0005c04840017059f0005c0edc001703130005c0c5c001707710005c0e140017038b0005c15740017000b000ec0494003b06c5000ec0104003b004d000ec1b1c003b005103504001e130e000784c18001e117e000780358001e0a0e000781e48001e0a56000781e28001e0b36000784378001e0b2a0007840b8001e03860007827a8001e0632000780488001e012a000781da8001e0b320007800e8001e000a000780078001e0dba000780d98001e0362000783f68001e0936000782748001e04e60007821280172000b01f10002c078c000b020d00174000e130e000384c58000e00020003845f8000e0afa0003818c8000e0012000381968000e0006000581e4800160a56000581e2800160b36000582ca8001610de000584d780016102e00058041800160ace000582b480016000a000784858001e0ad6000780568001e00a60007804d8001e01220007804a8001e015e000780548001e074e000781da8001e002e000781b58001e09c2000780728001e000e00458273801161486004581dc801160e660045847180116001e0045802580116041e00458108801160426004581c58011609d2004581e0801160246004580088011609b60045801f801160eca0045833f80116064e004580798011600ba004583bf8011605ea0045805d801160d2600458064813fa002309a10008c0044008b00450030c01340d41004b84c58012e1306004b84c38012e0632004b845f8012e0a56004b81e28012e0b36004b84378012e0b2a004b840b8012e001e004b847b8012e0afa004b80728012e135e004b82b38012e09c2004b80418012e0ad2004b802580186083600618212801860ac600618030801b601fa006d8064801b60eca006d836f801b60d36006d8201801b60186077e8030c262c00c304e70030c14ac00c303c50030c166c00c305950030c020c00c305690030c26bc00c305670030c1a4c00c306750030c0be400c300cb0030c042400c307650030c19fc00c303270030c0ca400c3005d0030c13a400c301b102f84017603ea05fe8025c262c009709870025c260c009703190025c22fc0097052b0025c0f140097059b0025c21bc009705950025c205c0097000f0025c23dc009704e70025c15f4009700e50025c26bc009705670025c1384009700830025c15a40097049b0025c1594009701b30025c10dc009704410025c18240097064d0025c1f4c009704650025c20140097003f0025c19fc009703290025c1034009705f10025c23fc009704e90025c0324009701f50025c17fc009702f50349400fe01fa003f8084800fe0d26003f81ea81a72001f09830007c23dc001f04e70007c10b4001f01bb0007c06b4001f01a90007c126c001f04e90007c10dc001f04410007c0844001f05f10007c1f9c0c99000784c18001e117e000782be8001e06320007800b8001e06d6000780728001e0152000780578001e015a000782958001e078a000782cd8001e0b2a000782c78001e0b12000784b38001e135e000782b38001e0afe000782268001e0892000781878001e018a000780f88001e03c6000781068001e005e0007800e8001e000e000f80da8003e0356000f80d68003e0c8a000f829c8003e0936000f819c8003e0f9e000f81848003e03a6000f81e08003e135a000f80918003e1346000f80268003e02ee000f835a8003e0d5e000f81a38003e0a3e063c8003c262c000f09830003c0c64000f00c50003c07c4000f01e30003c0834000f002f0003c1134000f08bf0003c15f4000f00170003c0dac000f00e50003c02a4000f00ad0003c14ac000f03c50003c166c000f05950003c163c000f05890003c259c000f00830003c15a4000f09af0003c159c000f06470003c1924000f08f90003c181c000f03070003c126c000f05630003c0c04000f07ed0003c073c000f02cd0003c2014000f03850003c0efc000f01170003c1c54000f00070007c28cc001f09a70007c003c007f00f502d8400be1306002f8016800be0c92002f847c800be085e049a8016c260c005b042d0016c06ec005b049b0016c11040a71001d8312800760c0a001d80d681fb2002f0983000bc0704002f0511000bc23dc002f00c5000bc143c002f0625000bc06b40fd9000584c580016130e000584c1800160006000581e4800160a56000581e2800160b36000582ca800160106000582b48001600120005845f8001610de0005840b80016065a00058000800160afa000582bf800160632000581a180016068a000584728001611ce0005820a800160b1a000582c28001612ca000580028005e06220017804a8005e007e001780528005e00da001784318005e0ab6001782738005e1486001781dc8005e0e66001784718005e002e001d80b180076077e001d800e800b6111e002d80b7800b60a22002d8159800b60c76002d82ef800b6019e002d8101800b60bb2002d822881272003b098b000ec0654003b00d5000ec14ac003b03c5000ec166c003b0595000ec26bc003b0567000ec1494003b0083000ec15a4003b0067000ec154c003b001d0016c26a4005b075b0016c03c4005b06930016c19d4005b067b0016c04240195001d84c5800760aa6001d80338007605fa001d806a800760a56001d81e2800760b36001d82ca80076135e001d82b3800760a4a001d8041800760ad2001d83ae800760e1e001d83498007614560674800bc262c002f00d5000bc14ac002f03c5000bc166c002f0595000bc26bc002f0567000bc1494002f0083000bc15a4002f030d000bc0764002f01dd000bc0784002f09ad000bc0e14002f036b000bc1f34002f0797000bc015c002f00c9000bc1a8c002f0501000bc1a74002f0045000bc136c002f0981000bc02f4002f0143000bc14bc002f075b000bc1d7412bd) (ReplayFast.packedGroup 3 0x7b90005c21fc001709070005c22140017087d0005c0bcc001704e50005c26bc001708170005c020c00170a430005c144c0017059b0005c159c001708750005c1f1c001702b70005c09ac001702670005c0f14001705250005c058c001700cf0005c0484001705750005c1674001708bd0005c14cc001709b50005c1dd40017085f0005c0624001701250005c054c0a410007845f8001e00d6000781dd8001e0a0e000781e48001e0a56000781e28001e0b36000780038002e0ab6000b82b58002e0122000b804a8241a000f09870003c2624000f08bf0003c01ac000f05070003c0f24000f052b0003c0f14000f059b0003c21bc000f05950003c205c000f04f50003c0ef4000f09090003c160c000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x90a8001c0004000708bf0001c15f40007057f0001c0c64000700090001c000c000f00070005c026c001700a50005c0284001700550005c029c0017055b0005c242c0017) (ReplayFast.packedGroup 0 0x184c1800060012000180008000e0006000784888001e06be0007845a8001e0136))))
def a15 : List (Nat × Nat) := [(0,0x15c03f), (2,0xde06082f81760b705a827c11e084), (7,0x6082f81760b705a027c12e084), (8,0xd805001e00c005e02d010004401c00b), (11,0x30417c0bb05b827c122084), (22,0x5f02f01760b204f825c11e084), (31,0x2c206e02f014009e030010004401c007), (46,0x3601820b7050026412c088)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4780328011e031e0047800e8011e089e004782b58011e101a004782c88011e0b12004784b38011e008a004781ab8011e129a004781ae8011e02620047829f8011e0ace004780008011e008e004981a78012610620049803e80126016e06bc8023c1084008f03410023c15fc008f057d0023c0514008f094d0023c0d74008f026b0023c0024008f00650023c04c4008f053f0023c108c008f041d0023c0004008f02870023c187c008f03270023c011c0093069f0024c0c1c009304d30024c0ad4009301df0024c251c0ad9004780ad8011e0842004781a08011e0ad6004781a18011e0afa004780c78011e02ca0047805b8011e0306004783728011e0d76004784be8011e01020876801bc260c006f0031001bc1654006f059b001bc0f14006f0421001bc0d04006f057d001bc0024006f002f001bc0194006f018f001bc0074006f044f001bc15ac006f080d001bc1644006f0589001bc259c006f0045001bc0d5c006f094d001bc0d74006f057f001bc09ac006f0131001bc108c006f041d001bc105c006f035b001bc2024006f05ad001bc14ac006f03c9001bc0004006f0047001bc0124006f0949001bc24e4006f0579001bc0cbc006f0007001bc042c006f0111001bc18b4006f034f001bc28f4006f0247001bc00dc009705bd0025c0c1c009703110025c1a7c009708770025c060c0097017304be401261306004982ca80126001200498210801260682004982be801260262004980178012600ca0049800e80126089e004982b580126101a004982c8801260b12004984b3801260062004982cd80126078a004980c780126008a004981ab80126008e004982bf8012604d60049829f801260ace0049821180126083a00498223801260896004981ad801260002004982bb801260f8e004984388012610620049834f80126069e0049818380126050e0049826980126112a004984898012603be004981a8801260192004984d1815b2008f094d0023c0d74008f04210023c0d04008f057f0023c09ac008f057d0023c063c008f053f0023c159c008f04230023c1074008f04470023c112c008f035b0023c166c008f03050023c24dc008f09190023c13bc008f05430023c15dc008f07c70023c0d2c008f034d0023c0ad4008f02b10023c244c008f01df0023c13d4008f08c90023c054c008f034f0023c17cc008f09310023c045c029500458210801160682004582be801160afe0045800480116127e004580a280116008a0047849b8011e125e091e8022c2024008b05ad0022c14ac008b03c90022c24fc008b04210022c0d04008b057d0022c0434008b01130022c28f4008b01190022c0d3c008b057f0022c0514008b032f0022c0024008b01310022c14fc008b05670022c1074008b04470022c112c008b035b0022c0004008b00370022c0c1c008b069f0022c015c008b00b70022c0344008b077d0022c1af4008b091f0022c0d34008b03130022c248c008b04a10022c15b4008b01d70022c268c06a100378210800de0682003782be800de0afe0037829f800de0ace0037820e800de088e00378225800de000200378004800de09a60037844a800de0c72003780ef800de06a200378189800de0ada00378023800de0e2609a28018c260c0063044f0018c1084006303410018c00740063056b0018c2034006305910018c1624006309670018c15f40063002f0018c063c006300090018c0194006301310018c14fc006305670018c10740063035b0018c16540063059b0018c0f140063052b0018c0cf4006300010018c15ec006308e90018c24a4006308710018c20c40063069f0018c0d3c006303070018c00c4006f0575001bc0384006f0829001bc249c006f018704f0400c60682003182be800c60afe003182b3800c6000200318004800c6050e00318260800c60c72003180ef800c60626003182b6800c60d7a00318072825c2003b0421000ec0d04003b057d000ec00bc003b018f000ec0024003b0131000ec15fc003b035b000ec1654003b059b000ec0f14003b052b000ec0cf4003b0001000ec255c003b000b000ec0074006301450018c15ec006308e90018c0d3c006301190018c0d5c006309450018c00c4006f0781001bc2504006f09d302bb400c60842003181a0800c60afe00318182800c60062003782a1800de03c2034a8017c0024005f04210017c0d04005f057d0017c04c4005f057f0017c0d6c005f05950017c166c005f03c50017c2024005f05ad0017c14ac005f03c90017c0cf4005f00010017c156c005f090b0017c255c005f01430017c04fc005f01470017c002c005f08e90017c0074005f034f0017c14bc005f010f0017c28f4005f002f001bc21dc006f00370022c0104008b069f0022c060c008b06830022c1a14008b01710022c057c0f090041829f801060ace004182a8801060a4a0041827080106069a004182bb801060696004180e0824d2005f03310017c0024005f04210017c0d04005f057d0017c04c4005f053f0017c159c005f00010017c0124005f01730017c1a0c005f01830017c16ec005f07010017c1a94005f03e90017c00e409b5001d84c18007606b6001d819e800760b2a001d82cd80076078a001d80058007611d2001d8210800760682001d82bf800760afa001d84ab80076028e001d80a180076065e001d8004800760262001d82278007612d6001d820e800760002001d80ee8007609a6001d80018007612a2001d8183800760ae6001d81ae8007602ba001d808a800760d0a001d81ab800760306001d848a800760d3e001d81308007604da07ba8005c255c0017032f0005c1084001703410005c15f40017057f0005c108c0017041d0005c105c001700070005c0d3c001701dd0005c134c001700030005c2544001705bd0005c0d740017048b0005c0454001703570005c09ac0c59000782108001e0682000782be8001e022e0007808c8001e06ba000784a680d5a000709570001c0cbc000704210001c0d040007057f0001c1074000701dd0001c07cc0941) (ReplayFast.packedGroup 3 0x92d001bc213410ed00318210800c60682003182be800c601ba00318070800c606b2003181ab800c6048a07de800ec260c003b0421000ec0d04003b057d000ec00bc003b018f000ec0024003b0065000ec15fc003b0447000ec113c003b044b000ec1654003b059b000ec0f14003b001d0018c15ac0063080d0018c1644006305890018c259c00630031001bc0114006f0357001bc00dc008f00470024c0c14009309370024c2464009304ef0024c150c009305770024c0d34009302b50024c034c009304f50024c13c406b1004784c18011e06b6004782ca8011e0b36004781e28011e0062004782108011e0682004782bf8011e0afa0047801b8011e028a004784ac8011e0af2004780048011e005e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x341000ec159c003b057f000ec15f4003b0131000ec00bc003b018f000ec0074006302fb0018c2484006305510018c1494006304e10018c01040063057b0018c0d34006305770018c0d2c0063056b0018c24a4006304f30018c098c006306150018c0aa4006301df0018c076c006306570018c18bc0063034f0018c0d4400630031001bc20a4006f) (ReplayFast.packedGroup 1 0x3b0595000ec166c003b03c5000ec14ac003b0001000ec0024003b0421000ec1074003b041f000ec14fc003b))))
def a16 : List (Nat × Nat) := [(1,0x6082dc152085), (3,0x7082140d2029), (5,0x70830415c085), (14,0x31182b810a07f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xd839d8003600b6000d82ba800360abe000d80068017e01b6005f83488017e0b3a005f817c8017e05220526802dc15f400b708dd002dc0f1400b7052b002dc0f2400b70507002dc01ac00b70767002dc000400b70009002dc1b4c00b70275002dc0a0c00b70337002dc184400b70685002dc0cd400b70135002dc0af400b70577002dc0b7400b704f702fa401561306005582be8015611ba005582cd80156078a00558295801560792005582838015600d60055839080156016a005581918015611ea00558396801560ece005580008015600120055806b8015601c60055806f801560f8a005582bb801560aea005582ce8015600aa005b82648016e0ab6005b80c88016e00c6005b802b8016e0e36005b802c8016e0506005b838e8016e05d6005b814880af200b306bb002cc156c00b30719002cc022c11090057835e8015e0ab6005783938015e00f2088c802ac15f400ab0341002ac108400ab0495002ac1d9c00ab06d704e44014e00b20053847a8014e11ba005383968014e09520053824a8014e0002005380048014e0b0a005384538014e1046005382c68014e0b2a005382cd8014e078a005382958014e0792005384458014e118e005383ab81d5200a309830028c233c00a309650028c160400a30567037e401360b36004d81e2801360afa004d847a801360ece004d81918013604c2004d812f8013611a2004d82ba801360b3a004d807f801360046004d84698230a008700630021c017c0087005b03a6400f60afa003d81a0800f60ece003d823e800f608f602ba801cc20b40073057f001cc000400730009001cc1a7c007306a7001cc00e4007b003d0021c010c009b036d0026c15cc009b05970026c267c1471004b84c18012e1472004b837f80e020093059d0024c1f0c0093059b0024c0f140093052b0024c15ec0093067f0024c19ec009308c50024c03e4009300eb05184011e0002004780048011e0972004784698011e0ace07068022c039c0d1d003584c1800d611ea003581a0800d6067e003582ca800d60b36003581e2800d60a56003582bd800d60ab6003580c8800d6003a00358404800d60b5a003581e4800d6067a00358000800d60012003583c1800d6008a0035840e800d6111600358411800d6006a004784b28011e0ea6004783a68011e11b6004784bc8011e00c60047805a81cd2008b055b0022c0644008b05950022c166c008b03c50022c0004008b08290022c2924008b09e10022c271c06d1002b84c1800ae0ab6002b82ca800ae0b36002b81e2800ae0a56002b82bd800ae0e4a002b83b0800ae0056004582b58011612c600458406801160a2e004582c881622008300e10020c0374008305750020c22440b39003784c1800de130a003784b5800de089a00378224800de0b4e003781f68168a00530029040c400c61306003180f0800c60c2e00318321800c6087a003182158126a005f05950017c166c005f03c50017c14ac005f057b0017c20a4005f08c50017c061c13c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5582ad8015609ca005583b980156097a07dc8011c15f4004708dd0011c166c004703c50011c14ac004703c90011c141c0047006b0011c1254004703230011c0d04004704210011c1d9c004702ed0011c220c0047082d0011c1c84004707950011c0cb40047033b0011c02d4004704c30011c00340047018b0011c1c6c004702750011c0a0c004706630011c0af4004702b90011c13dc004709ed03ee400360012000d82ad8003600c6000d82cd80036078a000d82958003600aa000d82bd800360792000d8283800360b02000d82b38003609c2000d80c080036016a000d8011800360646000d82be8003611ea000d83b3800360002000d835e8003600ae000d802c800360626000d838d800360e3a) (ReplayFast.packedGroup 2 0x5b819a8016e03aa005b82a58016e105607fa802ac260c00ab0767002ac0bb400ab057d002ac23d400ab0345002ac0d0400ab0421002ac125400ab06d7002ac1dcc00ab09b3002ac0ae400ab021b02864008e04f2002383b38008e05da002381918008e0afa002381a08008e08420023824a8008e0046))))
def a17 : List (Nat × Nat) := [(6,0x32f969823e0e406002b810007002f0144040011), (17,0x197cb4c11f07e83b01c80e1066832c1920ae0380144040011), (20,0x4f0184042011), (21,0x623070030013c021), (23,0xc461b307003301900c004001fc0dc05e02800f8060020), (24,0xf1068032c18e0c1050024411c084), (26,0x6230d283901c00c005702400fe05e028008003e00e), (27,0x56b), (28,0x62309703e819e0c105702a813c09a04882100dc030016807801c007), (30,0xee0728340160070), (32,0x65f07883941b80d006501c40c2051), (33,0x1a5048010406202f), (34,0xa401a00c2057028012408c044), (35,0xae03701840bc05502800c0040011), (36,0x197cb501600700330182091047022410808002f015c0a0020), (37,0x1e20cf06082d01400910470210058028), (38,0x32f834419e09003801840bc030010007c02200e), (40,0xd284400a0049018008002200e), (41,0x5d10d2847c15c051018008002200e), (42,0xfd07603901c20dc0680324182070), (43,0xb4c1a50a0030010007902880f8060020), (44,0xb4c1b30a0030010007d02880f8060020), (45,0x3a11c0caa81a509703bc1c20d605a02c414a09c046821010204101f00c005e00e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1347 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1347 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1347 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1347 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1347 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1347 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1347 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1347 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1347 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1347 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1347 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1347 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1347 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1347 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1347 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1347 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1347 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1347 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1347 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1347 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1347 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1347 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1347 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1347 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1347 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1347 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1347 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1347 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1347 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1347 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1347 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1347 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1347 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1347 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1347 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1347 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1347 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1347 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1347 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1347 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1347 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1347 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1347 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1347 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1347 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1347 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1347 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1347 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1347 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1347 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1347 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1347 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1347 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1347 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1347 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1347 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1347 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1347 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1347 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1347 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1347 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1347 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1347 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 11, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1347 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4043) : outRef i%2≠0 → outRef i/2<1347 ∧ newAt (outRef i/2)=i := by
  by_cases he0_32 : i<2048
  · by_cases he0_16 : i<1024
    · by_cases he0_8 : i<512
      · by_cases he0_4 : i<256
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
            · have h := routePg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
        · by_cases he4_6 : i<384
          · by_cases he4_5 : i<320
            · have h := routePg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := routePg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
          · by_cases he6_7 : i<448
            · have h := routePg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
            · have h := routePg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
      · by_cases he8_12 : i<768
        · by_cases he8_10 : i<640
          · by_cases he8_9 : i<576
            · have h := routePg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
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
        · by_cases he12_14 : i<896
          · by_cases he12_13 : i<832
            · have h := routePg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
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
    · by_cases he16_24 : i<1536
      · by_cases he16_20 : i<1280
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
            · have h := routePg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
      · by_cases he24_28 : i<1792
        · by_cases he24_26 : i<1664
          · by_cases he24_25 : i<1600
            · have h := routePg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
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
        · by_cases he28_30 : i<1920
          · by_cases he28_29 : i<1856
            · have h := routePg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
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
  · by_cases he32_48 : i<3072
    · by_cases he32_40 : i<2560
      · by_cases he32_36 : i<2304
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
        · by_cases he36_38 : i<2432
          · by_cases he36_37 : i<2368
            · have h := routePg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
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
      · by_cases he40_44 : i<2816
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
    · by_cases he48_56 : i<3584
      · by_cases he48_52 : i<3328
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
            · have h := routePg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
      · by_cases he56_60 : i<3840
        · by_cases he56_58 : i<3712
          · by_cases he56_57 : i<3648
            · have h := routePg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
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
            · have h := routePg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4043 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4043 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4043 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4043 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4043 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4043 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4043 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4043 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4043 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4043 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4043 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4043 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4043 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4043 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4043 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4043 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4043 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4043 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4043 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<4043 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<4043 → wantedMask (newAt (1280+i.val))=get4 s18 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 3, newAt (1344+i.val)<4043 → wantedMask (newAt (1344+i.val))=get4 s18 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1347) : newAt i<4043 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_11 : i<704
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
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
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
      · by_cases he8_9 : i<576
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
  · by_cases he11_16 : i<1024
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
        · by_cases he14_15 : i<960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
    · by_cases he16_19 : i<1216
      · by_cases he16_17 : i<1088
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
      · by_cases he19_20 : i<1280
        · have h := newPg19 ⟨i-1216,by omega⟩
          rw [show 1216+(i-1216)=i by omega] at h
          exact h
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
