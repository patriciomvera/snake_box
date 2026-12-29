import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x171ceff18e03b00e385830e205800e2858118d835418c831e15fc5e415e45be16f4ef53ba4edb170851d04e05a103f00fb1674ed914600b1145c53a01a453b148051a14543030e103c210842eb0e043be3b183a90d2c3aa03d83a401880610d14060028c05503c00dd03680d900fc03e else (if page < 2 then 0x23548ed173c5d51f387cc1f34585162879f1e705891e74f2e3ca4f233c68f043becef03b88ed01fd47cb0f303971e6c396216c7991f107921e4432d1f947941e4c7c21f047903c0cefa3bbcee11f0c7a4040c7a61e5c7951d847631d88f003bb0ede11c04e513684d913804e117306b8 else 0x1cb48a51cb87291cbc8a71cdc8aa24947382498f3e3cf4f3b3ce0f323c98f1e3c58f083bf4ef23b98f3c3cdcf1d3c1c6be1afc6c021dc8f03cd8f1c3b906951a5c69821808d83c84f1f1944f353cbcf2a3c14efc184c80f1860616185481623908172388819238c7fd1ffc5f21800800)) else (if page < 4 then 0x34e8bc72f38d502f20b9533d8b942e58cf22e44cf12d04b402cf8d252c10b033488b002b40ccf2b3cccd3330cc72b34cc42a10cee2a04ced14b0c752eccafb30e4afa2ff0a7b29e8bf32fc8a792f58ac02cccab72ad8b352cd0b312cc0ae72b98ae52b08ac32afcabe2980a5f2978727 else (if page < 5 then 0x2f70be42f8ce5e2f80e5f38a0b453918ad73888c9f1d0873f1d10dca1d247451d1cdc93244c7f36e0c883558ddb322cd5936c4c633504c5d3764c6034f4d9634a8d893118d293618c223450c1d364cd1236bcc203444d8f2ff8cfc3004cfa3614c0033e0cfb18f4d7b2f50bca3430bcd else 0x382ce0e3a68ebf383ce9b3790dc036fcdc23678d9d35a491c245c919246093a24f8946250c94939ac93c252ce6c3ad093d251494c35b89483580d663af0d443524e5d3968ea73adceb5345cd1c390cd193a90d1a3904e8e31a8c653a1cc293098e3f30a0be62f7cbde38f0be22f84e54))) else (if page < 9 then (if page < 7 then 0x15b856d15ac569159c564158c562157455c15403e425f07dc18e452635c462e330850f264c97b25cc971257c90623dc8e623648c522b889121fc86a218882620247b01e8c75d1b446c11aa0699194c62b18285d916a458e153050211603cf0ee035c0cd829205100ba3824e0a3834e99 else (if page < 8 then 0x18c056014003c011cf553d50f5025d09672594958226c899226089621348471f687d91f607d71f507d11edc7b61ed47b31ec87b11e147841e0c77f1df477a1acc6b21ac46af1ab06ab1aa86a919f867d19ec67a19e467519cc67219c466b16d45b416cc5b216c45af16b85ad16ac5aa else 0x3168b3a30f4b3630ecacb3068ac82fd8ac528fcc5f28c0c1f304cb052bf4af72bd8af52bb8aeb2ba0ae42a18a7e29d8a7429c8a642984a5d2900a3528a0a68289c63b16a054b1dc8770234452714a83b50d6c85d217085a212c846210c52518d452118d063304d83a802bc0ec035c064)) else (if page < 10 then 0x98c02120849e81a7874d2e04af81a68d0835185751cc4c9b1d380670dc485332a8ce537a4ac735bcd13048c655365c5712a90b552e2cb6d36d0da023f8d303ad8d0038c0eb13ab8eac3388ce13380eaf3a98ea33014e7b38b0c0439dccdc336cd943368d7f3364d7c3190b3d2cf0c5c else (if page < 11 then 0xb40cc3408d7218b478c1f7ce18386c64b29d44251c809dc2dccb0e174026e2ea499906342c130b061e340c85110a46b52bcca9c1ef01242c34574015c08e2328f51000457b248cda128040682534a1f09cc6763d58ded0b08c991ef4e603260c9725704233a509f427dca0e279c264 else 0x37ace8c3a10cc130b87171c64b173814e043a5cc0b34d4d4b320c7de35e0a561d5ce733038c0d31c4a4b3548a570d103420448086034c95125488cc22dc8b60ef037a0dec97a3d647be3d3c6b63d386433d3464215c8f4c16e0f4b3d18ebe248896f22888a320dc7e01e346813818f45)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x30c4a9029a8aed1c54ae33848d1e2d58dfd30c0d4d2fa8beb2fb8c342a58a9433a4d4a34047162c88e13144802c2c70a91296cb5c2dd0b6e38c8d0538d0b212c9cb242c3ca93301cd4c04a0dc534ccb713800be92d5cb592fb4aa82fb0a9b32accac32b4dc43720dea32b8b1630b4dee else (if page < 14 then 0x2b6c3f8293cb7027c8d842f9c9ea29b8a1129dcdc31cd0bc0091478a023caf90e646c61a746a011f048c04541171b1c6c8089c52e04642170920247093c216066007e0258097063c3371b846e41b9c4b920304ca12e011f042811d2658641141008a02346401a70d343768b5b2ab0a69 else 0x187c55f115426a24844e407001d12f4cb642d7c5873a84554153421b2efc55607ac55a20888c808749641fa45bf19d04ed0cc460307281971b5842210f0441282c95a28307e713b04ee215055e25e496e120c5e100e81010a8848e0850044081c9a70b109142828a502688d8a174c24e)) else (if page < 16 then 0x10502960a387d511bc5cd24145553a88bd722281b216104010a542851594bb52ef8bb62e28b4b305c55825a41d4112025f14e46eb172c55931e4439073880e12b06c52edc836204c27d070c2052158b53072c8a1231c8f3175c27c359cbaf1fc062109d81b52ef48e51b882751990710 else (if page < 17 then 0x2d448c616f08e72a607fb100002f36905d6163095b3a0083b3100df634b0ca827d4c4c2bf08792bf8c3f30e8c68312ce4839b4ade3158e503924e44314cc5439fce7137806d823e08bb1cb080a0dac98b263098a1b988f509c826c25f424122b0840135c2882f3ceab19b01f424104ab else 0x2d401a32a741b13aa8c4f264492b33745ed3a541f11b501a512ec85737bcd73064465f11585fa1268bc32f081c819784352ee429424387ec385066024d46651984b4f321465d0da448908c4a041848605385c980366824b3078df818446da32883fb08ac5e7123c49227b86db2ddcb10))) else (if page < 21 then (if page < 19 then 0x76c80707644a408b4bae2f486fa223cbd03b101be12781bc07685e8078c1ba08dc5c0324820a09501e808901dc16c0bbc2cc8ac12f60815209422f2f6c21c20fc25b329824d08949012f2cbbb122caba2f30bd12dac4cf09a04c133487fa22381c4198cbb809745c1137c6d91280236 else (if page < 20 then 0x246c81f0d38f470da8a9726e48931c1cde71adcdd61e3c274007c015003824a36d8c8428b4a32328471d1c8866d1f84c4436c0c962f64d913cfc03b0b248411b4c5e3224022e1fc44e30d784d418804d51ce441c1cacb1108244882c541a42f9429b1ce8609126c41d2ce0200179829d else 0x27cc9e01c04700024c703035498227601e914148552ec45e027c04952108c9e266c0900244d70130093f26a809f105883924d8a0022d448627b05d812a809224e470210a8c731038c24184043407c09d2266873326b4c520c146dd1a14a0727d84432870ca017d84d6106c96d22a023f)) else (if page < 22 then 0x26d0f4a3d207bf1e386820ff43ff1f889d12ca89c526a49b1277c2c536dc9a50adc9bc27909c62724bf7396ca151bfc9ce2c509cb1e1890c26702bd3908d473988ea03584b132720994332050e3a7850d20084f81b08988261c70909808a42478805379477b20604fb11f89161404a9a else (if page < 23 then 0x9689d52cac7eb27f0bd513f89d7276c4fd287477c055c4463d4cf5219bc9b610488011e605ca1ba84b20a4cb5d267456816e8b8d19889b70ba865a2c48a4a26cc9fb27e465836887c032386f017389ba1c98d7627509eb271c66932282ca0a2c2a9282499e26ac99709e845f27889e1 else 0x3d6c213140c21909546f81360cbc1bdc4de220425c2ec05f51db04db240089217444fa2208aef13741ec18046ef07cc1ed1bcc7a924e070401202232eb088023e889404609da26c09d61bf4804)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x1a5c23c343449a094449426ec4951a0045a16c8a0518c8ec11c501981fbc11f118c11e25d051a086c58f10f471617c05ec1c5c06017a007e09104032d0809701fc21c01f44cc097840e213c4cd1c641ee3b0442110483f20e7471a12081f12d2434113b88e92d842123b040de3b04000 else (if page < 2 then 0x13b0ec13b04ec11078ec13b04ec13b04ec13b04ec12634ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b046223b04ec13b04ec13b04ec13b0495d1918ec13b04ec1057c9aa23d040526241d9133c32a25c05eb23cc5f90cb0850093023d1290061 else 0x3b046d03b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b046243b04ec13b04ec13b04ec110a0ec13b04ec13b04ec13b04ec13b04ec13b04ec108a0ec13b04ec13b04ec13b04ec13b04ec13b04ec125a8ec13b04ec13b04ec13b04ec13b04ec1)) else (if page < 4 then 0x1c60ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec100ecec13b04ec13b04ec12644ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec1 else (if page < 5 then 0x3b04ec13b04b993b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b049563b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec1 else 0x3b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec1))) else (if page < 9 then (if page < 7 then 0x3b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec1 else (if page < 8 then 0x3b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec1 else 0x3b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec1)) else (if page < 10 then 0x3b04ec13b04ec13b04ec11b78ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec1 else (if page < 11 then 0x3b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec1 else 0x3b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec1)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x3b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec1 else (if page < 14 then 0x3b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec1 else 0x3b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec1)) else (if page < 16 then 0x3b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec1 else (if page < 17 then 0x3b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec1 else 0x3b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec1))) else (if page < 21 then (if page < 19 then 0x3b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec1 else (if page < 20 then 0x3b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec1 else 0x3b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec1)) else (if page < 22 then 0x3b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec1 else (if page < 23 then 0x3b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec1 else 0xec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec1)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x10407a03b016cec25fec07a03b019fa03b019806fc8104072019f204101c80a6080e40520198203901a80a6080e406e0198203901b80a7b80e406e033e406e03300bd980dc06a033e2041018804788104062029e204101880be080c405e029e203101780b6080c405e02d9784b65e12997847e080f406202dda03101680971016809401bac07602f015f602d015802ef01680ac017d80bc05a02b94847f480c4052025c4052025004f20310148097101780a404f780a404e007dc05e029013d2819405a025a503280a404ba80b4052025c2041010804708104042019c204101080770810404201f8202100f80470808403e019c202100f80763e111be02100f806e100f806c02f6c07601f00df601f00d802fb00f80740375c03e017003ee01f00b801f700f806402ff00c805c00f0804401a0099e02f007801e780bc01e00b9a02d006802e6804401a00bb402200d005c9008802400f48044012007,0xadd0aaf0a990a6b0a3e0a1009e209b409860958092a08fc08cf08a008720844081607e807ba078c07760760074a071c06ee06c1069306660639060c05f605c8059b056e0541051404e704b80489045c042e040003d203a403760348031a030402d602a9027b024e022101f301c60199016d0140011200e400b60088005b002d0000) else (if page < 2 then (0x7f03881bc0cffc0e206f035f1036813405bf40e206d016fd03881b409bc40da065026f103681ac09bc40d2049014f903881a4053e40e2069024f10348194093c40d2067014f1034819c093610a7d8429b610a4d8428361097d8425b61094d8423f61088ff030817c09ff40c205d026e102e816c03be40c205900cf90308164093e40b205700cf903081640af840b2057024f1030814409bc40a204d024e10288134093c40a204f008f1030814409fc40a204f024e1028813c093c40a204f026e1028813c09b4409e04d024d3c25f4f096d3c2534f08fe102e814409b4409e04d025cf026812c017ac09e04d025f10348144093840b2051024d1027812408f9c09e049023d7027812408f41097d042534108fd0010004101f00f0070030010608204082021c102080c404302041018808704082039010e0810407a021fa04101e80b7e810407a03b,0xa3b0a0d09df09b109830955092708f908cb089d086f0841081307e507cf07b907a3078d07770761074b0735071f06f106c3069506670639060b05dd05af05810553052504f704c9049b046d043f041103e303cd03b703a1038b035d032f030102d302a502770249021b01ed01d701c101ab0147011800e900ba008b005c002e0000) else (0x4081e40e20418103c81c40c30207d0388106040fe061020c081fc0e20418103f81c40c30207f03c8106040fe079030c081fc0f20718103f81f40830207f03e81c6fe17dbf85e6fe171bf8586fe14fbf8526fe141bf84eefe12fbf84b6fe129bf847efa179be8586fa141be84bff81ec0b603bfe07b03580eff81f40f603bfe07d03d816ff81f40f606bbc8586f2141bc847ff81dc0ae037fe07703380dff81e40ee037fe07903b815ff81e40ee067ba851eea145fa07903a80d6e2161b8853ee214db884bee212db802000e206e03601a00a0030b803c010007103701b00d0050b803c010007103701b00d0030b803c010007103701b00a0030b803c010007103701a00a0030f103881a40a3e208103881a7c40e206d028f881c40da069f103881bc0a3e207103781a7f81bc0ce04ffe06f035813f881bc09e02ffe07103780bff81c40de04f,0xa2f0a0009d109a209730944091508e608b708880859082a081407fe07e807d207bc07a60790077a0764074e07380722070c06f606e006ca069c066e0640061205e405ce05b805a205740546051804ea04bc04a604900462044c04360420040a03f40390032c02c80264020001d101a201730144011500e600b8008a005c002e0000))) else (if page < 4 then (0xf106082c415b620ad0548247c41620af048f883041620afb105782a4123de0af053823fbc17e0af053df82bc14e08fbf05782ac11fde0af055829ebc1560a7047df82bc1560a7ed056829411b7a0ad0528236b41560a5046df82ec15e0abeb05782ac117760af055822fac15e0ad055d782b415608be90548294113d20b90548296e41520a5044f482c41520a5b905882a414bd20a90538296a414e0a5044d882a414e0a5e7057829c10fce0af054829ebc1520a7043db82bc1520a7e5054829404bc20c1050827f8414209f048dd827c13608bbb04f82741373e09d04d822f5c16e09f04bdb827c12e087b704c825c10fae09f04c825edc13e09904bcf826412e087f106882c4123a20a1048822744142091046d0824411a089910478234113a20cd04882373415a091046e6827412208dad04e824411b9a091046822eb412208d045ce824411a08bb10548244113920a9048822724132091044d48264122089c9048822410f52091044821e64122089043c081c40c2041,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x688334192091f1068833c123c20d10678247c41c20d1067e8833c19a091f1077834419fde0cf065831f7419a0c5046f5833c19a0cbe90648314113ae0cf064831e000c105f02f01700b00504041820a1020e082f4142041c105e82e40830106082f41730106082fc083820bf05c81070417e0bd020e082fc17a0b9ff06082fc13f820bf057827ffc1820bf05be082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb04fe082fc1760afc105f82ec16ffa0c105e8277f41820bd056e082f415a09dfd06082f4177820bd05d82770417a0bb056e082f41760b5fb05d82cc157f60bf05d82cefc1760b304ddf82ec1660abbf05e82ec167f20c105c8267e41820b9054e082e4152099f906082e416bf20b905b82a7e41820b905be082e416e099c105c82dc153820b905b82d7dc16e0a704bfb82fc16e0a7f705b82cc12fee0b7059829fdc17e0b7059df82dc166097bf05b82cc14fee0b905b829edc16a0b3019dd82dc16a0b3f106082c4123e20b10548247c41820b1054f882c415a091,0xbeb0bbc0b8d0b5e0b2f0b000ad10aa20a730a440a1509e6098f095f0930090108d108a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x2020fd0708306020fd0788306020fd0788386020fd07c83c6020ff0788306020ff0788387fc1fa0fb05dff83dc1ae0b7f907b835c16ffe0f907b82dff41ea0e505afc83d41ca0b58003c41dc0ec07403401610007883b81d80e805801c3c41dc0ec07403401600708003c41dc0e806802c00e10007883b01d00d005801c3c41a20b1038c041e20b1038c041e20d1038f883a41a20718083c41d20718083c41d20d1f107682c40e30107883b40e30107883b41a30107883b41d3e20ef05881c7c41de0d1038c041e20ef038c041e20ef058f883bc1d2071f1077833c15ffe0f107782be020fd07883b7c41da0cd056fe83c41da0adfd07883b419be20ed0728337f41e20ed072fe83c41da0eb8083e41e20e9f10748324153f20f107482a7e41e20e9064f883a41ca0a9f907883a41cbe20e907382a7c41d20e7064c041fa0e106efe83841ba09de106e833413b0107c83841b3f20e106c8267841b20c904cfc83841b20c9e106c835c133e20e10688247c41a20c9048f08344192091f10708344193e20d10668247841a20cd048f883841a20cd,0xc9a0c6a0c3a0c0a0bda0baa0b7a0b4b0b1c0aed0abe0a8f0a600a0909b2095c090508ae087f084f081f07f007c0079007610731070106d106a206730643061305e405b505860556052704f804c9049a046b043c040c03dd03ae037f0350032102f202c3029302640235020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x1fc0a803f00a3f015007c0145401cc051c00a803000a2a00aa028ce0540138051980a802600a3201500480145d02a0074028b605400d8051580a801600a33813c04e00f7f02140fd9c08502778830416607102080cfc41820a5038810404bb30596cc065a505269404901040fe81f7ec0f7f2079f703bf781bfb40dbd2069e7033f28197840c3be05fdd02eec81675c0afa2051cf027e5812f240938a045bd01edd80eee40736e037b501ad880c6bc05f5a02dab015d480a69c04f420219f00fce80766c0372e01791008c7803e3401b120098083c41c20c18083e41c20c18083e41e20c18083e41e20e1,0x751072206f306d106a206800651062205f305c4059505660537051504f304aa0461044b0435041f040903f303de03c903b4039f038a03750360034b03360321030c02f702e202cd02b802a3028e02790264024f023a0225021001fb01e601d101bc01a70192017d01680153013e0129011400ff00ea00d500c00090006000300000) else (if page < 8 then (0x2700b801e3803c00f7007801fc012007b003f16381f02377eb034eff03f00fc07cfe07c01f80f1f80f803e01e3f80fc073fe07001f80c1f80e003e0183e01c00780307001cc0c1f807c02af001800abfc0ce03f013bf019c07c0277c03380f004ece039813b8019c06002767015409dfc0cc03f0133f019807c0267c03300f004ce006601800999805502667033009c04cfe06401f8091f80c803e0123e01900780247003200c0048c802a81233819004e0247f02e80fc03afc05d01f0075f00ba03c00eb8017406001d5d01540759c0ba02700eb3017404c01d6402e809003afe05b01f806df80b603e00dbe016c07801b5b01cc06dc00b603000dad80aa036ce05b013806d980b602600db2016c04801b5d02d8074036fe05601f8059f80ac03e00b2b00e602ce00560180059580550166702b009c02ccc0560130059900ac02400b2e815803a0165b02b006c02c,0xa760a560a350a1609f809e709cf09b7099f09700941091208f008c1089208630841081f07fd07ce079f0770074e071f06fd06ce069f06700641061f05f005c1059205630534051204e304b4048504560427040503d603a703780349031a02eb02c9029a02780249021a01eb01bc018d015e013c010d00eb00bc008d005e002f0000) else (0x5e828413b4209d046ee82741373a09b046d08274137b2099044ec828413342099044ec826412f32097044da8216d413b3a085b504cce82672c15608bab04d822f2c11e08bab047822e6c11e08bcb046822eac11a08b9b046822e3c11a08bc7053821f1c12e087c7047821e9c11e08797047821e9c11208797044821e3c112087c5042d282163410b160878b042f3019fb03580afb819c04fdc0ce047d2067023ef034819f2811404bb40ca025ba05b00df702b805fb817c0afdc0b2057be05902bf502add02ad702af501a8097a80d4067a80cc04be80d4067c80d40677403a00dba01d00dd900c8027600f005f80340171c02e007,0x7a7078507630741071f06fd06db06b9069706750653063e0629061405ff05ea05c805a6058405620540051e04fc04da04b80496047404520430040e03ec03ca03a80393037e03690354033f032b030a02e902c802a70286026502440223020201e101c0019f018b0177016301420121010100e100c100a0007f005e003f00210000))) else (if page < 10 then (0xaa801f008803eaa002800dc00ce06601c40a3c20b405082441097804001e40ec07402c00e3660f10608107b81a00cf065031811d820be04f826812c091045de010007903b01a00c204901c69415a0a9d2839415b880b4053f80f804081c40830007f83041780b705802a4141a506081069c06e02f014009e04900f801ed415fc038018afe0558003dc1c20d70680283c41ca0b805a82c01520a68003f41e80ec06e02f2f81700b7059029813c098044ef835c17c0b805b82ca000f907a03c41b00b8054d3019806c02a8140019a501aecc1760b5d982d4150028e805c02c01520a40445f028013e09a04b023b5813c09804b823ef81600af055029811db305d82df4a0b5e8471707503980fe071037fd83ac157de0ed075fb839c14fde0e7063fb83bc1cfee0e9073f783a41cfea0e5052f6839414bd20e5052f5839fac1cbce0e5df06b825fdc1be0d7df06b831f641ae097df06c835fd416a0a5bd05a8297d41720b5b905a8297d416a0b3b50598296e416a0b3dd05e82777413a08dbd04e82377414209d,0xc2c0bfa0bd50b990b5d0b060ad60a8d0a3709d309b0098d096d093108cd08aa0846081407fc07b2075c071206af0666060f05c505af058c055c051304ca048e04450422040c03b30391036f034d032b030902e702c502a30281025f024a0235022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (if page < 11 then (0x2aa0218108006aa808a042002abf86941580a8ba05b02d0167740b605980cabf83200915fc19c04ee40640317901980c5b301d80d7d81700b7059023c10f6a0afe041010807f00081680a104f8244109dc0b705802bc15408ed005482941400910470232e00f004001c40dc06802800b6aa00bc03e00fd805b82a414009904b0247601a00cc06483181100848f017807c01f00d005801da00b005002140217c0bc05d82c815409aac05401c4082031ba21a505602a34a0ac0540156d3018404201fafe0ba01d7703041760b00578238117f20e105c02801320960446941ca0cc0266803301600ac05002701220880420033c41920b004c824411c08cc440a80145200d0058028012401e0079401940700300148098011d08e2e0e5035019b771ac6aa013c05e00fb802000e206e0360134092030014fa83c40ea071c461b305ac001c20d006082f816809f0425380e206e02f013c09201f003e941e2071e106e836419a0b4042554027807c01f6c05a02b00dba01c0e000fd07d03d01d80bcf1070830410a010ff06f827ebf8330099c20df067f0837c13fbe0cf04ffe03d41c80b403a5a804e026008202100fff83841bf6809c04c0213041680a104f8213841820b40508213041680a10488212aa00bc02200f,0xe9e0e6c0e3a0e080dd90daa0d850d600d3e0d1c0cfa0cb10c720c5d0c210bd80b820b1e0aec0a960a4009e909ad0964092808f608c60894086f081907c30793071606c0069b064405ed05ae0596056404f304c4049f043b03d703b4036b0339030a02f202a8026c024a0225020301e101bf01830137011500e600aa006e00320000) else (0x10007e83e81e80dc05e4001fa0fa07a03b01b90007c83d81e80e806c7a03b01d00e50620293e817c0bb05902a81350005e02e01600a002040017c0bc0580280081780b005682a814808c8083f81f80f80780302020fe07e03e01c00c08083f81f80f80780383e01720b605a02a0131f80f007683a81c80acfe077839419c0aec105f82d016609fce05d02d816604eff06082fc1680b3e605702a014e086a203100c8048022ff03e01ee0e606b7c03641ac0c804c7003641ac0c804c7f03801be0ce04f6402a01300890436082fc1680b3057f302d815c0a70435fc1ac07602f01600ae04600b5841ac07602f01600ae04600b58413805c01e008003a01a00658413005801c008003201600453c11404a015006801c00c005f6a3a081cba181cba11c5c1d40e6035019ba11c0c1d40e40350193a11c0c1cc0e40330192d302700396a0afe09800c5a604c0063b583f00f9da0e8397c19804cd3865fc460ba01d65e311dfb05a00d31117ef1117e4168034bf45d105400a2fd174efd174415802cbf05d1b4c57fd203c348070ed60f803c70237683800c1bbc1c0060d620d602b01534e833809d97c190048c460b601b6c83480c0afc555,0xdb10d670d1d0cd30c8a0c410bf70bad0b640b1a0ad00a860a3d09f409b8097c0940090408c8088b084f081307d7079b075f072306e70683061f05bb055704f304ce04b6046a041e03d203ad037b03560331031902f402dc02b7029f027a0262023001fe01e601b4019c0184016e01580133010100dc00aa00850060003b00180000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0xff07e83041760aa04d6802c01400910458223401600a0048823010f7c0bc05d82c811a08b8002f016e0b005001032815409a0470230117d00d8068032418c0c4fa07703b01d60ca0556f028013e09a04b023a000ff07d03b81bc0befa05f02f01760aa04d7f03c01de0ea07302baf81700b7059029812dec0b805b82c814c096f605f02e016e0b204b7d02f81780bb059026b401600a00488238111a00b00500244118088f605f02e016e0b20537f030017e0ba05b02bbc01800b105702b01517c0bc05c02c0140040ec06803341940c40467603701a00cd06503124806401a00b0050025a301980ac04e023801bb01780b005682a8119600a00488238118088c6053025811c088043ef02f814009f04d023bb817c0b005782a811ddc0b005782a814c08ef0070034419c0cc0647c03a41cc0e406402a3e01e00e90730390191b80d0066832818808cec06e034019a0ca0467603701a00cd0620233401600a00488238119a00b00488238118088e0060028413c09c04c7f03bc1d40e606702bb3015809c04682280190007c83d01d00d805c7e03b41d40e406602b3b817c0b0057829811d0007f83e81ec0ee05f6f02f814009f04d025b7817c09f04d025811dbc0be050027c12c08ef605f02e016e0a604b7402e01600a90530223d817c0b7059029812db00b8050026412c088e106f03701b00d00504001c20dc06c03401410007083781b00d00507c83d81e80e806c02e2000f907b03d01d00b88003f41f40ec06e02f2000e106f03701a00a0dc05e028013a09a0467d02f01760b2055026a000fd07d03d01d80bc,0x124c120311ba1171112810de1095104c10030fba0f700f270ede0e950e4c0e030dba0d710d280cdf0c960c4d0c040bbb0b720b280ade0a950a4c0a0309ba0971092808df0896084d080407bb0772072906e00697064e060505bb0572052904df0496044d040403bb0372032902e00297024d020301ba0170012600dc0093004a0000) else (if page < 14 then (0x7603a81a00ce066831011808a8003841a00c105f027c11c01ebe05b028013e09a04c023810dfe0f105b82c015e0a60477082f816809f04d02581090007c83d01d00bf05b82cf841920b80548280132096f107202d01620a50488213b81820b705802bc11c087f107203041680b10528213401600a9050027c1220878003e41ec0f10708324171e20c105d02d0166071020fe83c41c20d706682801234e02f014009e04a023003ba019e0c9062024410e0489401a00700300148098011a00cd058028013e091045ce807c03c01d80c805401abe02000fa07403601700797804001e40ec06802c00e2f008003c81d80e806801c50018008001f00f0060020a0030010003e01e00e00412c01e00c005a02a01200325806c01e00c005a0240065f010007d03d01b00b803cbe02000fa07a03a01700792e03700f806002f015003a5c06e01f00c005e02a0134b00d803c01800b405400c9701b807c030017809801d4e03701780a004f023003a9c06e02f013c0940460075380dc05e028013c09400e9701b807c02f015009801d1e02f00f804001f00d003a20050018008002200e0045200d00580280124088008a401a00b005002481180111e02f00f804001f00b003a3c05e01f008003e01a00b5f810007f03b01b80bc03ebf02000fe07a037017807d7e04001fc0f407602f00fac008003081780b805001058010006102f01700b0050b002000c205e02e01600416004001840bc05802800829806c02e014009a04a0064400a0030010004401c00ca601b00b80500268110019dc0be05802bc14c0860425d01e807c03a81c80c80349401a007003001480980492801c00c005202601200225006801c00c00520240045d01e807803a81c80c8034bc02000f20740340160071e00ef07683901980acff07e83b81c20be05def02dc14009f04d023bbc1ce0b805802a4111820a904f8244118087,0x1593153014cc1469141313bd1366131012ba1264120e11b81161110b10b5105e10080fb10f5b0f040ead0e560dff0da80d510cfa0ca30c4c0bf50b9e0b470af00a990a4209eb0994093d08e6088f083807e1078a073306dc0685062e05d70580052904d2047b042403cd0377032002c90272021b01c4016d012400db009200490000) else (0x3c015c041018e5e0d282e808203d0146941fc0ce02f807f4a0ce05400a003e00ff00385a60308104043bb8d8a5a608f013c07c02000f803b771b14b4c11e02f00f804001f0076941c80c105882474a0e105982bc13e08efe077030016c0b0057829813c08ebc02d81000790340154053b30d283e01ea0e4ba21a501600a34a05501600a2aa069429c06e03201780a805002780b005000ed284001c20de064828012388834a02c0146232aa06cc34a12e03881b806002f016807c01d7007c03c010007d03881b80a003001469d07003380e2051d2839415006a0335540d984b815806e01f00c005e02c014803ba084041c207c03c6942000e106f02440e2051027f030b803c010007903881b80a0030016f0033816c07102880dabf869413c041010f003380e2051008ff03380e206f017eb10bf047810007f037015007c02000f803a000fe076037017807c02000f806801dac42fc08003f81d80dc05402780fad4024008202100feb102f815009e01fddc6c502f813c03f0007c83841bc0d005a0280109a5039c001fa0e106f03401680a00424001c20de05a0280108071028813f4a0e004f010404374034a09e0208086d30156e81580a802080f4051d041f807ce820f803c6942800c005b02a010007d01f00c004155025c0ae04001fc0e206e030817809e03b01980c005f9c06e02f013c09a049013005801c008003ce825c0ae03d01b807c03c01d80c005e00bee07683401600af05682941220870170042000fe06e03081780b605002680f8076020ac03600f807803001780b4054026012003b380dc05e028013c07c030017802400f0007f03701840b605002780f804000ee406802d01600a5050024411c084d906803301600ac04c824411a010f907883a01ce0e106483101600708003841bc0d006482d0140084de06b028013e09a04c023810dc20d906803341940990460213661a507e83e81d80dc05e02d3a11c0c1680a504201a80cc02da701fc0dc061027813409400e,0x16ba168b163f160215b815a3157114fe148b144e14041394133d130012ce129e120411ad117b10e1106310240fe70f5a0f1b0eb70e370dee0daf0d730d370caa0c2d0bba0b7b0b3c0afd0a990a830a1f09ae09710932091a08d108ac08870809075506cb064005b6052c04a2042503a8033802c8025801f40191012e00ca00640000))) else (if page < 16 then (0xd625a60b002000fa06102a014004001fd601a5067027801f5f812004f007fe0338198071036813afc169834a140060020007c0370180083f017404101e80b6e883c01c80ae037df80d280b0051b30d283f01ea0e4d283901a00cf06082474a0fe06702780fe05faa811e05b017807c03b010007c01da507703901a00c8057824411c04c02400a74a0e4070033815c07c03c01b80c003e01800a404001fd2833815c09e007e702e813c03a007ff03c01c80e1066832417e09f048814409e028d283901c20d006782fc15209f048e941c80d00578280123fc0f007503981c20cf05f82cc13e091f0060024411fa5068033c19a0c9054827c12208efe07803841bc0d006483101800a9050026781853c1e008003f81b80bc05001f00c0051d0434a10007e83901c20c105602440f1bb8b4c1a508f01fc07c02000f803b5881fc0be05400fe5f0d285381c20d104881fc0dc0540075c01e0080037014006002c01580a004f88cb4c0c105802800fe07b03b81840ba0540268102f808003f81f40d806102680ec05bc0c2fc17007802000fe06e02f014007c0300145f82d01660af04ff0331186942fc0e404001fc0f607703701900b603e00feb10b082000fe06e02a00f804001f0075c01e008003701940a1ac4b5057f0b002000fa06102f01500a0020be02000fe07d03601840b603cd2833c17c09f048eb102d01580a99c09003881840a3ac034a0ce00f803f4a17f04001840bc05001f008003e00ed6208003f81b80c2054028013c07c0200076ee36281680ada507203401820910476b109782000fe06e02a00f804001f0076941c00ac05401831106940cb980ac03e81c40dbc0c1e00ea07201b405b9c0ae00f803f4a0fd07203841820be0587f03c01c80e006082f81600af050027c123ac40fe05f02a013ee883c0082031d283f019c07c00f803f77069410007f03701900bc054028013c07c02000f803b4a0e406802c015e0a0048fc0320150071034df816c08003f81f40f206e02f00fb4a0e0067018003e00fd983f00f803a01b7c83841820be05802a4140040,0x17bc173c16fd16cb1682160215c615871555151814ce14841411138612d41297125b11c411531109108c105d0fec0f620ed50e550de20da30d230ca50bfe0b8d0af30ab70a030983093908ac0848080b07d9079d075e06e00653062105d70557051a04f504b9046d043e03e7035d031e02ec02a201ee0197015b00ea00a000630000) else (if page < 17 then (0xd283c41c80d006783241600af050824411d74434a065e847032aa05fc1680a504201b80a004f01f00c005e02de847032e886941ce0e404201abf81e00e406082dc15e0a90470223a11c0c1c807f037819009f88813c01eaa80e806c03401920c6048801ad302d7f019807103680b7c01c809104001b8053ac40e7fc0fc07d83bc1afac41ae05a02a4001c20d606802801370007f83d81dc0d605f6b83381960ab8003ec1c20d60680282000e106f03581a00c105a0260109be0d604deb027c13608bd602deb02ec13608bd605d827c137ac09f04e826f841ba0d604eee8358137ba0d6065ef83741adae0ba04e026c115f80e006e835c139f80e006e835c199be0d6065f5035c19c0cc065f003741ae0cc04e7e03741ae0cc04e7f03f01f60ea06bfd837c1adfa0fb06b02efa11a742e20e406702000fe06e03201500a003efe07803901c20cf05f82b815009f04881bb8183f81e00e40378193c01c80e005701bc0836004001840bc0550286b10d281fc0f6077032015007601c00c7802a013c080f006082a0101e00e406082a0122080e821b30d285f81f80f804001fc0dc05e01f65f07e03300e206df0030813c03e00ff003080bc03e00ffe078038013c07ed285f829c08003f81b80c805e02a014009e03e0075d007802780c3a7419c07f02f8153c004155029814803601a00b8058028013409200fd284001f20c105f02cc15e091c441a5072e230d980e806dac4cbe1a50a703381980c8037015003e00ef0072033815c06fd625a60b002000f206102f01500a0020,0x11c41139111410600ffa0f8a0f310f0c0ea60e8e0e520e090df10db50d830d390cef0cc00c760c050be30bb40b9f0b700b410b120ae30ac10a9f0a7d0a410a0509c909a7096b092f08f308b70895086607cc074206f606ad066305e305b40585053c04af0470043403f803bc031702e502a60291020401a0017b014900bc00800000) else (0x6942020f107703901be0cf056028412208ed8a1a507f039015c07e0370178082028010007c01dee0d705c028013e0990446b12d404780bc05401f00ec04001f0075d10d28396000ff07883b81c20be05e82d01660ac04e6941fc0e106082f8103d041f80f804081c6000f907283601700a5e061b30d285f81f80f807202000fe06402f00f805ffc0fc07d83b41bfd08d625540a701b80c8054028013c03e00ee846b10bf05381c808003f81900bc054028013c07da507703901a20cc0640244100061028013c07c02e010007c01da70b4c1a50b0033019008003081780a0020cbe0e006601740adb20d202fc17b7e0bd05b02d016755025c06e01f00c005e01b00b803b4a05101d00db6286941fc0e002f807f8183f81c8072037819005fa507883901a00ce057024410007f032017809c0410106941fa0f807703b01d20e406f834019e0c805e02c01500a1048c041e20ee076837c1a00cf05802b41500a5050824758969823c05e02a00f804001f0076940a204f01d00db1186942fc0e404001fc0f206e03201780a803e00fe941e20e4068027c123a507883901a00ce057024401f00072034019a0c906082d014a0a0048823c0e197c1e20e407083301820bd05a0294140091047814409ffa0f1070834019a0ca0626cc0a203a01b7883841b80d006683281920a004882300e3b307f01f8074036d983800c003a01b6941e20e4068028012208ed2833c1820b304fecc19c04e01d00db11030006801c00c6230d984bc18008003f81b80bc0300104001fc0dc05e01f00f407603301800bc01d0007c83841a00b404f8212e007f03881b00d00500278104061c5c1fc07103780bf301900c5d983f81740b603f6901fa0bd05aeb12aa05380dc05e02a014009e0490074001fe0f9074035c1520998003fc1f40ee06e82fba11c0c2fc17007202000fe07903881b80bc050026812407c030d6217e04001fc0fa07903701780a803e8003fc1e20ee07083401820be05069413c01ee847032aa04b81680a504201b807c03001780b401d74434a04101880bfa11ac42fc0e404001fc0dc06403081500a004f01f008358850410007f03701840a003e0106941e20e407082bc122084e846b12e886942fc0e404202000fe07d03701780a803eee074839c1be0d006783301600af0476941fa0ec06803341880b0050824411c08c,0x1abf1a34198d193718b71892180717bd177e1734168d165115c4151d145113c413851355131912a61276122a11d1111f10530fae0f3b0efe0e570e0d0da90d110c5d0c070bd70b4d0b100ad30a7c0a3f0a0209c3094308b9086207f107b207900753072306a3064c0602053404b4044304200379033a0286021301bc0108008b0000)))) else (if page < 21 then (if page < 19 then (0x358988834a0e4028013c04001f0076941c80ae037813f5886941c808003701780a004f010007c01da507203841a00ce06082c012204e01070332f069425c10007203041600a003f81ec0ee06e01880bc05a00ed284001c80e106803201820bd05802a413a091d283c41c80e106803341820b0048eef0d283c41c80e004882040fe040d2833818209102fe941dc0e406082bc123a507fe5f2d3038019808002780f804001f0076ee36296982c008003081780a00490106c52d3053c1c0080028013c07c02000f803ae8869410006e030814009e02000f803ae886940e2031017eb12aa069423c05e02a014404001f00755409781b80bc05002780f804001f0077032e8955034a12e03700c005e00ecbe17007803841bc0a004001b80a0030016e941820bf04fe941fc0d0057024410006e027810404000ed6214e03d81dc0dc05e02a014009e00ed621b30d284780bc054010007c01db30d284b81c806e02080bc05200ecbe1a5070032010006e02a013c04001f00770032015805102780b34a0f107203341920a905002474a0f106683241600a9050824411bdc0eb074834019e0c90528244113a5078839019e0c1048eb00d284001e20e406082440c2051cbe0f0072038013e091028f030d285c025c0f004001b805e02d0076942000f9070837c1ac0d00668310123ac4aa80f004001fc0dc05e02a013c09203e01800a001dac41fc0e0039017c0a9a7034a14e06603200dc05e02a013c01da5080038419e0cd05069c0d285381e20d006202c015209103f81b80a804f026812801d2e03881b807c02f01680a801dc5c1fc0f007203380e406fd283e81f00ee07603901c00d106703301900c005e02bc15a0aa048fb03b81d00e405f82c015e0ad0558294140091d283b01c00ce066030017e0b005782b412208003e81780a004e01b8083b41d60b005782a815008e044e941f80e807383901a00bf05c02bc158091d283a01c80d8068032415e091f107683a01c80d806803241600af056829411dac434a17e0b003f81c808003e81b80c205e0106942c211e04001fc0de06403081780b604d01d808003e00fcbe160070033019008002f0140041d80dc06803341880ba05582978183f81c8072037819009fa507f033817c09102feb108f01780ba05902a00f804001f0076cc1f007801d00db4a0f1072033413e091e8469d0b8839019c08003f81b80c806102f014001dc0c2e010107803040dc05001800b74a0e005b010406c021d285f81c808003f81f40dc05e02880fb4a0ce05f82bc10007f03701840a004e0268083819888aa81a509703900dc06401f00c005e00e,0x1dca1d571d1a1c8d1c0f1b341a9c1a2b19b8197b1931191b189b181b178e170e16cf164f15cf155c14cf149f14141394132112b0122311da117611051095104b0fd80f7f0eff0e810dcd0d810d010cb70be90b850b2c0a5309bc08d6087307e8078406ed06530594052104be0465041b039b035e0314026d01fa01b00132009a0000) else (if page < 20 then (0x10007c03d41e20ec06802c00e197cafc10007883801a00c105801c40a3ac42c008003e81840bc050010007c02f888aff88806801c00c7883841820b00488238111dc0e406082dc1600af04702134e837c0e206f03065e08003fc1f60f107703841ac0ba0420102000fd07d03b01c20d605e65e05d00ea000ff07e83b81d80be05e02eeaa053813c06e02f01540a004f0268127380aa01f007dd401400692802800d680ac00a00353819c07203701780a804f026812401dfe0fd07883b81bc0be05bff82fc1680b304ff0833c13e091042c001fe0ee07202cc13e085ff078838419e0c105f0283c019e0af0206c808197836603a01b6b0067013bf81f60d7055826e000ff07703781820be05d82de000ff07b03b818209ff107083701ae0c1048c001f20e807283601700b5d906971115501d00c105a82c002200d004801f110240021ac41fc0e002f8152fc0fe03981c40dc04101f6882440be05401800bf6283f81c00ce02fcb80e206e02080ec05e02d0076b1070017c0a804fd283901a20cc05702440c2041010eb12e8869410006e03081780a004f01800bc038018d283c41c80d106002b8122020c441a50570104063a5080039015e0910107e038010207f020e941c80e006703301900a8030008003ffc0f80408184083a507703b017e0b005782b415408e04669419c0b604f02440c204e020808001da508003901a00c00488140060020d284001f80e106803301900b00540244119a507202b80fc06e02f010405002000f803b4a100078839019e091d2839412205001000437786942000d00678244102041d283940de02fd283941a00ce0570244082020d284781ca0ce010007f3015809b046e9425c0e506002000dc02f010003b4a0e502080c405fa50608140040010,0x144113dd135d12dd12c51293123d11da119b110e10b71092102e0fae0f7f0f5c0f390f0b0e8d0e370dfb0dbf0d680d120ce30ccd0c9b0c760c3a0bd60b8c0b430aec0ad60a560a3109f2099b0952091308af087007ff075806f406b5066b062f05b1057504f704790408037d02f202a8025e01f801c80164011a00eb007a003d0000) else (0x1820be05d82dc16809f04b82130417c0bb05b827c1220848002f81680b005682801080408002f81680b00548280108040e847030d986901820b104001b80bc04f01d00d806a0300178022000f905f02d01600a004201025803c01800bc05a024006002fa083f80fdbc0d005f02d81600a004f8244109d08d6262206802c014009104001c40a004f01e00e006002f01680a404801f0076220a783401600a004880f007003001780b4052024c44055d006082f81680b0050027c1235c02eff078833c1820be0488213a11ac42fc10106082000fe07103081780a803e0106b108003a01c00d606402e013007f03b8153f41e20c105f02e016a0b00506f02f814009f048823811a0890424a00f207102080c005202600474109403041720b503880c00520260046f835817c0bc05d82cb2f85801c00d104882000bc0500104001fe0fd07883b81c80be05e02ec16e0b4038f883341680b0050024411c084aa811e02f00f804001f0070034013ac42c00ff07d82ec10006102a014004001fd620ff07b82dc0c205902a78837819e0ca06302380e39e0c105f02d013e084e8470303501980c9ac410007d03c81c40dc06c03401840bc05402800c0041e20cf06082d015209104274238182d014a08403f81c40de02dd6216004001f40f206102f01500a00208003881b809a04901c00d406002d0148023fc1c20d106082f813e0718003741b20be05a02c01400840205a80d204001ba0d906802f81600a0048823810802100fff83b81c20dd06602f814009fc465540d984780a804f01f008003f0007c83d81d00e10608267a11ac42fc17004001fc0f207703881b80bc054028013409203e0186ef0bf03c419a0c105002000fe06e030016c08203e00feb108003841ae0d0050027410007f03881b80a804f02680f803e00e8003841be0d006603241400990488212000e106802e814009f04e02381140890426082d81680b30388107c41920c105a024411c0848003f41e80ec070033017809cb5009c04c0104042011d6217e07883841bc0d0067830416808404001fc0dc05e02a00fb5885f810007f03701780a803e01d80dfc41c80d0067827c109dc0d0067828013e084c4617e04001fc0fa07903701780a801ff9078838419e0c105a02134a10007e83e41e20e406082fc1600a0e061a50bf04041e20e406081fc0c805e017e220d284001fa0f906082fc04188834a0e0067030415c050010007e000ff07e83e41ca0e105c01e3b59d041e20b404202040e2061d983f81f00d006702d81680ae05602a414009e04e826012208003881b80d005001f00e006200e,0x1d9d1d3a1ce41c801c1c1b4e1aea1a861a6119f118ef1848183017cd17b8176216bb162e15cb155b14f71477142e13bb132312c0124d11c01167111110c810890fd50f7f0f0c0e8c0e020dac0d3b0c870c240bb10b5a0a7f09cb08f0087207e7079e074806e4069805ca054a050104b8043803e2036402d7027101fe019a01340000))) else (if page < 22 then (0xe105f02ec16809f0470212e916a6e8169f4e0330099a70190048cbc0b601b5d22d3827803d74013c01ed600ce0276802f816c0b0050027c12e0910426b82f814009f04b823811bc20d006482c015a099048823c109e20cf05a02b414009104702137817c0b705a028013e08e0426f02f816e0b404f8244109a00b405802b41400910470043fc1e20e407082f816ffe0b705a027c12208e0426783301920b405802b41420910470220108010d283c41c80be05a02bc11c084f106803241880b005482801220849f048823c1099e09104782127c13a09b04bf883b41cc0cdd283c41d20c90560212000f907602fc1780b405982c015a09104201033c15e08f04268030415e0a00488232bc13e08f0427403401920c405802801220880420122000fd07883b81c80d005802100e19a0b4050024411a0890427403341920c105a02c01520910420043c41d40e9064f883b41cc0adf1077839019ffe0f10778393c41de0e4057e802c015e0a00488232bc12208f042450218109c80b405602a014bc80b40560294049d40e60727202d01500a501274238b83940e206f027da804f02400c2021be02000fa07a038818409a03c9f048823c0ff5c08503fc001dc0be05802bc14008e02069d07283380fe07000769d072834019c09f04881c00c30007f03941a00ce03874238b83940fe06f027e942000fd076039417e0bccbe0fd07603840e005102465f09784781fa0ec072038419c0c903801b80a3fa0ec07203841a00c905801c004369834a14006002000f205101f00c0041dc0e506802c00e188c1c00c004f0087601820b7050026412c088,0x12881232121a120211dd11b811931161113c111710a710510fe10f7e0f1b0ec50e620e190dc30d2c0cc80c580c290bfa0bcb0b9c0b520aba0a8b0a420a130996092508cf0852082307f407c507960767071e06ef06cd06910655063305f705ab056c050804d904b70453040703a10357030b02b4025b01c1015100d1009500560000) else (if page < 23 then (0x6ee09782000fe06e02f014009e00ed984001c20d005602a014009f0488213781b20cc056028013e09c047023730190071028813e000e106803041680b104f8213110304162091c4410107882c4108021de06802d01600a004f8244109b207082d014009f04882138103c41820b505802100430007d83841b80d006082d0109f80c803081740ac05402462204001840bc05002080ec06e030010007c02200ece030817c0a801fdd9b12000f1070030417c0b805a82040e204101b77030416e0b005782b411c084d6255404001b80c2054028013c04001fe8471706082dc16009104201c40de04fe006701c40a204997024411e08403881b808203b016ff6003c81c40c205e02b81400419c09e048003ff81f00f707302f813e09a0474001ac0c105f02dc1680b0055029c13e08e04582135815005601462205600b35c13c09c04d823f4808103080e806ddc0c105d82dc1600af04702131106cc1c0036010807c023dc0cf05d02c015e08402000e806da00b0050027c12208cc44085c105d82dc16809f0470213b81c80be05b82c015e09f0427702f81600af055027c109978366035cbc1b305ae9c0660132000ff078839017609fe821a5078839012208404081fc0c2040cbe0f007203801a20ce06082f81680b005782b01520a5048822410806902000b7b81c80cb05f02c015e08e0427f03c41dc0e406802c01080810380184083fe0f1072038417c0b4059df02f016e0a004f82741340910427883901bc0cf0528244109e20d006683101600ad050024411e0848003fc1dc0e404f80e806d0007f83c41c80b704fe2204800431115f81a00b405802a410804f007c001c20d006683241820b4058028012208402400434a100072030417c0b00500213b01b80d006682c014009104602134019a0c9058028012208e0426941c80cd05802bc14009104402133812001f007e5e2d305001800bf057820006002901077038419e09f04882134a0e105f027c122084,0x167316001582151214d61472144013f41391133a12e1127d1227118011441139112e10a310400fc00f400f040e930e8d0e290dfa0d970cf20cc30c9e0c620c250bc20b690af90ab00a980a4209df09890964093f091a08d00850074e06eb0661060b059b054504c8047104270402038f02ea0286021601b3014201130093004a0000) else (0x7423589888aa80e506702000e206e03401780a004f01f00f007002f01680a40498883660e10670304160080037017804200ec441b307f03381820b0010d540a701b80bc05002780ac04e00ed6212f04001fc0dc05e02a014009e00ee8210007c83c41680b305802b414008403e01035886cc2020f106082000fe07403881b80c205e02a00f007403801b00b4043f20f106082c01520a60524001fa0f907882d01660b0056828010807c02062201a0086fc101078838018206e030017aaa05381c00ce06601c40dc06002f013c01da00c105a02cc1600a004f8247661a50bf04041e20e406081fc0dc06402f00bf7718881f80e006603241780b4050024411e089027811f110104068021d983f819c0ba05b01c40dfa507883901c00b005002440de0640307420d985f81c80e005a029410808003f81b80c806002f00b6e803c019e061010f410d285f81f80f804001b80bdf80e106802c014009f04e026012208e045e2208000d00438881a00ba058028013209104601c40dc05e02780e806002f00f803bf81e20e105a024410807103780bf4a10007883901c20c105e02c01400910420180081d08c4414e06601b80c805e028013c03e00ebf05540d9869425c0e405b01b806002f00f803ba086942000e407082f01600a004081fc0e2040d3862206803041720b405802a414a0a0048813c097da43661a508003901c20c105f82f41700b005682801220718003fc1c20d006082c01400840206220a704001fc0e106803041680b005001f80e206e027807c02000e003d5409701c40dc03b01780a401da508003901c20d006082f41600a90500274123d083661a50bf04001e20e4070030417e0b705802a414009103701900c005ee0662206082440e4070037c001c80e006803041720b005002641220840380183a11c0c2fe07103200f006e03001780b405400c8003c41c20c1058028013e0910426b82f81700b705a02c814009f0470212000c105f02cc1600a004f82441090006082f81680b3058028013e08e0420103a11c5c1e20be04f81fc0de04f,0x17931691160415ab153814b8141e132912d3123b121611b2112510c2102a0f760f440eed0e6f0dae0d6f0d090c7f0c4d0b720b020a5d09d00936089c07f5073406c305db057504dd03e8038f02ea025001df016200f100660000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1516 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3931 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x400000000000000000000000000000000000200000000000000000000000000000000000400000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000004000000000000000000100024100400180005100a21000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3932 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3932 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3932 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3932 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3932 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3932 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3932 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3932 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3932 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3932 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3932 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3932 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3932 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3932 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3932 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3932 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3932 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3932 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3932 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<3932 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<3932 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<3932 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<3932 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 44, refAt (1472+i.val)<3932 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1516) : refAt i<3932 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_12 : i<768
  · by_cases he0_6 : i<384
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
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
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
      · by_cases he15_16 : i<1024
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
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
      · by_cases he21_22 : i<1408
        · have h := seedPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<3932, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1516) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3932, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1516
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf82ca8003e064e000f84fc8003e0b02000f85348003e1672000f81ae8003e06be000f85988003e0ada000f80338003e0b56000f81f88003e01fa000f85b98003e03fe000f81018003e040e000f816e8003e168e000f829e8003e162a000f807f8003e1162000f8007802ae0e7600ab84d7802ae16ee08728007c2d4c001f04cd0007c1654001f01f90007c2994001f05930007c0d74001f035f0007c019c001f056d0007c22c4001f01050007c1404001f03250007c2cc4001f05ab0007c0fc4001f05350007c0fcc001f08bd0007c10d4001f05bf0007c1034001f04110007c103c001f000f0055c29dc015701130055c1a3c015700570055c02ac04f3092f013cc2f440d81000f85a98003e0a02000f838a8003e001e0279827e809e6009202798539809e600b206c6807fc2d4c01ff0bc5007fc133401ff0595007fc03f401ff0207007fc2c5401ff01f9007fc299401ff0593007fc0b7401ff02c9007fc2ce401ff0b73007fc2cc401ff05ab007fc0fc401ff0535007fc0fcc01ff051f007fc0fd401ff035d007fc0d7c01ff0067007fc15b401ff0413007fc103c01ff0327007fc0c6401ff0a69007fc177c01ff0a13007fc22e401ff08a5007fc21cc01ff07cb007fc2cfc01ff0515007fc283c01ff0607007fc183c01ff0733007fc0cfc01ff0525007fc23c401ff0783007fc207401ff06d9007fc05a4143100fd85a9803f6178a00fd8598803f60b5600fd81f8803f60a6a00fd81f9803f60a3e00fd81fa803f606ba00fd821a803f60b7e00fd81af803f600ce00fd82b6803f6082600fd8207803f6099a00fd82ca803f609ea00fd82c9803f6064e00fd818c803f614d200fd859c803f60be600fd82ef803f6117200fd807e803fe0a6e00ff82f1803fe10e600ff807f809e60f9602798274809e60b1a0279828a809e604f208b78507822de0c0e08b78307822de0e6608b7819f822de0a4a08b78478822de0f0608b7840e822de0db208b780b48286209d30bc50274c0c9c09d3035f0274c14dc09d305e30274c2ce409d303190274c133409d305950274c164c09d304f50274c15b409d3035d0274c019c09d304350274c16fc09d30b310274c16ac09d303f10274c14d409d303f30274c0fd409d305f30274c177c09d308b90274c03f409d305a30274c167409d30afd0274c2d0c09d30aa10274c2b4c09d30a3f0274c2b9c09d3053d0274c13a4168d0537859c814de0632053785e2814de064e05378266814de0b2a053782c9814de06be0537827a814de0ada053781ae814de00ce0537821a814de0b7e05378598814de0b56053781f8814de0a6a053781f9814de07ea053782f9814de0bbe0537845c814de01fa053782d1814de0b3a0537857e814de148a0537807f814de14f60537853c814de14ea053785a3814de0a7a05378487814de02de05378279814de116e05378550814de15a604e88279c145409e702790279c181c09e70a350307413a609d204f381ae813ce081a04f38598813ce099a04f382c9813ce0b2a04f38193813ce04fa04f38527813ce143e04f3832f813ce0b5a04f382c3813ce06120a38807fc0d7401ff0bc5007fc0d7c01ff0067007fc15b401ff05f3007fc177c01ff08b9007fc29a401ff0b31007fc16ac01ff03f1007fc21cc01ff07cb007fc2ce401ff0319007fc0c9c01ff04cd007fc165401ff0593007fc13d401ff0435007fc16fc01ff0535007fc0fcc01ff03f5007fc03f401ff040d007fc104c01ff040f007fc168c01ff059d007fc2bf401ff0357007fc0c1c01ff08b7007fc2a8401ff0bcb007fc2b4c01ff0ae705a3403f6069a00fd8452803f601fe00fd807e813ce14ca04f3829b813ce159204f382e7813ce167a04f3854c813ce0a8e04f38312813ce164a04f3816c813ce155a04f38227813ca0bbf035d02efc2f140bbf035f02efc019c0bbf056d02efc13340bbf059502efc0c9c0bbf031902efc168c0bbf059d02efc2bf40bbf0b3902efc177c11eb09d3047ac298c11eb0a45047ac2a84116d05f385e2817ce166205f382d5817ce07e205f3829a817ce07e605f381fa817ce06ba05f3821a817ce0b7e05f381af817ce00ce05f382b6817ce099a05f382ca817ce09ea05f382c9817ce064e05f3818c817ce0b4605f382ce817ce15fa05f3859c817ce116205f385e9817ce05ee05f382ef817ce11ea05f382f9829b6069a0a6d8082829b615460a6d8532829b616420a6d858c829b615320a6d845b829b6155e0aa0847ac0d7c11eb0bc5047ac0c9c11eb0bd3047ac177c11eb04cd047ac165411eb02f7047ac0d7411eb0067047ac15b411eb08b1047ac2cc411eb05ab047ac0fc411eb04f5047ac164c11eb0319047ac29a411eb0b39047ac1cec11eb09af047ac21cc11eb0a3705cc417ce167205f3818c817ce178a05f38193817ce099a05f382ca817ce0b2605f381af817ce09ea05f38598817ce0b5605f381f8817ce0a6a05f385e9817ce0ada05f381ae817ce00ce05f3817b817ce0bbe05f3853a817ce121e05f380be817ce0b4605f382ce817ce15fa05f38536817ce14ca05f3815e817ce153205f38186817ce158a05f38557817ce17aa05f38550822da02fb02f700bec177c02fb0a7500bec17cc02fb0a7b00bec0fcc02fb051f00bec05f411eb08f1047ac163411eb0245047ac2e6411eb02c7047a429b613f20a6d82c0829b606ba0a6d85e2829b606be0a6d8033829b60ada0a6d8458829b60a660a6d8193829b606320a6d859c829b6099a0a6d82ca829b609ea0a6d85e9829b605ee0a6d82ef829b614ea0a6d8487829b60b260a6d853c829b60a7a0a6d8077829b614f60a6d85a3829b609d20a6d8598829b60b560a6d81f8829b6117a0a6d821a829b60b7e0a6d8206829b608220a6d8207829b60b460a6d82ce829b615fa0a6d8534829b617aa0a6d845b829b617ae0a6d855a829b616320a6d8439829b615420a6d853682f66050a0bd9814582f660b5a0bd982c382f6601f60bd984ee82f66024e053085ebc2d4c17af09f905ebc160417ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xfd81a0803f6015600fd8007803f6178a00fd8193803f6063200fd8534803f6167200fd807e803fe137600ff85b7803fe15c600ff84d780e6a01fb0535007ec0fcc01fb051f007ec0d0401fb00ab007ec003c01fb09cf007ec2f1401fb04cd007ec164c01fb0595007ec0c9c01fb0319007ec168c01fb059d007ec2bf401fb0a69007ec2ce401fb0031007ec163401fb0307007ec14ac01fb0a37007ec29c401fb0793007ec0eb401fb039b007ec2bfc01fb0a7f007ec188401fb0459007ec06dc01fb0851007ec2ab401fb0a1b007ec110401fb028f007ec08840c2900ab8125802ae04a203948033c133400cf05950033c0c1c00cf05930033c0c9c00cf02dd05bb4003e178a000f82668003e0b26) (ReplayFast.packedGroup 2 0x1fb00ab007ec003c01fb09cf007ec2f1401fb0327007ec0c6401fb05a3007ec167401fb0afd007ec2ce401fb0341007ec03f401ff03f1007fc16ac01ff0af5007fc27ac01ff0b37007fc29fc01ff0ae3007fc188401ff0b15007fc116401ff01b7007fc214401ff0aad007fc286c01ff0449007fc110401ff0221007fc23ec0c35))))
def a0 : List (Nat × Nat) := [(7,0x31106cc182021), (51,0x1c20c1058827c108035), (85,0xc105f827c074036), (126,0x311033818209f02f80e806c021), (190,0x6ef07f83c41820b405982c014008404081e40e2040), (633,0x2000f1070833c17c0b40580280108040)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29300d6c1b1c035b039700d6c02e4179d014385a98050e0a6a014384e18050e10ca0143819f8050e1452014380a1806b602d206ca80d5c142c03570a5500d5c2d14035706e500d5c19840357055300d5c12e4106d0151811e805460532015184e18295201fb0b53007ec2bd401fb05ab007ec0fc401fb0535007ec0fcc01fb051f007ec003c01fb09cf007ec21cc01fb002b007ec0e7c01fb0b39007ec0c6401fb0bc5007ec023401fb0087007ec021401fb04cd007ec165401fb0307007ec168c01fb059d007ec2bf401fb073d007ec0a3401fb00bd007ec142c01fb0a71007ec164c01fb09f1007ec0e8401fb05bf007ec27e401fb0581007ec148c01fb0327007ec288401fb0a69007ec0e6401fb00fd00a8c161c02a30a2500a8c143402a3023d00a8c289c14a900fd85a9803f6178a00fd8266803f60b2600fd805a803f60b5600fd81f8803f60a6a00fd81f9803f60a3e00fd8439803f614d200fd839d803f60b2a00fd8183803f613f200fd82c0803f60a4600fd82d1803f60b3a00fd857e803f6001e00fd84e7803f60e7a00fd85ba803f6011600fd8046803f6063200fd844e803f6024e00fd80b0803f60e7e00fd8354803f6069e00fd8515803f606a600fd8392803f601fa0151829880546114e0151829e8054606920151811580546145a0151813480546047a050c807ec2d4c01fb05ab007ec0fc401fb05a3007ec167401fb0afd007ec003c01fb09cf007ec21cc01fb073d007ec2f1401fb04cd007ec165401fb028d007ec0c1c01fb09f9007ec160401fb0523007ec2dd401fb0029007ec023401fb0593007ec0c9c01fb0319007ec29a401fb034b007ec03ec01fb081d007ec2d1c01fb023f007ec27b401fb0ae1007ec198401fb0a2705a2402f615ea00bd82d5802f607e200bd829a802f607e600bd828f802f6099a00bd82c9802f6064e00bd839b802f60c0e00bd8385802f60c1e00bd8399802f60e4a00bd819f802f6072e00bd819e802f60a4a00bd8393802f6103a00bd8076802f6025600bd8345802f602a206d88018c2d4c0063000f0018c273c0063008b0018c023400630bc50018c1334006305930018c1654006303270018c0c64006309f90018c160400630a690018c2ce4006300ab0018c03f4006300970018c0e6c00630af50018c0e54006303a10018c16ac006305bf0018c0fc4006305350018c0fcc0063051f0018c040c006301130018c0c3400630ac50018c2b5400630a650018c2c54006301050018c00c4017b00bd00d5c0e7c0357030700d5c14ac03570a3700d5c0a1c0357028100d5c29c40357039700d5c0e6403570bcf00d5c2274035706c100d5c1b1c0357012700d5c05840357073f00d5c1aa40357043100d5c10cc03570a4300d5c03ac035700f504534044e0c8a0113830e8044e036e011384288044e035a05088081c2d4c02070af50081c16ac020703f10081c14d4020703f30081c147c020703f50081c0e84020705bf0081c0e6c02070bc50081c1334020705930081c0c9c0207000f0081c273c02070a210081c021c0207008b0081c0234020705950081c0c6402070a690081c2ce4020705130081c14640207058d0081c1d2c02070a710081c00c402070b810081c26ec02070b750081c299c02070ad50081c293c02070a1f0081c0b64020703990081c0e5c020701030089c09a402270a550089c0cec0227049f0089c2384022704c50089c06dc022705090089c08b4022702290089c1c94022707890089c032c022706a30089c04fc022701290089c058c02270a2b02774040e15aa0103811d8040e047a010382848040e0206011380dc8044e130e011385568044e030606488081c2b54020704c50081c127c0207046d0081c06a4020708350081c192402070aad0081c11540bed009785a98025e001e009784e78025e011a009785e28025e099a009782c98025e0b2a009781938025e0632009785348025e1672009780898025e0a6a009784348025e07e6009782df8025e07ea009780818025e0b1a009780188025e1376009785ba8025e14ce0097856a8025e143e009785718025e14fa0097816c8025e05ae0097856e8025e0dce009781d68025e076e009781d48025e1702009780ff8025e170e009782c58025e10b2009780628025e012e01ab8262806ae062201ab80d5809e614be027982e581aaa03ff0ae300ffc2b5403ff026300ffc088403ff050900ffc2c7c03ff084f00ffc2b4403ff047900ffc06d403ff049d00ffc192403ff0aad00ffc11140c2d010385a98040e02260103829a8040e07e60103828f8040e10d2010382df8040e001e010384e78040e0116010380468040e178a010382668040e0b26010382ca8040e064e0103818c8040e13f2010382c08040e14d20103859c8040e060e010382898040e0a56010385728040e06720103851b8040e050e010381408040e061a010385628040e14e2010385328040e020601ff807f807fe0dce01ff81d6807fe075201ff81d5807fe179e01ff844e807fe0d8201ff8093807fe02c201ff818d807fe0e7e01ff81a7807fe145601ff832d807fe04460724807fc2f1401ff0327007fc2ce401ff0a7f007fc03fc0ded011385b18044e16a6011380078044e139e011380458044e011a011385e28044e099a011382c98044e064e0113818c8044e13f2011382c08044e1672011381f88044e15de011382d58044e13d60113853e8044e166e0113853f8044e162a011383fd8044e158a011380188044e017a011385328044e020a0113807f8044e0dee011383108044e0b1a011382c78044e0a320113828f8044e14e2011385bf8044e0d8e011383608044e063e0113818d8044e17a2011380b08044e0d56011383548044e069e011381a98044e0c3601138131819aa01ff0b39007fc29f401ff0b15007fc2f1401ff0327007fc29fc01ff0b37007fc003c01ff09cf007fc0c6401ff05a3007fc167401ff0afd007fc116401ff01b7007fc214401ff0aad007fc286c01ff0449007fc110401ff0221007fc23ec0c35) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb3900dbc2f14036f032700dbc168c036f059d00dbc2bf4036f000f00dbc273c036f073d00dbc2dd4036f031900dbc1334036f059500dbc293c036f0aaf00dbc2994036f059300dbc142c036f0ba700dbc0c1c036f030d00dbc0a14036f008500dbc022c036f09f900dbc1604036f083f00dbc2164036f084700dbc1844036f01ab00dbc06b4036f050d00dbc0884036f070700dbc11bc036f030b00dbc066c036f045100dbc2d1c036f0aad00dbc15f4036f044900dbc0124036f061b00dbc1b1c036f05d900dbc0164036f04b100dbc12bc036f06c300dbc0d2c05cd01ad811e806b60332060480d5c0c640357022300d5c0a540357026900d5c08f40a19015185a980546112a01518095805460266015180b3813da01fb0b53007ec168c01fb059d007ec2bf401fb000f007ec273c01fb0031007ec21cc01fb073d007ec2dd401fb002b007ec021401fb0087007ec022c01fb008d007ec2f1401fb04cd007ec164c01fb0595007ec0c9c01fb0319007ec27e401fb0581007ec29a401fb0b39007ec288401fb039b007ec2bd401fb0395007ec0e7c01fb0523007ec16ac01fb0307007ec0a3401fb03f1007ec14d401fb073b007ec0fcc01fb051f007ec02f401fb050b007ec27c401fb0a71007ec03f402a30a4f00a8c2abc02a30a6500a8c05440357050d00d5c06ac035b023b00d6c08fc035b0b4700d6c1c9c035b00f900d6c050c035b085d00d6c2164035b084700d6c17dc035b061100d6c0c7c035b) (ReplayFast.packedGroup 0 0xdbc2d4c036f))))
def a1 : List (Nat × Nat) := [(24,0x188819c0c104f80e806c021), (75,0x622067030417c0b704f8178074021), (94,0x8003841bc0d005b028010808001e00e006c035), (126,0x31103381820be05b00e806c021), (127,0x31103841820be05d82dc13e021), (129,0x18881be0ce06082f81760b604f817806c021), (137,0x6f02f81760b4050027c11c084), (161,0xd620f1070835c19a0c1050024410007f03e81b80d806002a010407801f), (168,0x35882000fe07d03c81b80bc05802b8150070035), (213,0x5a808003e41c20d906082f81760b7058010404201f), (214,0x6e03341820bb0500274134091), (219,0x18881c20df06b03341820be05d82dc04201f), (255,0x6082f81720b705a02c81600a004f8244108041)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d785ba80b5e005602d7804380b5e011602d7804680b5e178a02d7826680b5e0b2602d782ca80b5e064e02d7818c80b5e14d202d7837380b5e13d602d781d680b5e076202d783f080b5e075602d782d580b5e060e02d7814680b5e0a1602d784e180b5e0c2202d7805a80b5e07e202d784f880b5e076e02d7842a80b5e067a02d783d880b5e179e02d7814a80b5e044602d7810f80b5e076602d7829e80b5e026602d7807780b5e0d5602d780b381b5a052b0b53014ac118c052b0269014ac120c052b0ab1014ac1974052b0a65014ac1354052b031b0360403c6050200f180db803c6001e00f184e7803c610e600f18015803c60b4600f182ce803c615fa00f1839e803c6178a00f18266803c60b2600f182ca803c6064e00f1818c803c60a1a00f18110803c601e20295837380a5607620295826980a56060e0295814680a560a160295813c8184201e30b630078c168c01e3059d0078c2bf401e3000f0078c273c01e308730078c143401e302210078c0d0401e3073d0078c2dd401e3002b0078c00a401e3008b0078c023401e30bc50078c133401e305930078c165401e303190078c27e401e305810078c2ce401e302950078c174c01e3058f0078c0f8401e303d30078c13ec01e303c90078c0bdc01e303f50078c147c01e305bf0078c148c01e302690078c2d6401e305c10078c2f0401e3023b0078c08fc01e305b10078c02bc01e301270078c02b401e3079d0078c047c01e303490078c002401e302c70078c0a2c01e303bd0078c03b401e300f1016bc0f8c05af053d016bc0bb405af089b04304002616a6000985a38002616ea0009800780026139e00098045800260632000984fc800260b020009816b8002606160009800480b76156202dd832e80b7609fa02dd853280b76031202dd836080b760076053c816bc2d1c05af0b75016bc003c05af09cf016bc021405af008b016bc2f1405af0319016bc2ce405af0541016bc1b3405af0189016bc00cc0a790295818380a56051a0295830880a5604d20295823a80a5604760295838781972050301b70140c168c0503059d0140c2bf40503000f0140c273c050308730140c1cf405030b750140c2f14050304cd0140c164c050305950140c0c9c050303190140c211c05030281014ac1434052b083b014ac20e4052b0221014ac0c1c052b04d3014ac09a4052b023f037340a0616a60281842380a06036e0281800780a06139e0281843980a060056028182d180a060b3a0281857e80a060e7a0281804680a06178a0281826680a060b26028182ca80a0606320281853480a060502029584f580a56075a029581d880a560fc2029581d580a560b560295818380a56051a0295828580a5607e2029584f880a56144e03b68140c2d4c0503047b0140c1214050304870140c211c050305a30140c167405030afd0140c003c050309cf0140c21cc0503073d0140c2dd40503002b0140c021c0503008b0140c2f14050304cd0140c164c050305950140c0c9c050303190140c27e4050305810140c2ce405030281014ac0c1c052b028d014ac142c052b029b014ac09a4052b0ab1014ac18cc052b065d014ac19ec052b021f014ac2994052b0799014ac0c24052b0aad014ac15fc052b053d014ac2e9c052b045b014ac00ec052b066b014ac1b04052b08eb014ac219c052b0057014ac0b9c052b0349036f40a0616c6028185a980a06108e028181a080a0616ea0281843980a060b26028182ca80a0613f2028182c080a061672028182e980a060b1e028181f080a0607a60281842080a0605ee028181fa80a060b7e0281829180a0605e60281833f80a0616b2028185e080a0611320281818f80a06015e0281815e80a060d8e0a6480dbc2d4c036f05a300dbc1674036f0afd00dbc003c036f09cf00dbc21cc036f073d00dbc2dd4036f002b00dbc022c036f0bc500dbc1334036f059300dbc1654036f032700dbc0c64036f09f900dbc1604036f0b3900dbc0a14036f0a4f00dbc0c34036f0aaf00dbc2994036f01b70140c174c050303d30140c0ec4050302f70140c041405030281014ac211c052b0295016bc08f405af0199016bc139405af0269016bc197405af067b016bc14f405af0223016bc0c2405af057f016bc0f8c05af003b016bc296405af0057036040a5606320295828680a5610860295811080a56047e02688140c2d4c05030b390140c168c0503059d0140c2bf40503000f0140c273c0503073d0140c2dd405030bc50140c0c9c050303190140c1334050305950140c293c05030aaf0140c29940503030d0140c0a140503002b0140c02140503008b0140c164c050309f90140c1604050301ad0140c1434050302210140c09a40503023b0140c08fc05030b470140c0f94050300f90140c08b40503030b0140c11440503057d0140c0124050306c70140c01640d85022d8142808b60cba022d833d808b6161a022d80c5808b6155a022d8159808b608ba022d82b8818e2035b019900d6c06b4045b067b0116c1164155901b782d1806de0b3a01b7857e806de001e01b784e7806de0e7a01b785e2806de099a01b782ca806de050a01b785ba806de0b2601b78193806de063201b7859c806de060e01b78285806de036e022d8373808b6045a028184e180a060c220281841f80a0604f20281828680a0603320281858680a0611760281831c80a0605660570813cc088404f30295013cc11bc04f30663013cc199c04f304b502ec408b6108e022d814c808b609a6022d811081432036f0b5300dbc2ce4036f0bc500dbc0c9c036f05a300dbc1674036f0afd00dbc003c036f09cf00dbc1cf4036f0b7500dbc0c64036f04cd00dbc1654036f0a4f00dbc2abc036f0a6500dbc164c036f050b00dbc2e9c036f030700dbc0c34036f008700dbc022c036f01b70116c270c045b049d0116c125c045b049f0116c0a64045b050d0116c0884045b055b0116c2a04045b02690116c186c045b053d0116c0c24045b023b0116c0c6c045b0b470116c1b04045b00330116c015c0d21) (ReplayFast.packedGroup 3 0x2dd807b80b7607ca02dd81798182203570b5300d5c08f40357046300d5c168c0357059d00d5c2bf40357000f00d5c273c0357073d00d5c2dd40357008500d5c022c03570bc500d5c13340357059300d5c16540357032700d5c0c64035709f900d5c160403570b3900d5c0c1c0357050b00d5c270c03570b6b00d5c18440357026900d5c2164035701ab016ec087c05bb0605016ec19ac05bb05d7016ec14f405bb030b016ec065c05bb0191016ec0c7c05bb0a1f016ec2d1c05bb057d016ec0c3405bb0aaf016ec00cc05bb0a65016ec29cc05bb0ba7016ec01640d8d02d785a980b5e01e202d7814080b5e036e02d781a080b5e0b4602d782ce80b5e15fa02d7800780b5e139e02d7843980b5e0e7a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2dd804680b76178a02dd826680b760b2602dd82ca80b76063202dd84fc80b760b0202dd859c80b760ba602dd82c780b7607c202dd81e980b7609f602dd81e480b7605ee02dd827280b7607ea02dd828f80b760b7e02dd829180b7604d202dd829e80b7616b202dd82e080b76178202dd811180b760b2202dd809380b7601de02dd808f80b760696) (ReplayFast.packedGroup 1 0x2dd85b180b76068202dd82d180b760b3a02dd857e80b76001e02dd84e780b7610e602dd839e80b7616ea02dd801580b760116))))
def a2 : List (Nat × Nat) := [(4,0x188825c12c06803301820ac04e026412206e036013404200e), (120,0xc440df067030417c0b704f0270074021), (213,0x31103841be0dc068030417c0bb05b827404201f), (214,0x3701a00cd06082ec1600a004e824411e084), (219,0xc440df06703341820be05b8278074021), (278,0x1e20dc06682c0140099048823c118084), (316,0xfe07083641ac0c105f02dc164099), (320,0xc440df06e83381820be05b8278074021), (330,0x9704001a00c105f02e016e0b2058028013c09d04881b806000e), (363,0xc440df067030417c0ba05b8278074021), (366,0x622070037c1b80ce066030417c0bc05d82dc13c021)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x870075c022c01d7008d0075c2f1401d704cd0075c164c01d705950075c0c9c01d703190075c29a401d70b390075c091c01d7024f0075c094c01d709eb0075c0eb401d703b10075c1f8401d70a650075c0edc01d705ab0075c0a3401d701050075c204401d70ba90075c03ac01e303090078c2afc01e3018b0078c062401e3019f0078c0eac01e303a90078c14f401e30ae10078c28e4168d00eb85a9803ae167200eb818c803ae16ea00eb85e2803ae099a00eb82ca803ae051a00eb8073803ae13d600eb82d5803ae07e200eb82c9803ae064e00eb8007803ae139e00eb8373803ae011a00eb84fc803ae0b0200eb8534803ae13ea00eb833e803ae150200eb8556803ae052600eb82b5803ae075200eb81a7803ae017200eb844e803ae02c206aa8073c11b401cf01af0073c19f4155900ad85b1802b616c200ad85a9802b60b4600ad82ce802b615fa00ad8007802b6139e00ad8018802b610e600ad839e802b616ea00ad8015802b6011600ad8046802b6178a00ad8266802b60b2600ad82ca802b6063200ad84fc802b60b0200ad859c802b601fa00ad8078802b601e600ad8286802b6044200ad80568039e067200e781468039e05b200e781638039e050a00e781458039e0b1a00e782c78039e07c200e781e98039e076200e781348039e138e00e781de8039e0e7200e781fa8039e0b7e00e782918039e047e00e7811d8039e07ce00e785ac8039e07ca00e785e08039e0f3a00e780938039e02c200e7808f8039e0d5200e78073803ae01d6011180a08290a015b0b630056c2d84015b0b530056c168c015b059d0056c2bf4015b000f0056c273c015b00f30056c1434015b02210056c1cf4015b0b750056c00ac015b008b0056c2f14015b04cd0056c164c015b05950056c0c9c015b03190056c27e4015b05810056c2ce4015b00f70056c1634015b058f0056c0f84015b03d30056c0ec4015b07390056c0fd4015b05bf0056c148c015b0b590056c02b4022302690088c0b3c02230bc30088c0564022301610088c2f0402230a4f0088c2abc02230a650088c1b1c022306c10088c0c7c02230bd10088c0444047b023d0140c2d1c0503019b0325402b616c200ad84fc802b60b0200ad8007802b6139e00ad8015802b607a600ad8291802b60b1a00ad839c802b60b4600ad82ce802b615fa00ad8286802b60e7a00ad85e2802b6099a00ad82c9802b6047e00ad811d802b607ca00ad85a3802b601f200ad811e802b6079200ad85e0802b6015e00ad805680022047b0b61011ec27e4047b0581011ec148c047b000f011ec273c047b002b011ec1634047b0739011ec168c047b059d011ec2bf4047b073d011ec2dd4047b0085011ec021c047b008b011ec2f14047b04cd011ec164c047b0595011ec0c9c047b0319011ec2ce4047b0a4f011ec2abc047b0a65011ec04ac047b065d011ec19ec047b018b011ec0624047b057f011ec0ef4047b053d011ec14a4047b00330535404ae16a6012b84fc804ae0b02012b859c804ae0616012b80ca804ae0afa012b8024804ae0d8e012b802c81b0a01ef0221007bc168c01ef059d007bc2bf401ef000f007bc273c01ef073d007bc2dd401ef0029007bc2f1401ef04cd007bc164c01ef0595007bc0c9c01ef0319007bc2ce401ef0307007bc181c01ef060f007bc09a401ef0525007bc28cc01ef046f007bc11d401ef067d007bc197401ef0aad007bc1c3c01ef0449007bc08ec01ef06e70333403ce0b4600f382ce803ce15fa00f38007803ce139e00f3839e803ce16ea00f38015803ce178a00f38266803ce0b2a00f38193803ce063200f3859c803ce01e600f781d8803de060e00f78146803de0c0e00f78243806aa01e70b630079c2d8401e70b530079c168c01e7059d0079c2bf401e7000f0079c273c01e7073d0079c2dd401e7002b0079c022c01e7008d0079c2f1401e704cd0079c164c01e705950079c0c6401e709f90079c160401e70b390079c08f401e700f70079c0ce401e7028d0079c0b6401e702c70079c0a1401e7028b0079c163401e7058f0079c0f8401e703d30079c09a401e709c70079c0f2401e703bd0079c1ce401e703f50079c16fc01e705230079c088c01e7021f0079c0f9c01e70b590079c2f0401e703e30079c14f401e701270079c058401e708970079c14c401e706ab0079c128401e704a30079c03cc0257013102de403de16c600f785b0803de047a00f782d1803de0b3a00f7857e803de001e00f784e7803de0e7a00f785ba803de005600f78045803de011a00f785e2803de099a00f782c9803de0b2a00f78193803de063200f784fc803de0b0200f7859c803de035600f782c6803de0b1e00f781f0803de07a600f7839c803de07ea00f782df803de0a4600f785ac803de025600f780d6803de09f600f781e4803de178200f78093803de02c200f785e1803de04d200f78111803de043e00f781f1803de0a7a00f78077803de023e00f781a5803de01f600f7807b80a06168e028181f280a06032e0281832580a060c120281817980a061066028184e481812035b01ad0527404ae047a012b82d1804ae0b3a012b857e804ae001e012b84e7804ae0e7a012b85ba804ae0056012b8042804ae0116012b8046804ae178a012b8266804ae0b26012b82ca804ae0632012b84fc804ae0b02012b859c804ae067e012b8242804ae08f6012b8558804ae0c66012b832e804ae0cf6012b8532804ae0612012b8556804ae0afe012b822d804ae0cd6012b81a9804ae036e012b8134804ae0606012b817e804ae1786012b81f1804ae07ca012b80b4804ae025606c880dbc2d4c036f022300dbc087c036f03e300dbc14f4036f003b00dbc1b04036f0057052c406ae08c601ab8183806ae0c0e01ab8385806ae04d201ab8242806ae043e01ab832e806ae0cf605d08078c168c01e3059d0078c2bf401e3000f0078c273c01e308730078c1cf401e30bc50078c133401e305950078c06dc01e302810078c03c4035702d700d5c08f4035702dd00d5c0a340355) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5810014c29a400530b390014c00a40077039b001dc2bd400770395001dc0e7c00770523001dc16ac0077024d001dc09240077028d001dc02f4007703f1001dc27c4007703a7001dc299400770341001dc00ec01d709f50075c19f401d70aad0075c111c01d706150075c151401d7028f0075c0a4c01d703a30075c162c01d703970075c04cc01d700b90075c227401d701610355400ee16a6003b857a800ee0b56003b81f8800ee13f2003b82c0800ee14d2003b859c800ee0316003b80c4800ee0306003b81cb800ee0a7a003b82bf800ee0172003b801d803ae179e06c08014c003c005309cf0014c0974005305a30014c167400530afd0014c21cc0053073d0014c2dd40053002b0014c00a401d7) (ReplayFast.packedGroup 2 0x530b530014c003c005309cf0014c02b40053025d0014c097c005305a30014c167400530afd0014c00c4005308730014c1cf400530b750014c00ac005300850014c021c0053008b0014c023400530bc50014c1334005305930014c1654005303190014c27e40053))))
def a3 : List (Nat × Nat) := [(20,0x188819c0c104c80e806c021), (86,0x188819c0c105f00e806c021), (115,0x6802dc1600a004c825c122084), (123,0xc440e106f03401820be05b826404201f), (149,0x188819a09104681b80d803c01800bc05a00e), (213,0x1e20e106f03401820be05e02dc1680b00500274122084), (214,0x7883701a00cd06082ec1680b00500274122084), (219,0xc440e006082e416e07103701800820300178038010007)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2182ab800860d820021838e8008607fe04fc800fc2d4c003f0b75000fc118c003f0bc5000fc15b4003f000f000fc273c003f0085000fc022c003f008d000fc1334003f0593000fc1654003f0327000fc0c64003f09f9000fc1604003f0b39000fc0c1c003f028d000fc0124003f09c3000fc136c003f033f000fc121c003f0485000fc0a64003f029b000fc2ac4003f0633000fc1974003f067b000fc2994003f0799000fc0c24003f0aad000fc15fc003f045b000fc02b4003f00eb000fc03c4003f025d000fc021c003f070b000fc183c003f05d1000fc1264003f0665000fc0c6c003f01cb000fc1b04003f05f1000fc01f4003f014b000fc2d1c003f086d000fc011c003f0717000fc1044003f0415000fc1b6c003f06d9000fc0084003f001f0079c0f6401e703cd0079c1c7c0781008785a98021e0632008785e28021e099a008782ca8021e0b26008781468021e16ea008785588021e14ca008780568021e0c660087859c8021e0cf6008785568021e08b6008784fc8021e0b02008782bf8021e0cba008781848021e0f32008784e18021e067e008781838021e09b6008782b68021e001e008784e78021e010a00878043803ce011600f38046803ce068200f3824f803ce0cca00f3818d803ce0d8200f3802b803ce00fa00f38057803ce029600f380ac803ce136e00f382df803ce01e600fd82e8803f6039600fd82f8803f6168e00fd8436803f6008e00fd838b803f6082200fd820a803f60db600fd836c803f6003e00fd81ec803f6079a00fd838f80f0201e703090079c164c01e705950079c1ba401e7018d0079c14f401e70a590079c1b7c01e705390079c0f5c01e7011505d1403c6051a00f184e1803c6090a00f1833d803c60cba00f18558803c6053200f18243803c6060e00f1826d803c608c600f180d5803c604d200f1824d803c6092e00f1824f803c6043e00f1830b803c60ba200f182ee803c6094200f1814f803c60ade06728075c0a3401d702530075c142c035500ad8183802b6069a00ad83a2802b604a608928024c2f14009304cd0024c16540093028d0024c0c1c00930b750024c118c009305930024c0c9c009303190024c2ce40093085b0024c142c009300ad0024c012401d7034d0075c1d1401d70a650075c2b1c01d70aaf0075c1bbc01d701910556402b6060e00ad8146802b6109a00ad8308802b608c600ad8186802b60f3200ad850f802b60c6600ad8127802b60bae00ad8241802b6044602688024c2d4c009304630024c2f14009304cd0024c1654009303070024c2ce4009303270024c0a340093085b0024c142c009303410024c2134009303190024c218c009303170024c003c009309cf0024c02140093008b0024c0234009305930024c0124015b00590056c0564015b00ad0075c0f6c01d705890075c1aa401d7004b0075c051401d706050075c091407b100ad818b802b6009200ad8057802b600b200ad8231802b6178a00ad8266802b60b2a00ad8183802b6167200ad8193802b6051a00ad842d802b60a1600ad85ba802b6061e00ad8007802b6139e00ad8042802b6011600ad82c9802b6063200ad84fc802b60b0200ad8056803ae14e200eb85cb803ae0a3e00eb82bf803ae07e600eb833d803ae0a6a00eb81f88012a015b0b530056c0124015b01590056c0164015b03190056c2f14015b04cd0056c1654015b03070056c0a34015b084d0056c1844015b04630056c2ce4015b03270056c216c015b03410056c218c015b085d0056c2dd4015b056d0056c003c015b09cf0056c0214015b008b0056c0234015b05930056c29a4015b06a90056c1aac015b01450056c0d3c015b00ad0075c0fc401d7004b0075c181401d706330075c237c01d702630075c130c0cc5004b84fc8012e0b02004b859c8012e0616004b80cb8012e0322004b80cc8012e168e004b82be8012e165a004b807d8012e009606c28056c2d4c015b01590056c1aac015b05950056c0c1c015b05930056c14d4015b058b0056c2f3c015b03f30056c04cc015b051f0056c1c94015b07270056c0a44015b02450056c27b4015b02b505bc401260632004985e280126099a004982ca80126060e0049814680126109a004983088012610c6004985ba8012608c6004982b680126001e004984e7801260116004982c980126064e0049859c80126009200ad814a802b604c600ad8111802b60c0a00ad82eb802b6032e00ad850f802b616aa0b468024c003c009309cf0024c2f14009304cd0024c164c009303190024c096c0093024f0024c181400930a650024c065c009309b105a3400a616a600298007800a6139e00298045800a6011a002985e2800a6099a002982c9800a60b2a0029818c800a60b46002982ce800a615fa002984fc800a60b0200298534800a6167200298018800a610e60029839e800a6005600298056800a604be0029812d800a60052004982868012601e20049812380126049e004981298012613d6004981d6801260762004983f08012614ca004981db801260b560049814680126020a004984088012601d6004981f88012610c600498426801260c0a004980cb801260322004980cc80126168e004982be80126075600498024803ce016a00f385e781b1a01e30b530078c168c01e3059d0078c2bf401e3000f0078c273c01e300310078c21cc01e300290078c143401e300ad0078c096c01e3025f0078c1cf401e30b750078c00ac01e300850078c021c01e3008b0078c023401e30bc50078c133401e305930078c165401e303270078c0c6401e309f90078c160401e30a690078c2ce401e30a210078c0e6c01e30af50078c0e5401e3039f0078c148c01e305ab0078c093401e302490078c0a3401e300bd0078c0fc401e309f10078c0e9c01e30a650078c0d0401e3003b0078c03ac01e3085d0078c213401e306030078c06b401e3031f0078c0e6401e306c70078c02d4179d00eb85a9803ae0b5600eb81f8803ae051a00eb84e1803ae144e00eb814c816b200770859001dc11ec1385) (ReplayFast.packedGroup 3 0xb530042c16ac010b03f10042c21a4010b05350042c0fcc010b051f0042c1704010b058d0042c280c010b0a650042c081c010b08ab0042c01f4010b0ad30042c09f4010b0a3f0042c2b9c010b0a4f0042c18cc010b059f0042c166c010b05ad0042c0c2c010b0b950042c011c010b00fb0042c01640d85007d81f8801f60a6a007d82c6801f614ca007d82c4801f60eae007d8390801f6179e007d806e820a2009304cd0024c164c009304690024c119c009302070024c2b4c0093027d0024c28fc00930ae70024c293c00930a1f0024c197c0093053d0024c2d1c009303c90024c0ef400930309051c4008616a600218532800860aba0021800e800860292002183548008602a6002180ac8008602b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d825e800f6137e003d81af800f6065a003d82bc800f6064a003d829a800f607e6003d828f800f612d6003d8538800f606b6003d821e800f609c6003d8434800f60b7e003d8190800f60482003d80cb800f60eca003d833b800f60cf6003d801e8021e1416008785568021e02b20087822d8021e0d72008783258021e009a0087843c82ae2010b) (ReplayFast.packedGroup 0 0x3d85a9800f611ee003d845a800f610fa))))
def a4 : List (Nat × Nat) := [(15,0xc440e1067030416e09d04880ec04201f), (16,0x155015c08003f81b80bc05b01e00ec06001f), (20,0xc440ce06080e806c021), (29,0x3c41c20df0608274136091), (30,0x358974434a0f1068030415a0a004e82440dc05e01d80c405e00e), (36,0xc440f1070033c1820a004e824410006e03000e006a030), (37,0xd38622096027412208d03880f0076030), (62,0xd3a554070033815c08003f81c40dc05e01d80cc06000e), (66,0x32f97e8ba255407883801820b4057028012208403f81c40dc05e01d80cc06000e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd00a4c03cc02930b2d00a4c147c029303f100a4c0fcc0a690115819c80456118e011584488045606b60115821e80456097a0115837880456066e01158186804560f5a011583f1804560a46011583d280456116a0115829a80456110e011582c080456015a011582c680456016605168088c2acc022303390088c22d4022303190088c2694022304bd0088c0d6c0223043d0088c13e4022308c70088c2244022303370088c03f40223094b0088c2aac02230111008ac1e14022b0523008ac02dc022b057502c04044616a6011181ad8044606b20111801b8044612d60111819b80446067201118463804461122011183bd80446087a0111825e804460de20111839a804460b7e011182938044602220115805b80456011a0115857b804560776011581e18045615f6011581f8804560a6a01158466804560f76011581f98045602a60115848e804560a3e01158355804560e4e0115815d8045605f20115817180456077e0115815080456026205b88088c2d4c0223035b0088c0d64022300370088c25ac022303370088c1dec022307350088c16fc0223043d0088c26fc022304cd0088c12f4022303dd0088c1634022303e70088c2ecc0223094d0088c054c022305a70088c1f34022305a10088c166415f50105819b8041612d6010584628255201fb04ed007ec15c401fb04bd007ec0d6c01fb043d007ec0ce401fb08b5007ec13e401fb0319007ec231c01fb0891007ec1bc401fb0337007ec2acc01fb0ad9007ec03f4020b09a10082c0ae4020b019b0082c18d4020b099d0082c194c020b085f0424403f6067200fd805b803f6016600fd83f380dc201e70b530079c2acc01e7035b0079c10f401e708870079c269401e703390079c22d401e7096b0079c29c401e708c70079c224401e704bd0079c1bc401e700dd0079c03ac01e700f10079c14fc01e706310079c18bc01e705b30079c061c01e7047f0079c2ab401e7057f0079c076401e700110079c192c01e706af0079c0aec01e701530079c24140e4d00f1821e803c608fa00f180d0803c6032600f180f1803c60c5e00f18556803c60c8200f18239803c6089e05588075c0d6c01d7043d0075c221c01d708b50075c231c01d704bd0075c1bc401d70aab0075c2b3401d7018d0075c248401d706310075c11cc01d7047d031740376116a00dd84638037606b600dd821e80376097a00dd837880376015a00dd855580376128e00dd80c6818c2011b096b0046c1cd4011b04cd0046c12f4011b05990046c21f4011b05a10046c169c011b05ab0046c0fc4011b05350046c0fcc011b051f0046c2454011b008d0067c25ac019f0a710067c0d6c019f043d0067c05e4165100c7821e8031e15a600c781878031e015a00c7855d8031e128a0ada8046c0ce4011b04bd0046c1664011b04cd0046c1684011b05a70046c0d6c011b043d0046c23dc011b06f10046c0d0c011b00b70046c02cc011b05870046c16b4011b00870046c0234018f05030063c159c018f00a30063c02b4018f054f0063c251c018f018d0318402b6033600ad815c802b60a7e00ad8318802b60c5e00ad80c3802b608fe00ad8240802b6155a00ad8325802b608c206368051c0d6c0147043d0051c0c3401470aaf04aa40236097a008d82cc80236099a008d82d0802360b4e008d8059802360b5a008d805b802360b0e008d819c8023606b6008d821e8023611ee008d8378802360a4e008d845a802360fb6008d8051802361292008d8186802360a12008d82a78023612aa008d80cb802360572008d82b3802360cf6008d812080236155a008d822d8192a010f04bd0043c1664010f04cd0043c1684010f05a70043c02cc010f05ad0043c02dc010f05870043c0ce4010f035b0043c10f4010f08f70043c1bc4010f05270043c0d0c010f03190043c2a0c010f08b50043c028c010f09490043c1424010f054f0043c0904010f01970043c0ae4010f067b0043c192c010f045b0556400f609ba003d825e800f60b32003d8266800f60b42003d82d3800f60b56003d82c4800f60b4a003d82ce800f615fa003d847b800f60a6a003d81f9800f60a3e003d818b800f612c6003d83db800f60d3e003d8352800f60fc6003d83c7800f6134a003d817c800f60e4a003d8066800f6018e003d826f800f6019e07b08015c2d84005705350015c0c94005705930015c12f4005704cd0015c16940057059d0015c2bf4005707350015c16fc0057035b0015c10f40057096b0015c235c005707770015c0c5c005703190015c00ac007b054b001ec0094007b0027001ec2a84007b0bc5001ec159c007b0afb001ec137c007b05a7001ec23dc007b087d001ec1604007b05ab001ec25c4007b0943001ec1624007b0523001ec022c007b07db001ec2994007b003d0043c1424010f00a30043c021c011900a382c98028e11ee00a383bb8028e016e00a380598028e0b0e00a382d68028e031600a384a48028e0cba00a380cd8153a011b0b530046c148c011b05350046c0fcc011b08e90046c1afc011b08290046c058c011b06a90046c1aac011b01470046c10bc1485008b82d58022e0b12008b825e8022e099a008b82d28022e0b3a008b857e8022e09be008b82c08022e0e6a008b819c8022e050a008b81458022e0b5a008b82c38022e010e008b84f382772010f0b530043c0394010f01610043c20a4010f06a90043c209c0d55003d82d5800f611ee003d84a1800f60b12003d843e800f6064a003d81f8800f60a6a003d81f9800f60a3e003d84b5800f614e2003d825e800f6099a003d82d2800f606b6003d821e800f606b2003d801e8021e0b36008782a78021e008e008780278021e010e008b80c88022e0332008b82be8022e0b5a008b800d8022e0146008b82e181c02010f0b530043c16ac010f03f10043c14d4010f03f30043c147c010f096b0043c29c4010f035b0043c10f4010f065d0043c19ec010f018d0043c15fc010f05870043c02dc010f04e10043c0394010f01610043c20a4010f06a90043c209c0d55) (ReplayFast.packedGroup 3 0xaf900adc0bf402b7030300adc066c02b70baf00adc197402b7067b00adc054c02b7018b00adc15fc02b706af00adc00440b6500cd85b08033616a600cd81ad80336087a00cd825e803360a0600cd840780336067200cd846380336011a00cd857d80336016600cd808a8033612d600cd819b80336112200cd83bd803360de200cd84df803360a6a00cd83b98033607e200cd84a08033601ae00cd80a9803360b5600cd857c80336060600cd82d380336057200cd80cd803360f3e00cd832e80336161a00cd85de80336031600cd819f8033607da00cd82d980336019a06a080a4c165c0293058100a4c0d6c0293043d00a4c12f40293080f00a4c1bc40293033900a4c1e2c02930aaf00a4c140c0293))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15b85388056e019e015b80828056e0ace015b80ad8060e12be018383dd8060e02a60183848e8060e0d52018383938060e06a60183815b8060e05fa018381218060e178e018384ff8147202b70b5300adc203c02b700cf00adc165c02b7058100adc0ce402b708c700adc224402b7035b00adc10f402b704bd00adc1bc402b703f100adc250402b7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x15b82cb8056e0b02015b83958056e0166015b808a8056e12d6015b819b8056e1122015b83bd8056e06b6015b821e8056e097a015b83788056e0a4e015b84df8056e06be) (ReplayFast.packedGroup 0 0x56e16a6015b84be8056e101e015b819c8056e118e015b80468056e15f6))))))
def a5 : List (Nat × Nat) := [(21,0xd620e003f81c00dc06101d80c404201f), (30,0x1ac4ba257f0d285801e20ce04882000dc06102f014004001f), (67,0x5d10d283c413c091030814409e021), (69,0xd6265f0d283c41a20ce04f024410007f03701900c205e01d807003000e), (70,0x5d10d283c41c809e04881840a204f), (81,0x34a0fe068024411e080037013c082020), (86,0xf1070034019a0c906002c015a0a104f024411c084), (99,0x3c41dc0e9070034019e0c906002d01600ad052828413c091), (102,0xddc1a507203241820ad04882000dc061028813c05e020), (103,0x1d0434a0f10720244102061), (110,0x34a0f107203801a00cd064830012208e), (117,0x34a0f107203401920c005782b012208e), (120,0x3b81c00d006603241800b005782b414a0a104f024411c08d), (121,0x7412d3155034a0f107203241800af048823810006e02f014404000e), (126,0x34a0f1072032015e0ad04882380a204f), (130,0x6941e20e406802b8122080037013c082020), (136,0x6941e20e406402bc12208e04001b80a204f), (138,0x1a507883901920ad048814409e00f), (164,0xb4c1a507203801920af04882000dc05e028813004000e), (173,0x3a086941c80c905702b4140091030814409e020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43d008ac12f4022b030f008ac0c1c022b0ba5008ac25cc022b0b0f008ac2374022b0183008ac0844022b01a1008ac2aac022b0b93008ac1424022b055b008ac0624022b070f032e402ce16a600b384df802ce06be00b3825e802ce101e00b38103802ce177e00b38448802ce022a00b382d3802ce101200b383ed802ce14ca00b380ad802ce12fa00b38059806b6128601ad84b7806b613f201ad82c0806b60f3e01ad8534806b609c601ad81ad806b6087a01ad81ac806b60a6a01ad84a8806b607e601ad82c6806b600aa01ad8183806b6174a01ad84b9806b6120201ad80c1806b6034201ad8555806b6168e01ad85c9806b6009e01ad8284806b60312054080d0c0d6c034304ed00d0c090c034301e504cb4060e040e018384b98060e0ade018381838060e06b60183821e8060e097a018383af8060e15ae018385128060e155601838120814220167080f0059c169c016708090059c250c0167096f0059c1e7c01670a690059c0c3c016709810059c26fc0167096b0059c0234016703f10059c14d4016709510059c0fcc016701530059c147c016701830059c282c14e1008d805980236016e008d857b80236011a0b2c80c1c2d4c0307080f00c1c169c0307080900c1c147c030700cf00c1c25ac03070a7100c1c250c0307096f00c1c27e40307058100c1c1e7c03070a6900c1c0c3c0307098100c1c081c0307035b00c1c10f4030709bf00c1c2c3c0307094100c1c2544030707bb00c1c1e8c0307015300c1c24740307090100c1c1aa4030706ab00c1c1c9c0307097700c1c0d4c03070a0d00c1c2d1c0307076700c1c0adc03070243028e4056e16a6015b84078056e022a015b82d38056e1012015b84a18056e12de015b83ed8056e14ca015b84fc8056e0b02015b83cf8056e14d2015b84df8056e06be015b825e8056e040e015b85df8056e1122015b82718056e0a4e015b81ad8056e087a015b84b58056e0e6a015b81ed8056e1396015b84bc8056e07a6015b829a8056e12a2015b84b88056e07e6015b806b8056e00aa015b80a98056e171e015b848e8056e1202015b83548056e0d56015b85058056e07b2015b81a98056e161e015b84bb8056e141a015b85a38056e0ece015b815b8056e0486051c808ac0c3c022b0981008ac203c022b0207008ac149c022b035b008ac10f4022b04bd008ac16ac022b03f1008ac14d4022b011500adc162402b7094300adc2b4c02b704a700adc12a402b70a1f00adc293c02b702df00adc161c02b7054300adc0c1c02b700bf02c64045612d6011582d58045607e20115829a8045607e60115828f8045614e20115818780456130201158407804560a4e0115819b80456152e0115808a8056e0166015b82d68056e011a015b805b8161a011b080f0046c12f4011b035b0046c023402b70949055540456116a011582d58045607e20115829a80456040e011582718045606b60115821e80456097a011582c680456060e011585d28045612e608c08066c2d84019b0b530066c203c019b03390066c13b4019b008d0066c0334022b0149008ac22d4022b097d008ac2994022b011500adc25ac02b7033700adc231c02b7089100adc1dec02b7035b00adc10f402b704bd00adc1bc402b709bf00adc159c02b7010500adc056c030703e700c1c29c4030708fd00c1c2ba40307051f00c1c253c0307050900c1c0fcc0307005500c1c0c540307019700c1c14d4030706af00c1c19ec030703f100c1c0044030705ab02d34056e0ace015b82768056e101e015b82938056e0666015b80b98056e02da015b80ad8060e0a7a018381be8060e06f2018382d38060e056e0a8c80adc2d4c02b7056700adc203c02b7033900adc22d402b70a6500adc25ac02b708c700adc224402b7077b00adc0d6c02b7043d00adc12f402b706f100adc149c02b709bf00adc017c02b7094f00adc1f9402b7005500adc2ba402b706af00adc142402b7031500adc065c02b7067b00adc004402b705a700adc16ac02b703f100adc254402b703df00adc0adc1515001181ad80046087a001182668004613f200118457800460b0200118008815fa02930b5300a4c25f402930a6500a4c203c029308c700a4c22440293033700a4c0d6c0293043d00a4c25ac029304bd00a4c140c029304f900a4c159c029303e700a4c0de40293010500a4c017c0293017300a4c05b40fc900cd85b180336011a00cd840780336022a00cd82768033612d600cd819b80336067200cd846380336112200cd83bd8033606b600cd821e80336097a00cd8378803360e6a00cd82df80336099a00cd81ac80336134a00cd8443803360f1600cd85578033606ae00cd82c6803360b1e00cd81f38033606f200cd8281803360a6a00cd828f80336006a00cd81f88033610ea00cd82d5803360b4e00cd84fc803360b4200cd82c0803360b3200cd857d803ca011b080f0046c0454011b04ed0046c25ac011b03370046c0ce4011b08c70046c2244011b077b0046c0d6c011b043d0046c12f4011b06f10046c1cd4011b05bf0046c0d64011b03430046c02cc011b008d0066c2bec019b00cd00a4c26940293078b00a4c2abc0293035700a4c140c029300dd00a4c052402b70b2d00adc0f3c02b7037300adc042402b7010700adc0fc402b7003500adc290c02b703f3029a40336016600cd81ad80336087a00cd825e80336101e00cd8378803360a4e00cd819c8033612d600cd84be80336019a015b82818056e0ace015b80828056e06ae015b80bc8056e133e015b81e78056e054e015b815c80b7a019b0b610066c2d4c019b097d0066c2994019b080f0066c0ce4019b08c70066c0234019b0afb0066c02cc019b01150066c0c84019b08910066c0d6c019b043d0066c12f4019b06f10066c149c019b09bf0066c22d4019b015b0066c147c019b03f30066c14d4019b07730066c0fc4019b00550066c16ac019b0af90066c169c019b02b90066c066c019b0b1b0066c1d74019b065d0066c253c019b026d0066c159c019b02df0066c0d5c0199) (ReplayFast.packedGroup 3 0x18385dd8197202b7035b00adc10f402b704bd00adc090402b701e500adc142402b7018b032e4026e16a6009b85b08026e0ede009b81ad8026e087a009b808a8026e0fb6009b83f68026e07a6009b84be8026e12de009b82c68026e0f4a009b81868026e099a009b829a8026e07e2009b82d58026e0b4e009b85e28026e15aa009b84488026e097a009b82d08026e0b32009b857d8026e0ee6009b80a98026e1786009b85878026e0152009b85038026e0f3e009b81ee8026e09c6009b84df8026e06be009b839a8026e0b7e009b82b88026e077a009b849a8026e0136015b858d8056e0d7a015b85558056e173a015b85c88056e11ba05f4808ac1dbc022b04e3008ac26fc022b035f008ac0d6c022b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9b81e98026e0a6a009b84be8026e07e2009b82d58026e0b4e009b85e28026e0b42009b85038026e0b32009b857d8026e0ee6009b80548026e02a6009b85e18026e161e009b804d80296118600a582b780296079200a5856b80296014a018385558060e0d7a018380ad8060e0cee018382fa8060e171a018382848060e0bd2018380cb8060e1412) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9b81ad8026e087a009b83d28026e15aa009b84488026e0fda009b84b78026e061a009b83b78026e0fb6009b82718026e099a009b825e8026e0a4e009b808a8026e0b1a) (ReplayFast.packedGroup 0 0x9b85b08026e16a6))))))
def a6 : List (Nat × Nat) := [(8,0x188834a0c0043007c038017), (70,0x69c0d28390140091030814409e020), (77,0xd283c41c80d00608280122060), (89,0x35886941a00c1050024404000e), (102,0x1a507203241800ad048814409e020), (164,0x34a0e406802b81500a1048818009e020), (173,0x1a506803241820bd05802b4140091)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97d0021c1dbc0087035f0021c12f400870bbf0021c22440087096f0021c1e940087030d0021c25ac008703f10021c14d4008703f30021c147c00870a710021c138c008707350021c16fc0087035b0021c10f4008703590021c2c3c0087022f0021c08d4008701830021c0c84008707650021c010c032f019700cfc1c94033f0acb00cfc062c033f02b902d64065e16a60197809a8065e0d56019780b38065e02c2019783b4823a203170b5300c5c1dbc0317035b00c5c10f403170b0f00c5c25ac0317051f00c5c29c4031704e300c5c26fc0317035f00c5c1cd4031705bf00c5c12f403170bcd00c5c2b2c03170ab900c5c21e40317014100c5c0284031706a900c5c05840d75018383b78060e09c6018382fa8060e0eee018381ad8060e087a018384df8060e097a018385558060e0456018381148060e03a6018380ea8060e0ece018382848060e0cba018381708060e05be018380cc8060e090a0183825b8060e0bfe062680adc25ac02b7053500adc0fcc02b7051f00adc29c402b7017500adc25841355008784488021e0a960087857d8021e0b12008783ab8021e010e0776808bc0c3c022f080f008bc2604022f0943008bc0ce4022f07db008bc231401650115826680456061e0115804d804560b1a0115819c804560a6a011584c08045607e2011585e2804560b5605a68052c1dbc014b035b0052c10f4014b096b0052c1334014b05270052c203c014b08210052c2f14014b03570052c169c014b0b0f0052c16ac014b09570052c0fc4014b08170052c14d4014b017502c64026e0ede009b82718026e137e009b84b58026e099a009b804d802960eee00a5840780296178a00a582d3802960b5600a581f8802960a6a00a581f9802960b1a00a5828f802960b5e00a5853880296014a01158276804561042011581ab8045611e6011585cf8045604b20b9a8052c2d4c014b009b0052c1ddc014b07ed0052c1334014b080f0052c2f14014b05a70052c16ac014b05890052c0294022b0587008ac02e4022b0571008ac25ac022b03f1008ac14d4022b03f3008ac147c022b0a71008ac1634022b07db008ac200c022b096f008ac1dbc022b07a5008ac138c022b035b008ac10f4022b09bf008ac12f4022b0aab008ac0454022f0189008bc067c022f0441008bc074c022f0509008bc2ab4022f045d008bc045c02b7015b00c1c17d40307035700c1c0bfc0307030500c1c20740307081f00c1c1c940307016500c1c03b40239015b85a98056e0eee015b83f68056e099a015b84078056e178a015b82d38056e0b56015b82c48056e0b0e015b805c8056e12d6015b81f88056e0a6a015b81f98056e0a3e015b85388056e12de015b83b78056e137e015b84ba8056e048a015b81ab8056e060a015b840e8056e103e015b83928056e02ca015b807680472022f0299031c4045616a60115825e8045606b60115855580456063a0115804d804560eee011583f680456099a0115840780456178a011582d3804560b56011582c480456014a011582c3804560172011582b88045612d6011581f8804560a6a011581f9804560a3e01158538804560b1a011583ed804561006011584b7804560f4a01158186804560ede0115827180456137e011581af804560e6a011582df80456087a0115833e804560cba011585568045608920115822380456022a011780cc8045e0a12011781148045e0c2a011782a28045e0c32011782928045e0ece011783928045e0c76011781a48045e02de011782528045e068e0117808b8056e05fe015b83cb8056e0bea015b85b58056e045e015b82fe8056e0b52015b81a58056e023a015b80938056e02ca015b83548056e0d56015b80a38056e12a6015b838181d8a022f0b53008bc25ac022f04cd008bc203c022f0bc5008bc169c022f05ab008bc0fc4022f0535008bc0fcc022f051f008bc29c4022f0777008bc1c94022f016f008bc26fc022f081f008bc179c022f0161008bc1944022f0335035d4045616a6011583d28045606b60115821e804560ede0115833e80456155a01158224804560cba0115818580456097a01158555804560136011583bb804560fda0115826680456101e011585e2804560b4e011582d5804560b1201158052804560b0e0115805c8045612d6011581f8804560a6a011581f9804560a3e01158538804560b1a011583ed804561006011584b78045615aa0115818680456137e011583158045608c60115824180456022a0117830c8045e06560117810f8045e0456011782c28045e0e4a0117809a8045e02de011780768045e0d56011785008045e02ca0116808ac2d4c022b096b008ac1334022b080f008ac2f14022b05a7008ac16ac022b03f1008ac14d4022b03f3008ac147c022b0a71008ac1ddc022b04e3008ac26fc022b035b008ac0d24022b01d5008ac17d4022b0357008ac0bfc022b0305008ac2074022b081f008ac0594023900a585a98029612d600a5826680296013600a5840780296178a00a582d3802960b5600a581f8802960a6a00a581f9802960a3e00a58538802960b1a00a583f6802960b1200a583ed80296100600a583bb8029612de00a583b7802960f4a00a581ad80296087a00a584df80296097a00a5819980296014a0115855580456031a0115833e804560cba011585568045606160115822580456088e011580ad804560ade011582d6804560c56011582ac8045615860115805a804560906011581488045606920115808a8060e06ae0183817f8060e103a0183840f8060e02ca011c80adc0d6c02b7043d00adc12f402b7030f00adc2af402b7019900adc075402b706f3028440456031a01158199804560ede011582718045606b60115821e80456097a01158187804561622011582fa804560ade011580ea82b0a014b096b0052c1334014b009b0052c203c014b0bc50052c169c014b05ab0052c0fc4014b05350052c0fcc014b051f0052c29c4014b058d0052c1ddc014b076f0052c138c014b04ed0052c056c014b08210052c0d5c173d) (ReplayFast.packedGroup 4 0x3070b5300c1c14d4030703f300c1c147c030700cf00c1c250c0307096f00c1c1cd4030705bf00c1c25ac03070a7100c1c21f40307087500c1c010c0307076f00c1c138c030709bf00c1c0d7c0307035b00c1c10f403070b0f00c1c08bc030705f500c1c0cb40307080700c1c045c030704bd00c1c1334030705a500c1c167403070afd00c1c00940307002700c1c137c0307058100c1c148c0307008700c1c1aa4030706ab00c1c1ef40307013500c1c04e40307072500c1c1ec40307022b00c1c062c0a99008780b18021e02c2008784148227200870b530021c25ac00870a710021c26fc008702fd0021c0c0c008707270021c207c008707250021c0344008701630021c032c0d45002b82d5800ae07e2002b808b800ae12d6002b829a800ae07e6002b828f800ae14e2002b808a800ae0ede002b825e800ae099a002b82d2800ae0b3a002b857e800ae137e002b81af800ae0e6a002b82df800ae0fb6002b83d2800ae0fda002b85df800ae14ca002b8186800ae12de002b82c4800ae1122002b84be800ae0a96002b8012800ae004e002b857d800ae09be002b843e800ae0b02002b8043800ae02b6002b83bb800ae019e002b84d5800ae0056004382d48010e100e004380218060e177a018380b18060e02c201838414823a2008709bf0021c12fc008707770021c21f4008707db0021c16ac008707ed0021c16240087))
def a7 : List (Nat × Nat) := [(21,0x65f31186941c80e00680304140091), (33,0x3a086942020f106082000dc06102f014009a049), (67,0x1ac4aa817f04001b80c205e028013c09200e), (77,0x6941c80d00608280122060), (82,0xd283901c00c10540280122071), (138,0x6941c80e00608280122060), (139,0x1ac434a0e40608280122020), (173,0x358974434a07103701840bc05002780bc038018), (193,0x358988cba21a507883901820bb05002440c2050027813409201f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7781ec801de03120077817c801de0b660077803b81c92011b0b530046c12f4011b04cd0046c1684011b05990046c2bec011b0bc50046c159c011b09bf0046c2c14011b06d30046c1fdc011b075d0046c01fc1399002b85b0800ae16a6002b8045800ae0a6a002b82c6800ae099a002b85e2800ae101e002b81f9800ae0a3e002b8067800ae12d6002b8538800ae004e002b84d9800ae097a002b82d0800ae0b32002b857d800ae0f3e002b8534800ae0e6a002b82df800ae0056008d843a80236011a00a5814280296051600a584458029602c608e28045c2d8401170b530045c25ac011704cd0045c2f140117080f0045c009c011709b30045c12f4011705a10045c166401170afb0045c0d6c0117043d0045c1bc40117079f0045c29a4011700250045c26fc0117035f0045c2bbc0117002b0045c0ce4011709a90045c0a140117028b0045c0c8c011709a50045c2abc01170ab30045c2b64011703570045c1efc011708910045c1ff4011709650045c239401170bb5049a400ae16c6002b85b0800ae16a6002b8266800ae178a002b8407800ae004e002b825e800ae0b42002b82cc800ae15f6002b81ad800ae087a002b8378800ae13f2002b82c0800ae0f3e002b8012800ae0ace002b84b5800ae0fb6002b8388800ae118e002b8462800ae14ca002b84d3800ae12fa002b8051800ae1122002b81ab800ae1332002b8046800ae0b1a002b82c7800ae0ee6002b802a82402004f035b0013c10f4004f0ad30013c09f411690025826680096061e0025808a80096004a002782d38009e178a002784078009e13020027808b8009e1286002781f88009e011a0aee8012c1334004b05ab0012c0fc4004b01170012c2f14004b05ab0012c0fc4004b01170012c25ac004b05350012c0fcc004b051f0012c29c4004b01150012c138c004b04bd0012c1334004b05a50012c1674004b0afd0012c26fc004b035f0012c00ac004b03390012c022c004b07770012c0294004b01750012c0c74004b00f50012c1624004b0bb10012c2744004b08b30012c09dc004b07f30012c1d94004b0a650012c2244004b05ad0012c0174004b00fb0012c2064004b00250013c009c0307011900c1c137c0307012300c1c160412b500f585a9803d6022a00f58015803d6011600f583bb803d6014a00f58276803d6063a00f584b5803d60b5600f581f8803d60a6a00f581f9803d60a3e00f58538803d602ea00f5819c803d60ede00f58271803d606b600f5821e803d606b200f58069803d6020200f580c1803d604fe00f580c6803d60b5a00f580c5803d6112200f584ab803d615aa00f58587803d60f2a00f58324803d614ca00f58185803d6130e00f58262803d615d600f580cb803d60f7200f5843e803d601ea019d821480676006e019d80928067602ca019d857d806760d32019d81c5806760d52019d83e281aaa032f0b5300cbc2154032f077700cbc25ac032f03f100cbc14d4032f03f300cbc147c032f0a7100cbc0404032f033700cbc05d4032f073500cbc16fc032f04cd00cbc0d64032f019d00cbc002c032f000d00cbc2784032f09df00cbc193c032f041700cbc20c4032d019d85a9806760eee019d84b58067607e2019d829a8067607e6019d828f8067614e2019d80808067601a6019d819b8067602ea019d8271806760e6a019d82df80676097a019d8266806760b4a019d848580676032e019d82cd806760716019d857d806760b16019d82cb806760b02019d83b08067601ca019d80b0806760d52019d8355806760f8a019d820f81a8a032f077700cbc01741211018b83bb8062e12d6018b81f88062e0a6a018b81f98062e0a3e018b85388062e0202018b808a8062e01a6018b819b8062e014a018b82768062e063a018b80ba8062e022e018b83b78062e137e018b81af8062e0e6a018b82df8062e06b6018b821e8062e097a018b818b8062e1036018b80128062e004e018b84098062e02b6018b843e8062e0eca018b85328062e1216018b82af8062e155e018b84b68062e0b9e018b843b8062e0c92018b83448062e161e018b82bc8062e0b0a018b80c58065e0b72019780e28065e0d06019782608065e04c2019781158065e04520197811b8065e0bd6019782848065e090a070480c5c2d4c0317013700c5c10b4031706ab00c5c05840d7d0183808a8060e0056018380458060e0eee018384b58060e0b56018381f88060e0a6a018381f98060e0a3e018385388060e0202018380698060e066e018380528060e09da0183818e8060e02ea0183819c8060e022e018383b78060e09c6018384df8060e06be0183839a8060e0b7e018381ad8060e087a0183825e8060e0c7e018380ce8060e0306018b84488062e1026018b840d8062e004a018b80138062e10fa018b83b28062e1216018b80ad8062e0abe018b85328062e1612018b82e782c9a0307077700c1c02940307076f00c1c138c030709bf00c1c0d7c0307035b00c1c10f40307096b00c1c12f40307095700c1c2b540307068100c1c2c3c0307064900c1c2ab40307018900c1c075c030701d300c1c14240307065500c1c06d40307024500c1c1314030706fb00c1c17ac030707ef00c1c06cc0307021700c1c17540c19008b819c8022e0b56008b81f88022e022e008b84b58022e0a6a008b81f98022e0a3e008b85388022e07ea008b83b78022e0e6a008b82df8022e06b6008b821e8022e1286008b80678022e050a008b81458022e12de008b82c48022e0b5a008b82c38022e01160183857d8060e0a96018385788060e12ae018385878060e170200428045c0a2c011705870045c0a14011705ad0045c16ac011709430045c16240117096f0045c0fc4011705350045c0fcc0117051f0045c033c011703390045c045c0117096b0045c29c40117076f0045c26fc0117035f0045c1cd4011705bf0045c0d6c0117043d0045c12f40117087d0045c21d4011700430045c2c3c011705cf0045c255c011707e30045c2244011700250045c009c011701830045c022c0b51) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb610052c2d4c014b002b0052c022c014b05350052c1634014b04cd0052c2f14014b080f0052c0fcc014b051f0052c033c014b096b0052c009c014b09b30052c12f4014b05a10052c1664014b0afb0052c0d6c014b043d0052c1bc4014b00250052c26fc014b035f0052c0d64014b03390052c26a4014b02850052c0a2c014b09a50052c2abc014b0ab30052c2b64014b0b2d0052c238c014b02d30052c0b34014b00df0052c053c014b008d0052c029401eb0b47007ac1fc401eb003f007ac1b4401eb032f007ac03d4022b0af5008ac158c022b02130494403d616c200f58407803d6135200f584d2803d6059a00f5825e803d606b600f5821e803d6155e00f5856c803d6156600f58145803d6050a00f5819c803d612d600f584d9803d60de200f584df803d606be00f58194803d6124e00f582f0803d607b200f5811a803d6046200f5817c824aa014b0b530052c1334014b0bc50052c203c014b00cf0052c12f4014b035b0052c10f4014b0aaf0052c2b64014b008d0052c26fc014b035f0052c1efc014b0ab30052c2694014b096b0052c29c4014b00270052c1684014b05990052c2bec014b06f10052c159c014b03590052c0c84014b00530052c0144014b0aab0052c1b44014b00770052c0ca4014b05e10052c1dac014b02350052c08c4014b01c30052c072c014b01c50052c2ab4014b06490052c2a9c014b04570338401de0656007781af801de15ea007784e6801de041e007783e1801de0c32) (ReplayFast.packedGroup 0 0x14b))))
def a8 : List (Nat × Nat) := [(18,0x34a0e40700304140091), (19,0x34a0f1072033c140091), (21,0x34e188834a0e4070028012204f), (59,0x1d04cbc5a60d985f02020f1074033817e0b0054824410007f036018409c04d02080e406c02d), (69,0x3581a70c441a50720380140091), (70,0x65e31106942800c005f82bc100030), (82,0x69c32f188834a0e40700344140091)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd70016c1e7c005b0a690016c2cb4005b02cd0016c09f4005b01a30016c2acc005b06f10016c26fc005b035d0016c1cd4005b05bf0016c0d64005b09510016c239c005b09030016c00b4005f0b470017c1fc4005f099d0017c00fc005f01e10017c1b44005f09eb0017c01ec005f00790017c246c005f06a70017c1ab4005f042303d8400b616c2002d85a9800b612d6002d8538800b606b6002d821e800b6097a002d8012800b60a06002d8015800b60b56002d82d3800b60632002d84d2800b606ae002d8407800b6155e002d856c800b6099a002d82d0800b60b32002d857d800b60aca002d8448800b611ae002d8142800b60516002d819c800b611c6002d806f800b6011a002d80b1800b6029e002d8071800b601ae002d8596800b6059a002d8169800b604fa002d80d2800b61566002d8378800b60ace002d84df800b606ba002d81ac800b60642002d8029800b600a2002d8027800b61556002d8368800b60656002d803b800b600d6002d830c800b600de002d8034800b60d4e002d80f4800b6038a002d84fb800b60d5a002d81a9800b6154e002d8204800b60ce2002d819a81a7200570b610015c2d4c005700250015c0c640057080f0015c09f40057028b0015c0a14005703390015c2694005703570015c2acc005703230015c25ac005704bd0015c0d6c0057043d0015c1594005708910015c235c005707350015c16fc005703f10015c1624005705350015c0fcc0057058d0015c147c005708e50015c29c4005705230015c2794005705810015c165c005709f90015c2bec005705a70015c21f400570a530015c21d400570163044540096137e002581af8009606b60025821e80096097a00258012800ae0ace002b8015800b60b4e002d82d5800b607e2002d829a800b60b1a002d8052800b60e5e002d856a800b601ea002d8016800be121a002f84d6800be0f7e0ad88016c2d4c005b03390016c1dd4005b0afb0016c21f4005b035b0016c10f4005b0ad50016c25ac005b05a70016c16ac005b03f10016c14d4005b03f30016c147c005b0a710016c05e4005b09bf0016c0d7c005b07350016c16fc005b04bd0016c1334005b05a50016c1ddc005b07910016c20b4005b086b0016c167c005b07650016c00b4005f01f70017c1efc005f07b30017c244c005f002f0069c2c2401a705ad0069c03ec01a701190069c04a401a708290418400be16a6002f80fb800be12d6002f82d3800be0b56002f81f8800be0a6a002f81f9800be105a002f83bb800be0a3e002f8538800be0e6a002f82df800be06b6002f821e800be030a002f80e5800be155a002f8260800be03be002f80ee800be0b76002f83cd800be0b52002f80a3800be0232002f80b281aa2005b07750016c2bec005b087d0016c25ac005b03f10016c14d4005b03f30016c20b4005b07770016c0ce4005b002f0016c00b401a70a650069c26b401a700d3008ac09dc0b1100f58015803d60b4e00f582d5803d607e200f5829a803d60b1a00f58012803d60ace00f58052803d60eea00f5857d803d606b600f5821e803d60e5e00f5856a803d6005e00f58016803d612d600f581f9803d60a3e00f58538803d602f200f5825e803d6099a00f582d2803d60e6a00f583ed803d60e2200f58463803d614ca00f58192803d60eee00f58415803d610d600f5849f803d60b3e00f583b2803d603fa00f582b0803d6061600f58069803d60b1200f58509803d60f6600f5808a803d60b5a00f5807d803d6023200f58092803d6099e00f5849b803d2022b07b3008ac1444022b035b008ac10f4022b0a13008ac2b54022b0561008ac12f4022b0711008ac0724022b018f008ac231c022b07db008ac26fc022b035f008ac25ac022b07d5008ac0654022b0199008ac15c4022b0aad008ac1424022b01a9008ac19bc022b0647008ac08cc022b0845008ac12cc022b0273008ac212c022b0669008ac12dc0ca100f585a9803d60ace00f58397803d60b5600f581f8803d60a6a00f582c6803d6005a00f58017803d60eea00f5857d803d614ca00f583bb803d6105600f58069803d60b1200f58288803d612d600f581f9803d60a3e00f58538803d602f200f584df803d606be00f5839a803d60b7e00f581ad803d6087a00f5825e803d60b5a00f584c3803d60d1200f5807d803d60d0a00f5808c803d6120e00f5832c803d611ba00f580b2803d6046a00f58442803d60d5600f58393803d6027200f58382803d60b1600f58242820ea01a7096b0069c14d401a703f30069c147c01a70a710069c034c02b500a58015802960b4e00a582d58029607e200a5829a802960b1a00a58012802960ace00a584b58029607e600a5828f8029614e200a580bc80296101e00a58013802960b1200a58052803d60fb600f584be8022a014b0b610052c2d4c014b002b0052c169c014b05ab0052c203c014b00270052c1624014b096b0052c26cc014b03f10052c14d4014b058d0052c0094014b05670052c0fcc014b051f0052c29c4014b01790052c26fc014b035f0052c1cd4014b05bf0052c0d6c014b043d0052c12f4014b03390052c26a4014b02850052c0a2c014b0a530052c0c8c014b0aaf0052c2acc014b0ad90052c0394014b01630052c1efc014b08910052c2394014b05230052c2794014b05810052c239c014b05970052c21f415f5002b8052800ae0b56002a8052c1334014b0bc50052c203c014b00270052c27e4014b05810052c1e7c014b0a690052c0094014b05670052c26fc014b035f0052c0d6c014b043d0052c25ac014b07350052c12f4014b05890052c0fc4014b05350052c0fcc014b058d0052c147c014b09150052c033c014b008b0052c0ce4014b09a90052c2d6c014b0aaf0052c2b64014b07bf04394022e101e008b83ed8041200570b610015c25ac005704cd0015c2f140057080f0015c009c005709b30015c1e7c005700250015c159c0057008b0015c14d4005703f30015c16340057051f0015c29c4005700cf0015c00ac014b00a5007ac1f6c11a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2f83c2800be0b1e002f81f3800be07a6002f84b2800be10ea0ba28016c0094005b002f0016c14d4005b002d0027c147c07e5002f85a9800be0632002f8407800be04fa002f8145800be050a002f819c800be134a002f81ab800be1566002f8191800be097a002f81ad800be087a002f82b2800be1122002f8577800be0ffa08e48016c2d84005b0b530016c25ac005b0a710016c0d6c005b043d0016c12f4005b00250016c140c005b002b0016c16ac005b05a70016c0c64005b09a50016c0d5c005b080f0016c2abc005b0ad90016c1334005b05a10016c1664005b0afb0016c1594005b08910016c235c005b02850016c0a2c005b03390016c238c005b00df0016c0234005b01630016c0394005b) (ReplayFast.packedGroup 2 0xae16c6002b85b0800ae16a6002b8012800ae0632002b84d2800ae06ae002b84b5800ae097a002b81ad800ae087a002b82b2800ae1122002b846b800ae101e002b839a800ae0b7e002b8266800ae0672002b8142800ae04fa002b8015800b60b56002d82d3800b60f3e002d82d0800b60b32002d857d800b6005a))))
def a9 : List (Nat × Nat) := [(18,0x1a50720380140091), (21,0x34a0e4070034415e091), (69,0x34a0e40680280122080037013c082020)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b9001fc00ac007f0ab3001fc1bc4007f0527001fc1cd4007f0359001fc0d54007f02f9001fc0aec007f0767001fc1c94007f02e3001fc032c007f0349001fc14ec007f04fd001fc1014007f06ad001fc01a4007f0321001fc13b4007f075d001fc18f4007f003f0020c010400d703470035c1b5c00d7068b0035c1ac400d704230035c1a5400d7012f0326401a616c20069825e801a606b60069821e801a6004a006982b2801a6112200698017801a6006a006981e8801a6137e006984b5801a611ae0069818c801a61396006984d2801a6009e00698028801a6099a006982c4801a60b56006982d3801a60b42006982cc801a615f60069801e801a601ae006984a8801a60ae6006982c0801a6101e00698293801a6005600698559801a60de20069815d801a605c6006981a4801a601c2006981dc801a60a6a006981f9801a60a3e0069817c801a60e4a00698065801a60a760069827e801a60806006982bf801a60872006982b8801a606ae00698557801a615b200698555801a600d6006980eb801a60c620069823e818aa007b03d1001ec272c007b0357001ec203c007b07ff001ec2004007b03d9001ec0be407ad003585b0800d616a6003582b8800d600a200358027800d6005e00358015800d6004a0035818c800d6134a003581ab800d6097a00358407800d606b60035821e800d6155e0035856c800d61566003584b5800d60aca00358448800d611ae00358378800d606b20035803c800d6007a00358276800d600d20035803d800d60b4e0035848c800d601ca003580b1800d6013a0035843e800d6006a00a5857d802960ef20968804ec2d4c013b096b004ec14d4013b03f3004ec147c013b0a71004ec1cd4013b05bf004ec2454013b08e7004ec279412f5007b829a801ee07e6007b84b5801ee0e6a007b84fc801ee14d2007b83cf801ee0b02007b848a82d6a00f30b61003cc2d4c00f3096b003cc224400f308d7003cc133400f304bd003cc0fc400f307fd003cc16ac00f30af7003cc1eac00f305a7003cc29a400f3079f003cc168400f30599003cc2bec00f30965003cc01dc00f303f3003cc259c00f300d703b9401de16a6007784b5801de0e6a0077828f801de122a0077840a829c2007b0b61001ec2d4c007b04bd001ec0d6c007b0aab001ec0144007b004f001ec00bc007b002b001ec0094007b0319001ec2694007b0357001ec25ac007b043d001ec1594007b0891001ec235c007b080f001ec1bc4007b0735001ec16fc007b0535001ec0fcc007b051f001ec29c4007b0077001ec01e4007b0581001ec1374007b0597001ec2bec007b087d001ec21d4007b088b001ec058c0079007985a9801e612d60079829a801e607e60079828f801e614e2007981ab801e6101e0079839a801e60b7e007981ad801e6087a007984df801e6097a00798291801e612f600798084801e6020e0079848a801e60e060079843e801e607160079857d801e6145e0079806b801e60ffe00798400801e60e4e0079817c81c9200ef035b003bc10f400ef04bd003bc27e400ef0b1304bf40146009e00518012801460632005184d28014606ae005181ad80146087a0051855780146101e0051839a801460b7e005184b580146097a00518028801de00ee0079805b801e602220079807e801e615ee007981c2801e6078600798084801e6020e007981f8801e60e06007981f9814d200ef0b61003bc014400ef0571003bc013c00ef002f003bc00ac00ef0025003bc0c6400ef09a5003bc0d5c00ef04bd003bc203c00ef035b003bc10f400ef0aaf003bc2b6400ef0ab3003bc25ac00ef0565003bc224400ef08d7003bc1bc400ef0503003bc162400ef0573003bc0ee400ef05ab003bc160400ef00bf003bc027400ef03c5003bc01a400ef0aab003bc01ac00ef02cb003bc0aec00ef0acf003bc17b400ef0923003bc071400ef022503b5401ae063a006b825e801ae099a006b82d3801ae0b42006b82cc801ae15f6006b81ad801ae087a006b8557801ae0632006b8407801ae0a4e006b8281801ae0ace006b82b2801ae1122006b8171801ae039a006b80eb801ae0c82006b8318801ae03c2006b848b801ae08aa006b8185801ae08fa006b84f5801ae0efa006b819f801ae0afa006b82db801ae0036006b82e381a8200d3035b0034c10f400d30aaf0034c0ae400d3019b0034c267400d306530034c18d400d3085f04244014616c20051802780146005e0051801580146004a0051818c80146134a005181ab80146097a005184078014606b60051821e80146155e0051856c801461566005184b5801460aca005184488014611ae00518378801460a06005182b380146099a0051806e8014601d6005180788014609da00518066801460c620051829f8014606ea005182c480146078a0051818480146030e00518317801460b560051805380146155a0051818a801460b4e005180ec80146115e0051800880146133a005180398014605960051848f80146067a005182e281a82009f0b610027c2d8c009f002f0027c0094009f03190027c2694009f03570027c0d6c009f043d0027c2abc009f096b0027c12f4009f05650027c2244009f08d70027c203c009f05030027c1cd4009f05bf0027c1334009f058d0027c163c009f03e70027c14d4009f051f0027c0fc4009f05ab0027c169c009f09f90027c1e7c009f05a10027c1604009f05990027c2bec009f07850027c0f4c009f002d0027c21d4009f00f30088400be0056002f8012800be0632002f8407800be1566002f81ad800be087a002f8557800be134a002f825e800be0de2002f8293800be0a06002f84b5800be163a002f843f800be11fe002f82b8800be09da002f8467800be05c6002f8156800be0bda002f831e800be11a2002f8441800be03ca08808016c2d84005b0b630016c2d4c005b058d0016c14d4005b03f10016c16ac005b05a70016c1e7c005b096b0016c0f9c005b058f0016c0f74005b08d70016c1cd4005b05bf0016c1e14005b03d30016c21d40f19) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb53001ac0144006b004f001ac00bc006b002b001ac0094006b0319001ac2694006b0357001ac12f4006b080f001ac0d6c006b043d001ac2abc006b0ad9001ac2acc006b096b001ac1594006b0891001ac235c006b06f1001ac149c006b0503001ac159c006b0735001ac16fc006b09bf001ac1334006b0035001fc1624007f09cb001fc15cc007f03d1001fc0f6c007f03b9001fc16ac007f0535001fc1604007f05a7001fc0fcc007f079f001fc1684007f0599001fc2bec007f003d001fc035c007f00df001fc0384007f00e3001fc053c007f0951001fc0234007f003f0020c17b4008303d90020c0ab4008302e30020c0d2c008300410029c0e2400a700530034c1ed400d306d10034c1ec400d3032b0034c031400d309230034c2b3c00d305b90034c0f1400d309030034c034400d3042b04064010606b60041821e80106155e0041819180106061e004182768010603ce0041838d801060c620041823881742007f0b61001fc2d4c007f035b001fc10f4007f04bd001fc0094007f0503001fc00bc007f0035001fc1624007f05ab001fc169c007f0319001fc2694007f0357001fc203c007f0aaf001fc2b64007f0565001fc2244007f096b001fc235c007f004f001fc0144007f04cd001fc1684007f0599001fc2bec007f003d001fc037c007f008d001fc0f44007f09bf001fc272c007f00d7001fc2544007f00e1001fc04fc007f0535001fc0fcc007f051f001fc1e7c007f0573001fc1604007f) (ReplayFast.packedGroup 0 0x1ac2d84006b))))
def a10 : List (Nat × Nat) := [(22,0x1a5072038019c080030014004001f), (23,0x34a0e4070033c15e091), (26,0x34a0e4070032015e091), (30,0xb4c16008083380c205e028013804001f), (39,0x34a0e407002bc122060), (40,0x34a0e407002bc122051), (59,0x38186942fc14e07202000c805e02a014009e00e), (60,0x35806941c80e0067032013c080030814009e020), (78,0x6b10d285f829c0e406702000c805e028013c04001f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b81a1800ae097a002b81ad800ae087a002b827c800ae0136002b82b3800ae0fb6002b8013800ae118a002b8463800ae1122002b800a800ae02da002b81ab800ae12d6002b83bd800ae0de2002b8293800ae137e002b8015800be0b12002f84e5800be07a2002f81ec800be0b56002f829a800be12a2002f8560800be0b4e002f81f9800be00aa002f81a6800fa005700130015c0d0c005704bd0015c0d6c0057043d0015c13e40057009b0015c159c005707db0015c009c005708c50015c231c005708910015c00540057016d0015c05cc005703570015c25ac0057077b0015c22d4005706f10015c2994005709bf0015c25f40057002b0017c0fc4005f05350017c0fcc005f051f0017c1c9c005f07250017c00bc0083094f0020c00d4008309510020c02a40083003f0020c169c008300410027c0aa4009f02a70027c15c4009f08050027c2c6c1555004181ad80106087a00418293801061582004184b58010605be0041815780106056a00418316801060ade0041838682012007f0b53001fc2994007f09f9001fc1e7c007f09a7001fc16041201003585a9800d60e6a003582df800d606b60035821e800d6097a0035826e800d60ec6003582c0800d600b6088e8017c2d4c005f035b0017c10f4005f04bd0017c1bc4005f05270017c2b04005f00130017c13e4005f07db0017c25f4005f096b0017c009c005f08c70017c2244005f077b0017c2314005f09bf0017c0154005f09510017c1374005f05810017c2574005f002f001ac2aac006b02a9001ac0b7c006b02af001ac0ad4006b062d001ac15bc006b03c7001ac1c34006b00b101dd400be097a002f81ad800be087a002f8009800be09f2002f845a800be0de2002f81a1800be0136002f8066800be0ae2002f81dd800be1636002f805880f1a00570b530015c2d84005704bd0015c0d6c0057043d0015c004c005704f90015c1f6c0057097d0015c0d0c0057009b0015c159c005700270015c2314005708c70015c2244005700150015c05b4005701730015c0d5c0057096b0015c1dec005708b50015c1bc400570a650015c1334005705ab0015c169c00570a690015c1684005709a70015c1664005709990015c2bec005700250015c0154005700af0015c1dc4005703f30015c147c005707270015c1c940057002b0017c0aa4005f02a70017c2aac005f05710017c2c6c1269002b81ad800ae087a002b8293800ae1582002b82d5800ae0b4e002b8534800ae12fa002b84b5800ae05be002b8157800ae056a002b8316800ae0ade002b8386824d2004b0b530012c27e4004b05810012c12f4004b04cd0012c1684004b09bf0012c253c004b0ba10012c1b1c004b075d0012c0ca4004b004704654005616c2001585a98005612d6001583bd8005614ca001584df80056099a0015825e8005614e2001581ed800560a3e001584be8005607e60015829a8005607e2001582d5800560b4e001585e2800560b42001584ca800560b32001584a78005615f60015802a81dca00270b610009c0d6c0027043d0009c25ac002704bd0009c0094002703190009c1594002705030009c203c002708910009c159c002708d70009c004c002b0a65000ac26a4002b00150015c0d3400570ab70015c23140057002b0017c0d5c005f002f001ac033c006b0179001ac147c006b03db001ac23f4006b03f3001ac0c74006b005f001ac14d4006b0aab001ac2664006b03f1001ac0334006b00b7057b400be16c6002f85a9800be004a002f818c800be101e002f800a800be156e002f8015800be06ae002f8009800be06b6002f821e800be097a002f8281800be1352002f8462800be069a002f8532800be0de2002f8293800be0ace002f839a800be0b7e002f84b5800be06b2002f81ee800be0b1a002f82c7800be07ce002f81e9800be0a6a002f828f800be02e6002f84d1800be0292002f81f8800be0e4a002f8276800be0b56002f8154800be071a002f82d3800be05be002f801b800be00b6002f84fc800be055e002f815a800be0b02002f82dd800be0ade002f81e4800be1202002f8050800be015e0930800ac0094002b0319000ac0d6c002b043d000ac12f4002b0503000ac203c002b0013000ac26a4002b06f1000ac149c002b0567000ac25ac002b00150017c00ac005f03570017c2c8c005f0ac10017c268c07cd002b85b0800ae004a002b818c800ae06b6002b821e800ae097a002b8281800ae101e002b8009800ae1352002b84b5800ae0aca002b8448800ae11ae002b82b3800ae0056002f82c4800be07b6002f8469800be0b56002f82d381e7a005700250015c0c640057035b0015c10f4005704bd0015c140c0057080f0015c004c005709a90015c159c0057097d008240056004a0015818c8005606b60015821e80056097a0015828180056101e0015800980056135200158378800560a4e001582b28005612d6001584c98005615a60015858e8005611fe0015827680056119e0015817180056018e00158156800560bda001584688005608fe001580f2800560c5e00158238818c200270b610009c25ac002704bd0009c0d6c0027043d0009c0094002705650009c2244002708d70009c0c640027080f0009c1bc4002705030009c159c002704cd0009c16940027059d0009c2bf4002709a50009c2abc00270ab30009c2b64002703570009c00ac0027002f0009c013c002700510009c00d4002700dd0009c03ac002700f10009c13b4002706310009c14fc002703090009c061c0027062f0009c2ab4002704770009c0764002706750009c158c0027099d0009c2494002703350009c20f4002702cb0009c247c0027033d0009c1a7c002700150009c1604002709f90009c16d4002705850009c01bc0027001302e24005616a6001580728005601ae001584488005606b60015821e800560afe0015800a800fe0a46003f8357800fe080206e2800ac2244002b096b000ac272c002b03d1000ac0f6c002b039b000ac266c002b058b000ac0054007f0139001fc0ff40b91) (ReplayFast.packedGroup 4 0x2b825e800ae06b6002b821e800ae0026002b827c800ae0fb6002b81a1800ae0136002b82b3800ae004e002b8462800ae118e002b8448800ae002a002b84b5800ae0ef6002b8378800ae0a4e002b8532800ae099a002b82d2800ae0b3a002b857e800ae0e6a002b82df800ae06ae002b80b9800ae02da002b8015800be0ad2002f85dc800be0e5a002f8044800be0b02002f82d3800be10fa002f82d5800be07e2002f82c4800be0a6a002f84be800be07e6002f84ad800be0a3e002f8057800be0e4e002f8392800be1582002f8017801061556004181548010605be0041815780106056a00418316801060b76004182b7801060b5a00418386801060142004182c380106016206ba8017c0d6c005f043d0017c12f4005f06f10017c0d5c005f05270017c004c005f03430017c13e4005f009b0017c159c005f07db0017c009c005f08c50017c231c005f08910017c0054005f016d0017c1334005f002b0017c2ee4005f05a70017c16ac005f03f10017c14d4005f03f30017c147c005f07270017c2b04005f05a50017c1674005f0afd0017c15a4005f05810017c0224005f072d0017c2994005f05890017c25f4005f095b0017c02bc005f087d0017c25ac005f077b0017c22d4005f07350017c16fc005f02b70017c0b7c005f0a890017c12b4005f05710017c161c005f05b90017c2c6c005f00990017c16b4005f00b1035f400ae0026))
def a11 : List (Nat × Nat) := [(9,0xd283901c0091), (10,0xd2839019c0ae03f010403e00e), (18,0x311069425c0e4037014409e04101800bc03e00e), (21,0x34a0f10720340122081), (26,0x7030d284b80dc05502080bc05000e), (31,0x703311069425c0e405701b808200e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ab0006c0fc4001b05350006c0fcc001b03f50006c2294001b051f0006c29c4001b01770006c21ac001b07df05804002e0082000b81aa8002e0026000b81a18002e097a000b81ad8002e087a000b827c8002e0136000b82b38002e099a000b80138002e101e000b85dc8002e0b4e000b82d58002e0b12000b83bb8002e12d6000b83ed8002e14ca000b81f88002e0a6a000b81f98002e07ea000b84528002e0a3e000b85388002e02ee000b84358002e0efe000b839a8002e0b7e000b81ac8002e0fc6000b800580036001a00518299801461602005182898014613c2005182c0801460e66005183278014609ba005183a880146009e0051805c80146016a005182c3801460fbe05ac8027c2d4c009f03f10027c14d4009f03f30027c1ddc009f083103a6401060026004181a180106097a004181ad80106087a0041827c801060136004182b380106099a0041801380106101e004185dc801060b4e004182d5801060b12004183bb8010612d6004183ed8010614ca004181f8801060a6a004181f98010607ea00418452801060a3e004185388010602ee00418435801060e6a004182e0801060efe004182d880106009e00418408801060056004180ac8010602ca004180208014600a2005383f18014e0a26005384548014e0e6207588028c2d4c00a307770028c25ac00a304cd0028c203c00a30bb90028c169c00a305ab0028c0fc400a305350028c0fcc00a3051f0028c29c400a301770028c0fd400a308a50028c1b1c00a306c10028c24f400a307c70028c1d9400a3074f0028c144c0e59004f84b58013e0a3e004f85388013e02ee004f81fa8013e114a004f820c8013e0836004f826e8013e0ec6004f82c08013e0106004f807c8013e0a66004f836c8013e029600348020c2d4c008300130020c0d0c008304bd0020c0d6c0083043d0020c13e40083009b0020c25ac008300270020c17bc008302970020c0d44008307350020c159c008304cd0020c203c00830bb90020c169c008305ab0020c0fc4008305350020c0fcc0083051f0020c1704008305b10020c26fc008307ef0020c1624008307770020c1f6c00830a650020c0fd4008308a50020c29c4008301770020c21ac0083077f0020c0564008301690020c0594008300410027c1b1c009f06c10027c24f4009f07c70027c1d94009f00b90027c02d4009f072d0027c161c009f05ad0027c1f7c160100418532801060e6a004182668010606b2004183f180106001600418006801060a26004184f08010613c600418309801060c9e0041834680106067e004180418010601f206d88015c2d4c0057096b0015c169c005705ab0015c0fc4005705350015c0fcc0057051f0015c29c4005707350015c16fc005709bf0015c1aa4005706ab0015c0514005701410015c201c0057013705214009e097a002781ad8009e087a002780098009e09f2002783ed8009e14ca002784b58009e0e6a00278013800ae0056004184be801060b12004184e5801060b560041829a801060b4e004181f9801060f3e08d48015c2d4c0057002b0020c12f40083035b0020c10f4008300130020c13e4008307db0020c0d0c0083009b0020c159c008300270020c2314008308c70020c2244008300150020c25ac0083077b0020c2994008304cd0020c16940083059d0020c2bf4008309bf0020c013c008305a70020c16ac008303f10020c1624008305350020c022c008303f30020c15a40083072d0020c16040083087d0020c22340083095b0020c0564008300410028c0bec00a30301047640106009e004182d380106097a004181ad80106087a004180098010609f20041802880106008207328028c2d4c00a304bd0028c0d6c00a300510029c15c400a7043d0029c004c00a704f90029c1bc400a708b50029c009c00a708c70029c1f6c00a708c50029c013c00a705a70029c224400a703430029c026c00a705670029c133400a705a50029c167400a70afd0029c00ac00a705ab0029c162400a7008b0029c15a400a705810029c1cb400a703f10029c14d400a703f30029c299400a7088d0029c256c00a700af0029c00bc00a70b1b0029c2aac00a7096b0029c1dec00a700150029c056400a706ab0029c0d3c00a7087d0029c26fc00a707ef0029c23b400a707370029c0aa400a7093b0029c125c0bf5005185a98014612d60051825e8014606b60051821e8014600260051827c80146004e00518463801461122005183bd801460056005183ed8014606860051804d801460ace0051846280146002a00518266801460b4a005182ce8014615fa00518027801460b4e005182d5801460b1200518045801460ad2005182c0801460e5a005181f8801460a6a005181f98014614ca005184468014612b6005180ac801460d56005181a78014610fa005184df801460e1600518020801460fde0051847680146054e00518148817ea009f002b0027c12f4009f035b0027c10f4009f00130027c13e4009f07db0027c0d0c009f009b0027c159c009f00270027c2314009f08c70027c2244009f00150027c25ac009f077b0027c22d4009f04cd0027c2f14009f079f0027c028c11a50041801580106097a004181ad80106087a004180098010609f200418013801060de2004182938010606860041804d801060ace004182d5801060b1200418045801060082004f85448013e009e0051815b82aaa009f035b0027c10f4009f04bd0027c1bc4009f00130027c13e4009f09490027c15bc15ad0041825e8010606b60041821e8010600260041827c801060fb60041801380106118a00418463801061122004181a1801060136004182b380106099a004182d2801060b3a0041857e801060056004182d5801060b1200418045801060ad2004182c0801060e5a004181f8801060a6a004181f98010614ca004184468010612b600418057801060ae20041801780106117e00418372820fa005f05870017c16ac005f05890017c0fc4005f096b0017c2244005f077b0017c16b4005f08050017c02c413cd) (ReplayFast.packedGroup 3 0xd821e8003609f2000d804d800360ace000d84b580036099a000d8407800361772000d82d3800360b56000d81f8800360a6a000d81f9800360a3e000d85388003602ee000d83eb800360e22000d82d2800360b3a000d857e800360172000d805a800360b0e000d82d680036001a0051844880146104a005183a4801460ac2005180e880146039e005182c080146032a005180cc801460afa00518556801460a1a005181fb801460de60051814980146089a08708006c004c001b03430006c12f4001b035b0006c10f4001b04f90006c026c001b05670006c1334001b00270006c203c001b0bb90006c169c001b07770006c02d4001b05ad0006c02e4001b05870006c25ac001b07db0006c2994001b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5890028c1ddc00a3096b0028c0fc400a305350028c0fcc00a3051f0028c29c400a301770028c0fd400a308a50028c1cd400a305bf0028c0d6c00a3043d0028c26fc00a304bd0028c224400a307490028c1cb400a307eb0028c160400a307650028c21ec00a3075b0028c048c0f81000d8013800360eee000d8009800360686000d825e8003606b6) (ReplayFast.packedGroup 0 0xa30b530028c133400a3080f0028c2ee400a305a70028c16ac00a3))))
def a12 : List (Nat × Nat) := [(5,0x6941c80d006702440c800f), (6,0x34a0e406802440a204f), (19,0x1a507883901a0091), (21,0x31186942fc08003e81b80c805e), (23,0xcbe5540d2853819c0cc06402780dc00e), (32,0x6941f80e40680338122064), (39,0xe8469d078039019c08003f81e40dc06402a014006002d), (40,0x34a0f006702780a004101800bc05000e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7270013c1dbc004f07cf0013c090c173d000d84b580036099a000d8009800360016000d814680036101e000d85e2800360b4e000d82d58003607e2000d829a8003607e6000d828f8003614e2000d839a8003604f6000d81fa80036125a000d8144800360b0e000d8141800360672000d825e8003606b6000d821e8003609f2000d84df8003606be000d80068009e0ace002783b78009e1042002784b78009e004e003782e7800de12ae003783f1800de006e00418093801060f92004180178010609ba0580801bc2d4c006f000d001bc159c006f0013001bc12f4006f035b001bc10f4006f04f9001bc002c006f0339001bc0a34006f0283001bc0a24006f04cd001bc203c006f0bc5001bc169c006f0587001bc1cd4006f027b001bc25ac006f05ab001bc0fc4006f0535001bc0fcc006f03f5001bc24b4006f076f001bc2084006f096f001bc009c006f0957001bc2244006f09bf001bc0d7c006f05cf001bc2994006f04ed001bc21ac006f051f001bc29c4006f0777001bc1ee4006f00370020c1f040083002b0020c0174008307270020c1d8c008302ff0020c23240f9d003784df800de06be00378006800de0ace0037825e800de0026003781ad800de087a0037827c800de00160037819c800de051a00378141800de051200378266800de101e003785e2800de0b4e003782c3800de0e6a0037813d800de12d6003782d5800de07e20037829a800de07e6003781fa800de125a003783b7800de1042003784b7800de004e003782e7800de12ae003783f1800de14ca00378435800de0a3e00378538800de02b2003780b0800de127a003783b181f22004f05670013c1334004f080f0013c2f14004f05a70013c16ac004f03f10013c14d4004f03f30013c147c004f07770013c1e5c004f07810013c2074004f0baf0013c1c94004f01650013c03b40239000d85a9800360e6a000d8009800360016000d813d8003612d6000d814680036099a000d840780036178a000d82d3800360b56000d81f8800360a6a000d81f98003607ea000d84968003610d6000d828f8003614e2000d82c4800360512000d8141800360672000d84df8003606be000d8271800360fae000d80068009e14ca002783b68009e1122002783a48009e0e5a002783f58009e0b02002783c88009e0fa200278291800ba001b0b530006c1cd4001b00130006c002c001b027b0006c25ac001b028d0006c1334001b080f0006c2f14001b05a70006c16ac001b03f10006c14d4001b03f30006c0fd4001b092d0006c21ac001b051f0006c29c4001b07770006c0ce4001b04bd0006c0d6c001b043d0006c13e4001b05bf0006c0184001b000d0013c1604004f04dd0013c165c004f07490013c2bec004f05130013c21f4004f07650013c20c412b1000d85a9800360026000d800580036051a000d83bb8003600c2000d839a8003604f6000d84b580036099a000d840780036178a000d82d3800360b56000d81f8800360a6a000d81f98003607ea000d84968003610d6000d828f8003614e2000d82c4800360512000d82c3800360672000d825e8003606b6000d821e8003609f2000d82998003600a2000d82898003600a6000d857d800360e56000d84da824e200170b530005c12f40017035b0005c10f4001700130005c13e4001703430005c25ac001704cd0005c0d64001707db0005c026c00170a650005c159c001700270005c1ddc0017080f0005c2ee4001705a70005c16ac001703f10005c14d4001703f30005c0fd40017051f0005c229400170a710005c05dc0017086b0005c0104001705890005c002c001b000d001bc1ee4006f087d001bc00dc00ab0127002ac059400ab0afb002ac1d8c00ab0597002ac204400ab073f002ac160400ab06a9002ac14cc12a500418013801060eee004184b580106097a004181ad80106087a004180098010609f2004183ed8010614ca004181a1801060136004182b380106099a00418407801061772004182d3801060b56004181f8801060a6a004181f98010607ea00418452801060a3e004185388010602ee00418435801060fae00418388801060efe004182d2801060b3a0041857e80106137e0041828a8010600820055844880156104a005583a4801560e5a005582b08015603a2005582c0801560eca005582ae801560eb6005580298015602460055802a8016e0a1a005b802d8017e0ae2005f82c38017e0182005f804f8017e0b5a005f808d8017e0696005f807c8017e0f36005f83938017e04de005f83288017e053a0932802dc0a4c00b707d3002dc184c00b7027102b7401560332005580c8801560ade005582d680156155a00558060801560dc205868027c2d4c009f096b0027c169c009f05ab0027c0fc4009f05350027c0fcc009f051f0027c29c4009f07cb046440106004e004183bb8010612d60041825e8010606b60041821e8010600260041827c801060fb6004185328010606860041804d801060ace0041826680106101e004185dc801060b4e004182d58010607e20041829a8010607e6004181fa80106114a00418580801060fba082e8005c009c001707770005c25ac001704bd0005c0d6c0017043d0005c004c001704f90005c1f6c00170a650005c0d0c0017009b0005c159c001704cd0005c203c00170bb90005c169c001705ab0005c0fc4001705350005c0fcc001703f50005c22940017051f0005c29c4001701770005c21ac0017077f0005c1cd4001705bf0005c1624001700410005c0d540017000b0027c0034009f00510027c144c009f07330027c1d44009f00550027c1604009f04dd0027c165c009f004f002dc1d9415f5005585a9801560b56005582c48015612d6005581f8801560a6a005581f9801560a3e00558538801560eee005581fa80156114a0055839a801560b7e005580298015615f60055839580156102200558027801560fa207608029c1ddc00a7096b0029c16ac00a703f10029c14d400a703f30029c0fd400a708a50029c1d9400a7095b0029c048c12b1) (ReplayFast.packedGroup 3 0x3f10009c14d40027035b0009c12a4002704a70009c25ac00270a930009c0b7c0027098f0009c081c0acd000d81ab8003612d6000d8404800360b4e000d82d58003607e2000d829a8003607e6000d828f8003614e2000d81ad800360956000d825480036094e000d84df8003606be000d825e8003602ee000d80ba8003602d6000d80b7800360ace000d82c6800360e4e000d83928003611e6000d8547800360dea08dc8005c0d6c0017043d0005c25ac001704cd0005c12f4001700130005c13e40017000b0006c0a34001b07770006c203c001b0bc50006c169c001b05ab0006c0fc4001b05350006c0fcc001b051f0006c29c4001b000d0013c0d5c004f01770013c05ac004f016f0013c159c004f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1381ac8004e06b6001380df8004e0952001382538004e09d6001384df8004e06be0013825e8004e06ae001380068004e0eee001380098009e051a0027813e8009e034e002783d08009e05ca002780b88009e02f2002782f28009e0e4a002782b38009e0b9e080a8009c002c0027000d0009c1ddc002703570009c2024002705a70009c16ac0027) (ReplayFast.packedGroup 1 0x1384b58004e0016001384048004e0b4e001382d58004e07e20013829a8004e07e60013828f8004e14e2))))
def a13 : List (Nat × Nat) := [(5,0x6941c8091), (6,0xd28394102071), (9,0x694122081), (39,0xc461a50bf039010007903701900a801f), (41,0xcbe5d12aa06941e00e106f028010005001800bc05000e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13857d8004e0af6001382a68004e0b56001382c08004e07e20013829a8004e07e6001381fa8004e0a3e001385388004e002600278013800de0eee00378407800de104600378412800de09760037818c800de0ace003783eb800de0aa2003783ba800de0b1a00378580800de0a26003783b6800de0fb200378532800de0cae00378408800de0b12003785b8800de0a660037819c800de0f92003785e7800de111e003783a981f42004f000b0013c23dc004f030f0013c00dc004f00410013c2644004f00510013c1cb4004f05670013c0c1c004d0051801b80146051a0051825e8014606b60051821e8014609f2005182898014600aa0b708020c00dc0083028d0020c0144008304bd0020c0d6c0083043d0020c13e4008305270020c004c008307350020c002c008308090020c169c008305ab0020c0fc4008305350020c0fcc0083051f0020c1704008304a90020c129c00830041002dc0b7c00b702e3002dc0c1c00b702fb002dc0c0400b705b1002dc1c9400b7005b002ec144c16e1005b82b38016e12d6005b84048016e0b4e005b82d58016e07e2005b829a8016e07e6005b828f8016e14e2005b82758016e06b2005b81ad8016e037e005b82a68016e11ee005b84488016e0e5a005b83e58016e1422005b802d8017602a6005d84c1801761312005d815f829920083096b0020c002c008308090020c169c008305ab0020c0fc4008305350020c0fcc0083051f0020c29c4008304eb0020c0d640083035b0020c06fc0083054d0020c23dc008302070020c159c008300550020c22440083072d0020c1f2c008100558005801561012005582d3801560b56005582758015606b2005581ad80156037e005582bd801560b02005584b58015607e20055829a8015607e60055828f8015614e2005582938015603f6005585328015600860055801b80156051a0055825e80156087a0055827c80156137e005585be8015605860a128021c2a5c0087053302c440106040e004182b38010603f60041819280106006e004181468010600a20041825e8010606b60041821e8010609f20041800980106001600418404801060b4e004182d58010607e20041829a8010607e60041828f8010600b6004184c5801060e4a0041828a8010606020736801bc2d4c006f0527001bc004c006f096b001bc002c006f0809001bc169c006f05ab001bc0fc4006f0535001bc0fcc006f051f001bc29c4006f0735001bc1704006f04eb001bc0d64006f035b001bc06fc006f057b001bc1604006f054d001bc23dc006f0afb001bc12ac006f04a9001bc129c006f0345001bc26fc006f035f001bc12f4006f030f001bc1e84006f0937001bc00dc008305670020c1dd4008309910020c0ce4008300510020c0154008300430020c010400bb0325002ec07ec00bb08ad002ec299400bb0985002ec157400bb0891002ec1ecc00bb005b002ec1c9400bb06f5002ec237400bb0a8f002ec16c400bb0723002ec05740055005b85a98016e12d6005b84048016e0b4e005b82d58016e07e2005b829a8016e07e6005b828f8016e14e2005b847b8016e15f6005b81ac8016e06b6005b80df8016e150e005b80ae8016e0d52005b83558016e0262005b809a8016e0eaa005b80a38236200ab096b002ac002c00ab0809002ac169c00ab05ab002ac0fc400ab0535002ac0fcc00ab051f002ac29c400ab04eb002ac0d6400ab035b002ac06fc00ab057b002ac160400ab0a97002ac162400ab0a95002ac148c112100518293801460016005181a680146131a005185428014603f60a648021c0c3c0087000b0021c23dc00870afb0021c13ac008703590021c0d6c008701bf0021c1e84008700370021c159c008707750021c2644008703390021c1cd40087096b0021c1534008708090021c169c008705ab0021c0fc4008709370021c004c008705350021c0fcc0087051f0021c29c40087057b0021c16040087043d0021c26fc008704bd0021c0104008703250021c07ec008702c30021c22b400870a650021c26140087055d0021c224400870565050940106061e004180058010611ee0041857d8010609d6004181ac8010606b6004180df801060f420041801b801060ace004183ba8010613220041819c801060e6a004184b5801060a9a00418404801060b4e004182d58010607e20041849b801060a4e00418009801060a6a004181f9801060a3e00418538801060af6004182c08010609520041825380106087a004184df80106097a0041817180106057e004185328010613060041845680106130a004182ae801061122004182b2801060a220b70801bc1cd4006f096b001bc002c006f04eb001bc0d64006f035b001bc06fc006f054d001bc2024006f05a7001bc16ac006f03f1001bc24dc006f07a1001bc149c006f0013001bc14d4006f03f3001bc147c006f0a71001bc1704006f057b001bc1604006f08f7001bc2bec006f04a9001bc129c006f09bf001bc0d7c006f043d001bc12f4006f0503001bc081c006f0027001bc0bf4006f0303001bc16c4006f0725001bc00dc00830bbf0020c0b8c008308910020c0d340083054b0020c2844008300b30020c054c0083055d0020c2624008302bf0532400de004e0037839a800de12d600378005800de09d6003781ac800de06b6003780df800de0a9a00378404800de0b4e003782d5800de07e20037849b800de0f4200378009800de0a6a003781f9800de0a3e00378538800de07ea003782df800de067200378142800de05160037813e800de0a86003782c3800de0b12003785488010a004f02070013c0d6c004f043d0013c12f4004f05030013c138c004f05270013c25ac004f000b0013c2024004f05a70013c16ac004f03f10013c14d4004f03f30013c147c004f0a710013c13ac004f03590013c06fc004f057b0013c1604004f04a90013c129c004f04a30013c1284004f09bf0013c0d7c004f02e50013c0b7c004f02750013c18b4004f0a970013c1624004f0aaf0013c173c004f05230013c2e0c1121) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x357001bc0b14006f02fb001bc0c04006f02f5001bc2c0c006f05b1001bc1fd4006f0725001bc2284006f0bb7001bc2044006f0895001bc05740da5002781af8009e0376002782898009e0016002782ca8009e051a002782c98009e0402002781028009e03f6002781648009e05a20027816d8009e16fa002783038009e08d60027821b8009e08760027821f8009e13ae0027854d8009e0dfe002781b38009e13b20a308009c06ec002705130009c002c002705950009c0a340027030f0009c155416e1000b85a98002e06b2000b81ad8002e097a000b839a8002e12d6000b84df8002e087a000b82df8002e06be000b80058004e0942001382518004e10120013847b8004e09d6001380df8004e0b4e) (ReplayFast.packedGroup 2 0x1bc2d4c006f000b001bc164c006f0567001bc004c006f0583001bc1324006f0063001bc0d74006f0435001bc2cbc006f05ab001bc0fc4006f0535001bc0fcc006f051f001bc1704006f052d001bc29a4006f0327001bc2f14006f035f001bc082c006f04cb001bc1654006f028d001bc0c3c006f01bb001bc1554006f0b7d001bc2d1c006f))))
def a14 : List (Nat × Nat) := [(5,0x34a091), (9,0xe105a02c013e091), (19,0x3660ea07082c413e091), (27,0x3841800b005602a013e091), (33,0x1a74aa80e506701fc0e002f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x135002dc1aac00b70167002dc058c00b704ef002dc2da40d49004780058011e0b26004782a88011e004e0047856a8011e0cbe004781848011e1676004780098011e0b2a0047850a8011e008e005b81258016e1656005b85338016e14b6005b853e8016e0472005b852a8016e04d2005b833c8016e0676005b85568016e030e005b82228016e0072005b85328016e15660624801cc2d8400730b53001cc089c007309b3001cc092c00730593001cc1d140073005b001cc05dc00730039002ec161400bb074b002ec0e7c00bb039b002ec040c00bb0521002ec27e400bb0713002ec16040a6500398113800e60b26003983c4800e60656003982ca800e60072005d802f8017600ba0069805d80f5a00730b63001cc2d4c00730227001cc163c00730379001cc0f8c0073051f001cc00e400d301350034c295c00d3015503554017600be005d8392801760a3e005d81f98017616da005c802fc2d4c00bf0135002fc1aac00bf0167002fc055400bf04ef002fc0dc400bf0039036f4017616c2005d85a9801760a6a005d83d38017607e2005d8577801760b56005d8389801760b4e005d82998017613f20580802dc2d8400b709b3002dc164c00b70595002dc0f9c00b70a71002dc0f6c00b7037f002dc0e9c00b703ed002dc0f0c00b70181002dc147c00b700bb002dc00e400b700cb002dc2db400b70a59002dc03640d3d004785b08011e0016004782ca8011e142a004782c98011e0aa2004780138011e1676004781858011e15aa0047832f8011e0026004780268011e0652004781288011e162e004785338011e14b6004784d98011e043a004785af8011e09a6004781348011e14ba0047842c8011e065e004782628011e0362004785568011e0dba0047827d8011e00ae004785328011e0e8a0047802d8011e07ce004785388011e0726004781db8011e07de004781e78011e0a3e004784368011e008e005d80688017616da005d83618017601b606a4802dc13ec00b70051002dc21b400b30b53002cc094400b30059002dc1b0c00b70047002dc16a400b703af002dc152400b703b1002dc27ac00b703ad002dc025c00b70581002dc16ac00b70533002dc1ea407e1005985a98016600b2005b80ab8016e00aa005b83558016e0636005b81a78196a00af0ab304f94014616a6005181c6801460706005181c4801460722005181c3801460202005180a2801460d52005180b482a7a009b0ad50026c197c009b03090026c2cec009b030b0026c004c009b000b0026c013400a30a670028c29bc00a30aed0028c11a400a304c50028c216400a3045304224013616c2004d85a9801360b26004d82a88013604aa004d812b8013614ca004d83a2801361366004d801b8013602ee004d802880136168e004d81c7801360716004d81b5801360702004d81c1801360b4e004d82df801360072004d8036801360b56004d81f8801360a6a004d850b8013607e6004d80ac8013602aa004d8362801360dbe004d829c80136009a005780748290a00a30b610028c164c00a302570028c095400a30a650028c1d1400a300370028c05dc00a309b30028c154400a305950028c010400a3007f0028c1ca400a303af0028c152400a309eb0028c0eb400a303950028c160400a309fd0028c16ac00a300390028c14cc00a303f10028c2f3c00a9004185b0801060b26004180bb8010604ae004184d98010604aa00418532801060e8a004180208014600a20057802a8015e0072005782c28015e0736005780558015e13f2005784d88015e0b020532802ac2d4c00ab06c5002ac1b0400ab0047002ac152400ab03ad002ac16040a65005185a98014606f60051829e8014606da005181bb8014606de005182df801460b4e00518023801460b56005181f8801460a6a0051850b8014607e6005180ab8014617160051836180146084e06ce8020c2d4c008305930020c05dc008301590020c010400a300330028c14f400a303770028c0dbc00a305a70028c285c00a303f102d5401060b0a004183a58010615ea004181ce801060736004184fc801060b56004182c08010607e20041829982f3a00670b530019c0254006700590019c015c006705930019c1654006700390019c01b4006706df0019c1a440067008f0019c043c006700330020c1b0c00830bc50020c011c0b51003785a9800de0b26003782a8800de0b2a003781c9800de06fe003781db800de074e00378023800de00fe0037801c800de00da00378362800de00ae0037802c800de0dbe0037808781b0a004f000b0013c164c004f05950013c2e14004f03630013c092c004f025102bb4004e0016001382ca8004e061e001380dd8004e0026002781038009e060e0027828d82e22002701bb0009c002c002705950009c0a34002705930009c160c0027035f0009c009c00270013001bc0804006f0205001bc07ec006f02c9001bc0b6c006f0b7d001bc2754006f0a9b01b34004e0376001382898004e0016001382ca8004e051a001381878004e0aaa00138009800de15aa00378234800de08ca00378265800de0cbe0037801b80106155a0041851180106030e004182218010606020041833780106108a00418425801060bae0612801bc004c006f0465001bc11a4006f000b001bc1654006f028d001bc0c3c006f01bb001bc1554006f0ad5001bc2cec006f0513001bc1b74006f0193001bc2eb4006f0b7b001bc0bec0c1d002780058009e0b06002781af8009e06ba002780dd8009e0a26002782ca8009e051a002781878009e0942002782518009e004e003782aa800de167600378009800de15aa00378234800de08ca00378265800de091200378105800de091a00378245800de0cbe00378537800de00820037801b8014609b20051837580146054a00518556801460b9a005185d68014603e60051817d80146056202e68020c2b54008304a10020c06ec0083000b0020c16540083028d0020c164c0083019b0020c2ae4008301930020c2ab400830a230020c061c008302d50020c228c0bf1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4d8184801361676004d8185801360026004d82ca80136009a005d81258017614ce005d852d8017615da005d811c801760a32005d852a80176098a005d8134801760cf2005d819d80176130e005d8195801760922005d811380176091e005d8556801761616005d815980176088a005d83c4801760072005d8532801760982005d831280176063e005d84e480176069a005d8160801760c02005d82fc8017609ce005d81988017600be005d802e801a60726006981f7801a601f200698041801a6023e0069809081b0a00bb0b53002ec164c00bb005f002ec139c00bb0341002ec017400d3038d0034c0f8c00d303e50034c03e400d300830034c1e1c00d301570361401760b26005d8273801760682005d81258017600ba006982c2801a615ea006981ce801a6070200698081801a60746006981d2801a60b560069807c801a6148203f0802fc1d5c00bf0b57057b4017616a6005d82c98017609ce005d8193801760b2a005d802d801761756005d85b6801760b4e005d828f801760b0e005d8392801760e4e005d8065801760f0e005d80af81aca00b70b53002dc139c00b7005d002dc169c00b705ab002dc0fc400b70535002dc222400b703f3002dc023c00b7051f002dc1c9400b70727002dc016c00bf008301c54017616a6005d85b08017609ce005d853480176168e005d802d801760e4a005d81f5801760a3e005d80418017601f2005d81f980176011e005d83d380176029a07b4802dc2d4c00b7) (ReplayFast.packedGroup 0 0x136008e004d8005801360b26004d82a880136004e004d856a801360cbe))))
def a15 : List (Nat × Nat) := [(9,0x38413e091), (19,0x10006082cc1600a004f8244108041), (25,0x1a409782e810004101e00dc06002f01680a4018008), (27,0xd203f81740b605602a00fc06e02080bc018008), (28,0xd203f81c00df06703201820bb05c82d816a0b0054027c10805602080c005e008), (32,0xd2038019c0c105f82e816c0a804f81fc08203c01800b4018008), (35,0x8003901a00c105802b01500a004f8244108041), (38,0x10006803381820b605802b01500a004f8244108041), (40,0x7e038019c0cc05d02b010007f038817807802c), (42,0x97033817406e01800bc05a026), (43,0x7883901820b705802bc11c084), (44,0x38019c0c105d02e016e0b204f82000fe06e03601780a003c01800bc05a00c), (45,0xfc07c032015807f03881b80d006102f01580a004101c00dc060020), (47,0xe006703200e2051)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab30049c0b04012702c70049c0b140127034d0049c07040127053d0049c018c012701f90049c08340127021b0049c08640127034f0049c2bbc01270a690049c2ce4012708730049c1bf4012703d30049c26e4012706ab0049c058c0127015d0049c023c012700750049c0f5c012702ef0049c215c01270b4b0049c13c4012709c10049c1ebc0127033d034f4024606be009184e780246167200918556802460122009384398024e0372009382628024e04ca05528048c2d4c0123035f0048c26fc012305930048c273c012301770048c018c0123034f0048c2bbc012305350048c0fcc0123051f0048c2ce4012309f90048c16040123057f0048c2ab401230a690048c203c012307cb0048c1aac012301530048c0574012301690048c023c012300750048c01cc012300710048c0f5c012309f70048c0bbc0123058b0048c214c012300170048c17dc012305530048c1ab4012306af0048c0d4c012308330048c08e4012302650048c08ec012304090048c2c1c012307270048c293c0123079d03654007616a6001d84078007603f2001d81af80076137e001d82c980076139e001d80bb8007607a2001d8577800760f96001d8189800760a6a001d81f9800760a3e001d82c4800760b56001d82d38007606ca001d800e80246075a009185a08024603ba00918186802460bee009182a98024606a6009181978024604760091811f802460d4e009185a3802460e4e009180a98024602d20091807c802460d5e0091836580246002e0091821281ec2003b07cb000ec273c003b080f000ec0074012300190048c1ec4012300170048c01fc012300810048c01cc0123007104fb4020616a6008184df802060b26008184e78020600c6008180bb80206101e008180478020602ba0081802280206021606aa803fc07e400ff032f003fc01fc01030b470040c2d7401030ab90040c07640103045103254011616a600458048801160126004583578011607f206de800dc2d4c00370aef000dc14d4003703f3000dc147c00370589000dc16ac003705a7000dc15cc00370581000dc0f4400370365000dc093c0037080f000dc07e400370313000dc164c003702f7000dc0af40037009b000dc27ac003700a1000dc0da40037001d000dc006c008b00450040c2194010307b10040c15f4010303410040c2d94010308610040c1074010304210040c10e40103066d0040c276c0103058d0040c0bb4010306970040c1c9c010308f10040c27bc010303d70040c0704010300810052c14f4014b00630052c01d4014b00ef0052c023c014b013d036b40286057a00a1817b80286049e00a180fc80286158a00a1828c80286138a00a1837c802860436061e8022c2d4c008b080f0022c0af4008b02f70022c1624008b05ab0022c169c008b05730022c1604008b0aef0022c0f44008b03650022c093c008b01f90022c0074008b001b0022c0064008b08650022c1ec4008b057d0022c13f4008b08610022c10e4008b00170022c0d3c008b02ed0022c1a5c008b03d70022c0c6c008b02150022c0704008b035f0022c14f4008b09cf0022c018c008b00750022c03bc008b017f0022c0114014306af0050c0c34014303f90050c2d7401430a590050c2d1c014300930050c01fc011d0045809d80116008a00a1836b802860daa00a1834980286019200a1820a827da0137080f004dc0af4013702f7004dc2bbc01370535004dc0fcc0137051f004dc1624013705ab004dc169c01370573004dc1604013703d1004dc0d940137024f004dc07e401370593004dc0cb4013704bf004dc2d04013709c7004dc02840137009b0052c273c014b030d0052c2b14014b0aaf0052c0d04014b050b0052c1c9c014b03690052c2c54014b03d30052c0194014b07470052c028c014b00d70052c1a7c014b0a4b0052c29240c4500a385a98028e0d5e00a384fd8028e01aa00a3834d8028e149a06b48050c0bdc014302470050c08fc014302f30050c1984014302090050c27a4014302b105284018616a6006180308236a013f02f7004fc142c013f0687004fc1414013f02c703994026e05ee009b81d68026e048e009b81948026e1162009b84e78026e15de009b829a8026e0b26009b85a18026e02fe009b80bd8026e0b1a009b81eb8026e07b2009b856f8026e04460a04804cc2d4c01330163004cc035c0133017703a14025616a60095825f80256139e009581238025613f2009582c0802561672009580948025601ae00958407802560d5e0095835680256061a0095827f802560aba009582918025606260095820280256137600958532802560afa0095810380256143e009582818025603ba009582a380256149e00958335802560982009581a680256057e009581e28025604760095811f802560382009581ec8025606ea009583fc802560772009582a88025602f605308045c2d4c011702470045c21bc011702390045c0824011706610045c0c4c011708510045c1ab415e5008985b08022616a60089803d80226064e008981f280226076a0089839380226079a0089828f802260186008981f9802260a6a008981f8802260b56008982d380226178a0089838c802260f4e008980418022607d6008984e080226067a0089834f8022602c600898174802260c16008981a781aaa01070b530041c04cc01070b510041c058c0d55007b825e801ee0b2a007b8234801ee113e007b8158801ee05d60a1c8037c0de400df007501f1401b616a6006d80bb801b600d6006d803a801b606de006d85a4801b6028a006d85a8801b602c606a88035c2d4c00d703b30035c0f2c00d701450035c1f0c00d701690354401a60b26006982ca801a60a2200698523801a604d60708802ec2d4c00bb0327002ec164c00bb0551002ec165400bb03e9002ec0f9c00bb0a71002ec0e4c00bb037f002ec0f3c00bb03ef002ec147c00bb086d002ec034400bb0b6d002ec1a9400bb00df002ec038c00bb014f002ec023c00bb0699002ec1b6400bb0075002ec0cc400bb05db002ec04b40d19) (ReplayFast.packedGroup 3 0xb530038c1d0400e306ab0038c0fec00e3015303564006616a60019810a8006606be001984df800660b26001984e78006603820019829e8006600c6001984078006603f20019810d800660432001981a7800660b12001982d58006615de0019859c8006613f2001982c0800660afe00198556800660b46001982ce8006615fa0019853480066069a0019815e8006603da001980fa8006607b6001980bb800660122001984f5800660126001983e5800660d56001980a98006602ba0019847c80066011e001981fd8006600e600198038800660d5a0019800c827da01270b530049c08540127035f0049c26fc012705930049c273c0127080f0049c0af4012703db0049c05dc012701f50049c07b40127))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d82c980076139e001d803180076101e001d80fc8007615de001d829a8007607e6001d81fa8007607aa001d82df800761672001d84fc800760b02001d82bf80076155a001d85348007602ee001d800e801c60f9600718038801ce021a0073825d801ce09460073802b801ce061a00738557801ce0d6e0073858a801ce00460073800081ad200e3) (ReplayFast.packedGroup 0 0x7616a6001d81af80076137e))))
def a16 : List (Nat × Nat) := [(12,0x31103dc1de0ce06082dc15e0a70430138078020), (13,0x1a407f83381820b7057813804001b), (14,0x622077039819c0c105f02dc1640af04301fc0ec04e014809804001f), (34,0x5040d005e01c00c0052026010007c02c007), (46,0x1a407f03f01e80e0066030416a0b005602a010808003f01900bc050024010407800c), (48,0x55409701c40dc041017806c02e00e), (52,0x3480cf065032414009f04d026011c086), (53,0x7c033017408003f81f40f006e03601840bc02d), (54,0xf806b03301740a803f81f40e206e03601840bc05002080e405a020), (55,0x1f00e00540180082039), (61,0x2000fd07283801980b5), (63,0x31103c41dc0e606082dc15e08b042010407a03b), (64,0xd901fc0ec05e01e00e0052026010007c02c007), (65,0x10007f03c81c40dc06102f015c0a0020), (68,0x2000e807283801980ba05c02d410007f03e01c40dc05e), (69,0x174823c0fa06b03041760b705a8178040016), (74,0x31105841f40c105d82dc16807102f008003e016), (76,0xd6216103f81c40dc054020808003e00e), (79,0x1fe0fd07883841820be05d82d0108071), (80,0x7f83c41820b7057827c134084), (81,0x6b12aa047810007d03081780a0030010007c02200e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x25f0000c0fcc000303d50000c16fc000303650000c1904000300050000c13f4000300010001c000c00cb053d0032c0ee400cb01c50032c0a1c00cb02ab0032c26f400cb02e70032c131c00cb0ab90032c28f4168d000785a98001e02ee000781e88001e15de000783e58001e0736000782c48001e0b56000782d38001e0b46000782ce8001e15fa000782b98001e0b02000781b28001e061a000785578001e03de000780f88001e162a0007839e8001e00ca000783f48001e0046000780a98001e142e000780868001e0d360007835a8001e0612000780028001e09fa000780008001e00060007829e8001e07720007815581862000b030b0002c1624000b05ab0002c169c000b00050003c001c014b0b470052c0f14014b02b903254026e03d6009b82248026e0be2009b822882ab2012706430049c1894012701d90049c076c01270aad0049c071c154d009185a9802460b12009182d5802460b4e0091858a80246178a009185778024607a2009181b480246169e009184888024600460091834d802460d6a0091820580246080e09f6803ac2bbc00eb03d1003ac28ec00eb00750048c0adc07b1008f85558023e154a008f81b0829ea00eb0aef003ac0f4400eb0a3b003ac1a9400eb03d9003ac0cfc00eb0243026b401ce06b60073825e801ce1012007384ab801ce0a0e0073837682c3a00e30b530038c203c00e303030038c0f5c00e30aef0038c14d400e303f30038c147c00e302fd0038c1c9c00e302f70038c0f6c00e303d10038c0c1c00e309b90038c0f4c00e303570038c0f5400e305bf0038c0d9400e302d90038c298400e301630038c28ec00e307af0038c13ec00e3005f0038c2a741615006382718018e0b26006381b08018e0926006385548018e0476006381208018e0dce006382848018e08da0666800cc138c00330593000cc080c00330303000cc2f2400330361000cc1344003308ef000cc14bc00330495000cc143c00330507000cc2aa40033024301344005e16a60017810a8005e06be001784df8005e0b26001784e78005e041a0017810d8005e0432001781948005e096a001781a78005e15de0017829a8005e07e6001781fa8005e07aa001782df8005e1672001785568005e0636001784078005e0382001780fc8005e0a7a0017800c8005e002e006384398018e158a0063859a8018e1666006382518018e08be006382788018e098a0063830f8018e01420063858a8018e037a006382838018e04ce006381a08018e07b6006385a68018e0e8e006381e98018e16be006381748018e0976006381518018e0c52006383558018e067a006380b181a7a002f0b53000bc0d7c002f09bf000bc164c002f09cf000bc018c002f034f000bc2bbc002f0535000bc0fcc002f051f000bc2ce4002f09f9000bc1604002f057f000bc29a4002f001d000bc29c4002f02f1000bc0bb4002f058b000bc0f5c002f00170038c05fc00e300750038c03bc00e3008f0038c04f400e300450038c10740dad) (ReplayFast.packedGroup 2 0x305730000c1604000309eb0000c168c0003059d0000c2bf40003073d0000c1fa4000300230000c05dc0003039b0000c054c00030a170000c0434000306b50000c0c24000305350000c2d9c0003058d0000c1a6c000301f90000c237c0003025d0000c001c0003))
def a17 : List (Nat × Nat) := [(0,0xd6265e31106c83480f107703381820bf05d02d815e0aa04801fc0e205e02a013808203e018007c02200e), (2,0xf106702f01600aa027004401a00b), (11,0x18881ee0ce06082dc15e0a70430138078020), (12,0x3e41e20d806082f81700a9053027c108041), (49,0x7883901820be05e82e016e0a60528224108041), (56,0x10106703041600a004f81c409c020), (57,0x188834a100078830413e084), (58,0x2c010007a03c419c0c105682000f206102f014009c020), (71,0x8003c41c80c105f02d01600a80528280108071), (72,0x19c09e04801780ba0590280138068030), (73,0x77039017c0b005782b411c084), (77,0x5e02c015e0ad053829011e084)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1517 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1517 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1517 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1517 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1517 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1517 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1517 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1517 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1517 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1517 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1517 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1517 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1517 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1517 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1517 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1517 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1517 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1517 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1517 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1517 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1517 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1517 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1517 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1517 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1517 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1517 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1517 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1517 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1517 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1517 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1517 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1517 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1517 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1517 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1517 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1517 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1517 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1517 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1517 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1517 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1517 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1517 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1517 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1517 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1517 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1517 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1517 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1517 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1517 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1517 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1517 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1517 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1517 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1517 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1517 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1517 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1517 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1517 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1517 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 1, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1517 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3777) : outRef i%2≠0 → outRef i/2<1517 ∧ newAt (outRef i/2)=i := by
  by_cases he0_30 : i<1920
  · by_cases he0_15 : i<960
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
  · by_cases he30_45 : i<2880
    · by_cases he30_37 : i<2368
      · by_cases he30_33 : i<2112
        · by_cases he30_31 : i<1984
          · have h := routePg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := routePg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := routePg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
        · by_cases he33_35 : i<2240
          · by_cases he33_34 : i<2176
            · have h := routePg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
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
      · by_cases he37_41 : i<2624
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
        · by_cases he41_43 : i<2752
          · by_cases he41_42 : i<2688
            · have h := routePg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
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
    · by_cases he45_52 : i<3328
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
      · by_cases he52_56 : i<3584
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3777 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3777 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3777 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3777 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3777 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3777 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3777 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3777 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3777 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3777 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3777 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3777 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3777 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3777 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3777 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3777 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3777 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3777 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3777 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<3777 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<3777 → wantedMask (newAt (1280+i.val))=get4 s18 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<3777 → wantedMask (newAt (1344+i.val))=get4 s18 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<3777 → wantedMask (newAt (1408+i.val))=get4 s18 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 45, newAt (1472+i.val)<3777 → wantedMask (newAt (1472+i.val))=get4 s18 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1517) : newAt i<3777 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_12 : i<768
  · by_cases he0_6 : i<384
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
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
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
      · by_cases he15_16 : i<1024
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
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
      · by_cases he21_22 : i<1408
        · have h := newPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
