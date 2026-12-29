import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0xeb45a81978e5d15d464d15cc64919205a6179433139d4e6a3970e4a39240f803dc5c217040f41700e5a39200ab0198570019456c019056b018c56a15103a70f7830d391c3ca03bc0ee0f103c303b0374016c05a0db436c016409d01140e104b412b04a40cf03340a5028403800dc036 else (if page < 2 then 0x1f9c3e8221c7e50ed83b31ef03b20ed48741ee83540d347b80d407e21ed0352200c7b71f84e833988e5039847c71f18e6001b078c1e0ce893a00e7739b0e5f393449c14505091af850d143c6bc17b06671b483e217a066339fce5e0f3c5c60f303d00f385c50ebc5aa0eac661169c699 else 0x3a20e7d39c8e672278eb23a68e8739506db1b7088c1b686dd22388f93ac4eab3a64e651abc6b121e06b221e48e3234c63118e463e20d082e23b882f18f483024188ed23ec61e184c6202070818238081a23d85ee1fa45ab1f007bd16bc7be2378ea93a94e9f3a44e70398ce5111c03ea)) else (if page < 4 then 0x2e2cceb33a4c96335cb242c8caf4330caf32bc0cc031d8ac82b30ac731bca8a2a24a883250c932a18c922e18bc93024b7c3088b7f2adcab62c80b1b2c60ae02b70adb2b0cabe29b4a6929a07481d3c8b81d2475022e49261d448ba22f492724a0eb93ae0eb63accead3a88e9b3a50e8e else (if page < 5 then 0x2e58deb3730de02db0b6d36ecb292cacdb02becaf73758ace2b40acf36b0a902a34db936e0daf312876d1da07691da876b318477133ccc293540cef30d0cf13524c0d3048cdd3030d2e3040cda35c0c0f3364cc63474bd332ccbce32bcd472f44cae35446562e30b8932b0b8a3358ca7 else 0x387cda53880d7b3594e113568e0838dcd3634dce2e3400922246c94525289503410943252c9522538d032510953253c95133dccfd37cccfc37c8ce037a8ce1379ce2c37a4e3a32d8cbb3750cb838a4dd238c8c633190e0d3830c193050de62f68bd73740dcf3800dce2e5cb933734dca))) else (if page < 9 then (if page < 7 then 0xb1c2c60af498222c88691fe47d81ebc6cf1a4c40d0b7c6511554d071914c6e14f8996263898025e096624308fa23c08e423508c0229c895220887b21048241f407c41e687871bb46de1b0c6b319b864218a85cc16cc57b14c44800fac3b70d6c2b5050410202d00723680da33878da4 else (if page < 8 then 0x1fd87f51fd07f11fb47d71f587d51f507d31f487d11eac7aa1ea47a81e907a21e8079f1b386cd1b306cb1b286c71b186c51b106921a4468a1a246881a1c68217605d517505d3165c593164458f1624408101c406101440410043fd0fe83f90fdc3f60fc43f00b5c2d60b542d00b382cc else 0x29f0a7b29b8a6c29a8a6628f4a70195095d25685cb1728579155c8df0f543d222243d30e083801e1485e223485f21745531988660192c3c70f183710dc00f903c80f003a40e703900d403480cc01a805c013c04b012003f00d40403b40ecf3b2c97925b896c257c8b022b88ad22ac7f7)) else (if page < 10 then 0x21b0c5435fcd051a78be619c0d2d01c469029bcaa434ecb47353037e34e0905369cc9e3284c9f320cdb43214e2d3210db338a8e3438ace282ed4dc02edce0336fcbb63804dbe37fcd1531f8d133448b22302cc082c7cbea2b14bca2b08a463038bd02f14ae92ba0ae22b7cadd2b64a8b else (if page < 11 then 0xa287b03058972266c7460b846381b40ae6306892b048cafd374459c168039535788d81a8cecc1028b100a885a32494d39018895428a82913b44d8331047dc37b4c4030fcc4f258c43f37b8e1a27e49fe28509ec0a0c28227fc01d2d5c83c27b45d01de4b580d0c755311c1112b005a4 else 0x339c7da1ff00c1350cd442f08c1e2970a5333b484a16d85610da0367042c083256095725648f323c88dc232c3da0e78ed321c87dd3b280003b24ec8196c5db3b1cec6390092425d08b622dc8511ff87b21a5459b0ba4d9d3b00027030cd081ec47fd36b8db136c866504b873e27849f3)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x3864d932f84b9c2e80a9a2a60c8d31b07373198b0d36a40262ab8ab02d68aaf2bd8b0804906462d34b482950ab22c30b122c3cafe2a5c5bd04a0d5d323cb4b3228d922e7caa93154c56315cd5f3600df43160d811ca8b6f2db8c6d15985681cd873d1ce0b062c0cb0531a8bbe2ef42bb else (if page < 14 then 0x1adc49f12a011222406e41b9836508b423f15701151f6422f0d842661c1026509b477d0ee83b9069407d01cc090023c1980d746fd1c0070313ac4fd13a811a041007713a011c162c9990d8c56014d0a1a3654b352cbcde52a50b4c29c47342d58b5936d8b5b2b60da82ad0cbd2cccb04 else 0x8e458320c883d20c44330818221236c1d71bcc35606001a410f81b3117c4642584b852c2c18525f89732d9c176052c08001ec2ee06884bb00a80561e7423606103fe2718a190dcc6520714ab32840b4f0eb872612886a432700fc301ca1728a4a752860c461d6408b2ba85b50ee087c)) else (if page < 16 then 0x2b4cc042b5cdd53764dfe35a0dfa37f4d7823f885a1420cec38c0d0b11a87441a941ba06f03321264c9106f82a5121c1d8077846b17ac2a6207c4c1214086f075845b23588360a6c80d0a3c1970a3082a1290d7d20dc4d50c0416b07301dc05842f60bbc3a1189c16206a4d3f0684ab5 else (if page < 17 then 0x3808d7a354c82b2930db536144840668dc619dc61a05549c8074ca0819d4340181867919d838e09208d71d68b500740d14261844409a4d8e0ca43f82d546f6313041504b061b10649a300a4d3c1c589620f083bd22148553630cc73148bfb223cdd7305cdf7378cde42fe8dd837d8df8 else 0x1ddca4f0c143570d20d4e36dc74025586841ffcd8229783070bd469c2e38d273ae80691cf02ea2c1c85b1bbc8a6203875e1d30e46077c46313841f5063417008f4a651e4029813cc81713f0843189887f2d182fe054c35937849933370995304492d24b87292c50cbe07008703660afc))) else (if page < 21 then (if page < 19 then 0x5b8a2f26a026e34c432834ccb091ab469b28344e0300c7f8289ca2c14006250c0030a11fc157293434102d84f51228a5b06e48383b083dd0e1014d0e3c14e2a6c17509504ca12b842c2a30dc738244e22cb06fa1ce81cd1b441c3070429300648c400380b709a019c2394dfb2398169 else (if page < 20 then 0x2078d8d1f08402220c6df095872818cc91f12a84a9139877b1c80723027098821b84c417f04c31140c48349808c0608b7810bc4df131c43505984f2015431313bccff37209ad10c81eb24f08c613e84dc2cf039324100a013241f410a832011589db11004291dd8028075036626c48b1 else 0x273093d05b09c5272c2da1eb8a212724a2e273c2eb34f490f283c90d1e949ae2878476363cec53b0c3911f787b31a584170ba08001fcc9852700cea26989f627282e730d89e728b49ce27449d537a02d928709d72c049d31eb07120b78dd3338cdef3894cf82c009d0265cc7114f4e23)) else (if page < 22 then 0x268445514cc7ad142889609b047109e89070af020215c89e01ccc809091468505c820b090066f2e349df14b04db34ac15611a444f3b48ece3b3423a1a1862f17a870613942b62cb8d2309d45dc19e81860c1030c2944c8c19c8d3a27987df24c4cf633b889436409d810d89c33624cf0 else (if page < 23 then 0x1a7425209e4c45081015b36685062880a1f28885121d3494907dc1f610509c224ec6ea20f8c0a317818821001bf051063027a81b027c841b27a445c117499e1fb81b1067c34924bc21c1e70741112c7fa025815922604e41af4a5820ec9c11578b822e6092c26a443a1430b7b0904033 else 0x3b5844814c8a0e1138cf208746d807b815c32402990a484511a9ca1b1ab03ff114cb30132c22704382b726809af120847d20e40210ae47600a3428e0a6828b2d389bb056847b2c587542f2ccf435d047707e00de12d0930057c70e08a42281c68a601c2c7101c30c4409ac4c6)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x23fc80a26dce9b1ea41ae0910cc01cb49021de41a82740e9b24209b101ecba308041102fe880e0a7841910a8a121574a6d2c446fe106855c000480810f04eb27f430907c0b6706b01501eb0a0b094490e1eac7aa0d2c7a805d04c612c44a2267461513bc901283421513cc71732f40ae else (if page < 2 then 0x3a6c1a708e0e9b3370d8e283c156110086f27e86863a6ce9b27188021dcc5ae3a6ce9b200ce9b053c14e078017e1cb01e8117cd44356827c3a6c8343a6c9bf25cc1a606c83dd06c4e9b3a6c9cd0830a0e0a4ce9b3a6c2233a6c421248ce9b1ae89100a10e9b2d781a53a6c411201c497 else 0x3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6c4663a6ce9b3a6ce9b1038e9b3a6ce9b3a6ce9b3a6c41d3a6c9b4202c9a7)) else (if page < 4 then 0x3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b else (if page < 5 then 0x3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b else 0x3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b))) else (if page < 9 then (if page < 7 then 0x3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b else (if page < 8 then 0x3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b else 0x3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b)) else (if page < 10 then 0x3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b else (if page < 11 then 0x3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b else 0x3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b else (if page < 14 then 0x3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b else 0x3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b)) else (if page < 16 then 0x3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b else (if page < 17 then 0x3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b else 0x3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b))) else (if page < 21 then (if page < 19 then 0x3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b else (if page < 20 then 0x3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b else 0x3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b)) else (if page < 22 then 0x3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b else (if page < 23 then 0x3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b else 0x3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b3a6ce9b)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x8203901b8066080e406e0298203901b80d66e11fee037019809fb80e406e033e406e033013d980dc06a033ec06e035019f102080c4053c4082031016e202f01480465e12d9784a65e11f9784465a111d602f015802fb01780ac017ac07602d015eb01780b4057780b405600bec05e02d015ca423f29088d20270128027380bc04e007ce037017809f7017809c00f9c06e029013ee029013801f380bc052027bc052027003ee02f014809f501680a404b8408202100ce1020808403b0404201f008c7c2236c07601f00ddb00f806c017d807c03600bb601f00e806fb00f8074037f00e806c0175c06e01f00bd700f805c00fb807c02e007ae01f00c805f700f806402ff00c805c00f10078034013f008803c00ff008803c0174409a011006cd016804401b6807402200d9a011006802fa011006802e88124022009a4032011004c9008802400f48044012007c8044012007,0xa880a5a0a2c09fe09e809ba098c095f0930090308d508a7087a0864084e08380822080c07de07b107830755072806fb06e506cf06a206740646061905eb05be059005630536050904db04ad047f0469043b040d03e003b203850359032b02fd02d002a202750249021d01f101c501970169013c010e00e200b400870059002c0000) else (if page < 2 then (0x1f40c205d026e102e816c03bf40c205d02de102e816c09be40c205900ce102c8124033e40c2059024d902b8124033840b205700cf903081640af840b2057024f10308144023c40a2049008f10308144093c40a204d008f1030814409bc40a204d024f1028813c023c40c2051027f1028813c093c40a204f026d3c25f4f08fd3c2234d08feb02781340976c09e04d025d2423f5c092047003d7027812408f9409a049022d0426f41097d0425b41094d0423f41088d0010004101f00f0070030010608204082021c102080c40438208102080e704082039010e0810407a021c102080f4073f408203d016fd02080f406bf408203d01dc101e80ec03b0407a03b016c101e80ec06b3b097cec23fec07603300dfb01d80cc057d80cc05601bf603d01d806fd01d80cc037e80ec06602bf204101c8067c8104072029820390148067c81040720358203901a80a7c8104072037,0xa810a530a2509f709c9099b096d093f091108e308b508870859082b07fd07cf07a107730745071706e906bb06a5068f067906630635060705f105c3059505670551053b0525050f04f904e3047f0450042103f203c3039403650337030902db02ad027f0251023b022501f701c9019c016e0141011400e600b8008a005c002e0000) else (0x2fe12fbf84b6fe129bf847e040fe06f02fdf42c37d0a0df425f7d088ff03d816c077fc0f606b01dff03d81ac0b7f40f605b01dff03e81ec077fc0fa07b02dff03e81ec0d7790b0de429f790a0de423ffc0ee05701bff03b819c06ffc0ee06702bff03c81dc06ffc0f207702bff03c81dc0cff40f2075032dc010007103701b00d00500187881c40a2031f104081c4063e20810388147c40e2069028f882040e2069f103881b40a3e207103780c7c40e206f028f882040e206ff103881bc0d3e207103781b7f81bc0d602fe206f02780bff81c40de02ffe071037813f881bc0ce04ffe071037819f881bc0d604ffe07103781af881b409a02de206d0358137881a4092029f20710348127881a40ca049e206903380a7881a40ce049f2071034819ec214fb08536c2149b084eec2129b0847ec2111fe05f02d807fe81840ba01d,0x9fa09e409ce09b809a20973095d09470931091b08ed08bf089108630835080707d907c307ad079707810753072506f706c9069b066d063f05db05ac057d054e051f04f004c1049204630434040503d603a8037a034c031e02f002c2029402660238020a01dc01ae01800152012400f600e000ca00b4009e00880072005c002e0000))) else (if page < 4 then (0x7882c415e091f106082c415f820bf05882befc15e0ab053f883b41620adb1056829411b5a0ab0528237ac15e0ab045f582ec15e0abbb05782ac1175e0ad055822eec15e0ad055f482c41520a5b10548294113d20a90538226a414e0a5044dc82a414e0a5e705b829c10fce0af053821edc15e0a7043f382dc1520a7e705782a414f5e0a9053821edc15e0a9053f08304142091e10608284133c20c105082770414209d048f0830414209fc1050827c1234209104682264411e08d044e682b413a08dcd056824411b5a09d04882373415a08d045e6824411a08bad0488234117920a904c822724152091044e482a4112087c9048822410f52091044821e040e2061020c081e40e20418103c81c40c30207d0308106040fa071020c081f40e20618103e81e40e30207f0388106040fe071030c081fc0f20618103f81e40e30207f03e81c6fe17dbf85e6fe171bf8586fe14fbf8526fe141bf84eefe137,0xadf0ab00a810a520a2309f409c5099609670938090908da08ab087c084d081e07ef07c0079107620733070406d506a606770648061905ea05bb058c055d052e04ff04d004a104720443041403e503b603870358032902fa02cb029c026d023e020f01e001b101820153012400f500c600b0009a0084006e00580042002c00160000) else (if page < 5 then (0x3c41a20cf048f883841a20cff1068833c193e20d106783377c19e0c7047ef833c19608fdf067832c18fba0cd0628237b419a0cb046ee83341960c5eb067832c1179e0cd065822fac19e0cd065ec832418a089e9064831c113b20c90638227a41920c7062f3833c18e087cf064831c10fce0cf064831f5c19e0c9063f283341920c580030417c0bc05c02c0141010608284083820b10508107041720a1020e082f4142041c105f82840830106082fc143820bf05c8107fc1820bf057e082fc15e09fff06082fc16f820bf05b82bf0417e0bb04fe082fc1760afc105f82ec16ffa0bd0568277f41820bd04efe830417a0adc105e82b413bfa0c105e82d7f417a0bb04efe82f41760adfd06082f4177820bd05d82770417a0bb056fd82ec1660abfb05e82ec167f20c105c8267e41820b9054e082e4152099c105c82d4153f20c105c82df041720b704cdc82dc16a0a9ff07b82fc16f6e0b505980cfc41820b1048f882c4152091f106082c4153e20b10568247c41820b1056f882c415a0a9,0xbea0bbb0b8c0b5d0b2e0aff0ad00aa10a720a430a1409e509b609870958092908fa08cb089c086d083e080f07e007890759072a06fb06cc069d066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x10107e83c41c30107f83c41830107f83c41c3fe0fb07582ee020f906c82e7e41ee0f506cff83e41ee0b7ff07c83dc1affe0f907b839ff41ea0e505afe83e41ea0b5fd07c83d41cb0007883b81d80e806802c2000f107703b01d00d00387883b81d80e806802c00e10107882c40e3e20e906881c6020f107481c6020f107482c7c41da0b1038f883b41a20718083c41da071f107683a40e3e20ed07482c7c41de0b1038c041e20ef038f883bc1d2071f107783b40e3e20ef06782bffc1e20ef057ff83c41de0cff107783ac15fe20ef075833fc41da0cd056fe83c41da0cdf1076839415be20ed0728337f41e20ed072f883b41d60cdfd07883b41d7e20e906482a7e41e20e9054fc83c41d20c9f10748394153f20f10748397c41d20e7064fc83c41d20e7e106e8364143c20df06c8286020e106f8367841be0dd06cfe83841ba09de106e833413bfa0e106e8337e41c20d904cf08364192099f90708364193f20d906b8327e41c20d906bf083641ae0c9f10708344123e20d10648247c41c20d1064f8834419a0c9,0xc410c110be10bb10b820b520b230af40ac50a960a670a380a0909b2095b090508d508a608760846081707e807b80789075a072b06fb06cc069d066e063f061005e105b205830554052504f604c704980469043a040b03dc03ad037e034f032002f102c2029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0xba04800e80216c09001b00427812001e0087f02140fdc00850304281573810a04ecc04281332010a048ba04280ead810a0369e042807a4010a010f106082cc0e2041019f8830414a0710208097660b2d980cb4a0a4d2809202081ff03ffe81f7ec0f7ee077ef037f581afa40d3ce067e5032f081877c0bfba05dd902ceb815f440a39e04fcb025e481271c08f8a045bd01edd80eee40736e037b501ad880c6bc05f5602ba9014d3809e840433e01f9d00ecc8066440231e00f8d006c5802e240130e0078083c41c20c18083e41e20c18083e41e20e18083f41e20c1,0x6dc06ad067e064f062d060b05f605d405b20590056e054c052a050804bf04760460044a0434041e040803f303de03c903b4039f038a03750360034b03360321030c02f702e202cd02b802a3028e02790264024f023a0225021001fb01e601d101bc01a70192017d01680153013e0129011400ff00ea00d500c00090006000300000) else (if page < 8 then (0x3f019c07c0277c03380f004ece039813b8019c06002767015409dfc0cc03f0133f019807c0267c03300f004ccc0398133801980600266601540999c0cc0270133f819007e0247e03200f8048f806401e0091900730247003200c0048c802a81233819004e024660320098048fe05d01f8075f80ba03e00ebe017407801d5d01cc075c00ba03000eae80aa03ace05d0138075980ba02600eb2017404801d7f02d80fc036fc05b01f006d6c05501b6702d809c036cc05b013006d900b602400dae816c03a01b7f02b00fc02ce00560180059580550166702b009c02cfe05401f8051c00a803000a2a00aa028ce0540138051740a801d00a3f813c07e00f7e02780f801ef804f01e003d3c07300f7002780c001e9e02a807b3813c04e00f66027809801ec804f012003d7409e01d007ad813c03600f56027805801ea804f00a003dfc09003f0043f012007c0087c02400f0010e0048018002120055008660240098010,0xb0a0adb0aac0a8a0a5b0a390a0a09db09ac098a095b0939090a08db08ac087d085b082c080a07db07ac077d074e071f06fd06ce06ac067d064e061f05f005c1059f05700541051204e304b4048504630434040503d603b403850356032702f802c902a702780256022701f801c9019a016b013c010d00de00af00800051002f0000) else (0x31c11e087a7047821f1c112087a7044821e5c1120878f044821e9410b16087e6033f6073ea073f606b015ef03580af7819c04fa40ca025d6067f605b00ddb025806fd817c0b7740b601bee05700bd902b805ea8116c81579816ed8156b8157d01a8097a80e406be80e406be80d40677403a01bf403a01bb201900bf201900bcb015802e5806c0175806c0172c01e00bac01e00bd803c0172c01a00bac01a00bf006802e3809c00f3805c00f1c01e0079c01e007b803c00f1c012007f004801ec00fc58e07c08ddfac0d3bfc0fc03f01f3f81f007e03c7e03e00f8078fe03f01cff81c007e0307e03800f8060f807001e00c1c00730307f03380fc04e,0x7de07bc079a077807560734071206fd06e806d406c006ac068b066a06490628061405f305d205b10590056f054e053a0526051204fe04ea04ca04a90489046904480428040703e703c603a50385036403440325030402e402c602a50285026402440225020401e601d501bd01a5018d015e012f010000de00af00800051002f0000))) else (if page < 10 then (0x2bf8156000f7070835c1a00a08003f41e80ec06e02f37c1ae0be05c02dc165b301d80df2c13c09c04de9406bb305d82d69c06e02f014009e04a003c001e80ec06e02f016c07c01b77034019e0ca044821fa01700b005482901116a0afe0b5be05802bc1540a60476cc1760b7e406602d015009004700be9416bd08e2e0ea07301fc0e206fe806c03401920c606273831c14fee0e7053f4839c14fca0c5052fa839418bda0e5052fa83b41cbd20e5052f4839418bea0e9072f5839fac1cbce0e5d7063825fdc1ae0c7df06b825fdc1be0d7df06b831f641ae097f706c835f641ae0c7df06c835fd416a0b3b50598296f416a0b3b905a82cf7413a08ddd0508276f414209da104e82368413a09bd904c822764142099a104c8226d410b6a09db504cce82672c11e08bab047822f2c11a08bab046822e6c11a08b8f046822f1c14e087,0xa0a09f209a8095e091508f208c308ad088a083307cf0786073d071806cf06ac0657064105e8059f057d055b0539051704f504d304b1048f046d044b04360421040c03ea03c803a6038403620340031e02fc02da02b80296027402520230020e01ec01ca01a8018601640142012d0118010300ee00cc00aa00880066004400220000) else (if page < 11 then (0xaa802f00f803f660c805d02d80910007083781b00d004eecc1f00ba05b01e3601a00cc0648318110084dde0f1066830414007c030016c083e20c9058028010a010ac05401c4082031afe0ba01d7703041760b00578238117a20cf05a828413dfc0e006002040e3a00cc05802b014009c048822010800cf106482c01320910470233a41ca0c9c440a801469405a029b4c01c00c4001f20f60740360171d08e2e0e5035019afc07f038815c09e04101beee358cf020403dfa0ec070834019a0c404655402780bc01f7004001c40dc06c0268124060029f507881d40e388c3660b5a701c40dc05e027812403e007d283c40e3c20dd06c8334168084aa804f00f803fa01c0e000fd07d03d01d80bcff06f827ebf8330099c20df067f0837c13fbe0cf04fc001c20de0668324141f80f507202d00e96a0138098020808403ffe0df067ff83841bf6809c04c0213041680a104f8213841820b40508213041680a10488212aa00bc02200faa801f008803f841680a104f8212aa002800dc20d0067832818c08ee006703300e2051e105a0284122084c804882340980480166cc1e20c1020f7034019e0ca063023b04082031008fe03e0102071020c001fe0c105d82e016a0b00504b00d803001680a804800cd604f025c1137004001c40dc0650280134060029,0xf180ee60ea90e5f0e220dcc0d590d100cd40caf0c590c1d0be10b640b0e0aec0ac70aa40a7f0a3509f6099f09870965090f08dd086c083d081807b407910748071606fe06b40692066d064b0629060705bd05810535051304f104c20486044a040e03dc03aa036e0349030002c40288023f020f01c60197015b00f700a000710000) else (0xfe077839419c0aecc05d02d816604cce05d02d816604ea501ec09804b0057f03dc1cc0d605b7f03e01ee0d605b7c03801b20d604c7f03801be0ce04f6b02781300970436402a01300890436082fc1680b3057d2c0e405a02b01525e0ea03d01b80d806b02500aa5e0e603b01b80d0067023009a6e0d603b01780b0057023005a3e0d603b01780b0057023005afe09c02e00f004001d00d00328209802c00e004001900b0023b51d040e5da0e7e072e86072e8071707501ab9f1c541d406ae7c715073019b8b1bb41c8064b4c09c00e5a604c00639f1c5f771b141ac056cbe0cc02669c32fe2305d00eb2f188f1117ef1117e4168034ba60ac0165fa2e9df82e8e901e1a403876b07c01e3811bb41c0060dde0e00306b106b01580a9a7419c04ecbe0c802462305b00dae982a00515f8120010d906901815f8aab55010c0840035540450210015740b605a02cebf83200915fc19c04ee40640317901980c5ed0660316cc076035fe06602b00fc011006e00102d014209f0488213fc1e20e106482d0122084,0xc240be80bac0b700b330af70abb0a7f0a430a0709cb098f095208ee088a082607c2075e06fa06d506b0069806660634060205d005ab0586056e053c051704ff04da04c204aa04780453043b0423040d03f703d203a0037b0349032402ff02da02b50290026d0255022301f101c2019d017801560134011200f000a7009200560000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x10007f83e81ec0ee06f4001fe0fa077037817df40be05e02ec15409abe05c02dc1640a604b7b02f81700b7059025b401600a00488238111a00b00500244118088f605f02e016e0b20537a02f01700b50590292000be05c02c0140040e805c02c01520a605276034019a0ca0620233b01b80d0066832818946033015809c0470036c03401920c60620223a01b00c90630310111dc0de068033c18c08ee8068032418c0c40447703781a00cf063022fb01780b005682a81195809c048023411400c9901c807403601a00cfb817c0b005782a811ddc0b005782a814c08eae04f024011e08a0437403601a00c90620223701a00cd0650310119d80dc068033419408cec06e034019a0c40466802c01400910470233401600910470230111d40ba05602ac11402acc056027012008d0064001f20f40740360171ec0ee074039c18c0a6ee05f02c015e0a60477702f81600af055029a000ff07b03b81bc0bef605f02e016e0a604b7402e01600a90530223841bc0dc06c03401410007083701b00d00504001c20de06c03401410007c83d81e80d805c4001fa0fa07603701790007083781b80d80684001c20de06e03401410007e83e81e80dc05e40017c0b80580274081c00a104f0270130090c005082781380980487a03b01d00e506202939816c0a8053821804dcc0b605702a014e0268002f01700b00500102000be05e02e01600408002f81780b00500103b01780b00568290119780b005682a814808cec05e02b41540a40467602f01600ad0550293e01800b905b02d0131f00b905b02d0150098e0047818003c010,0x124511fb11b11168111f10d6108d10440ffb0fb20f680f1f0ed60e8d0e430dfa0db10d680d1f0cd60c8d0c440bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088d084407fb07b20768071f06d6068d064305f905af0565051b04d10487043d03f403ab0362031902d00286023c01f201a90160011700ce0085003c0000) else (if page < 14 then (0x17804001e40ec06802c00e2800c004000f807003001050018008001f00f00600209601b007803001680900197c04001f40f40740360172f808003e81e80d805c01e5f010007d03d01d00d803c9b01d807c03801b80c802d2e01f00c005e02a013003a5c06e01f00c005e02a0074b80dc03e01800bc0540269601b007803001680a8019d80e1066831013a0910264b80dc03e01800bc04c00e9b00f8070037019009802d4e03701780a004f023003afc08003f81e80ec06e01f5380dc05e027812808c00ea701b80bc050027812801d4c03601700a004d02501127407a01f00f007602a00d4e80f403e01d80c805401a8f017807c02000f806801d1002800c0040011007002220030010004401c00c0045200d00580280124088008a401a00a004902301100111e02f00f804001f00b003a3c05e01f008003e01a00b5f810007f03b01b80bc03ebf02000fe07a037017807d7e04001fc0f407602f00fac008003081780b805001058010006102f01700b0020b002000c205e02c01400414c036014009a04a022003220050018008002200e0064400a00300100044018008b002000c205c02c01400414c03601700a004d0220032d007003481980c80480147702f81600af05302181093603b00f8070037013005a6c07601f00e006e0320134a00d003801800a404c024e405b82bc1560a70427f83d81e20ee07082fb6417c0a004f825811de20c9054828012208efd07883841bc0d8066e802c01400910458223c41ce0af05502a411da00b005002441180878002f016e0b00500103781a00cf065031811ddc0de067832818c08eee06f034019e0ca0637703781a00cf065023b2815409a0470230117d00d8068032418c0c4e806c03401920c60447d03b81d80eb06502ab7814009f04d025811dd80b005682a814808c,0x14b5145e140713b01359130212ab125411fd11a6114f10f810a1104b0ff40f9d0f460eef0e980e410dea0d930d3c0ce50c8e0c370be00b890b320adb0a840a2d09d6097f092808d1087a082307cc0775071e06c70671061a05c3056c052304da0491044803ff03b6036d032402da0291024801ff01b6016d012400db009200490000) else (0x3661a509703900dc03e01800bc05200ec441a501600a3f01c00ce03e01c40a3a741c00ce0388147f01c009003e01c40a36004001f40c205b028008003f8008003700f806e03001780a404000ed621600a702000dc06102a014009e02000774038b81a80cdac428208003f81b80a803e010007c01dac42fc09e04001fc0ec06e02780fb8019c0710288046d305002200c0040014007c030010004401d0007f03b01b80bc03e010007c03400eb50090020808403f69825e0c0040017807c030010007c01dac40be054027807f771b140be04f00fe940e70007e83841bc0cd0500247ec1b80d006683101740ad0465a608801c4092030010004401dd041f807ce820f803c7b82d815c0a7047da62aa04400a0030016808002200eaa80ae04801b80bc03e01800bc05a02500f806402200ea40440190068028013409604902300c00400110044801600a003801b80c003e019008803801180098040016007c0380148080032016008cf01c40dc05e02080bc05402000f806801d0007f03701840bc05b028013407c03b0106e02300f806002f013005801c008003d2022006802c0140092030010004400f0007083781a00b40500210098048aa812e03700f807603001780a401d698aa81100280124060020008803bc41a00cf06082bc14009f027007bb81da0e8068033c1920c60470213b817c0b805b82c81600af0530212aa05380dc05e02b813c03e01b00bf883901680b30540294108071019dfc0dc05b028013c07c02000f803bc41d40e506803341920c60444001c20de06803241680a00427f03dc1dc0e6068033c16c08ebc02000fe079034015c07001980036417c0b805a02c0108040d985001800b501f00e8060020bf01fc0ec07102f013c0820378003e41e80e805b82cc14f4e03701780a004f023002e000f1070837819a0a004ef883901680b10578294109f20e106f03401820b404277030416e0b0057823810fe20e406082d01620a50424001820bb05b82d41600a0f106082e81680b303881065006801c00c00520260046803341600a004f82441173a03d00f807803b01900aa7403e01e00ec06402a00d5e010007903b01d00d0058,0x18b21834180217b9177a173116cd165015c315911511149e146213d5135813191299125a121b120511ae114b10e510c0109b105f0fec0f380e930e090d7f0cf50c6b0bef0b710b000a8d0a1a09aa093a08ca085707e70776071306af064c05e80584052004bc0465040e03b70361030b02b5025f020801b2015b010500ae00570000))) else (if page < 16 then (0x1ae0ba04e026c115f80e006e835c139d40d7067032c115ac0cf066832f7c1ac0cbff07e83ec1adfc0fb075035c175f60df06b7f83ec1d60d6fd07d835817797c1f80cc03881b74e83380fe05f02a780082000ff07c833c17c0b405982bf1106941cb0007f83e41dc0de05f02d0167ac40c205f02a007f5896982f80e106e833410007d036017c0a8041ed66b10bc03841b20c904001e40d005402080df58955023c05e02a00f806e02000f803b58955023c05e02a00f807602000f803aaa04a016e0af05382100d003801800a40237e0b4c1a50a0030010003e01b80c00418e0b6054029eaa047816c05e01f00ec04001f0076702e813c03a007f690d285001fc0c004001f807c030014808358853c10007f037015007c02000f803b77169834a11e03f80f804001f0076b103f817c0a801fbe02000fe07d036018409a03b016d540b081b00d005c0280134092044007f4038b81c40de04fd6217e0b002000fe06e030814007c020d6205a02b0153771b140b4056d6212f04001fc0dc05401f008003e00ebf02000fe07d037016c07c01fc441a5032e70320120071028e702b803e00fd6207f02f815009f9c0cc026007c01f0007f03b01b80bc03e010007c02c00ece05d00e803e00fce04801c40aa051c004001fc0fa06e02f00f80760300104001fa0fa076038419a0bcce06602400e2051ddc6c50b002000c2058028013c041bb8d8a1a5030813c07c030010007c02369822005001800a40400110076ee362969823c04f01f008003e00eddc6c52d304780bc03e010007c01d55023e06e01f00bc052025010004401dbb8d8a55408f017807c02000f8074023bb8d8a55408f017807c02000f8064023bb8d8a55408f017809e03e010007c033d00e2e07f03780bed305002200c004000f806002d012808002200eddc6c52aa04780bc03e010007c03a00efe07b831c16dbb8d8a55408f017807c02000f806401dd00e406c032418c088,0x162515e915ad15711542152014f114b514931464143513f613b713a2133e131912b5127611dc114210c210420fb50f350f060e930e570dca0d4a0cd70c980c270ba70b680ae80ab60a840a0409a0097b093f091008d10895081807dc07a0072306cc0690061d059d053704c4045103d1035102d102510212017800f800c900490000) else (if page < 17 then (0x2000ff07e03d81dc0ea06f035e000ff07b03b81bc0bb8003fc1dc0de06b830416f9009003881840a3d80dc068033410bca0d806803341920c6d9069017e0bdc44140060020007c03b01800a404155025c06e01f00c005e01b00b803bc41ca0dc06803341940c9d28144074036e060fe07201c80de064017ec531106941fc0e406002000c805e01f00c005e02d010007c02200eee07683a01ce0d0067832411c084d625a608f01780a803e010007c01d0007083401920b404f8213660c802400e806d88834a03101780466607f037819006602fd983800c003a01b6cc19c04e01d00db11030006801c00c4001fc0dc05e01f00f407603301800bc01dd00e2a0e5035019bc41820ba05b02cc0e2041fe07c83dc1dc0d006782d811dac4aa811e05d02d80bc05401f008003e00e8003e41ec0e006b02d4167b307f02e816c07eb5009c04c018404201fd625540a701b80bc054028013c09200e8003fc1f40ee06e82fad404001e20e106f034019a0410108047901be0cf065830413c04100f7703b01be0d006783341940c40476b10bf02000fe07d03c81b80bc05401f4001fe0f107703841a00c105f0282bf827803d6981c20d0066831011e084016804401bd08e060e403f81bc0c802fc4409e00f68030417a0b005682a412208c04255407403601a00c9063024400d69816bcc081ac40e77f06b81e80bc05c02d81280351f06b81e80bc05c02d8128035bb8d8a0d702d6b106b81680a90007f83d81dc0d605f6b83301960ab8003ec1c20d606802837c1ac09bd602df5835819e0cbe106e835813bfa0e106e835b841ba0d6066fe83741ac0cddd06b026f741ac0cbdf06e835bec1ba0d6,0x132212be1274121d11e111a5115c112c10b910460ff00fc00f670e8c0e1c0da90d520d150cd60c8c0c4f0c120bd30b490b0a0ab40a5109c4096d093008e40864081a079a073706c7064705d605b1053104d804b3044303dd03c503b10399033502d1029f026d022301f401aa018801730144011500e600b700880066004400220000) else (0x7f83e81f00f107703981c20d00608107f01f00f5042dfc10a07f02800c004001f008c001c20c904281440230a031008ff83f41e20ee06f02f816fe20ee07583841bc0d6067831b64040b520fe03f01cb2f06cc074036d600ce0274001fa0fa07c83b01ca0bcd904f025c10d7f03881b80b604f01f008003e0118f017808203e017807c034011ddc6c50bf02000fe06e02f00f8076037f107083701ae0c1048c001f20e807283601700b5d906971103c41ca0b805a82c005e027003e902000be05a82c0081888120010ec06082d41600ad05502335883f81c005f02a5f81fc07303881b808203ed8a0fe07003380bfac41c005f02a013ff01c008103f8107f81f008103081074a0ffd625a608f038007c02000f803b6283800be04f00fd800c205e02a8140041ac43661a508f01780a802000f803b7706942820f1072033c0fe030010004401da508f81b80c805101800bc05a020008803a5c07103700f805e02d015003b7c1ae0a6047022010fbb8d8a5540278134096047c441a5048007c01f97c2c00e0066032010005e02800838183f81c8072037819009f6004001840bc0550106940d406602d01580a9c5c1fc0fc03e01bc05fd04b4c0fc07c01840ba059f107703901c20cf052823b1106941fc0a803701840a203e017808003e011d626220d283f807c02f014808003e01100769c0d28330190051008e220d283f41e20e106f033c19bb30d283c41820be0580206000fd07a03c41b80bc056e941c20c105f0206000fd07a03b01c20bc04ef6907f03f01f0081038f4107e03e01020718002f81780b004c8103b81d80e606f834019e0ca064031015809c0470237b41740ae05602aeaa04780bc04b02380f804001f00765f07003300ba056d904001fa0f107703941b80d005ff883b81bc0dc06b833c19a08b,0x14af14321403139f1355133312dd127a12641232120011db1184115510e4108010000fb70f600f4a0ed70e8d0e680e120dd30d7c0d3d0cfe0cc20c860c700c0a0bcb0b810b0e0a8109f60992094908f008b1083e07e5079b0751070506ac065605bc052f04e3047d042603cf0392033b02ef02b0026601c20186011300d400630000)))) else (if page < 21 then (if page < 19 then (0x4400e2049014808002200ef107703b01c80de068033c19a0ca0427883b81c80de067833419408d0425380e206e02f016c09e04d0077c83d81e20e1064830416b6a013809802080840230007e83e41ec0e806082d7c41ca0bc05a82c015a08cd620e106c81fc0ee05401beb10bf02000fe06e02f015007c03b01bf883901a00cf04f82132f85801fc0d106782000a80500104001fe0fc07703781ba0d906b834019e09cd906901dc0e1068033c1220840277c83c41c20cf06082d0109e20ee074037819e0c90630310109bb8c441a50bf05e02c008003f81f40f207603401840bc020e2e0fe07c01e00de02fddc6220d281b80bc051017808003e011c441a505701780a002000f80471106942000f1070030415c07e00fda60d204001c20de068033818009002880f8070030010007c02200ef407603a01ca085c440c105b02bc0e203601880463c0b603f81780b4056010007c01c00acbe160078834419e08002f0140041e20d006082f01700b005782a41400910470210100071037014007c02c0107883981a00cf065032015e08e0436b12aa02000fe07903701780a803e01b808003e00ecbe57e08003c41c00d006082c00e2051c4457fa0020008203e01c00c005a02000ee5e0a002b010003e01c00c004001c00c55407702d810007e03601a80d0066028013c08203e01d80dc06002e014808003e01c008803b1100d0038018ba05b02000d0050027810407c030014808003e01d008803bc41c20c1058024411c088b50554088027013005001800b404001100765e09703041780b805a82a80dc03e01d80bc01d6003881840bc0570248104041d04d3865e0d2047c1dc0e106f83581a00c806082bc10006c03501a00cc0650280138060020b4c16007e0380190080028012004001ff107403241820b7054821fc41ca0dc0668328193fe0fc07c83c41ce0e406c58010006102a8140041a00cd06082c013a0910475f810007f03d01b80ae03ecbc0e105081035884441c008003f81500a003e010007c01d97817403ad6208003901b80c2054028013c07c02000f803ac208003901b80c205e02a014009e03e010007c01d9c05500f803e8e00a0035a40e406a0330192d0158014006ac04701b006002e00aa703380e406e02f015009e04d024803a9c07203701780b4054028013c03601700770835c10a07f0347f83e01e20ee07583841ad82085034554088014009a030014808002200e,0x1b9b1b441ac71a5719f3199d195118fa18a4184b17cb1782170f1684161315bd154d148c144013c0135a12e7120c11d0116a10ec10790f870f170e700df00dd80d670ce70bbe0b8c0ace0a7809eb095108ed07c4074406ee06a5064f060505af055805260499047403da0335030602e302a60278023001b2012700eb009500730000) else (if page < 20 then (0x1d08e2e0e503881bc09f0007f83e81dc0d705f6082c010a071024eb82780b401efe06b81f80b57c04001f40f40710308134079d08e2e12e07281ec0ee071037010407c02f0074001dc0be05802bc14008e0206941ca09e0480140061fa0ec07203841a00cf06482c40e169836614006002000fa05101f00c004169834a14006002000f205101f00c004197cb501600700330182091047022410808002f015c0a0020a401a00c2057028012408c0448002f81680b005682801080408003e417c0b40580280108040aa814e03701780a004f0070034013d041fc07ec44055d625a60d205802000ff05a021010006102f01500a004f0200082b805dd08d6217e080830410007f03881840bc05401f00835885f810007f03e81b80bc05401f00dc03ffa0f106082f81700b505802837c1820be05d82dc16b2803c81c408203001480980116a0aa811005a8140092030010004401de20e807283201700b505802a4121ac4b5016005a82000fa06102e81500a002000feb10b0040418208003081780a80500106b12d4058016a07103081780a8050024810404197cb50160070033016a08002e814004001faa811002800c005a029010004401d97c2c00e0068824410005e02800829011003401400920440180080022007cbe5a82aa04a02200d1034014009204101b80c0052020008e5f0b003801820b4058028012208e04202000bc0500104001e20ee07283341920b0e807283601ac0d00670334193e20cd05a02c014009104702135885801fe0fb05d82000c2054028008003f88c10007f03701840bc054028008003e00ef106f033c1940c604701c7a11c0c0d406603274235882000fe07d03c81c40de06102f0150041ac42c008003e81e40c205e02a0140041a408003fc1dc0b4050027c11d6a016a01c00c74238b83781a00cf04702100fe071037da60b002000c205e028008001a009d6216004001f40e206102f01500920410106b12aa04781fe0c105f81780a802000f803b11955036611e02a013c07c02000fd540bf81c40dc05e0278104040011dde17e07883341820a004001fc0dc06002d810407c01f8003841be0d006603241400990488212d402d408202100feb12aa027810007f03701500a004f01f008003ffe0fd07883b81d00e106783040835501d40de06e834019e08e0468224108006d625a82aa047813c09c04c02000fe06e02a00f804001f0076b01fc0e205e02c015c09e04902080dc02de20c906082d012208e0426230d204001dc0d00678244108060,0x1ca51c591c0f1bd31ba41b751b111a771a1319c9195918d918591798173416d0166c15f915d415bc14ee14d9143213a5134212f91295121511a5110b108b0ff10f640ef10e7e0e000d3f0c8b0c340bd10b6e0ae10a5409fe09bf092508a50841080f078f071c068f0602058f051c046803ea03ab031102a10214015300c900730000) else (0xee07203781a00cf0470213c41dc0e906f834019e0cd06482380e3a70b4c11007f039019e0cc05082100fc05101800a40400110074001e20ee074034019e0cd06482c011c084f1072037819e0cd0470213401920c105a02c012208e0420043c41dc0e8072834019e0cd0648244108048ee06f034019e0cd0578213c41dc0de067832411c084f1077037819e0cd0648213c41a00cd06202c015a0a0048823c109888120010cbc1b305d02da000f1072033c19a0b004201c34a100072030417c0b00500213c41dc0e8068033c19a0c90580238108070f1077834019e0cd06482441080710246803341920b0050024411c084d283c41c80cf05f02bc1099c07f02f807e000ff07e83b81c80de05f5d22d4dd02d3d7f04e0260038018d380cc02669c06401232f02d806d6a413c01eaaa0900086b0067013bc41c20cf05a02441080710277f83c41c80e105d82bc0fddc0e405f02dc1600af04702134a0e406082c415fd80e106683241680b00488230109dc0de0678324122084ee06f034019e0cd0470213401920b4058028012208e0084001fe0ee07202ec13fe20d006483101600a905002441099e0cb064831c1093e09104782133c12208f04267827c11e084f1076839819be20cd060827c12208c04200434a0f10748324158084cf057823c109a00c1057828012208caf04f823c109d00d006483101600a004882201080488003fc1fa0f907882d010807e03e01e00e2040e806683241820b405802a41220840087883a81d20c9f1076839815be20ef072033ffc1e20ef0727883bc1c80afd005802bc14009104657824411e0848a0430213901680ac0540297901680ac0528093a81cc0e4,0x133012da125d118f110410ae103e0fb40f5e0f080eb20e350e100dde0d7a0d160c8c0c0f0bac0b550b260acf0ab70a9f0a600a3b0a1609f109cc09a70982091f08c90866082907b90770071a06b7066d05fd05c1059205630534050504a20458042903e003b10334029c021f01f001c101920163013400eb00bc009a005e00220000))) else (if page < 22 then (0x3c41b80cd05802801320910478230109ac41e20e106b83341820a004882000fe07d03701b00c005402080f003f8883660c1010c001c20d006683241820b4058028012208402462201a0086fc101078838018206e030017ba11c5cddc5540a703941c00ce03881b80bc04f024803b6617e07002000fe07d03881b80c005e00fd540a7038019c0cc03881b80c005e027803b660fe06702e816c071037e2208003c41c00c005802800c001e008742311053819806e03201780a004f00f803b1103c41ca0b805a82c006e02f013f8833c17c0b0050027c1220848002d41600a00206603200e2051027e5e2aa06cc25c071037010406002f016803bc416a0b00500180080036c4411002800d006002d010004401d8883660c0038814406002f016808001d55025c07103700dc06002f016803b2f030006b8881820b1048ef03401680b0050027c122084e040f106082d4160084010e220670304162071030817809e020f905c82d71102000c205e0280104076037018008003e0110076701840be05400ff003381820b505702840e204101b007f8a6ecd89978aa812e05f02f01700b705a82100dc03001780a401dc00ce060028412207102080db1103801a00ce06002dc1680a104882100e204101d80c25c09104782100e206e02080ec05bfd800f207103081780ae05001067027812000f8003c41dc0ec06802d81600a7050024411d0007f83e41dc0be05c02dc16bd00d8a5540a703940dc05e02b814009e00ec440ac01669010206101d00daaa05840dc05e028013c060020008803ad315502c205e02800c004001f008e220d9838006c02100f8047110216000f607883b81d00d006683181600a6cbc1b301ae5e0d982d72f06902000ff077027c122084d380cc0264001e20ee06783341920b004702100e30007f83c41c80cf057c001fe0ee07203781680b3057f02070035c19805dff07e83c41c80de05f7703a01bc0d0067832418c0c40478212d3058019808003e81840bc050010007fb81c80cb05f02c015e08e0424001fe0e4068033c17dfe0e4070830416e0af,0x17ba173d16551623158b15661502144e13c3133612df125f11d2115f10fc10bf10830ff60fa00f2d0ead0e3a0e150de30d800d270cb40c920beb0baf0b320b270b1c0b110a5d09fa094608d508cf086b083c07b1074d06c0069b065e05de056b051204fa047c0457043203cc03a7032902df027b023c01f3017600f6009300490000) else (if page < 23 then (0xd6217e07f038010006e02a00ec06f978aa812e05d02d80dc030017803aaa05381980c803701780a004f0077f83841a00c1057828311047816a05e02d807c01d55023c11002f014006002000f804401db20d2040417f9782800c005d02b01000710107703b01d00e406e034019e0cd0578213b81d80e406e034019e0cd06382bc109dc0e406f034019e0af0426002780c2041010e9d0b004001f40f107603901be0d7067832c1820bc04f01c40de0418003fc1fa0f10770304176071afe11e03881bc0bc02000f803b8195fc2c20cf06081c40de05e010007c01d69c36609e00f77032c18e0be05802bc11c0848003fc1e20ee073037819e0c805f02bc11c071fc05d02b008203dff070834019c0c00508264108051ec06803341880a104eff83841800b5050e5f31104402000fd07a03841780ad0520140060020008803bfc1e20e106703241820a1028f8838419c0c906082d413c08003f81b80a804e01d808003e00e8f033817409002a008003e01000778834019c0cd064830412208003881b80d80680270104061e20d006683241820ad0500244109888aa80d006482c014009104602100dc05e02b80c005e02000f803a000ff078834019a0c906082bc122084c445540d983000e205101800bc05a02000fc001e20ee06803341920b00568280122084f1070837c19c0c104881c40a204e020807f5898881e20e106b83341820b4048821010007f03701b00a804100ff883701a00cd06402c0140091047822410900070837c1a00ce06482800fe07702b813aaa04b810007f03b01c40dc05e02080bc04001f0074001e20e1067032410007f037017809c04101c808003e01900778837819c0cd0648304170078038814406c011f106f034019e0cd0648230116084038eb131103c41bc0d0067833418c0c1050027013008b04001c40dc06002d810404000ef107083781820b405002100980488003fc1dc0e1068031c1820bf02601200830007883a419c0bc05d02e01640b005782ac14009104701fc0e204e02080dc05201ff1067030417e0af048013b1115501e20e405c02c015e0ab053021002200a004eb12aa047810007d03081780a0030010007c02200e8003a01ca0e006602e81700b504001fc0f8071037017a000fe07903881b80c205e02b8140041f00e00540180082039d2033c1940c9050027c134098047021b8019c0c80388147c41c80c105b82c015e08e0424b819c0ba03700c005e02d01370827c123a5048e941ca081038f883801a00cd06483001600ad050827812208e04262207083381820b704e824407602100fe220670304074036010f883841be0c104e826c12388819a09104681b80d803c01800bc05a00ec440e006082e416e07103701800820300178038010007,0x1f501edd1e6a1df71dae1d551cd51ca51c3f1bc21b451aef1ab319d81974190e1881184f17ec1754171816a8165f1623156214ff143413c31305129511ba113c10af10240f9a0ebf0e350daa0d030c370ba00b230a1409a40919080c07b6070f066805b6053904f00472043603d3036f034d03370307026301e30197014100b40000) else (0x1c0cd626230d906901e20cd06082fc1740b5057827810807f02f015009e04901f008403db205f82bc04201fd902fc1680af010c001e20e106782bc140084d6214103f815007803b01c00dc06401fc005f82bf1104402000af04801c008202000774235885f81dc0de068033c15e08404001fc0e205e02a00ef58858023c08003081780a002000f803aaa05040bc050018008003e0110077b03c41dc0e7067832414d5f812001f007c8015403e00fb083580fe05e02c015c08c03700fde00fe07903a01a0082037f1076834019e0cd057829c109d08d6217e07703781a00cf057823810808003f81c40bc05401bf7033c13c090038814403dd08d6217e07883841a00cf057823810808003f81c40bc05401b807f241680b0050024411d97c2c00e006401c40bc05a02a0104041ac410007f03881840a804f010003b480c003f81b80d805e01d80b404000cd600ce04f003fb819e0cd06502c012208e0460213b819e0cd06502c0140091047021311050018008001980c005a0290107f03800be01fe006603200e2051e405a02b015006c01800b801b3c1960c105f82bc01f9e0cb06082fc15e0910470210083fc0fc070034419e0cc05d02400e204100f803ff81c00d7066030417e0b605782400bc04a00f803f11024003e00fba04800e803e00fee068033c1980c6055823bb81820b405982c015e0a904702136611e08801780a0030010007c02200efe067017c03f9809c048023c11bfc0e004081c4083ca0ad05482981339781fe0f106f033c15f0007f83b81bc0d606082ef800fe05f00fe5e0a0833c15e091010007c01d97823c0cf057829c12208701b808003e00e005e5e3111698366140067830015e0a70458200060020f1070830417c0af050027c11c084038d540a783040bc050020808003e0110077410a783c41ca0e006703301680a104802100dc05e028010311053c1ca09e04801780a00200076ee0d9847813c05e027808001d0005f02d01600a70480224108040df067031c14e086e0610007703a01c00c905802bc11e08704201c40de04f02074108003c415e08404081c40c2040e0610007703a01c00c906302c015e08804201c40de04f0204001d80c105f02d41600ad055028377155029c06e02f014009e0490075a80b003f81c00ce05a81c40a80500270124082020,0x1a69194d191018d3187c17fc17da176716a6162615b3155d152b14fc148b143413d1130312ad11d211891109109610180fe60f760f060e930e640e280dc60d7d0d0d0c760bd20ba00b640b0e0a9e0a2009f109b50979093d08f1089a086b0805076b06c4064705c705060493042d03bc038002bf024c018b011a00a70000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1534 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3798 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x80000000000000000000200000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004001000000000000000000000000000000000000000000002000000002002842080004000001080000000401082004000000240000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3799 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3799 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3799 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3799 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3799 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3799 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3799 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3799 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3799 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3799 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3799 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3799 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3799 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3799 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3799 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3799 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3799 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3799 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3799 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<3799 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<3799 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<3799 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<3799 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 62, refAt (1472+i.val)<3799 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1534) : refAt i<3799 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3799, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1534) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3799, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1534
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83d02864000e17e2000384788000e04820003841a8000e0072000382cf8000e0a160003846d8000e0b62000382d98000e058e000385ec8000e0736000384178000e0b7e000382e18000e0826000381218000e16e6000381248000e06d2000385fa8000e11a2000385108000e0aaa0003820a8000e073e000382eb8000e0b360003811c8000e07260003811e8000e0722000382a98000e074a0003801b8000e072e000380588000e0006011785038045e0b2e011780068045e016e011781ca8045e115e011780828045e021e011780c58045e0d6e011785bf8045e0866011780998045e024e011780918045e0d7201178061826a2016f0a6f005bc096c016f0577005bc1434016f04af03fb4000e0162000385f88000e0482000381cb8000e11e20003841a8000e0072000382cf8000e0a160003846d8000e0b62000382d98000e058e000385ec8000e0b360003811c8000e07260003801b8000e048a000380fd8000e061a0003828c8000e016e000380fc8000e00be000380028000e0006011781ca8045e071a01178157818c2016f0471005bc02c4016f0bf1005bc0904016f0397005bc236c016f05b1005bc16cc016f02c7005bc00e4016f0bd9005bc0e6c016f082f005bc16fc016f05c3005bc104c016f0243005bc2dcc016f08f1005bc0924016f0369005bc2fd4016f08d1005bc0e74016f0a21005bc0e7c016f05d7005bc08e4016f0393005bc08f4016f0391005bc154c016f03a5005bc00dc016f0245005bc07ec016f0651005bc02dc022f0699008bc045c0293014900f1c1a3403c7094900f1c12dc03c702af00f1c205403c702e700f1c13a403c7068b00f1c284c03c7036300f1c133c03c7030f00f1c18fc03c704930501405261442014982e1805260826014985178052604e6014984578052603160bda808bc2ad4022f082f008bc16fc022f05c3008bc104c022f0555008bc1054022f0417008bc0e7c022f05d7008bc154c022f050d008bc196c022f07f7008bc09ac022f09f9008bc13740e8100b7818e802de08e200b783e8802de0c2e00b78286802de0cb600b78260820f201630bf10058c0904016303970058c23c4016308350058c00e40163059f0058c142c016308db0058c16c4016305b30058c0b1c01630bd90058c0da401630a210058c08e4016303930058c00dc016301fb0058c08f4016300b70058c1944016300b1008bc0c74022f0479008bc185c022f07d1008bc281c022f04c1008bc1434022f083d032d402de061600b781cb802de06d200b78510802de176600b7802f802de08f60a068058c2ad40163030b0058c2fc4016308f10058c0904016308350058c00e40163059f0058c142c016308db0058c16c4016305b30058c0b1c01630bd90058c0e6c0163082f0058c16fc016305c30058c104c016302430058c2dcc016302490058c0da401630bf50058c23440163039d0058c2884016302390058c0e4c0163023d0058c0e44016305530058c00dc016302450058c07ec016306510058c1a64016301e30058c1c94016302e70058c284c0163038f0058c027c016300110058c1ad4016301050058c02dc016306bb0058c02d40163033f0058c02040163055b01d04017e0642005f80f58017e071e005f804f8017e0022005f80908017e0d6a005f802f81ba200730bf1001cc09040073039b001cc20bc007305bf001cc170c00730413001cc090c007308db001cc2dcc007305b3001cc23c400730249001cc0da400730bf5001cc23440073039d001cc2884007302c7001cc08e400730393001cc20d400730553001cc0e9400730a49001cc00dc007305b1001cc07ec0073023d001cc09fc00730bbd001cc287c00730675001cc251400730bc9001cc14340073068d001cc13ac00730397001cc12dc00730a07001cc16a4007301b5001cc121c007309e7001cc0e3c00730651001cc05d400730121001cc1f0c00730aaf001cc1f44007301d5001cc0e8c007302b1001cc0ad414010037846d800de0b66003785b9800de11e2003785f8800de0482003785fb800de092600378248800de092a00378193800de15ee003785fc800de14920037841a800de12ea003782cf800de0162003781cc800de058e0037813f800de13020037801c800de006e09a08058c2ad401630bf70058c1254016308f10058c124c016304910058c2fc4016302410058c2fe401630a490058c25d4016308350058c167c01630a090058c166c0163039b0058c0c9c01630af70058c16fc016305c30058c104c016308250058c175c016302430058c236c016305b30058c07ec01630acf0058c14fc016309dd0058c08f4016305a30058c08e4016305c10058c02b4016300b30058c02c4022f0249008bc16c4022f07ad008bc04ac022f096d008bc0634022f017b008bc0624022f0149008bc0e54022f0285008bc2974022f069f008bc19d4022f0397008bc0e34022f030b008bc06b4022f00d7008bc1404022f0599008bc13bc022f0043008bc0334022f0709008bc045c13510149855a8052617e2014981218052617ee0149824a8052611b6014982d98052603f601498567805260a7e014984ee805260482014985fc805260736014981938052615ee014982df805260b8601498209805260f5a0149811c805260b820149811e805260b4601498478805260166014982d8805260256014984b6805260312014980c18052603020149841a805260b36014980568052601560149806c805261086014985fd80526072e0149808a805260a320149821080526083e01498277805260d56014980658052602ae07ba808ac2ad4022b07ad008ac10bc022b0431008ac1c64022b06d7008ac0314022b016d03dd401660242005983748016602920059837c8016600b20115823180456022a09a885fdc2ad417f70bf105fdc090c17f70bf705fdc125417f708db05fdc16cc17f701fb05fdc2b3c17f7053f05fdc277417f7024105fdc2fe417f7039b05fdc0c9c17f70af705fdc16fc17f705c305fdc104c17f707ad05fdc08e417f5) (ReplayFast.packedGroup 4 0xa490001c0da4000700370001c23c4000702490001c0914000708db0001c16c4000705b30001c2dcc000701fb0001c0b1c00070bf50001c2344000700390001c167c00070bd90001c142c000700030058c0b7c0163027b0058c09e40163094d0058c0e54016303970058c0414016301090058c04340163018b0058c2dfc016301350058c049c016301230058c26e4016309a90058c0e34016300c30058c26ec016305990058c1464016301d30058c0034016306310058c0c2c0d69000385f88000e11e2000381208000e106a0003801c8000e0b3e000382858000e11b6000382d88000e0b66000381638000e17b2000381cd8000e105e000382df8000e0b86000382098000e0486000385b98000e0492000381b48000e17ea000384688000e073a000385108000e0aaa0003820a8000e082e000381cf8000e0bae000382cd8000e0472000381c98000e047a000381c88000e0aa6000381d28000e006e000380fd8000e000600b18538802c6152600b181ca802c60162011780828045e021a011780c58045e16fe0117809a8045e024e011780918045e0ab20117841e8045e0b1e0117841d8045e0a1a011785138045e04ba0117825b8045e0b32011782d48045e01d6073c8058c0e540163039d0058c20bc016305bf0058c170c016304130058c0e6c016305530058c236c016305b10058c16cc01630b730058c23c401630bd30058c1afc0163099b0058c204c016303410058c0e8c016304b70058c220c0163))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5c30001c104c000705550001c10540007039f0001c175c000708350001c166c000702390001c0e4c0007023d0001c0e440007039b0001c154c000702430001c0e940007) (ReplayFast.packedGroup 0 0x70bf10001c09040007082f0001c16fc0007))))
def a0 : List (Nat × Nat) := [(1,0x1b206782fc15e01e), (27,0xd902fc15e021), (44,0x1d08e0617009602000e206e028013409203c01d80c005a00c), (47,0x15e0ab04f022c0e205002681040760300100078022008), (91,0x1e20ee068033c1980c9047022010e084), (138,0x6b10a704e80fe06e02a014009e04901e00ec01e00b)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4384ee8010e078a004384778010e075e0043829f8010e09ce0043803e8010e082a004382cd8010e0aaa004382a08010e0b32004383e78010e022e004380218014600a2011d809f81c22022b0ab5008ac15c4022b019b008ac04ac022b0117008ac0454023b044b008ec1134023b03c1008ec2454023b03ab008ec0ecc023b094f008ec01f4023b009f008ec02e401690117855a8045e0826011785e68045e0b86011782df8045e1496011784a18045e0ac2011785548045e0b360117803e8045e013e011783e78045e017200b4808ac2ad4022b098d008ac166c022b0943008ac139c022b05a3008ac2954022b096d008ac1684022b05b9008ac0614022b007d008ac027c01690109855a804260b26010981ed8042607ba010985268042607ce010982cd80426025601098209804260336098c8036c282400db0bf10036c23c400db02490036c236c00db05b30036c2dcc00db01fb0036c08f400db02c70036c2ef400db027f0036c2f2400db050d0036c287c00db06750036c11ec00db0a070036c121c00db06510036c2abc00db07d10036c136400db058b0036c28c412910045800180116006e004585f88011611e2004581248011611b6004582d8801160b66004585b98011603f60045811e8011604860045811c801160676004580a080116120600458022801b600da0109850480426143e0109833a804260212011581638045617ea011585de804561792011582868045609d6011585e180456140e0115834f80456090e011583e88194202130ab50084c0cec021306750084c0c2c021301470084c0504021301430084c04e402130bad0084c0424022b0591008ac0efc022b0a45008ac1004022b03f7008ac0f6c022b059b008ac25b4022b069f008ac06b4022b0599008ac05ec022b03a9008ac010c022b007d038440426175a0109819d8042601ae0109806f804260826010982aa80426082a0109829f80426022a0109808482772022b03eb008ac297407b90109855a8042601be010982098042602120115852e804560a72011583d580456077a011582cd804560fae011580bc825b202130ab50084c164c021303bb0084c166c0213096d0084c15040213017904254037e152a00df852e8293200db0ab50036c011400db0bf10036c236c00db05b30036c16c400db01410036c240c00db01430036c04e400db00030036c00dc00db08f10036c092400db0b730036c07ec00db023d0036c090c00db02390036c090400db006d006fc2eb401bf0b25006fc2ac401bf07a5006fc037401bf0b4b006fc29a401bf038b006fc0df401bf0179006fc16fc01bf096d006fc104c0b85006d8163801b61442006d85fa801ae00d6006d843c801b601d2006d8070801b6152603808035c0f7c00d703850035c2a4c00d700e301f64011617e20045846d801160b66004582d8801160282004584818011611e2004581248011616e6004580738011601b20045807280116008a006b81c2801ae17ea0b248022c236c008b05b10022c037c008b00e50022c0364008b0bf10022c16cc008b01410022c240c008b08f10022c0924008b0b730022c090c008b006b0022c1554008b04150022c16ac008b053f0022c2fd4008b09dd0022c0fdc0089006b8504801ae17e2006b8478801ae0492006b846d801ae0b66006b80fd801ae0826006b8475801ae152a006b8163801ae177a0bc88022c2fc4008b033b0022c23c4008b02490022c287c008b08db0022c16c4008b00df0022c0394008b00d90022c16cc008b01410022c240c008b013d0022c050c008b01390022c000c008b0b730022c08e4008b05550022c1054008b05ab0022c14fc008b0bf50022c2cf4008b03e90022c188c008b07590022c06f4008b080b0022c1d4c008b0b59057e4000e156a0003801b8000e17e2000384788000e04920003846d8000e0b62000382d98000e03f60003811e8000e04860003811c8000e0482000381b48000e074a000382a98000e105e0003841a8000e0736000381c88000e0726000382df8000e0b36000382e18000e082600038001801160fd2004581cc801160256004584b6801160316004580c280116132a004581bd8011614120045801c80116143e0045833a801160212004581ca8011601b20045855a8011617e2004581208011611e20045846d801160b66004582d88011604920045801b80116047a004581c8801160472004581c9801160486004581d280116073600458417801160b7e004582e1801160006004583f4801160826004582a9801160732004580958011612da004580c280116106a004582cd80116132a004581bd8011606d2004585048011603160045801c80116143e004580fd801160cea0045808480116072a004580c480116030600458022801ae1086006b81cb801ae037a006b80db801ae071e006b82cb801ae013e01148022c2ad4008b0bf10022c0904008b08f10022c236c008b05b30022c16c4008b02490022c00dc008b023d0022c0e44008b02390022c0e4c008b02430022c0e94008b039b0022c20bc008b05bf0022c170c008b00030022c1fa4008b04130022c154c008b03990022c04ac008b096d0022c0614008b08350022c166c008b09950022c0dec008b03690022c2824008b018b0022c00e4008b0a1f0022c07ec008b06750022c0424008b03950022c0c2c008b030f0022c05f4008b017b0022c0634008b05550022c1054008b039f0022c175c008b02450022c21cc008b00590022c252c008b038d0022c01b4008b007d0022c0474008b054d0022c1404008b07090022c047c008b004504d44016611b6005982d88016611e20059803580166013e00588084c2ad4021305530084c0da40213069f0084c06b40213038d0084c281c0213006d0084c01f4021301b50084c02d40213009f01c7402c60cea00b18417802c60b7e00b182e1802c6082600b181cd802c60aa600b18524802c606d200b181ce802c6136e00b1835f802c6138600b181ca802c614ba00b184f3822120073033b001cc0a1c1379) (ReplayFast.packedGroup 3 0x4380fd8010e062600438021801460ae6036e8021c2ad4008700450021c000c008700370021c2fc4008708f10021c0924008708db0021c16c4008705b30021c07ec0087023d0021c090c008702410021c28240087006d0021c2eb4008701090021c0a14008709830021c29740087069f0021c287c008706750021c0c3c0087030b0021c06b400870a070021c06d4008705710021c010c00a305910028c0efc00a30a450028c100400a303f70028c0fa400a303a90028c0ec400a3059b0028c066c00a3007d0028c027c00a301210028c166400a300b50028c008400a300b90028c02f400a30bf30028c1b1c00a3009303744010e156a004382b88010e140e004381868010e175a0043808a8010e0816))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x93801b8024e11b6009382d88024e0b66009385f88024e0482009385928024e1562009384728024e0d920093801281eea00a30ab50028c0dd400a30a9f0028c0d9c00a303790028c240c00a3036b0028c23dc00a305bf0028c066c00a301350028c23ec00a305c30028c104c00a307c504b64010e17e2004384788010e04920043846d8010e0b66) (ReplayFast.packedGroup 0 0x24e156a009380bc8024e0006))))
def a1 : List (Nat × Nat) := [(1,0xd902fc15e01e), (28,0x32f85801e20d104882000bc020), (33,0x3640bf057824409003b), (34,0x1b205f82bc0a203b), (40,0x7f03c41820b604802140e205002080ec04001f), (44,0x74238186c82e012c04001b80a004d02480ec05a00c), (53,0x8003c41dc0e006782c012008e04201c40a2048), (54,0x3640cf05f82bc122084), (73,0x35886c82fe0ce05f82bc12006e02f015006e011), (88,0x5801c00d006082c014009e04882380e205e028010404001e), (111,0x69c06802c01400910470210098048), (132,0x1fc0ce06402780e2050024010404001f), (139,0x6b006702d81580a804f02000bc04101d80c004001f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x135008f4024e17e2009381218024e11b6009385b98024e0b66009384788024e0492009380018024e047a009382d88024e006e009380228024e0086009380288024e0242009381c58024e012603e68090c2f1402430bf505d64024e0006009385f88024e0486009384ee8024e0a7e0093820a8024e0aaa009382098024e0b86009382df8024e176e0093811e8024e078a009384788024e0a160093846d8024e0b66009382d88024e006e009380228024e00a2009381248024e16e6009380498048617ea012185d480486159204088049c2ad401270bf10049c23c40127050b0049c0114012700370049c000c012702430049c27740127053f0049c1054012705550049c104c012705c30049c16fc01270bb70049c08f4012709430049c166c012707cf0049c00cc012706d10049c1adc01270b970049c0f14012708db0049c16c4012705b30049c08e4012703230049c2c94012709df0049c0d3c012701330049c04d4012701370049c04a4012701250049c2b24012704090049c0a0c012700930090c0abc024305610090c24e412790093855a8024e17e2009384788024e0a16009380228024e006e0093811e8024e0486009384ee8024e0a7e0093820a8024e0aaa009382098024e0b86009382df8024e1286009382cd8024e0006009383e78024e0066009383688024e0616009381228024e11b6009382d98024e16e6009380fd8024e0482009381738024e01260121815e80486144e0121808b8048603aa06308049c2fc4012708f10049c142c012700370049c1b440127030b0049c1adc012702430049c27740127053f0049c1054012705550049c104c012705c30049c16fc012709430049c166c012702450049c236c012705b30049c07ec01270a4f0049c161c012709010049c284c012705610049c07540c610011855a8004617e200118478800460a160011812180046047a0011846d800460b66001182d880046006e0011800180046008a001180218004600a20011812480046048a001185b98004603f6001180cd80046024200118049800460826001182e180046149a001182df800461496001184a180046176e001182cd800461592001185cb800460f9e001180198004602f20011835b800460da20011800880526164a014980958277a00230ac10008c2afc00230ab50008c1b440023030b0008c1adc002309430008c166c002302c70008c288400230bf50008c09ec00230a930008c16ac002305ad0008c100c002303ed0008c2384002304170008c175c002309010008c00440293012700a4c048c0293056100a4c2aa40293055900a4c0abc0293063100a4c1634029302e700a4c1974029304d905094048614b2012185fa82e8201270ab50049c1554012704150049c14fc012708f10049c236c012705b10049c066c01270bf10049c090c0127023d0049c16cc012700370049c000c012700450049c010c012700510049c0924012702450049c2dcc012701fb0049c08e4012701150049c024c024305a30090c292c024309430090c2edc0243059b0090c212c024301070090c05e40243012100a4c0d3c0293012b00a4c2c9402930a2100a4c2fd4029300bd02d540486156a012182aa8048611e20121846d804860b62012180cd8048600060121801b8048617e201218124804860b66012185b9804860482012184c6804860f7a012185928048617ea05aa808ac2ad4022b08f1008ac236c022b05b1008ac066c022b0bf1008ac142c022b0243008ac08f4022b05b3008ac00dc022b0003008ac0114022b0051008ac0924022b0b73008ac13fc022b0be3008ac166c022b0b97008ac1f3c022b0107008ac00cc022b08ab008ac1adc022b06d1008ac16ac022b0bf5008ac2c94022b012b04ef4024e0aaa009384788024e11b6009382d88024e0336009385f88024e0a16009381218024e047a009382d98024e006e009380018024e008a009380218024e00a2009381248024e048a009384398024e16e6009380fd8024e04720093808a8024e0126012181a780486025601218592804861442012185fa804860b560121808e80486023e012182df80486176e0ac8808fc2ad4023f0555008fc16ac023f034f008fc1054023f053f008fc2094023f05d7008fc066c023f05a5008fc2a4c023f05c5008fc02f4023f015f008fc05d4023f011f0090c0b4c024302ab0090c1d44024301510090c269c02430bdf0090c1b04024307530090c152c02430353029e4047e04f6011f81a78047e0aaa011f820a8047e0a7e011f820b8047e104a011f82eb8047e0336011f81738047e10ca011f826e8047e1426011f81588047e0ea6011f85ac8047e02ca09f4805ec1694017b0a93005ec1afc017b06bb005ec2214017b00bd008fc2acc023f02ab03a8404760aaa011d82d580476082a011d829f804760316011d80bc8047617d6011d835f804760d76011d85db8047617ca011d82df804760b26011d805e804761526011d815580476110a011d855981d4201270ab50049c1554012704150049c14fc012708f10049c236c012705b10049c066c01270bf10049c090c0127023d0049c16cc012700370049c000c012700450049c010c012700510049c0924012702450049c2dcc012701fb0049c25b40127018b0049c05e401270093008ec0b1c023b0a21008ec2fd4023b05ab008ec2fac023b06bf008ec1aec023b0bb7008ec2f94023b05bf008ec164c023b00bd008ec2a4c023b02ab008ec2214023b0ab303a840456156a011582aa80456082a0115829f8045611e20115846d804560b62011580cd8045617e20115812180456047a011582d980456006e0115800180456008a011580218045600a20115812480456048a011585b98045603f6011581a580456026a011584b6804560316011580bc80456012601158163804561442011585fa804560b56011585f5804560d7e0115835d80456017a011582df82eda017b033f005ec1694017b027b005ec2a4c017b02e7005ec2194017b0725005ec2214017b00ed005ec156c0ea1) (ReplayFast.packedGroup 3 0xa470021c0314008705390021c1eec008708e50021c1ed40ae90011855a80046008a0011800180046006e0011846d800460b62001182d98004611e2001185f880046048200118021800460126001180cd8004600220051853480146070600518523801460b7e005182e18014608260051802880476164a011d80958263200a30ab50028c010c00a300930028c004400a30a690028c16fc00a305c30028c104c00a30bf10028c08f400a3037d0028c0e0c00a308f10028c236c00a305b10028c066c00a302430028c2dcc00a305b30028c092400a300030028c00dc00a300450028c0144023b0121008ec0914023b0873008ec07ec023b0239008ec0b1c023b0a21008ec2fd4023b011d008fc25b4023f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x43846d8010e0b66004385928010e0486004385b98010e11e2004381248010e0006004382d88010e03f6004380088010e13f6004380908010e008a0043801b8010e0482004382aa8010e00860051808a80e0a00870ab50021c2094008705550021c04ac00870ab10021c066c008707c90021c263400870bd10021c1b840087090b0021c166c0087) (ReplayFast.packedGroup 0 0x10e17e2))))
def a2 : List (Nat × Nat) := [(8,0x1b205f82bc09003b), (33,0x35886c819c0bf05782400fe03b), (94,0x74132f85802000fe07883b81c00cf05c02d816008e04202000e206102f0140090020), (138,0xdde1b205f82bc12007f02f0154076011), (144,0x8003f81e20af05002100be01f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x119036640266156a009984a18026613b6009982cd8263201270ab50049c16fc01270a4b0049c276c12d9006f855a801be0336006f8021801be082a006f829f801be0826006f8475801be179a006f82e1801be0b7e006f8525801be1286006f82cd801be0f9e006f8069801be02f2006f85bd801be0e3a006f8361801be1362006f80a8801be06a6006f80b2801be0ea2006f83a9801be05d6006f815d814f200870abf0021c2ad4008705550021c104c008708eb0021c2f34008705c30021c04ac008705bf0021c292c008708e10021c250c008701790021c166c0f9d0019855a8006615860019856080066157e0019846d800660b62001985f88006603f6001980088006613f60019800a8006600da00198504800660486001985b9800660b6600198478800660492001980018006602420019802280066006e0019811e800660482001984ee8006608020019829f80066082a001982aa800660826001985e6800660b86001982df800661286001982cd800660f9e0019808380066019e001980648006601a6001985c18006602760019809980066026a0019809b80066025200198092800660f7e00198428800660b9e0019800b80066050e0019849b80066143e0019818580066061e0019800c8010e149e004380618010e0d960043845981ae2003301bd000cc06dc00330117000cc06ac140d0017855f8005e13ba0017829f8005e082a001782058005e11de001782048005e0f3a0017835f8005e12620017807a8005e0f72001782e38005e01fa001785468005e134209b0800ac2fc4002b0243000ac236c002b0b73000ac16cc002b08f1000ac0924002b0003000ac16c4002b01fb000ac0044002b09fb000ac0484002b0045000ac00dc002b023d000ac0144002b05c3000ac104c002b0555000ac1054002b053f000ac2774002b0bf1000ac08f4002b08f1000ac00dc002b0003000ac0114002b0011000ac090c002b08db000ac2dcc002b05b3000ac0924002b05b1000ac07ec002b09fb000ac0484002b0051000ac170c002b0413000ac1554002b0415000ac105c002b0825000ac175c002b0335000ac21cc002b0239000ac0904002b019b000ac010c002b02c7000ac2884002b0bf5000ac16ac002b0015000bc29a4002f059f000bc0e0c002f0017000cc26b400330127000cc048c00330b61000cc156400330969000cc22bc00330bd3000cc266c00330099000cc267c00330813000cc0e2400330267000cc0aec003307f305b34005e156a001785f88005e047a0017800a8005e06fa001785238005e07060017846d8005e16e6001782d98005e11e2001781248005e0b62001780fd8005e0022001784fd8005e0086001785fa8005e006e001780018005e008a001781218005e0242001780288005e0b86001782098005e0aaa001782d58005e1442001781638005e0336001784128005e0bae0017820a8005e066a001784398005e0472001785df8005e0132001780c58005e12da001780998005e026a001780938005e02460017804e8005e13520017816b8005e04f2001785dd8005e0702001780618005e0f82001781a08005e110a001783138005e02ae001781a981b02002b0ab5000ac236c002b0b73000ac16cc002b0bf1000ac23c4002b0249000ac16c4002b01fb000ac0044002b09fb000ac010c002b0bf5000ac08f4002b0037000ac000c002b0045000ac090c002b0121000ac0144002b05c3000ac104c002b0555000ac16ac002b0a21000ac0b1c002b019b000ac2094002b05d7000ac1054002b0335000ac21cc002b0239000ac142c002b0115000ac01bc002b059b000ac250c002b05a3000ac024c002b0bbf000ac0264002b0105000ac0434002b010f000ac062c002b096d000ac04cc002b0135000ac049c002b0123000ac26a4002b009d000ac0b5c002b0279000ac2eec002b05c5000ac030c002b0015000bc16a4002f00c5000bc2794002f033303484005617e20015811e8005611e20015801b80056000600158022800560022001581218005611b6001585b9800560b6600158124800560b62001580fd8005613f6001580908005600a2001582e280056002e0015800a800661226001982858006617ea0019819c80066066a0019819e80066177200198442800660cca001983a480066003206b08062c1fc4018b08030313402760aaa009d820a80276082e009d8412802760bae009d84cf802760a1a009d819980276096e009d82d48027601d60be0804cc25a401330bd3004cc1a340133050d004cc12dc10250093855a8024e1286009382858024e0b86009382098024e0aaa009382d58024e03360093820a8024e0a7e0093820b8024e104a009382eb8024e066a0093848e8024e135a0093835b8024e024e009380918024e16c2009381878024e0ab20093835f8024e12d2009384578024e1336009382c78024e0682009383a98024e057606468037c2ad400df05c30037c104c00df05550037c16ac00df019b0037c105400df053f0037c105c00df08250037c175c00df03350037c147400df07cf0037c247400df01070037c05e400df06b70037c1afc00df07bd0037c25a400df08af0037c266c00df030f0037c0d0400df01270037c048c00df07530037c156400df02bb0037c163c0c8d0051855a801460b7e00518525801460b7a005184a18014611aa005185db801460b6e005182cd801460a160051852a801460f9e005180198014601320051839b8014613960051835b801460da20051852980146000a005182da801460a32005182dd80146005a0051821580146013a0051803781c0a00870ab50021c2fc4008702430021c236c00870b730021c16cc008708f10021c0924008700030021c16c4008701fb0021c0044008709fb0021c0484008700450021c00dc0087023d0021c090400870b250021c2ac40087012b0021c010c00a304130028c170c00a305bf0028c250c00a308d50028c166c00a3050b0028c2e5c00a307cf0028c151c00a306db0028c00cc00a305190028c10b40d6d) (ReplayFast.packedGroup 3 0xcb80b68032e0d8e00cb800e8032e0196011584db804560b56011582498045609220115835f8045601fa0a508065c204c0197030f0065c237c019703410065c1294019708230065c032c022b0539008ac26c4022b0295008ac06f4022b0491008ac2d64022b05df052840436066a010d840e804360f76010d85e980436004a010d84c280436067e010d8316804361006062a8067c2ad4019f01890067c1b24019f06d30067c1cac121100c9855a8032609fe00c9848a803260b3607ce804ec2ad4013b0825004ec175c013b0415004ec041c013b00c9004ec05e4013b076b004ec1b0c013b07bd004ec05ac013b05ab004ec24dc013b030b004ec25b4013b0155004ec1144013b0453004ec26a4013b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9d82d9802760b62009d812480276006e009d800180276008a009d800880276066a009d84fd802760486009d809080276002a009d85048027600da009d800c8027600de009d80cd802760086009d811c802760132009d82d180276013a00c982df80326019200cb84c68032e12da00cb82cd8032e031600cb801c8032e143e00cb80868032e0062) (ReplayFast.packedGroup 1 0x276156a009d85f8802760482009d811e8027603f6009d84788027611b6009d85b98027610e6))))
def a3 : List (Nat × Nat) := [(10,0x1b205f82bc12003b), (11,0x2c00fe07883801600a0048823810808003f01c40bc0500278124082020), (12,0x1b205f82bc0fc03b), (33,0x1bb819c0b604f02000fe07102f00ec04001f), (40,0x19781820b604801780a004902080ec04001f), (55,0xd6010007883381900bc05b02c014009e048823810807f03881b80bc05002080ec04001f), (73,0x6b132f05f816c08003f81b80bc03b), (76,0xd6262204f02000fe06e028013c04001f), (78,0x3640bf05781b809e03b), (98,0x2000fd076037c1ac0bc), (103,0x5fc23c07203701780a8050027808003e00e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b10008c129c002303270008c0d7c0023046f0008c175c002301fb0008c0044003303cf000cc251400330015000cc041c0033018b000cc1f6400330bdb000cc2efc0033050d000cc0ccc00330785000cc12dc00330849000cc16a400330579000cc03b417c1001582e1800560826001582aa80056082a0015829f8005613b60015805e800560d760015835f8005601d60015807a800560f760015807e824ea00230ab50008c2fc4002302410008c0014002300030008c0d84002305eb0008c15ac002304950008c28840023023d0008c08e4002303b90008c1524002309430008c166c002302430008c211c002308290008c2d7c002309db0008c299c002305c30008c104c002307c50008c2bec002304df0008c16c4002305b30008c0d7c0023046f0008c175c002301cf0008c2f5c00230bb50008c05e40fb10005855a8001617e20005811e800160472000581dc800160006000581b0800160bd6000582a4800161286000582cd8001609be000582d9800160a1e0005812180016108e00058120800161052000585af8001613b600058533800160b8600058209800160f8a0005857d800160b62000582538001609520005824a8001606be00058237800160bae000580fd800160c26000581ac80016059a000581838001606020005818280016079e000581ea800160af2000584ea80016134e000580c580016128e000584e2800160622000585db800160f9a000585df8001601c2000585e480f2200070ab50001c2fc4000701fb0001c08f4000702430001c08e4000702410001c236c000708f10001c2dcc000705b30001c16c4000702450001c0924000700370001c000c000b00110002c0ee4000b03cd0002c0db4000b091b0002c0f5c000b056f0002c0484000b05c30002c066c000b059b0002c104c000b05550002c1054000b053f0002c0054000b02c70002c2884000b0bf50002c01b4000b03cf0002c2ed4000b037f0002c1f64000b050b0002c03a4000b01070002c00cc000b06d10002c02f4000b06bb0002c25fc000b030b0002c0014003300f3000cc0e9c00330599000cc0f4c003301d3000cc0ab40c610015855a800561236001582e1800560826001582aa800560ade001582cd800560336001581e6800560796001583d3800560256001585e8800560fb2001584c68005602f20015806b800560aae001584e9800560792001582ba81eea00230ab50008c000c002300370008c2fc4002308f10008c0924002308db0008c16c4002305b30008c2dcc002301fb0008c08f4002302430008c0904002300450008c0044002b09fb000ac0484002b0015000cc28240033006d000cc0064004b019b0012c010c004b04150012c01bc004b034f0012c04ec004b01330012c04d4004b012b0012c049c004b01230012c1644004b05a70012c0efc004b03fb0012c2914004b03f70012c166c004b05c30012c175c004b05bf0012c26a4004b009d0012c0094005300290018c01fc006301070018c042c0063003103ec401fe07f2007f82d3801fe0b86007f82df801fe0b7a007f82db801fe14aa007f81fb801fe1702007f835f801fe01f2007f84d880fa200530ab50014c2fc4005302410014c08f4005308db0014c16c4005300370014c000c005302430014c2dcc005305b30014c23c4005302490014c07ec005300110014c27ec005301210014c00540053006d0014c00640053019b0014c010c005304150014c14fc0053006f0014c04ac005303bf0014c0274005300450014c0d3c0053013b0014c04cc005301350014c049c005301230014c169c00530a450014c0fdc005305910014c166c005303fb0014c175c005309a90014c00940053016d0014c1b04005301510014c1d44005303510014c2824005302390014c213c005302450014c21cc005302870014c25bc0053055b0014c0b4c005302ad0014c2abc005303a90014c2c9c0ca10025855a800960b86002582df80096082a0025829f800960b62002580cd80096066a002582d980096103a002583dd8009602ae00258012800a60d82002980b2800a60ea600298014801fe0d8e007f8083801fe1262007f82d5801fe050e007f8406801fe125e06228014c2ad4005300250014c00b400530029003fc025c00ff0091003fc146400ff00c7003fc030400ff06f1003fc01fc0187007b049d40306156a00c180608030e0bc600c3805a8030e01e200c3803d824ea013b0ab5004ec236c013b05b1004ec0064013b006f004ec049c013b0123004ec2fc4013b0241004ec08f4013b0037004ec000c013b0243004ec2dcc013b05b3004ec23c4013b0249004ec07ec013b0011004ec27ec013b0121004ec0054013b006d004ec066c013b0043004ec1054013b012b004ec0fec013b05d7004ec26a4013b05a7004ec170c013b05bf004ec1644013b059b004ec0fdc013b0a45004ec0efc013b0135004ec2824013b0045004ec062c013b0187004ec05e4013b0183004ec1f64013b0031004ec1eec013b0025004ec24c4013b06c7004ec16ac013b042f004ec0a1c013b0937004ec165c013b0519004ec287c013b030b004ec06dc013b0423004ec1eac013b00c30365401be156a006f85f8801be0482006f811e801be11b6006f82d8801be006e006f8001801be0486006f85b9801be0b66006f8478801be0492006f80fd801be0022006f84fd801be0242006f800a801be00da006f800c801be0336006f8021801be082a006f8504801be066a006f8022801be10e6006f803780276104a009d82eb80276013a00c982c8803260b4e00c981df8032607ee00c982cd803260b8600c984b6803260b7e00c980c58032602f200c980c68032602fa00c980c1803260fb200c98018803260f7600c9801280326126200c98363803260b5600c9821780326050e00c982cb80326143e00c980db80326036a00c98187803260f5600c9802c80ec200630ab50018c00c40193016d0064c1b1c0193041f0064c0074019305190064c10c4019306d70064c1b54019304430064c02841275) (ReplayFast.packedGroup 3 0x11811e800460472001180018004614ce001182e1800460826001182aa80046082a0011829f8004606c2001182f58004609be001182d9800460a1e001182d880046092a0011812180046108e0011812080046058e00118510800460ad600118008800661712001980c980066032a001982d58006607aa001982bc800660a6e001984268006612e600198153829fa00230ab50008c2fc4002302410008c0014002300030008c0d84002305eb0008c15ac002304950008c2884002304df0008c16cc002302c70008c091c0023023d0008c08e4002303b90008c1524002309430008c166c002302430008c211c002308290008c2d7c002309db0008c299c002305c30008c104c002307c50008c2bec0023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x943000cc166c00330011000cc1e9c003307d9000cc034c003304df000cc16c400330aed000cc17ec00330005000cc091c00330555000cc10540033053f000cc16cc0033050f000cc12b4003304a7000cc125400330143000cc2e2400330195000cc210c003305ab000cc15e4003303c7000cc0a3c003302ab031e4004617e20011800280046048e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5eb000cc152400330afb000cc08f400330239000cc0ee400330241000cc20a400330b5f000cc090c00330847000cc276c00330a67000cc170c00330413000cc1f140033) (ReplayFast.packedGroup 0 0x330ab5000cc000c00330bf1000cc0d840033))))))
def a4 : List (Nat × Nat) := [(1,0x6c817e0af), (2,0x5f82bc14003a), (8,0x6782fc15e03a), (10,0x65f31105802000fe07883b81c00cf05c02d816008e04202000e206102f0140068020), (12,0x5f82bc10203a)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x110012c103c004b00250022c0b24008b02c10022c2834008b08e90022c0ba4008b07f30022c203409f50025855a80096157e002582aa800960826002582e180096123600258008800960632002582df800961286002582cd8009603fa002580128011606860045829b8011611d6004585e6801160f9e004580698011617060045836d801160dc200458084801161166004581418011605560045854a80116057602e68012c2ad4004b05550012c104c004b05c30012c246c004b00110012c0c64004b05bf0012c250c004b059b0012c07f4004b00250022c00a4008b0a4d0022c00dc008b08eb0022c2f34008b0bad0022c1f3c008b00d305c1400de000600378510800de04fa00378346800de16ba065e8018c073c006302870311400a60506002984bb81c4a004b03190012c104c004b05c30012c246c004b01fd0012c000c004b07850012c00940053080d0014c17dc005304c10014c1314005304d70014c0a8c005306ad0014c18dc005306390014c11c4005304750014c0c84005306410014c288400530a090014c225c00530bad0014c0144005302f50014c1e0402110025855a800960f0a0025818c800960826002582e1800960b7e002584a1800960b36002580fe800960006002584fb8009609660025834e80096149e00258012800a60ca60029840c800a6135600298475800a6179a002985d6800a612f20029806981f3a004b04130012c170c004b05bf0012c250c004b059b0012c0c44004b0a210012c2824004b08eb0012c2eb4004b038b0012c2e5c12f10011855f80046156a0011818c800460aaa00118209800460b86001182df800461286001182cd80046000600118162800460a5200118351800460cfa001185d2800461516001183fa8004611d6001185e680046068e0011840f800460966001183ae800460f9e00118227800460d3a00118069800460bae0ae88006c000c001b09dd0006c1d4c001b07510006c0b14001b05290006c1a8c001b067d0006c0bc40fe9000584788001611ae000582ca80d8200070bf10001c2ad4000702410001c08e4000702430001c08f4000701fb0001c000c000b03610002c299c000b08470002c17ac000b05c30002c124c000b04df0002c1244000b04950002c20a4000b04a90002c1524000b04a70002c12b4000b04ab0002c104c000b05b30002c16c4000b0b5f0002c16f4000b09430002c276c000b0afb0002c1554000b07c50002c143c000b05b70002c166c000b04150002c2954000b053f0002c0014001b000d0008c0d64002301430008c051400230b890008c064c002306130008c16ac002307530008c073c002308d50008c2edc002307cf0008c00cc002309350008c2d441551000d8002800360006000d85f88003606c2000d82f5800360a92000d84a1800360b36000d826f800360b66000d828780036047a000d811c8003614ce000d82e1800360826000d82aa8003615f6000d84ed800360482000d84148003616be000d82d880036094e000d825480036092a000d8248800360926000d81af8003608de000d82eb800360486000d84238003603f6000d8006800460b56001180088009614d20025850480096004a0029819d800a601c200298072800a6128a002982fe800a60afa0029812382972004b0ab50012c2fc4004b00030012c0d84004b05eb0012c1254004b05490012c0904004b023d0012c07ec004b02390012c090c004b08470012c0d7c004b046f0012c175c004b04930012c1244004b04a90012c129c004b0a670012c170c004b04130012c137c004b05b10012c20a4004b0b5f0012c276c004b0afb0012c16cc004b050f0012c250c004b059b0012c0014004b000d0012c0044004b0a690012c2824004b05550012c16ac004b04f70012c16f4004b05b70012c2954004b07c50012c12b4004b00190012c184c004b00250014c041c0053018b0014c212c005305410014c17ec005302c70014c15ac00530bed0014c2efc0053050d0014c1e14005304b70014c2124005305a90014c1fc4005308030014c15e4005306210014c2c74005309a701e1400960b8600258209800960aaa002582d580096082a0025829f8009609be002582d9800960d7e002581a0800961382002584e38009609da0025815d81d4a00330ab5000cc27540033018b04e240046156a001182aa800460b56001183e28004606260011828e800460c3a001183e7800460c26001180bc82752001b0ab50006c000c001b00050006c13dc001b0bf10006c0d84001b05eb0006c1524001b05bd0006c16dc001b0a550006c250c001b059b0006c137c001b05b30006c143c001b02390006c090c001b023d0006c211c001b02410006c20a4001b0b5f0006c276c001b0a670006c170c001b04130006c1f14001b0afb0006c16c4001b04ab0006c129c001b04a90006c1254001b04910006c124c001b01fb0006c0d14001b0add0006c073c001b08d50006c2edc001b09510006c1f3c001b00330006c0044001b09350006c1adc001b06d10006c2aa4001b030f0006c25c4001b060b0006c1834001b01f90006c2c8c001b02bd0006c00340bf90011855a8004617e20011811e8004604720011812180046000600118423800460482001181b0800460bd6001184148004616be001182a48004613b600118533800460b8600118209800460f8a001184a1800460b36001180028004615f60011826f800460b66001182878004603f60011827b80046068a0011856e80046039e001185db800460f9e001180bc8004611aa001182d880046092a001181af8004608de001182eb8004606760011806e800460bf600118163800460a6e0bec8002c2ad4000b00030002c2fc4000b03610002c17ac000b05490002c250c000b059b0002c2bec000b09db0002c0904000b08290002c2d7c000b04df0002c16c4000b023d0002c08e4000b0a670002c170c000b04130002c090c000b08470002c001400230011000cc17ec00330aed000cc0064004b098d0012c1de4004b00dd0012c073c06fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x450008c0044004b00250036c103c00db02330036c08b400db024b0036c149c00db09630036c048400db02930036c23ac00db0bcd0036c1f3c00db00d30036c2e0c00db06db0036c1b8400db01090036c22cc00db02830036c2a5400db0295031640116156a0045855f801160632004581ac801160336004580d380116034200458006801160a7e0045820a801160aaa00458209801160b86004582df801161286004582cd80116026e004580a18011600060045828480116082200458162801160a5200458351801160cfa004585d28011605e2004581778011611d6004585e6801160fde004582e3801160eba004583e78011614020045806982aaa004b05550012c104c004b05c30012c246c004b) (ReplayFast.packedGroup 2 0x230ab50008c2afc002303190008c0d64002300030008c2254002305b30008c07f4002300050008c066c002301a70008c06840023000d0008c14fc002304150008c1554002304130008c170c002305bf0008c250c0023059b0008c246c0023013f0008c240c002301370008c050c0023))))
def a5 : List (Nat × Nat) := [(1,0x17e0af), (2,0x6902000be05d02d8160040), (6,0x3a084001e20e105781f80f8078), (8,0xe106082e816c0af04081c404001f), (12,0x3a11ac42020c104001fc0e206102f01500a0020), (20,0x7c83d81e20e106f0324182084), (24,0x4001e20e106f0370182091), (27,0x7883b81c20de06782c015e084)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5550060c104c018305c30060c16fc018309430060c166c018304030060c175c018305ad0060c105c018301370060c050c0183053b0060c14ac018305530060c0fe401830af30060c2ba40183028101ef402f6156a00bd82d5802f60aaa00bd8209802f60b8600bd82df802f6128600bd82cd802f6058a00bd809b802f6028600bd81ac802f6000600bd852b802f6152200bd81a1802f60a7600bd81fc802f6179a00bd82a9802f60f9e00bd8069802f6170600bd8577802f607be00bd8140802f6057600bd815580b9a00db03590036c000c00db05b30036c1f9c00db035d0036c2c3400db031b0036c11cc00db0a3d0531400461582001180068004606b2001180018004603fa0011809f80046120600118008801b600da00bd8057802f6013a00bd805e80306111e00c1829f803060b5a00c180d280306033e040c805ec1514017b08d7005ec0854017b02f3005ec1c84017b0629005ec156c017b054b005ec0a9c0a5d00af80cc802be03260406804ec1024013b019f0208401b60a8a006d80fe801b606b2006d8001801b60022006d846b801b6027e006d8481801b6001a006d8036802760596009d816280276141a009d804e8025e012e00af80ca802be034a0408804ec0854013b02e9004ec1c840c79006d82a2801b603fa006d81ac801b60006006d8008801b611ae006d809f801b61206006d8022801b60a42006d8292801b60636006d8478801b6026e006d80a2801b60286006d8006801b600da009d80ca80276034a009d8204802760b56009d81c28027611ea009d8295802760aaa009d81a1802761562009d8475802760826009d85c8802760b86009d80198027601a6009d82df802760d6e009d8368802761286009d82cd8277a00db0ab50036c2afc00db013f0036c240c00db05450036c07f400db03590036c000c00db00110036c235c00db00450036c149400db05530036c148400db031b0036c23c400db03610036c051400db01430036c0ca400db000d0036c01b4013b08f5004ec2f14013b0097004ec0854013b061f004ec1844013b0527004ec08c4013b0315004ec0274015f0b890057c0664015f0aa70057c14fc015f038b0057c0edc015f05890057c1054015f05550057c104c015f05c30057c16fc015f09430057c2edc015f0adb0057c24ec015f059b0057c00cc0f21009d855a80276157e009d82d580276079e009d81c280276076a009d82aa802760b12009d8209802760b86009d82df802761286009d85db8027615b6009d849d802760b36009d801981e42012f0405004bc0664081d006d82a2801b603fa006d81ac801b60006006d846b801b6027e006d8481801b6008a006d8290801b60a4a006d818d801b611e2006d809b801b6028a006d80a1801b60686006d80368025e080a009781c38025e0ea2009780cc8025e0a7e009782078025e082a009782958025e0aaa009785588025e11d6009782098025e1722009782e18025e0066009780698025e0b7e0097835b8025e0da2009784a18025e0b3609de8036c151400db01fd0036c000c00db08d70036c011400db05250036c23c400db03610036c01b4012f05f1004bc2884012f0b15004bc18e4012f02a7004bc0ba40e35006d81aa801b606ae0a188008c0034002303590008c000c002301a70008c0684002301a90008c2ea4002304050008c101c002302c50008c0bcc002302150008c2ab4002308f50008c206c0023070b027c4003606b2000d800180036112a000d82d98003603fa000d80a180036028a000d809f80036026e000d848180036004a000d82a9800360022000d8036800360636000d829180036039e000d846b800360336000d80d3800360342000d804b80036001a009d829f80276082a009d82aa802760826009d82e1802760b7e009d85db8027611aa009d804880276148a009d8163802760a6e00368048c2afc01230ab50048c1554012304130048c170c012305bf0048c250c0123059b0048c1d7401230b970048c2e0c012306db0048c1b8401230a4d0048c0cdc012308b30048c221c012302830048c2a54012300330048c0a54012302bb0048c19240123030f035b401b60022006d8001801b6112a006d82d9801b6027e006d8481801b6004a006d80a2801b60286006d80fe801b606b2006d85fa801b60122006d8188801b61412006d804e801b60336006d8059801b6034e006d80d0801b6015e006d804b801b6001a006d8036802f60a7e00bd8506802f6150200bd820a802f6081e00bd81c5802f60aaa00bd810a802f6082600bd8129802f613a200bd82e1802f6046200bd8385802f60b7e00bd81db802f60e6200bd84a1802f603a200bd82cd802f6075e00bd84df802f6009e07d4804ec2afc013b0553004ec16cc013b013f004ec240c013b0145004ec050c013b0359004ec23c4013b08d7004ec278c013b09e1004ec0114013b088f004ec14fc013b0415004ec1554013b0413004ec23ac013b05c3004ec1d74013b05bf004ec2a6c013b0afb004ec2354013b0aa9004ec2e44013b0033056d4024600060091844a802460b660091809f802461206009180fe80246162a0091803f8024600da0091804b80246104e009180488176200db00030036c225400db05b30036c07f400db006d004ec0b14013b0529047a4025e0006009780378025e0a12009781628025e05e606a28048c16cc0123013f0048c240c012301fd0048c0d64012300030048c235c012309e10048c27c4012300450048c0b141121007f8561801fe0986007f8260801fe0ba6007f82308174200df019b0037c06840821006d844a801b60b66006d809f801b61206006d81ac801b6008a006d80cd801b6034e006d8207801b6042a006d8153801b605d2006d8129801b613a2006d831e801b60466006d81498149a008b08d70022c1a54008b066d0022c08cc008b021302934004600060011844a800460b660011809f80046120600118012800460aa6001180fe8004606b20011800280046016600108012c000c004b01c70012c28741731) (ReplayFast.packedGroup 3 0x1182df80046063600118292800460a42001183f0800460fca001184a1800460aa6001185db800460686001181fc800460b36001185c98004617060011857780046136a03de8006c01b4001b05450006c07f4001b03590006c000c001b000d0008c0044017b0005005ec02cc017b01a7005ec0684017b01a9005ec2ea4017b05ab005ec101c017b03cf005ec1014017b02c5005ec1554017b00bd0063c0ad4018f02a70063c0b9c018f00c30063c14ec018f052b0063c2f34018f0ab50063c14ec018f05530063c0d0c018f05ab0063c1554018f04130063c170c018f05bf0063c250c018f059b0063c0304018f00d303e74030e0cfa00c3831a8030e05e207f48060c2b04018303470060c16ac0183))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1180a1800460a8a001180fe800460006001182d580046080e001182aa80046033a001180d0800460826001182028004611e20011846b800460b86001184f08004606c2) (ReplayFast.packedGroup 0 0x1181ac8004600da0011800680046058a001185b280046027e0011848180046026e))))
def a6 : List (Nat × Nat) := [(6,0xc105d02bc102071), (8,0x7f83941c00c105782040e2060), (18,0x3c41c20c1057827c108071), (34,0x34810007e830417c0b70580280108040), (54,0xf006082bc102071), (55,0xfe07e02040e2041), (63,0xe7c0e5), (72,0xddc0fd078838418206e028013c082030010007c02200e), (75,0xfe07c0380102071), (78,0x1fc0fc07002040fc071), (87,0xfc07002040fe071), (96,0xa703fc1e20e5070037c1a208103881800bc00e), (97,0x4001fe0fd07c83b81bc0be)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb38059802f6123200bd85af802f6106a00bd81bd802f613b200bd82cd82a92016704ff0059c0e0c016708ab0059c166c154900af8413802be001a00af818d802be118a00af82d9802be03fa00af817e802be000600af846b802be0a4a00af8290802be002200af820a802be0a7e00af82ed802be082e00af82d5802be11e200af8271802be06c200af82eb802be058a00af85b2802be065a00af8048802be151e00af833e802be0c6a00af85d1802be0fc200af810f802be044200af81a8802be097a00af8259802be067a00af82d7802be0c2200af8446802be0ca600af831b802be065600af8301802be0a4e00af823e802be171e00af8154802be062e00af8059802be0b8600af8057802f6082600bd82d3802f6136a00bd8330802f613fe00bd8442802f60fd600bd82e2802f6066200bd805e8031e08a200c784658031e0f7600c785ca825e2017b06b3005ec057c017b010f005ec1bfc017b06d9005ec044c017b00cd02ac402ce0b7e00b3854d802ce11da00b384a1802ce105e00b3846a802ce127600b382cd802ce01ee00b383a3802ce000205988057c170c015f05a50057c104c015f05a70057c03cc015f011b0057c27fc015f06ff0057c0574015f015f004ec24940ee100918462802460b660091816280246000600918510802461522009182958024614de0091826082d6a002308c50008c16cc002305550008c104c002305c30008c16fc002308d50008c004401230a450038c14ac17490011855f80046118a001182d98004603fa0011817e8004600060011846b800460aaa00118209800460b86001182df8004611e20011854d800460b76001182da8004614a6001184a1800460b360011841780046058a001183ae800461722001185518004600660011856d800460d6e00118368800460f320011855480046061e001184ce80046075a001181118004603d200118308800460c6e001180ef8182a001b0ac10006c2afc001b00030006c0d64001b006d0006c07f4001b05450006c050c001b01450006c04fc001b01370006c240c001b000d0008c004400e30a0d0038c01c4012303570048c2904012300bd0048c2a4401230a330048c2d94012305ab0048c16b4012303f90048c154c012304070048c15540123053f0048c1d740123019d0048c0684012304130048c2f34012307510048c23c4012308d70048c170c01230a9b0048c2784012305bf0048c2bdc012305210048c250c01230b910048c0e140123059b0048c00cc012300d30048c1adc012309df0368401c600da00718008801c6141a00718006801c6027e00718481801c6026e007180a2801c60286007182a2801c603fa00718001801c600e200918012802460aa60091803f8024613ba0091829f80246082a009182aa802460826009182e1802460b7e0091804e802460636009180e780246123e009181c580246176e0091803780246012200af8522802be0a6e0036804ec000c013b006d004ec07f4013b000d004ec1514013b0143004ec0514013b013f004ec240c013b0071004ec01fc013b009d0057c2774015f053f0057c1054015f05550057c0094015f05530057c0044015f0a0d0057c04dc015f03590057c2fd4015f04010057c2f34015f00af0059c01bc016708d704f0402be0aaa00af8209802be0b8600af82df802be03fa00af81ac802be000600af8113802be0c1e00af8129802be016600af8048802be159600af810d802be043a00af8534802be141200af849b802be17aa00af831c802be08f205ec804ec2774013b053f004ec1054013b0555004ec104c013b05c3004ec0d64013b00cb004ec103c013b091f004ec0674013b060f004ec089c0821007f81ac801fe0336007f80c9801fe032a007f846b801fe0a46007f8307801fe13c2007f81138103200e30ab50038c2afc00e3032d0038c0d6400e30ba90038c025c00e308f10038c235c00e309e10038c0d7c00e303610038c138c00e3031b0038c149400e305210038c154c00e30bc50038c01fc00e302270038c184400e3088d0038c086c00e305270038c0c5c00e3009d0038c066400e305ab0038c216400e303850038c0eb400e305550038c01c4015f04130057c170c015f05bf0057c250c015f0bb70057c24ec015f059b0057c1e3c015f00070057c00cc0da1009d855a80276157e009d81e28027613ba009d81c580276075e009d8038802760a7e009d820a802760aaa009d8209802760b86009d82df802761286009d85db802761276009d82cd802760f1e009d800380276006606d0803fc02bc0139001180068004600da0011809f800461206001182a28004603fa001181ac80046000600118008801fe00fe00c785d48031e012e00c7846b8031e018e00c9805780272018f09e10063c089c018f02b50063c0ba4018f088d0063c13ec018f04a30293401fe00fe00c7809f8031e120600c782a28031e06b200c7806380326044e00c980648035e019600d7846b8035e0a46060e8065c066c019701a7020740326056a00c9811380326054e00c981748032611d200c98449803260fda00c98145803260c7a00c9856580326043a05268063c0d64018f006f0063c209c018f08d70063c1764018f05230063c27841121001180068004600da0011809f800461206001182a28004603fa001181ac800460006001181628004616ca0011805e80046002200c782948031e0d4600c7833e8031e174600c781788031e0a1200c784788031e11ae00c781b08031e0a4600c7810f8183a017b0359005ec01b4017b000d005ec0b14017b0b65005ec04fc017b0903005ec04dc017b0145005ec050c017b0545005ec07f4017b0003005ec06a4017b0b89005ec0694017b019f005ec23c4017b08d7005ec14fc017b040d005ec0d84017b0415005ec2784017b07e1005ec1f94017b0555005ec0c6c017b0525005ec1484017b0343005ec23ac017b0bcd005ec104c017b0389005ec2e44017b05c3005ec00cc017b00d3005ec16fc017b06b7005ec1b44017b0943005ec166c13bd) (ReplayFast.packedGroup 3 0x5c50063c26bc018f0a010063c289c018f07f70063c07bc0d0900bd83a9802f6063600bd8462802f60b6600bd8001802f60b7e00bd854d802f6128600bd8417802f611aa00bd82dd802f60b3600bd82da802f614a600bd8551802f60d7600bd835f802f6067e00bd8080802f6114a00bd8493802f60b9a00bd8500802f6094200bd824e802f603de00bd817c819ea016708f10059c2314016705b30059c02cc017b05c3005ec16fc017b0a9b005ec250c017b082f005ec2354017b05bb005ec166c017b05b5005ec294c017b0aa3005ec1aec017b06bf005ec2a1c017b0101005ec26d4017b055d005ec03d4125900b3855a802ce104e00b382eb802ce11e200b38462802ce082600b382d3802ce13fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc983aa803260e9a00c981c6803260b4a00c981c780326176200c9815780326170e00c980f480326171600c985c6818da018f05c30063c104c018f03430063c1d4c018f08f10063c2314018f05b30063c0b14018f09250063c1aec018f06bf0063c2764018f09a50063c0cfc018f00fb0063c03fc018f0b5f0063c1d44018f09270063c2074018f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc98048803260b8600c982d380326068600c984788032606c200c980fe80326000600c9846b80326058a00c98552803260da200c985ba80326061600c985af803260f32) (ReplayFast.packedGroup 0 0x326020e00c9808280326118a00c982d98032605fa))))))
def a7 : List (Nat × Nat) := [(6,0x6082bc102071), (8,0xddc0ff07003041760af04f024010005002000c004000e), (56,0x65e07f83c419e0af), (63,0x3480e106082f81760b004202040fe071), (72,0x2000ff06782bc108071), (78,0xd621600a702000dc061028013c04000e), (87,0xff07003781820bb0578284108071028010006000e), (89,0x1c5c2000ff07e03b81ca0e006702d016009e048021010007d03881840bc05002000c004000e), (94,0x74132f06cc1fe0fc07202ec1680af050827812008003081780a0030), (99,0x1d04cbe16008003fc1f80e406f82ec1680af04f0210100061028013c080020), (100,0x1c0ccbe5540b083fc1c00df06082ec15e09e04201c40a0040018008002200e), (101,0xfe07c02040e2041)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1385118004e113e001380fa8004e03e6001382dd8004e0b9e001380df8004e0826001385328004e0d0a001382da8004e0b86001381ac8004e06a6001385298004e0b9a001380138004e0da6001380198004e00c6001380bc8004e0f26001383678004e0d82001384ae8004e009a001380a88004e0dde0013802d823b2000f0ab50003c0c3c000f07e70003c0abc000f05610003c01a4000f0a150003c2a7c000f04090003c27dc000f002f0003c1b4c000f00330003c018c000f06cf0003c1adc000f00070009c03a4002705b10009c0d6c0027035d0009c13cc00270a230009c0134002701f30009c24ec002706ef0009c1a14002700fd0009c10e40027035304104002e14da000b813d8002e0016001380098035e144200d785158035e04ee00d7806b80386142a00e18159803860cce00e1833480386100600e1824180386095e00e185038038608ea0662806bc09dc01af0533006bc197401af0689006bc13ac01af04af006bc193c01af0803006bc120c0c950013813d8004e0a1a0013841d8004e04b20a268005c09ec001702670005c28bc001707f90005c2854001704af0344400260676000984628002613ba0009829f80026082a000982aa8002608260009826f8002609e6000982dd800260b6a0009852980026161e0009846a800260fc6000981ae800261286000982cd80026153e000983f38002611460009829b800260026000982c78002607ce0009844e800260012000b83678002e061e000b84198002e076e000b80fb8002e12fa000b83238002e091a000b814b8002e0b2e000b800581732002705370009c0d74002707e70009c1f8c002708a30009c0cec002708c50009c27740027053f0009c1054002705550009c104c002704df0009c13cc002705bb0009c16d400270a530009c2c3c002708d50009c2a7c00270a6d0009c1634002703f50009c004c01af06cf006bc000401af02db006bc079c01af0727006bc29ec075d00018185800060a6e0001826f8000609e6000182dd800060b6a0001852980006161e0001846a800061286000182cd80006153e00018544800060c9a0001823f800060522000182cc80006000205ca8052c0964014b02a504b04020e0a6e008382d88020e06ba008383f18020e11460083819d8020e161e0083846a8020e153e0083844d8020e113a008382c68020e13da008381688020e0562008385448020e04b20a008027c0d64009f05b10027c1ecc009f0b0f0027c22c4009f07e30027c236c009f08c50027c1d6c009f04df0027c0d74009f09db0027c2a7c009f07e70027c14fc009f08ad0027c21a4009f09dd0027c275c009f01770027c000c009f07150027c296c009f08990027c2914009f05850027c22f4009f003305f7400b6157e002d855a800b616ea002d8082800b60626002d83f3800b60632002d845f800b6005a004f809b8013e0b62004f83ad8013e118a004f846d8013e0f36004f84f78013e132e004f820a8013e0f6608ac8016c2afc005b0ab50016c2dd4005b01050016c22fc005b016f0016c013c005b06d30016c1b24005b0be90016c0d3c005b03390016c1f9c005b06bb0016c1afc005b0beb0016c1154005b043d0016c1164005b04410016c104c005b07b90016c170c005b04150016c16fc005b053f0016c24ec005b04f30016c2b54005b0a9b0016c16c4005b08f10016c04cc005b01350016c04bc005b012b0016c2b34005b09d70016c2774005b02fd0016c020c005b04190016c00b4014b00d70052c246c014b0bc10052c2d94014b007b0052c1d4c014b00a5005a4035e05fa00d782798035e0b6200d782358035e08da00d781e88035e16ca00d783a98035e014a06f28041c000c01070a9b0041c23c4010705bf0041c2a7c010705970041c243c010704710041c0084010706ad0041c292c010701d10041c15840107008303ea4034e157e00d3855a8034e068a00d384608034e01a200d384138034e104a00d382098034e0b8600d382df8034e128600d382cd8034e019a00d385cb8034e0db600d3844381b8201a30abf0068c2ad401a303450068c230401a309170068c246401a306bf0068c104c01a305c30068c16fc01a309430068c166c01a300cd0068c1b2401a306d30068c2dd401a304590068c0344121100cd80198033601a600cd835b8033613be06d08064c2ad4019300c70064c13fc019303830064c0fdc019308ab0064c166c019301050064c041c019301110064c2dd40193013b0064c1b6c0193088703704031e157e00c781a28031e158e00c7846080fda010b0abf0042c2ad4010b07750042c0404010b081f0042c1054010b053f0042c1d44010b00f70042c24ec010b00850063c0294016900bd82aa802f6082a00bd829f802f6118a00bd82d9802f613fa00bd8257802f6103a00bd81a9802f605f200bd807d802f60dee00bd8500802f6029600bd849381d42016701070059c0414016700af0059c170c016705bf0059c250c016708d50059c166c16e900af8209802be0b4e00af82aa802be082a00af829f802be0ea600af8057802ce0b3600b385908167a015f0ab50057c2094015f04ff0057c2d8c123100118462800460b660011817e800460122001180fe8004600060011846b800460a4a0011829080046156200118462800460b66001180fe8004605fa001180018004611ae00118290800460a4a00118478800460636001181628004616ca0011804880046001a00118008802be082a00af82d5802be082e00af829f802be0ea600af8057802ce068600b38059802f6017a00c782e18031e0b4e00c7806380326020a00c9808380326019200cd82cd80336148e00cd85d7820d201930ab50064c0034019308c50064c16cc019302fd0064c0b1401930b650064c07f4019300030064c235c019300110064c16ac019304150064c14fc019300910064c105c019307530064c0d0c019300b30064c170c019305a70064c031c019301070064c104c019308f10064c138c019300c90066c0dec019b03830066c1f6406f9) (ReplayFast.packedGroup 3 0x7829b8001e0686000784a18001e0b36000781878001e0906000782cb8001e000e004d8009801360b62004d804b80136025a004d8013801360d92004d83698013610de004d80178013600c2004d840f801360d6e004d8074816aa004f0ab50013c018c004f01790013c1bb4004f06c30013c0c84004f035303424004e15820013855a8004e1286001382cd8004e153e001382418004e0b2e001381878004e1442001384eb8004e14560013846a8004e0fce001381578004e0ac2001380348004e142a001381598004e0556001385368004e04ea001381888004e00160013812a8004e0a66001384178004e0a56001381a18004e06b6001381ae8004e09be001382798004e11b6001382a28004e0f66))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12d0026c009c009b06c90026c1b4c009b086f0026c0184009b017f0026c2dd4009b06c30026c03a4009b045f0026c16ac103d0007855a8001e157e0007854f8001e1442000784eb8001e14560007846a8001e0fce000781578001e0ac2000780348001e142a000781598001e0556000785368001e04ea000781888001e0a66000784178001e0a56) (ReplayFast.packedGroup 0 0x26c2ad4009b0abf0026c025c009b))))
def a8 : List (Nat × Nat) := [(0,0x188834a0ee07403841a00cf064831011e009), (3,0xc440ee074835c19e0cd064823c11a020), (4,0x31106942200ee070833c16207e02880c004000e), (5,0x3c41dc0cf0668324188084), (8,0x3fc1c00c105d82bc1420840388140080030), (9,0x188834a0ee074833c19a0c904782340fe020), (19,0x8f83b81d80eb06502000fe06e02f00c005e00e), (22,0x2aa04780de06102f014009e030010007c02200e), (38,0xaa80fe07c03b81d80eb070035c19407f038817806002f010007c02200e), (39,0x1c0cc4408103801bc04001f), (65,0xd3862207e83c41dc0e106782c40e0051), (66,0x18882c014007c035c10007d03081740b205002080c004001f), (82,0x7883b81ce0de0678324188084), (87,0xd3a11e07e033812008003881840bc050018008003e00e), (89,0x16107e033812008003881840bc050018008003e00e), (94,0x6b10be04001fe0fc07703901be0d705f02ec10007d03601940c2054), (99,0x6701840be01f), (100,0x3c419c09004001c40c2055028008003e00e), (102,0xaa811f03701780a004f018008002200e), (104,0x4001c80dc06102a014009e030010007c02200e), (105,0x6082000dc06102a014009e030010007c02200e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x351000dc12e4003705c7000dc006c009b09570026c0c14009b040f0026c17d4009b00ed0026c24ac009b05990026c1094009b042702f04006e156a001b82c28006e034607888009c2b0400270ab50009c16c40027075b0009c1f8c002707b30009c173c002705c90009c1764002704df0009c13cc002705bb0009c16d400270a530009c2c3c002708d50009c23140027035d0009c0d6c00270a9f0009c1f9c002702e30009c0b940027070f0009c0d64002707cb0009c1e240ef9000f855f8003e156a000f82d88003e161e000f846a8003e153e000f85108003e13ae000f842e8003e0fce000f83f18003e1422000f85368003e04ea000f813d8003e12d6000f84178003e1162000f81a18003e0f66000f84628003e09be000f81ae8003e000e000f80098003e1006000f80078006e05c6001b81728006e0c92001b83878006e06b2001b80fa8006e10ce0aa88007c2b04001f0ab50007c004c001f08130007c16c4001f0b0f0007c2354001f0a9f0007c2884001f09d70007c2174001f07e70007c09ec001f07e30007c25ac001f082f0007c2844001f0a6d0007c0d0c001f09590007c09dc001f08b10007c14dc001f04df0007c13cc001f05bb0007c16d4001f0a530007c1ecc001f05cf0007c236c001f03610007c2314001f035d0007c001c001f09430007c166c001f09db0007c0af4001f0a270007c0aec001f0aa90007c2814001f03490007c006c001f07810007c0cfc001f004d0007c1c3c001f0a650007c0c14001f05f30007c123c001f02190007c1734001f06310007c003c00c3047d0030c075c00c305990030c165400c3032d0030c21ac00c300210030c1b2400c300330030c22e400c306cf0030c04c400c3095d0030c107400c308a90030c05440bc1004d855f80136156a004d85878013611aa004d842e801361162004d83d9801360fc6004d8462801360b0a004d84648219a00370abf000dc2ad400370ac1000dc16c4003707e7000dc0af400370aa9000dc157c00370a27000dc0d24003704df000dc1f8c0037035d000dc2814003702bb000dc2c3c003708d5000dc2a7c00370a21000dc275c0037085d000dc284400370a6d000dc09dc00370275000dc09ec0037096b000dc20bc003708b1000dc14dc00370343000dc13cc003705bb000dc16d400370a53000dc1ecc003705cf000dc1d6c003705d7000dc23140037035b000dc001c00370335000dc250c0037059b000dc13ac003701b3000dc0794003701e1000dc1664003705cb000dc29940037063b000dc1d2c0037001b0026c0d64009b03510026c1e2c009b08310026c04c4009b08a70026c1b24009b08670026c176c009b04150026c16b4009b09110026c0564009b01070026c05e4009b03050026c16bc009b06af04af4004e153e001383f38004e0b62001383f18004e1422001385368004e04ee001385108004e0a6e001381a18004e09be001381ae8004e000e0013813d8004e0972001382578004e0d0e0013800980136057a004d851380136140a004d80f082f9a00270ab50009c16c400270b0f0009c2354002709d70009c2174002707e70009c2a7c002707e30009c25ac0027082f0009c2564002708b10009c137c002704f30009c16ec002705b50009c294c00270a110009c236c0027035f0009c1ecc002708c50009c1d6c0027035d0009c0b8c002702e50009c1c3c002701e50009c0d64002707610009c1584002700d70009c1dfc002708bb0009c216c002707d30009c21c40ca9000783f38001e04f6000784a18001e0b360007854f8001e05560007850a8001e0ac6000781578001e057e000781598001e04ce000784b58001e0ac2000785368001e0016000784178001e06860007829b8001e0a560007812f8001e0a1a000781888001e1442000785158001e13ae0007846a8001e00d2000780038004e009a001382d88004e0026006183248018601c208028026c2ad4009b0abf0026c025c009b012d0026c013400c300270030c1b2400c306d30030c21bc00c300610075c05fc01d70b750075c1b1401d700e90075c115c01d705ab02e34001e157e000783f38001e055e000782b08001e153e0007850a8001e04ce0007813d8001e057e000780058001e04be000782868001e14560007846a8001e1442000784eb8001e00d2000781888001e14da000782958001e0a6e000781a18001e0ac6000784b58001e105e000781598001e0556000784a18001e0b36000784ee8001e0812000782078001e0a7e0007820a8001e01d6000782d88001e012e000780748001e01e2000785598001e0d7e000782e38001e0682000780038192201e301050078c041c16e900eb8560803ae157e00eb855a803ae153e00eb83f3803ae142a00eb815f803ae14da00eb8295803ae13ba00eb829f803ae082a00eb8155803ae081e00eb829b803ae081200eb8157803ae0ac200eb8133803ae04f600eb8005803ae04be00eb8286803ae145600eb846a803ae144200eb84eb803ae00d200eb8188803ae068600eb82b1803ae12d600eb8417803ae056600eb81a6803ae09be00eb8279803ae0f6600eb84ac803ae144600eb8450803ae0b7600eb82e7803ae0b6a00eb83b7803ae14a600eb8232803ae0f2a00eb8031803ae017200eb8377803ae064200eb8342803ae0fe200eb8003803ae0c9200eb8075803c60b0a00f18463827a201d704df0075c0d7401d70a9f0075c1c3c01d709570075c196401d703010075c08bc0ff900e1856080386156a00e181a08038613ae00e182b08038600d200e183f380386056600e184a1803860b3600e1854f80386009a00e182d88038606ba00e1826f8038609e600e183ad803860f6600e184ac803860b7600e182eb803860b9e00e182da8038614a600e1806b80386117600e183e38038612b600e1808380386106200e184ae803860b5a00e180cb803860d7a00e184f48038601ee00e18387803860aba00e1853280386062e00e1818081ff201af0ab5006bc1ecc01af075b006bc105401af05ab006bc21a41141) (ReplayFast.packedGroup 3 0xb9000dc1f4c0037087104354004e04f6001384328289a001f0ac10007c2ad4001f0abf0007c16c4001f0b0f0007c1f9c001f027b0007c2a7c001f07e30007c25ac001f082f0007c22c4001f0a110007c29b4001f05370007c0d0c001f04df0007c13cc001f05bb0007c16d4001f0a530007c1ecc001f05cf0007c2354001f08c50007c0d74001f035b0007c001c001f09430007c166c001f0a210007c09dc001f09d70007c2564001f085d0007c003c002709dd0009c10240027053f0009c10540027095b0009c1e54002700330009c018c002700b90009c004c003702bd000dc289c003702b3000dc0aec00370aa9000dc2814003705d5000dc104400370467000dc1bbc0037031d000dc18ec0037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4df0007c13cc001f08c50007c2c3c001f07e30007c1ecc001f05bb0007c2354001f0a110007c25ac001f05b50007c29b4001f082f0007c294c001f03430007c14dc001f08b10007c003c00370a61000dc0c9400370715000dc1c3c003709d7000dc256400370013000dc0b9400370359000dc219c0037077d000dc0c7c003700d7000dc1e540037) (ReplayFast.packedGroup 1 0x1f0abf0007c2ad4001f00070007c1f9c001f027b0007c2a7c001f05b10007c0d74001f))))
def a9 : List (Nat × Nat) := [(3,0xc440e90678334192020), (7,0xc440cf06683240e0020), (9,0xf107703b41d00cf066832411c084), (120,0x5540b081780a0030010007c02200e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d70079c16b401e704170079c0c4c01e701430079c04e401e701470079c2f1401e700350079c01a401e706c30079c1b1401e700ed0079c1fe401e705c70079c054c01ad00ed8560803b6157e00ed8201803b60bae00ed82d6803b6082e00ed82d5803b6103e00ed8146803b602d200ed8202803b6029a0558802bc012c00af00e9002bc16ac00af0555002bc104c00af05c3002bc16fc00af00e7002bc0f7c00af00e3002bc0fb400af0769002bc0ddc00af033b002bc284400af096b002bc002c00af082f002bc00d400af0007002bc015c01db09d70076c288401db07330076c143401db026d05b74015e157e0057855a8015e01d2005782d58015e0aaa005782098015e0b86005782df8015e01c6005781f68015e0ed2005780738015e07be0057819d8015e06ee005784b58015e105e0057801a8015e000e0057802b803b6103e00ed8189803b6176e00ed8508803b614da00ed81a1803b6128600ed82cd803b6009a00ed8204803b6028600ed809c803b6028e00ed8034803b60d8600ed83da803b608be00ed83bb803b60da600ed815d803b600c600ed805c803b6003600ed857a803b600c202e68034c2ad400d301790034c05fc00d306c90034c21bc0da5003582df800d6006a0069857b801a6153608f0802bc2afc00af0ab5002bc0c4c00af00e9002bc16ac00af0555002bc104c00af05c3002bc16fc00af033b002bc1da400af0377002bc25ac00af082f002bc2edc00af00e7002bc0f7c00af00e3002bc0fb400af0a11002bc29b400af0343002bc012c00af0943002bc166c00af004d002bc102400af0143002bc04e400af0147002bc1fdc00af05c7002bc1fc400af0803002bc143400af0a21002bc275c00af00570034c0a9400d300ed0034c0c3400d304830034c146400d306490034c008c00d302bd0034c2aa400d300690079c05fc01e700f3007ac014c0dd90069855f801a6156a00698189801a601d200698071801a607da0069819d801a606ee00698073801a607be006983b4801a6142200698536801a61006006983fb801a6009600698286801a6028e0069809c801a6028600698026801a60812006982d5801a60aaa00698209801a60b86006982df801a612d600698417801a6068600698510801a613ae006982e3801a60fe20069802b801a6054a00698076801a6090600698324801a60576006983bb801a605b20069816a801a61286006982cd801a6061a0069828c801a60046006985db801a60b7a006982db801a614aa00698362801a615e2006981a8801a611e200698034803d60ec600f5803181b2201e70ab50079c0c4c01e705bf0079c2edc01e709430079c166c01e701790079c05fc01e706c90079c2b5c01e700350079c23b411e100ed855a803b6062600ed82df803b6176e00ed84a1803b60b3600ed8503803b60b2e00ed823e803b60c7600ed81a8803b60d8a00ed80bc803b602fe00ed8376803b6086a00ed8369803b611c600ed857b803b6153608f0802bc2ad400af0313002bc2edc00af0a27002bc280400af0685002bc009c00af0321002bc1bb400af017f002bc1b1400af0157002bc115c00af06c9002bc00d400af0aa104784012e01ce004b80748012e07be004b80718012e07da004b83b48012e06ee004b819d8012e04ae004b812c8012e144e004b80258015e13ae005781638015e14e2005780058015e10060057812a82db200970ac10025c2afc00970ab50025c03a4009703770025c16ac009705550025c104c009705c30025c16fc009709430025c166c009700e70025c0f7c009707690025c096c009705990025c095c009705c70025c28bc009700e30025c0fb40097004d0025c1024009704030025c175c009705ad0025c105c009703130025c050c009701390025c051c009701410025c0cec0097051f0025c012c00af00e1002bc248400af017f002bc1bb400af0321002bc03ac00af0929002bc156400af0803002b403ae04b200eb8513803ae04ae00eb8517803ae142200eb8500803ae14da00eb83f881a1201c302590070c289c01c3025b0070c281c01c302570070c28bc01c3033b0070c0d4c01c300d70070c284401c30a010070c29b401c306850070c200c01c3048703244035e125200d782ac8035e101200d780b081dda00970ab50025c09640097004b006bc1b9401af0abf006bc0ccc01af0257006bc179401af015302e34012609860049812d80126035e07288020c16ac008305550020c104c008305c30020c250c0083059b0020c2a7c008300410024c012c00930049006bc0eb401af0599006bc24ac1495009785608025e156a009782018025e0bae009782d68025e0272009780a38025e0676009784a18025e0b360097854f8025e0dca009783768025e00ae009784d48025e0082009780258025e0092009781d68025e0b32009784958292a00af0943002bc166c00af0a9f002bc017400af0057004bc165c012f0aa9004bc06e4165d008f81898023e1286008f82cd8023e153e008f85db8023e0a3e008f84178023e13ae008f829281cd200d30ab50034c0b9c00d30a930034c289c00d30a210034c2f9c00d309d70034c0c740dc90061855a801860272006180a3801861286006182cd80186040e006181018018603fa006182b0801861552006184eb80186116e006183728018600aa0061801f81462009b052b0026c0b0c14d90033855a800ce1096003383e7800ce0826003382e18246a00370ab5000dc20bc003707e7000dc151400370585000dc15a40037059d000dc1bf4003706fb000dc0d7c00370361000dc11140037001b0019c294c006705b50019c16ec006704f10019c1c7c0067020d0019c02340067008f0019c211c0067012d03a14006e156a001b82b48006e0df6001b837e8006e003600338364800ce0da60033821d800ce087e055c800dc2ad4003707e7000dc15140037059d000dc0d7c00370569000dc1bec003706fd000dc00cc00370179000dc1d9c003700e9000dc04e400370409000dc1b1400370853000dc01d410b1) (ReplayFast.packedGroup 3 0x5d82cb80176103e005d814680176035e005d8202801760ac2005d804b8017602fe005d80768017608b6005d836f80176029a005d84d48017600ba05e6804bc2ad4012f05ab004bc1554012f0413004bc170c012f05bf004bc250c012f059b004bc04e4012f0147004bc1514012f06e5004bc025c01eb0739007ac00f401eb08ed02ce403b6156a00ed8361803b601da06c48079c2b0401e70ab50079c2afc01e700e90079c16ac01e705550079c104c01e705c30079c16fc01e709430079c166c01e707690079c0ddc01e700e30079c0fb401e700e70079c0f7c01e700570079c095401e7000b0079c0b1c01e709d70079c147c01e7004b0079c0cec01e708750079c013401e704090079c100c01e7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b82d58012e0806004b80268012e0aaa004b82eb8012e0812004b82098012e0b86004b82df8012e1286004b82cd8012e00960057802b801760986005d81a3801760ac6005d812a8017610ea005d8394801760016005d81638017613ae005d828f8017601e6005d8417801761452005d8299801761356005d819b8017604d2005d83fc80176140e) (ReplayFast.packedGroup 1 0x12e1582004b855f8012e156a004b80748012e01ce004b80718012e0286004b809e8012e0272004b819d8012e06ee004b83b48012e07da004b81ef8012e0b5a))))
def a10 : List (Nat × Nat) := [(13,0x6220a003f81c00c004f01c40bc030017808002200e), (25,0x55408f02e816c05e02a008003e00e), (26,0x32f008403e011), (32,0xc440f107403801920c1033818005e027), (36,0x7883941a00cf0668324152087), (37,0xf107001c40a2011), (38,0x1fe0f10678334192084), (48,0x31104b81e20c105881c40a200e), (52,0x5540bf81b80bc030017808003e00e), (71,0x622078834019e0c105a013802200f), (107,0x1d08e2e0f107283801ac0cd065032412007f03d81c40cc051), (112,0x1d08e2e0f1070033c19a0c9063824010807f03d81c40cc051), (117,0x78839019e0cd064831c154084), (118,0x5f81ca0e006c835c19208003f81b80c005e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75821f801d611da0075803a81d9201030ab50040c0c1c010303030040c0bfc010305850040c1674010306fd0040c1bec010303fd0040c0ffc010300810080c028c10ad00ff855a803fe0b7e00ff82de803fe0b6e00ff852a803fe0fae00ff83ec803fe130e00ff8476803fe0396059c805ac2ad4016b0537005ac169c016b05c3005ac16fc016b05bd005ac16dc016b0a55005ac1644016b059b005ac14a4016b0401005ac14d4016b0399005ac2914016b0343005ac0cfc016b028f005ac0a7c016b029d005ac0a44016b03fd005ac2cdc016b06c5005ac1ea4016b018f005ac05e4016b001f005ac1c04016b06ff005ac261c016b0447005ac0c5c1275008980258022601ba008981898022602860089809e802260272008980a38022602820089819d802260a8a00898044802d60f4a00b583d8802d6016a00ff807a803fe051200ff814d803fe0fee086c807ac095401eb0563007ac136c01eb04b704d9402d6156a00b58522802d60aaa00b5820a802d60a7e00b582d3802d60b8600b582df802d604aa00b582b1802d606e600b5815b802d6098600b5819d802d6016a00f58183803d605f600f58181803d605fe00f582c2803d60b3a00f5856a803d613ba00f581fe803d607fe00f5854c803d615ee00f582dd803d60b6a00f58529803d613d600f580ad803d602e600f580c2803d6107200f5852c803d60fba00f58417803d610da00f58323803d60a3600f58244803d60c5e00f583fd803d6052200f582d4803d60b9600f5804581c8a016b0ab5005ac169c016b05c3005ac16fc016b05bd005ac16dc016b0a55005ac2914016b0555005ac1054016b053f005ac1644016b059b005ac0dcc016b033b005ac14c4016b031b005ac247c016b0057005ac2d54016b005d005ac20bc016b0ab1005ac186c016b0b4f005ac092c016b09dd005ac2eb4016b0987005ac05e4016b06c3005ac1b14016b0353005ac0d44016b07a1005ac00a4016b03ff005ac20e407f9008980258022601d2008980738022601c6008981898022602860089809c80226028e0089819d802260a8a0089829b80226012e008981b7802260b4a008981ee80226149a008982c9802260b7e00898209802260b36008982de802260b6e0089852a8022601e600898044802d6059e00b58165802d6058e00b58161802d613ae00b581f3802d60a3e00b5805a803d601ee00f5807c803d611e200f58249803d6092200f5841f803d601ea00ff8315803fe0c4600ff8405803fe052a00ff825a803fe096200ff840e803fe07ca00ff8596803fe01fa00ff8417803fe145200ff8350803fe0d0600ff811d81ffa01fb0ab5007ec1f1401fb006903da403d6156a00f582df803d600ae00f58126803d6049600f58124803d6105e00f584e4803d60f6e00f5807d81582016b0ab5005ac039c016b033b005ac012c016b0097005ac164c016b059b005ac0224016b02c7005ac275c016b051f005ac0b0c016b03e7005ac03cc016b0a4d005ac104c016b0555005ac1054016b0417005ac1694016b05bf005ac16f4016b05b7005ac2954016b03e1005ac175c016b03dd005ac0dbc016b0537005ac038c016b0143005ac04e4016b0147005ac1514016b0585005ac1674016b083f005ac2a64016b073b005ac015c016b082f005ac1f14016b07b7005ac01a4016b0b35005ac27cc0d850089819d8022600960089804b8022601e600898073802260b26008982cd802260b4a008982df8022606de0089829b80226056e00898071802260626008980a3802260a8a0089851b8022614e2008985148022613ae0089841780226006a00898044802d6052a00b5834e802d60c4600b5824c802d6123e00b5805a803d60b3a00f585a0803d60c3600f58554803d6046a00f585aa803d609a20896805ac188c016b00f9005ac092c016b02ed027d40226156a008980738022606760089802580226012e008982d2802260b7e008981b7802260a6e0089851b8022614520089841780226006a008985388022613ae008981888022601e6008982c9802260b3600898526802260826008981ee80226056e00898071802260626008980a180226027a0089809c80226028e008982a28022607ca0089807a8022601ee008984788022601f20089824980226011200b58315802d60c4600b58405802d612ce00b5840e802d607ce00b58081802d600d207b48044c2ad401130a4d0044c104c011305550044c10540113053f0044c164c0113059b0044c1694011305bf0044c0f740113036f0044c093c0113024d0044c092c011302490044c0b9c011302a70044c0aa4011304cb0044c131c011303e30044c15840113066f0044c0224016b00fb005ac02fc016b07b7005ac02d401fb09dd007ec029c01fb00a3007ec19f401fb0aa9007ec246c01fb02210303403ee156a00fb82df803ee0dca00fb855e803ee15ce0a4a807cc148c0e7500f78287803de153200f7848f81cea01eb0ab5007ac16fc01eb082f007ac0cec01eb0585007ac167401eb0ad5007ac2d0401eb0a99007ac16ec01eb0aa9007ac1cec01eb05b5007ac294c01eb09eb007ac02e401eb00bf007ac05cc01eb0863007ac1bb401eb07dd007ac0c8401eb0625007ac126401eb061b007ac127c01eb0b55007ac128401eb04d30304403ce156a00f38073803ce149a00f38209803ce0b4a00f382df803ce07ba00f381b7803ce009600f3829b803ce028600f3809c803ce028e00f3819d803ce0a8a00f38166803ce060e00f3817d803ce05fe00f3851b803ce0b3a00f3856a803ce07ce00f381f2803ce062200f38514803ce153200f3857b803ce0b7600f38417803ce0eda00f382da803ce14a609ea804bc14dc012f02b7004bc158c012f0255004bc025c01e702cd0079c0c0c01e702ff0079c29b401e708fd04a94025e0a6e009782988025e012e00f38144803ce054200f383fc8199a012f0537004bc1894012f04db004bc095c1015005d824b801760932064c802bc16fc00af0a9f002bc146c00af01c7002bc2a640b39) (ReplayFast.packedGroup 3 0x62d0081c05b40207081d040540406156a0101829b804060b4e010182e180406149601018522804060aaa010182948040608020101829a804060732010181b98040607960101847680406046e0101847880406139e01018291804060c5a010181a08040610160101814a80406052e0101840e8040607fe010182938040602c6010184c9804060426010180c88040604a60101819781bd201430ab50050c16440143059b0050c2914014307d90050c05e4014306c30050c25b4014309d30050c0d4c014303cb0050c0ffc014302270050c0aec0f410075855a801d60102007582d3801d60b86007582df801d60b0a007582ce801d615aa0075837e801d60df6007581af801d616660075842a801d60142))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x618558801860802006182e180186006a006183db801860eda006182df8018601020061803a8018600c200b58080802d6051200b5805a816a202030ab50080c0d0c020305370080c14d4020303990080c14a4020304010080c0284020305910080c166c02030a450080c0dcc020301010081c1f5c02070b4d0081c05e4020705230081c1b0c0207) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6180a180186027a0061809c80186028e006180a0801860676006182a28018606860061829b801860a6a00618294801860f4a006182d380186148a006183d8801860732) (ReplayFast.packedGroup 0 0x186156a006180258018601d20061806e801860626))))))
def a11 : List (Nat × Nat) := [(43,0x65e0d2038414209f), (46,0x1d00d00648310142099), (48,0x1e20df06681c40a2011), (58,0xd205001e20e1067032418008003f81b80bc04e018008003e00e), (64,0x34814008083c41c20ce0400138060020), (68,0x1e20e506681c40a2011), (75,0x7883941c20d00678334192071), (80,0x8003c41c20ce066830410007f03701780a804e01b808003e00e), (121,0x8083c419e0cd06401c40a2011), (122,0x3941be0d8068033819a0c9), (123,0x197836610007883841bc0d00608210098048), (124,0x10007083781a00c105a0210098048), (125,0x32f155025c0f107282f81780b805a82c010806e01800bc05200e), (126,0x6b12aa02000fe07d037016c0a8030017808003e00e), (127,0x6b132f155034811e070828413c09804001fc0dc05e02a008003e00e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x415000fc14fc003f0539000fc166c003f05bf000fc050c003f0139000fc051c003f0545000fc0cfc003f028f000fc0a44003f03f1000fc02d4003f09dd000fc0bec003f00dd000fc026c003f059d000fc2b54003f0ad9000fc2a64003f0aa9000fc149c003f02b9000fc0c5c003f02e7000fc24ec003f0201000fc022c003f001f0051c1d140ac1009b855a8026e0676009b80718026e01ce009b80258026e0056009b81b88026e0b8a009b81898026e0f3e009b829b8026e149e009b82098026e0aaa009b820a8026e0a7e009b80a38026e0272009b80a18026e07d6009b829c8026e0b36009b81ec8026e14de009b81888026e1452009b81cb8026e1442009b84eb8026e006a009b80308026e0b52009b81f88026e016a009b84ee8026e05f6009b806e8026e0112009b82b18026e0982009b82df8026e01f2009b85d18026e11fe009b84c58026e0926009b81e48026e06a6009b840b8026e0ea6009b85d58026e049e009b81258026e049a009b80518026e05ce009b84b88026e099e009b82668026e1112009b85548026e0cde009b84998026e00a6009b81b28026e01360704806ec161401bb00f70478402d6156a00b583e2802d6029e00b5803481b1201130ab50044c038c0113002b0044c0fac01130a4f0044c104c0113033b0044c012c011303710044c0c4c0113079f0044c039c011303d90044c14dc01130a6f0044c0184011305a90044c171401130a290044c0e5c011300350044c2884011309d70044c0c44011305550044c10540113053f0044c14e40113059b0044c050c011301390044c051c0113058d0044c029401130a010044c0224016b028f005ac0fc4016b0905005ac2774016b07c5005ac053c016b0069036240226062600898015802260f3e00898025802260a6e008980738022601c6008981ec8022606e200898537802260b1a008980528022614020089819d8022600c2008984798022604b6008985038022609160089840880226011200b58326802d605a600b5816e802d60d0a00b584008189201130ab50044c038c0113002b0044c0fac01130a4f0044c104c0113033b0044c012c011303710044c0c4c0113079f0044c039c011303d90044c14dc01130a6f0044c0184011305a90044c28a4011303970044c14e40113059b0044c23cc0113025b0044c1664011300230044c281c0113048b0044c0ccc011308110044c1714011300350044c2884011309d70044c0c44011305550044c10540113053f0044c16fc011301430044c04e4011301470044c15140113030b0044c098c011305030044c1cfc0113031d0044c011c0113003f0044c292c011305610044c06cc01130089005ac1894016b062f005ac0b54016b02fb005ac2774016b07c5005ac009c01fd008982a280226101e00898400802260a4e00898342802261532008981088022605aa0089816c8022611e2008982ce802260cd60089831580226095600898124819e200c305370030c0a2400c302570030c15dc00c3065b0030c11d4140d002b8073800ae0626002b8044800ae00c2002b8015802d606ea00b583d2802d607ba00b58508829b200570ab50015c0184005700890015c012c005700e70015c0c4c005701430015c04f4005701390015c051c0057033b0015c1514005700b50015c2844005700dd0015c03a40057036f0015c163c005705a50015c293400570b6b0015c29dc0057096b0015c16fc005704130015c275c005703110015c0e54005705550015c00d4005704150015c14fc005700f30015c2074005701010015c277400570a830015c040c005702950015c0a5c005703e50015c259c0057062b0015c247c005702490015c167400570b530015c2b540057061b0015c16ec005703150015c16d4005708550015c294c0057002b0082c27ac020b00b90082c05cc020b07dd04714040e0b7e0103819d8040e0c46010383128040e123e010381248040e0932010382598040e0b3a010385a98040e15b2010382938040e0cfe0103843e8040e15520103824f81d5a02030ab50080c2934020304130080c2074020305930080c166c020305a50080c1f14020300690080c1b0c020303530080c058c0203016d0080c0f940203091b0080c0a54020302bb0080c1e84020305510080c2204020302290080c08ac0203030f032b403ce142200f38405803ce0ff200f384bd8192a01d308f9053640376011200dd85088037600c200dd802580376028200dd819d8037605aa00dd817d8037601e600dd85368037606f200dd84838037610160876805ac2ad4016b0061005ac012c016b00dd005ac0c4c016b0143005ac04f4016b0139005ac051c016b0141005ac0cec016b0545005ac0dcc016b05a7005ac2914016b07b1005ac170c016b05bf005ac02d401d303070074c0bec01d303030074c0bfc01d305850074c167401d30ad50074c100401d303fd0074c0ffc01d30a990074c2bdc01d305bb0074c020401d305b50074c056c01d301730074c061401d30a530074c20e401d30a590074c1f7401d3082f0074c146c01d3062f0074c0a2401d302910074c16a401d305cb0074c022c0e4500b5855a802d601ba00b58522802d60aaa00b5820a802d60a7e00b582d3802d60b8600b582df802d6062600b583d8802d606e600b58030802d6009600b580a3802d6067600b582a2802d60a6200b5818d802d6123e00b5802b802d6073200b58558802d6016a00e984ee803a6169e00e985ab803a615aa00e985a9803a60c3600e982dd803a6062e00e982bd803a60b6a00e9849d803a6051e00e98529803a607fa00e9804582552016b0ab5005ac0c4c016b0545005ac012c016b00dd005ac169c016b05c3005ac1ec4016b0061005ac14c4016b0057005ac2ac4016b0399005ac247c016b031b005ac1644016b059b005ac2914016b0143005ac04e4016b0147005ac2964016b076d005ac01d4016b00a1005ac0734016b024d005ac092c016b00ff005ac2cc4016b0179005ac20e4016b06c3005ac0ffc016b0353005ac0aec0f41) (ReplayFast.packedGroup 4 0xfc2ad4003f00e3000fc00ac003f0a4f000fc104c003f0555000fc1054003f053f000fc105c003f03ef000fc175c003f0539000fc166c003f004b000fc0c4c003f079f000fc14dc003f03eb000fc1714003f00e7000fc0f64003f0371000fc050c003f0139000fc051c003f033b000fc29bc003f0311000fc28a4003f0a21000fc0e5c003f09d7000fc00d4003f0061000fc16a4003f0089000fc007c011709dd0045c1f14011707b70045c01a4011706c30045c1b14011706ed0045c11a40117015302ac4007e156a001f800f8022e0112008b819d8022e0096008b80158022e01c6008b81b88022e0626008b83cf8022e01ce008b81ec8022e0a6e008b85378022e00c2008b82e28022e1452008b81cb8022e006a008b85108022e13ae008b81888022e0b7e008b80a18022e0272008b80a38022e0a8a008b817d8022e0c4a008b82bd8022e0c56008b806e8022e100a008b84008022e0d1e008b84208022e0cfe008b81078022e1652008b83a78022e1496008b82ce8022e15b2008b830d8022e0ee6008b85548022e174e0560800fc2ad4003f00e7000fc038c003f002b000fc0f64003f0089000fc158c003f03eb000fc293c003f0413000fc0cec003f004b000fc0dc4003f0313000fc1e7c003f0537000fc29bc003f0061000fc16a4003f05c5000fc28a4003f0397000fc00d4003f0a21000fc275c003f0311000fc1554003f))
def a12 : List (Nat × Nat) := [(15,0xf107701c40a2011), (21,0xf106681c40a2011), (48,0xee070835c1a00cf066032411e084), (90,0x6b12aa02000fe079037015c0a8030017808003e00e), (110,0xcbc10007883841bc0d00420130090040), (121,0x1e20e407083781ac0d00678334188084)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x670054c19cc015306450054c1a5c01530a2b0054c2ce401530a070054c16640153080b0054c0a540153048d0054c02a401cf062b0073c13f401cf049b0073c150c01cf04b10073c17b401cf0ae30073c263c01cf00e70074c289c01d302b30074c0b4c01d3087f0074c2a7401d30bad0074c0c7401d301d70074c1b9401d30a4b0074c018c01d3002103644039e05ce00e783348039e0552058e8054c007c015305bf0054c29a40153033b0054c15140153008b0054c191401530a9f0054c1a5c01530a070054c122c0153048d0054c2c440153082f0054c250c0153059b0054c051c015302d50054c0c1c015306690054c167401530ad50054c163c015304d30054c2bdc015306810054c2d0415510067855a8019e0a8a0067800f8019e0b7e006785348019e0116006784a18019e0b360067854f8019e027a0067809c8019e028e006780a08019e0676006781878019e037a006780db8019e1552006785038019e0b2e006785818019e00aa006783768019e00ca00678033802a60a0a00a98224802a615ee00a980548039e145600e78073803a6060e00e9856c8167201cf033b0073c18ac01cf06230073c1d6401cf05430073c2b8c01cf00a70073c0ffc01cf00d901f2402a6011600a982df802a6153e00a9833a802a6136200a98185802a6035600a9854c802a60ac200a98478802a60b3a00a98053802a6013e00a98183802a6015200e7848d8039e0eb200e783848039e0e1a00e7801e80f0a01c700030071c282401c70a0b0071c18e401c706750071c06dc01c7047905034028e062200a382bf8028e13ae00a380018028e03fe00a385058028e0c7200a3833a8028e036e00a3823c8281a005705450015c007c005705bf0015c29a40057008b0015c2c440057082f0015c0d14005709430015c166c005709db0015c2a7c005701430015c04f4005701390015c0cec005702cd0015c0b3c0057002b0051c18ac014706230051c0d04014700a30071c1c5c01c705430071c1d6401c705310071c202c01c70a990071c2b8c01c7028b0071c167401c700e30073c0c4401cf05410073c2f3401cf07af0073c191401cf03ff0073c0b1401cf01bd0073c100401cf0aa90073c029c15f900e381938038e15ee00e382488038e059200e381678038e059a00e3800f8038e14d200e385888038e105e00e384ed8038e028600e3809e8038e027200e380a38038e067600e380718039e148a00e781ff8039e07fa00e7840e8039e01ce00e984eb803a6058a00e98200803a6175a009a8073c291401cf05550073c105401cf053f0073c0ffc01cf03270073c2bdc01cf0ae30073c250c01cf059b0073c276c01cf00fd0073c277401cf0a0f0073c039c01d301bd0074c2aa401d300a705814039e156a00e781ff8039e15c600e782488039e128600e782cd8039e153e00e783398039e0c8a00e7834b8039e140e00e782cc8039e0bda00e782458039e042e00e784698039e11b200e782838039e0dca00e781e58039e16b200e780b88039e02ce06f48071c2ad401c703270071c2bdc01c704910071c0b3c01c7001f0071c29a401c70b110071c20bc01c709430071c166c01c709db0071c2a7c01c701430071c04e401c701470071c0cec01c700d90071c0f9401c70a4d0071c0f8c01c704130071c155401c7075f0071c207401c704150071c026c01c70b770071c14fc01c709dd0071c018c01c70b790071c283c01c709d70071c1b9401c706ed0071c037401c706730071c1a5c01c705990071c17b401c70217046c40376036e00dd82888037600aa05968051c2ad40147033b0051c0b34014705450051c007c014705bf0051c29a40147008b0051c188c0147062b0051c00ac014702c90051c0b3c01470b110051c20bc014705bd0051c16dc01470a550051c250c0147059b0051c276c01470a9f0051c050c014701390051c051c014701410051c293c014703e90051c0fbc014707ab0051c104c014700d90051c2b84014705550051c1d7c014700dd0051c10540147053f0051c176c014707270051c0a440147028f0051c0a240147080f0051c2a640147098f0051c0fc4014705a90051c20340147059d0051c1d4c0147009b0051c277401470b790051c275c01470b450051c028c01c707d70071c1f6401c7091b0071c1c34149500a3855a8028e061e00a385bc8028e13ae00a382df8028e13b600a3854f8028e02b200a380318028e0fb600a383728028e0dda00a385258028e009600a381908028e047e00a380e08028e170a0566804dc2ad40137082f004dc16f4013705b7004dc295401370943004dc166c013709db004dc261c01370179041c4022e0b7e008b854f8022e039e008b82898022e1532059c8025c250c0097059b0025c2a7c009706750025c1a7c009701ad0025c15840097003f02cc400ae059e002b8166800ae0b7e002b800f800ae14d2002b8588800ae105e002b84a1800ae0b36002b84ed800ae153e002b80a1800ae0272002b80a3800ae0676002b82a2800ae0672002b8521800ae1456002b8163800ae1422002b815f800ae0586002b8193800ae1532002b84eb800ae15ee002b8478800ae0b3a002b82bf800ae039e002b8018800ae126e002b8322800ae1312002b820c800ae0b2e002b80db800ae149e002b81f7800ae07ea002b8209800ae0bae0088800fc050c003f0139000fc051c003f033b000fc1514003f0313000fc038c003f00e7000fc012c003f002b000fc0dc4003f079f000fc293c003f03d9000fc1714003f03eb000fc14e4003f03ef000fc14dc003f0413000fc166c003f05d7000fc1554003f0415000fc14fc003f001f0045c0b34011702c70045c2844011702c30045c0374011709d70045c27740117051f0045c022c01370397004dc00d40111008b829b8022e1452008b84308022e00ae008b82488022e0c56008b83118022e0512008b84028022e100e008b828b8022e04b60b188044c2ad4011305550044c1054011304170044c1f14011307b70044c01a4011306c30044c27cc0d89) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9b83158026e051e009b81448026e07e2009b84068026e07e6009b804d802a613ba00a985bc802a6106e00a985d1802a613ae00a9811f802a6133200a9803182df200cf002b0033c007c00cf05bf0033c29a400cf0a9f0033c0cec00cf05450033c019c01530a4f0054c2b84015305a70054c290c01530a9904b24019e0a8a0067800f8019e0b7e006785348019e01160067854f8019e067600678033802a615a600a98170802a60b3a00a98315802a60c4600a9854c8150a00cf0ab50033c0cec00cf05bf0033c2a7c00cf001f0033c29a400cf09430033c166c00cf0b110033c20bc00cf05450033c022c00cf00a30033c16f400cf05b70033c295400cf01390033c051c00cf00e30033c275c00cf) (ReplayFast.packedGroup 2 0x26e149e009b82098026e0aaa009b820a8026e0a7e009b82df8026e13b6009b85888026e105e009b854f8026e1472009b81f48026e0ebe009b83d58026e0116009b84a18026e0b36009b82498026e0922009b81938026e1532009b857b8026e0b3a009b81838026e0062))))
def a13 : List (Nat × Nat) := [(15,0x7881c40a2011), (21,0x32f03c41de0e106f01c40a204c), (37,0xc440f106803241600a0048823805e027), (51,0x32f03c41c20de06401c40a204c), (68,0x1d08d6255407282000fe0710370150082030017808003e00e), (69,0x65e0d20384142091), (77,0x19783480f107703841bc0d0066032416a09104001b8098030), (81,0xaa80f1077034019a0a0048821003e00f), (110,0xaa80cd064024411a084026012005e02b), (113,0x77034019a0b00578280122084)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x143001dc04f400770139001dc051c00770141001dc0cec00770545001dc28e400770779001dc00ec01d303270074c2a6401d30af70074c23c401d3059d0074c082c01d30b490074c036c01d305ab0074c026c01d303190074c230401d305410074c023401d3005b0074c275c01d301790074c000c01d30a090074c18e401d300a90074c2bd401d306530074c0f3c01d309b50074c2d0c01d306a50074c010c0811009b85348026e153e009b84178026e0c02009b80e28037a011b0abf0046c2ad4011b09430046c166c011b01470046c007c011b0a690046c050c011b013d0046c0504011b01390046c0cec011b0b490046c153c011b00db0046c16ac011b020b0046c2304011b005b0046c018c011b06ed0046c0c84011b008d004dc2aa4013701bd004dc0af411a5008d8191802361286008d82cd8023600e6008d856b82b1200b70abf002dc2ad400b70327002dc2bdc00b705bd002dc16dc00b70a55002dc250c00b7059b002dc1e1c00b7078304d0400ee0b7e003b854f800ee003e003b8534800ee1472003b8015800ee1286003b82cd800ee0286003b809e800ee0272003b80a3800ee0282003b819d800ee0a8a003b802d800ee11e2003b82ce800ee0416003b853a800ee1692003b8290800ee0622003b8516800ee1412003b806d800ee168e003b8417800ee13ae003b8554800ee00e6003b8031800ee00ca003b805f800ee01aa003b8046800ee15ee003b8055800ee015a003b8581800ee0d2e003b8339800ee0b32003b80d8800ee0ac2003b801d8026e007e06a68046c2b04011b0ab50046c2afc011b05ad0046c14fc011b08c10046c16ac011b05bf0046c250c011b059b0046c01a4011b0af50046c1e1c011b06d30046c1e0c011b06c90046c24ec011b093f0046c02340137072f004dc01ec013709dd004dc171c0137087b052540236156a008d855f802360d86008d83628023608be008d822b81ee200e70ab50039c250c00e7059b0039c2a7c00e706e50039c1bb400e700550039c165c00e705190039c1a6c00e7003f0039c06c40ac1005b855f8016e0b7e005b854f8016e003e005b85348016e1472005b80158016e1286005b82cd8016e0286005b809e8016e0272005b80a38016e0282005b82a28016e06be005b854d8016e15ee005b804d8016e0042005b85698016e0412005b80ff8016e040a005b82c28016e0ac2005b84eb8016e1552005b85a08016e15b2005b85e38016e105e005b82a78016e017e005b805d8016e152e005b82008016e119a005b80298016e1496005b84768016e09c6005b85e78016e1626005b82148016e084205188029c2ad400a7003d0029c01f400a706eb0029c1c2400a704310029c106c0a31002182df8008615360021857b800861286002182cd80086003e0021853480086153e002180a3800860676002180108014e1362005384c18014e0b06005382c28014e1576005384178014e1616005381948014e1552005385338014e1682005380548275a00430ab50010c16fc00430a9b0010c16ec004305b50010c294c00430af70010c0d7c004309430010c166c0043001f0010c29a400430a9f0010c050c004301390010c051c0043033b0010c0c4400430a2d0010c28240043082f0010c275c004300e70010c018c004300b90010c1b94004306ed0010c008400a704710029c165c00a700550029c016c00a70aa90029c23b400a70b3f0029c01cc00a70521037e40086156a00218188800860b7e0021854f800861412002184eb800860dda0021851680086105e0021854d8008615ee002181af800861286002182cd80086140e002182cc80086036e00218245800860042005384768014e0e720053802980236011a00e982b0803a6155200e9837d803a6105a00e9815e8196201cf0abf0073c2ad401cf08c30073c23ac01cf00db0073c16ac0f2d0021855a80086157e0021802380086004200e783728039e00c600e784618039e0d9200e78460823aa01370ab5004dc16fc01370a9b004dc2bdc01370a9f004dc007c01370a69004dc28e40137002b004dc250c0137059b004dc050c01370139004dc051c0137033b004dc0b84013702d5004dc0b740137009b0073c148401cf05830073c161401cf0abb0073c20bc01cf03290073c299c01cf00a90073c275c01cf07af0073c2d0401cf07730073c2aa401cf05610073c2c2c01cf01bd0073c039c01d30a070074c166401d3048b0074c011c01d306590074c1b9401d3032f0074c02fc0df500e780d88039e061200e7823e8039e08fe00e784158039e0c6200e7824c8039e05ee06048054c000c01530a090054c18e4015306530054c07b4015301ef0054c281c015301ad0054c1204015301db0054c1ca41401009b855f8026e156a009b81708026e06be009b82378026e0bae009b854f8026e003e009b85348026e1472009b83bc8026e066a009b84a18026e0b36009b84ed8026e0286009b809c8026e028e009b819d8026e01be009b85688026e01c6009b81888026e105e009b84eb8026e00ce009b85548026e15b2009b817e8026e119a009b80348026e15ea009b806d8026e148a009b84ea8100200cf02d50033c0b8400cf03610033c0d7c00cf0a6b0033c06f400cf02550033c19cc00cf06970033c06c400cf0a070033c1cb400cf048b0340400ae0b7e002b84a1800ae0b36002b800f800ae14d2002b854f800ae0286002b809c800ae028e002b819d800ae0a8a002b8588800ae105e002b8045800ae0056006780338026e013600a98298802a605c200a9816a802a6060e00a98071802a60b3a00a9856a802a613ae00a9854c802a615ee00a985a0802a6147600a980de82aa201370ab5004dc16fc01370a9f004dc28e401370335004dc022c01370b11004dc20bc01370943004dc166c013709db004dc293c013703e9004dc1eac01370413004dc1d7c0137009b0054c1cec01530b2b0054c1604015303030054c0bfc0153059d0054c2b54015303f50054c0fc4015303f30054c2bdc015309470054c1e8c11d9) (ReplayFast.packedGroup 3 0xf982cd803e6028600f9809e803e6027200f980a3803e6028200f982a2803e6000600f98506803e6058a00f98504803e6068e00f9812a803e6119a00f9806f803e616aa00f9802e803e60a4e00f9854c803e611ae00f982ce803e6169200f980e2803e6049a00f9806d803e6105e00f982d6803e60b5600f98201803e6081200f982a0803e600b600f982eb803e602f200f98361803e60d8a00f981a8803e601d200f98525803e601ee00f98338803e60cee00f980ec803e611ce00f982f7803e6097e0688807bc12b401ef04ab030c403a6157e00e982ab803a602aa00e983dc803a602d209a8801dc2afc00770335001dc00ac007705bf001dc250c0077059b001dc007c00770a69001dc2a7c0077))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f007fc16fc01ff0a69007fc050c01ff013d007fc04e401ff0147007fc050401ff033b007fc151401ff0a99007fc23c401ff059d007fc2d2401ff008d007fc036c013500f9855f803e6158200f9855a803e6003e00f982df803e614d200f9854f803e6067600f9819a803e614be00f983bc803e6059600f98164803e6059e00f98166803e61286) (ReplayFast.packedGroup 0 0x1ff0779007fc0cd401ff))))
def a14 : List (Nat × Nat) := [(16,0x65e0d984001e20ee070033819a0c905a02c00e2051), (21,0x19781e20e106f01c40a204c), (29,0x65e07883b81bc0cd06481c40a204c), (41,0x155025c12803701a008203701800bc05200f), (45,0x1bb8c4411e05a817803e00e), (51,0x1b308083c41a00cd06482d015a0a0048823c108071), (57,0x31104b81a00c9058028012206e01800bc05a00e), (70,0x622078838019c0cd064830416a071028810405e01f), (77,0x1a70c440e00680304160060026012003c010), (84,0x1e20ee06803341920bb05802bc122084), (115,0x5a608f038019c071028808003e00e), (116,0x3a11c0cddc17e03f81ec0ee071032013c082037), (123,0x1d80e8072831016a0b3), (124,0xcbc0f1077838019a0c905781c40a204c), (127,0x32f03c41c00ce066832416a0b0038814409802f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3210043c0924010f024b0043c0934010f09330043c246c010f067b0043c13d4010f08150043c095c0a190077855a801de003e00778534801de04160077854f801de0a2a00778515801de178600778527801de0826007784ed801de02860077809c801de028e0077819d801de000600778163801de0c7200778329801de063a007785d9801de04b60077812c801de140e00778243801de0ada007780f8801de143e00778321801de142a00778500801de04a200778126801de0616007780d8801de04c20077846e801de163e007782b0801de07e2007784e6801de02f608388011c16fc0047082f0011c007c00470a690011c2a7c00470a2b0011c250c0047059b0011c276c004701430011c04e4004701470011c0cec004705450011c260c004705850011c167400470ad50011c2da4004705bb0011c16d400470a530011c00ec004709d70011c000c004702c70011c07fc004706390011c194c00470bb30011c095c0047025b0011c16a400470a070011c166400470023003bc121c00ef0b9b003bc190c00ef0565003bc0c2c00ef01b1003bc172c00ef0561003bc021c00ef00ef02ee400ee0b7e003b84a1800ee0b36003b82bf801da005705bf0015c250c0057059b0015c007c00570a690015c276c00570a9f0015c050c005701390015c051c0057033b0015c15140057002b001dc00ec021b0bc30086c1454021b0a4f0086c0fbc021b0a2b0086c28e4021b04130086c175c021b02cf0086c0b1c021b0a110086c0b0c021b08d10086c275c021b03f50086c042c021b00b90086c260c021b082f0086c15fc00ed010b82df8042e1286010b82cd8042e13b6010b854f8042e0922010b81938042e1532010b857b8042e11e2010b82ce8042e020a010b84178042e0afe00888082c28ac020b01c50082c1914020b06750082c06b4020b0a070082c1224020b0485058c400ee0056003b82df800ee1286003b82cd800ee003e003b8534800ee153e003b819d800ee0a8a003b801d80416162e0105851580416146e0105853b80416059e01058163804160586010584eb804160206010580828042e0926010b854c8042e0b3a010b804f8042e0afe010b84178042e038a010b83838042e0cea010b85728042e140e010b823d8042e0476010b823b8042e0d26010b83418042e0ffe07f8804fc1514013f0a99004fc1674013f08f1004fc2c5c013f001f004fc16fc013f0a69004fc2a7c013f0143004fc04f4013f0139004fc051c013f0107004fc20bc013f01c5004fc2894013f0ae5004fc06f4013f023b004fc2aa4013f091b004fc027c1605010785608041e156a010781938041e15ee010780818041e1286010782cd8041e13b6010785e28041e00d2010784678041e0d86010783628041e0bae010780448041e0826010785268041e01ca010782d68041e0b560107820b8041e00b601078031827ca020b05bf0082c250c020b059b0082c007c020b0a690082c2a7c020b01430082c04e4020b01470082c0cec020b05450082c02e4020b09b10082c20bc020b05210082c15fc020b0bc5003b4040e08120103807280f9a0077002b001dc007c007705bf001dc29a400770a9f001dc0cec00770335001dc00ec020702cf0081c297c020700f90081c275c020700ff0081c02e40207082f0081c1ebc01370ab5004dc007c013705bf004dc29a401370a9f004dc0cec01370335004dc297c0137009b0081c2914020703f90081c276c020707df0081c1554020704150081c14fc020702cf0081c03e4020709d70081c03fc020707790081c0b2c020702c90081c050c0207013d0081c04e4020701470081c0504020705450081c040c020b00df0082c0404020b02550082c283c020b09dd0082c01dc020b0b490082c2d1c020b08f10082c2aa4020b0afb0082c1edc00e5007782df801de0b3a0077856a801de00ee010582dd804160b6a0a528081c2ad4020709430081c166c020709db0081c2a7c0207031b0081c1484020705850081c167402070abb0081c2d04020707d90081c2aa4020701bd0053402e60b060ad08053c2ad4014f00630053c02e4014f06ed0053c1bec014f03210053c0cbc0cb1009b855f8026e156a009b81678026e003e009b82df8026e14d2009b854f8026e0676009b819a8026e14be009b807c8026e13ae009b807f8026e0592009b81668026e1286009b82cd8026e0286009b809c8026e028e009b82a28026e01b6009b82a78026e013600a782ce8029e15aa00a7857b8029e0b7600a7856c8029e0b6a00a785548029e14a600a780de8029e014e010384608040e01ce010383b08040e0172010383768040e0df6010381908040e065e06588053c29a4014f0a9f0053c20bc014f05830575401de156a007782df801de15aa0077857b801de06be007782c2801de1286007782cd801de0ec200778034801de0dca00778376801de166a00778361801de00ee00a7804a823b201370abf004dc2ad4013700db004dc16ac013705bf004dc250c0137059b004dc03e4013709d7004dc153c013702cf004dc007c01370a69004dc2a7c0137033b004dc0cd401370a5f004dc03fc01370779004dc0b2c013702c9004dc0b3401370143004dc04f401370139004dc051c01370141004dc29d401370521004dc285c0137009b0053c28b4014f0b470053c2304014f0aa90053c01cc014f00630053c05fc014f01010053c0954014f0a0f0053c1024014f06c30053c1b14014f03530053c0d44014f00a70081c23c402070afb05c84029e067600a782df8029e128600a782cd8029e0a9e00a780398029e00ca00a782b08029e01b600a7854f8029e014e0103834b8040e0ce6010382cc8040e02060105818580416007e010585258041600fa07088053c09c4014f0b030053c0cbc014f00a70082c189c0ef5010382b08040e1286010382cd8040e153e010385038040e0b320103834d8040e007e010381858040e04ca010383848040e1602010382ad82c6a020303350080c286c020301ad0080c070402030a070080c12340cd1) (ReplayFast.packedGroup 3 0x778105801de02f2007783b5801de0d86007781a8801de12ee007781f8801de128e007780a7801de1496007783dd801de0e1a007780b680f2200470ab50011c0fbc004705d70011c293c004704130011c00ac004703430011c16fc004705bd0011c16dc00470a550011c250c0047059b0011c007c00470a690011c276c00470a9f0011c050c004701390011c051c0047033b0011c151400470bc30011c1454004703ed0011c28ac0047052b0011c14cc004703f50011c20bc00470023003bc124c00ef0491003bc2a6400ef0845003bc23c400ef059d003bc082c00ef00770043c275c010f010b0043c15fc010f00690043c2844010f07b70043c1b0c010f06e50043c1bb4010f03530043c012c010f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x59b0043c276c010f06c30043c024c010f016d0043c2c24010f07bb0043c1edc010f0b450043c2adc010f01bb0554401de156a007782df801de162200778417801de011600778527801de0826007782de801de0b6e0077852a801de1286007782cd801de13b600778249801de092200778193801de15320077857b801de0b3a007784c3801de060e) (ReplayFast.packedGroup 1 0x10f0ab50043c16fc010f0a9f0043c2824010f09d70043c2c44010f082f0043c250c010f))))
def a15 : List (Nat × Nat) := [(17,0x19781e20e006601c40a204c), (21,0xcbc0f106f01c40a204c), (29,0x32f06901800b404001fc0e206e02f00c005e01f), (59,0x19783480f107083301920b504882000fe06e02f013c09800e), (67,0xd6265e0bf03841a00ce06483041600a004e824411e08003f81c40dc05e02080ec06000e), (77,0x19781e20ef0700334192071028813003e00e), (79,0x65e07f03c41ca0e0066832016a0b0038814405e00e), (83,0x8f83b01800b0056823010006e01800bc04000e), (92,0x3781a00b4058027c122084), (128,0x3b01d00d006683241880b0050024411e084), (129,0x1fc0e006401f80e2051), (130,0x3480d006783241820b004f8260122084), (131,0x18881fc0e5070032016a08003881b80a204101800bc03e00e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21001fc2a64007f08f1001fc1674007f020b001fc00fc008f01cf0023c0944008f01c50023c011c00f70a2b003dc297c00c70a7d053c4011e105e0047800f8011e14d20047854f8011e0676004780468011e0be2004785a18275a007f0ab5001fc007c007f05bf001fc29a4007f0545001fc0084007f0a99001fc1674007f020b001fc23c4007f0327001fc2bdc007f0335001fc008c007f002b001fc0d0c007f0943001fc166c007f09db001fc2a7c007f0143001fc04f4007f0139001fc051c007f0141001fc0cec007f0b47001fc2974007f0aa9001fc0c44007f0a2d001fc28ac007f0a09001fc20bc007f0b49001fc275c007f00ff001fc01a4007f0073001fc14a4007f0063001fc0354007f08cf001fc2ddc007f005b001fc1b4c007f06c9001fc1054007f072f001fc14fc007f05e9001fc2774007f06c3001fc1b14007f0351001fc25dc007f0751001fc0534007f04e1001fc1b74007f043702fc40086004600218015800860686002182df800861286002182cd80086003e0021853480086153e002180a180086027a0021809c80086028e002180a0800860676002180238008604160021853a800860a420021818880086145a00218515800861412002185a380086105e002184eb800861552002180398008600c60021803280086017e0021806a8008600ce002182f88008601360021817e800860042003f8478800fe1692003f806d800fe0b56003f8017800fe0156003f8056800fe1606003f834b800fe0ce6003f82cc800fe0616003f80d8800fe0ac2003f801f81c22005f0ab50017c2afc005f05bf0017c250c005f059b0017c1b4c005f06c90017c1e34005f07870017c1cbc005f093f0017c24ec005f07b90017c01ec005f045d0017c00bc010f090d036e4019e0a42006781058019e066a0067818382be2008f03350023c008c008f002b0023c16fc008f09430023c166c008f001f0023c29a4008f0a9f0023c051c008f033b0023c1514008f05850023c1674008f00470033c01dc00cf00670043c160c010f082f0043c021c012b0311004ac15fc012b09d7004ac000c012b00f9004ac02a4012b091b004ac299c012b0ab9004ac28fc012b0a7d05394021e0b7e0087854f8021e003e008785348021e00ce008782c18021e105e0087803b8021e008e0087856a8021e0b76008782da8021e14a60087857b8021e0a8a008782ce8021e0b0a008780118021e0286008780a38021e06760087804d8021e010e009584eb802561412009580548025616160095848d8025616e20095853380256173e0ab88043c20bc010f05450043c1674010f001f0043c29a4010f0a9f0043c050c010f01390043c051c010f033b0043c2b64010f0aa90043c06f4010f02bd0043c2c2c010f00a70043c28ac01cd0067803b8019e008e006782df8019e15aa0067857b8019e0a8a006782ce8019e0046006784a18019e0b360067800f8019e14d20067854f8019e028e0067819d8019e14ba006781888019e145a006785158019e1412006784178019e13ae0067804d8019e1682006780108019e00ce0aa8803bc2ad400ef05bf003bc2b5400ef0af7003bc151400ef059d003bc0d7c00ef0585003bc008c00ef002b003bc0d0c00ef0943003bc166c00ef001f003bc29a400ef09db003bc2a7c00ef0143003bc04f400ef0139003bc051c00ef0141003bc0cec00ef02cf003bc0b6400ef02e1003bc082400ef01ff003bc081400ef0561003bc275c00ef0aa9003bc2d0400ef0ad9003bc2f1c00ef082f003bc0c4400ef054f003bc02fc00ef00bb003bc061400ef0533003bc160c00ef09a3003bc291400ef0401003bc014c00ef06c3003bc23b400ef016d003bc2f3c00ef081d003bc0c3c00ef07f7003bc200c0c91004782df8011e15aa0047857b8011e0a8a004782ce8011e0046004784a18011e0b360047800f8011e14d20047854f8011e028e0047819d8011e1622004780458011e105e00478023801de059e007780ff801de040a00778051801de13ae0077856c82aa2008f0ab50023c16fc008f001f0023c29a4008f0b110023c20bc008f05450023c022c008f0ad50023c16ec008f05b50023c294c008f0af70023c1674008f05850023c008c008f002b0023c0d0c008f09430023c166c008f0a9f0023c050c008f01390023c051c008f033b0023c2974008f03110023c2824008f07610023c275c008f0adf0023c2aa4008f01bd0023c0af41475002380158008e06860023800f8008e0b7e002385348008e153e002380a18008e0272002380a38008e0676002382a28008e0046004785888011e01160047829b8011e0a52004784178011e07d2004783d58011e07ea004785708011e00ee004780238021e0076008784eb8021e1412008780ff828d2008f0ab50023c1514008f01390023c050c008f001f0023c16fc008f0a690023c00ac008f03430023c008c008f05370023c0fa4008f0b110023c20bc008f07ab0023c14a4008f03f50023c2b84008f00770023c022c008f0a4f0023c104c008f09430023c166c008f09db0023c2a7c008f01470023c0cec008f03070023c082c008f0a750023c2644008f0a090023c149c008f09d70023c2c14008f00470043c0f24010f0087004ac23c4012b035f004ac2bec012b07b7004ac01a4012b06ed004ac02540d850047855a8011e0b7e004785888011e105e004783d58011e07d2004785278011e0826004784ed8011e065a004781128011e008e010b83b58042e0d86010b81a98042e01de010b85258042e160e010b811b8042e0f6e010b833d8042e064206ec8077c2ad401df0a4f0077c104c01df09d30077c25bc01df03f30077c0a640c590047855a8011e1286004782cd8011e153e004780bf8011e00d2004783728011e00e6004785838011e155200478023803be037600ef834b81662010f05bf0043c2a7c010f0a090043c275c010f0b110043c20bc010f07ab0043c293c010f04130043c250c010f059b0043c0f24010f00870077c05fc01df00690077c2c2416f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa2b000ec0c6c003b0143000ec051c003b01c3000ec06f4003b026f000ec22d4003b0aa9000ec0b9c003b031d000ec1354003b0a01000ec0aa4003b04cb000ec131c003b0561000ec1854003b066f000ec01f4003b0b9f000ec2e74003b0365000ec2504003b093f000ec01e4003b001d0371401ee1456007b85e5801ee0a1a007b80de801ee036e007b8503801ee04ba007b8513801ee1116007b8173801ee0992058e8023c13d4008f08150023c12dc0a19003f8015800fe0042003f858b800fe0a56003f8011800fe0b7e003f84a1800fe0b36003f8163800fe1422003f84eb800fe0afe009e8010c008c0043002b0010c007c004305bf0010c29a400430a9f0010c0cec004305450010c0cd40043) (ReplayFast.packedGroup 2 0xec2ad4003b0a4b000ec16fc003b0943000ec166c003b0a9f000ec008c003b0021000ec007c003b0a69000ec073c003b0b17000ec0cec003b002b000ec082c003b01c9000ec1484003b0a99000ec23c4003b0251000ec0714003b082f000ec00fc003b007b000ec09a4003b0597000ec281c003b07f9000ec099c003b024d000ec092c003b))))
def a16 : List (Nat × Nat) := [(14,0xcbc0f106082d814208d038814409800e), (16,0xcbc0f106481c40a204c), (17,0xcbc0f106601c40a204c), (23,0x1bb8cbc14e0a00478158080037017809e041018008003e00e), (31,0xcbc0f1077838016a0b0038814409801f), (35,0x77037c1a00cf04f027013608e), (49,0x8003c41dc0df068033c19a0c90580238108071), (51,0xf1070834019a0c906082d0122084), (59,0x32f03c41800b405881c40a204c), (61,0x10007883b81be0d006783341940c80580270122084), (119,0xbf04001c20d0066028013a08003f81dc0dc05e02a013006e01f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x537003cc008400f30023003cc276c00f30143003cc1b1400f30079003ec036400fb0a45003ec028400fb07b7003ec1ce411d90079855a801e61286007982cd801e613b600798526801e607c600798209801e602a2007983db801e60e72085e8032c007c00cb0a690032c2c4400cb082f0032c14a400cb05370032c082c00cb05bd0032c16dc00cb0a550032c250c00cb059b0032c276c00cb0a9f0032c050c00cb013d0032c04e400cb01470032c2cf400cb00d90032c0f8400cb0a4d0032c0f9c00cb05d70032c104c00cb00890032c263c00cb00ab0032c14b400cb0b3b0032c2c0c00cb080b057f40156156a0055819d80156153e0055800f8015614d2005581058015601c6005584eb801561286005582cd8015616220055841780156014600558183801560a520055829b8015613b6005580a1801560272005580a3801560c8a005584d880156037a005580db80156064e00558571801561552005582cb8015615ee0055859e8015600aa0065806c801960dda006585268019607ce006583db8104a007f001d001fc007c007f05bf001fc29a4007f020b001fc0084007f0023001fc00ac007f0943001fc166c007f0a9f001fc050c007f0139001fc051c007f033b001fc2c5c007f0a2b001fc14ac007f0533001fc26c4007f082f001fc2a64007f003f0032c23c400cb00e30032c028c00cb010704eb40076156a001d800f800760b7e001d8534800760416001d8010800760046001d8015800760686001d84a1800760b36001d854f800760286001d809c800760676001d80e780076038a001d8290800760392001d858b80076105e001d854c800761456001d82958007611e2001d80818007604a2001d8124800760496001d812680076007e001d803d8007604d2001d850380076003a006582bf8019613ae0065831c80196150a006580e9801960e220065818e8019617ba006582b0801961496006581738019600fa0065826580196098e00658153801960cde006581b280196007a006580a8801960d8a006580c081aa2007b0405001ec039407c5001d8015800760046001d801080076003e001d82df8007614d2001d80e780076162e001d819d80076153e001d8105800760392001d8290800761532001d84788007604a2001d80e280076105e001d801f8007600f6001d83fc800760976001d825c8007604d2001d85038007604ce001d8126800760492001d8295800761456001d800e800f60e22003d8319800f613ae003d80ee800f6013e0a00800ec2ad4003b05bf000ec2a7c003b0023000ec0084003b001f000ec29a4003b01cf000ec2c5c003b033b000ec00ac003b020b000ec0724003b0521000ec2a64003b08f1000ec0944003b01c5000ec20bc003b003f000ec01ec003b0269000ec281c003b0249000ec28ac003b0139000ec051c003b0141000ec292c003b001d001ec190c007b030b001ec11e4007b01ab001ec18e4007b0561001ec275c007b003d0032c01f400cb07090032c01940dc9) (ReplayFast.packedGroup 4 0x1fc082c007f0023001fc00ac007f0943001fc166c007f0a9f001fc00fc00cb0b110032c14dc00cb03070032c20bc00cb0065003cc0c4400f30541003cc26c400f30b3d057140196156a006580108019600560065801f801960a6e006582948019600fa006582df80196003e006585348019616220065841780196060e006581a28019609860065800e80196041600658011801960b7a006582db8019614aa006584a1801960b36006584ed80196153e006580a18019602720065819d8019600ca007984eb801e6000600798504801e614160079849b801e6136200798491801e6037a007980db801e6092200798571801e6131e00798503801e6167a0079823c801e601b200798272801e6149a00798190801e60c8200798209801e60e1a007982aa801e6130e00798525801e602f2007982ab801e6132607ba8032c008400cb002b0032c00fc00cb05370032c14a400cb007d0032c0c1c00cb00230032c0adc00cb001d0032c007c00cb05bf0032c29a400cb020b0032c2a7c00cb033b0032c0c8c00cb05ff0032c0b9c00cb00550032c132400cb02a70032c0aa400cb0a6b0032c1b9c00cb05610032c2aa400cb00790032c019411e1007d81f3801f601b20400803cc2ad400f30147003cc04e400f305bf003cc250c00f3059b003cc007c00f30a69003cc2c4400f3082f003cc00ac00f30343003cc2bec00f30069003cc0c1c00f3))
def a17 : List (Nat × Nat) := [(14,0x19781e20c105081c40a204c), (30,0x1f00e006401e00e2051), (31,0xcbc62207883941820a004881c40a204c), (42,0x31103c41dc0e106f83341900c105002380e2051), (62,0x1fc0ce06401f80e2051)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1534 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1534 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1534 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1534 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1534 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1534 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1534 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1534 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1534 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1534 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1534 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1534 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1534 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1534 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1534 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1534 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1534 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1534 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1534 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1534 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1534 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1534 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1534 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1534 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1534 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1534 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1534 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1534 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1534 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1534 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1534 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1534 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1534 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1534 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1534 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1534 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1534 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1534 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1534 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1534 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1534 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1534 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1534 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1534 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1534 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1534 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1534 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1534 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1534 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1534 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1534 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1534 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1534 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1534 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1534 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1534 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1534 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1534 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 27, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1534 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3739) : outRef i%2≠0 → outRef i/2<1534 ∧ newAt (outRef i/2)=i := by
  by_cases he0_29 : i<1856
  · by_cases he0_14 : i<896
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
      · by_cases he7_10 : i<640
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
            · have h := routePg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
    · by_cases he14_21 : i<1344
      · by_cases he14_17 : i<1088
        · by_cases he14_15 : i<960
          · have h := routePg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · by_cases he15_16 : i<1024
            · have h := routePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := routePg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
        · by_cases he17_19 : i<1216
          · by_cases he17_18 : i<1152
            · have h := routePg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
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
      · by_cases he21_25 : i<1600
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
            · have h := routePg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
  · by_cases he29_44 : i<2816
    · by_cases he29_36 : i<2304
      · by_cases he29_32 : i<2048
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
      · by_cases he36_40 : i<2560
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
    · by_cases he44_51 : i<3264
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
      · by_cases he51_55 : i<3520
        · by_cases he51_53 : i<3392
          · by_cases he51_52 : i<3328
            · have h := routePg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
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
            · have h := routePg58 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3739 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3739 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3739 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3739 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3739 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3739 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3739 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3739 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3739 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3739 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3739 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3739 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3739 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3739 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3739 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3739 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3739 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3739 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3739 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<3739 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<3739 → wantedMask (newAt (1280+i.val))=get4 s18 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<3739 → wantedMask (newAt (1344+i.val))=get4 s18 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<3739 → wantedMask (newAt (1408+i.val))=get4 s18 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 62, newAt (1472+i.val)<3739 → wantedMask (newAt (1472+i.val))=get4 s18 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1534) : newAt i<3739 → wantedMask (newAt i)=get4 s18 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
