import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x1208b872de050b1430507141829f0a6429b12cc4ce12b8b862e40b852dd80fa03ec0ce12580cd124c0cb1248b750230058116c0571158443110043f0a282e1099430e09b436709d82de0c2cb7408302fc03142b9013c04d0acc04102f40bb00f40b703d00a50290086021003000bc02e else (if page < 2 then 0x2e2cb7e0e183870c643151910318190c3171ac46420bb82eb18902ed1a746232ee8bb32eacba42e28b7d08a4baa040062e18b4b7b023c60317d4061017c608017805d180860117e4ba92e64b922e24b7a10444150c4c4b615d831212d45212e20b79126050d0c004830b902e315102e6 else 0x2f08bbd2edcbac2ea0b962e38b812f20b8d2e0057d15fc6b516006b71c50bc72ed4bb015905661aac55715646a015686a21c045281bd44fc13e470b13e870913ec7211c28716136066919986671c444bb130064712f86451bc84bf1918484121c62818946ef18986fc2f0cbbb2ed0ba5)) else (if page < 4 then 0x28b451614545142a0c94e252ca382530a5b28d894d29a4a372960a2a23e08f72334a4c2330a4a2324a4921c8a2c21c4a2928a0870289ca13284494926049bd24f88c5267896921a492b23bc8ed23b08bb22e08b722d889f227485621545c717286e2172c5cc1b9072a1cacbcb2f24bc6 else (if page < 5 then 0x2900b1a2904b6129089c92710b2a263cb162c54b1425549522c4c9532c98b112550b2f2c48b2523e48d12340b1c2bf89ed179c5e2178c5e417945eb2b109da27749d72b409d92ab89c2297c9bf2970ace2974a99269ca4f269498c28f898828e89872ab498b28f0a392a48a3025a8a2e else 0x1ab06a419b064818d460d17f456714b04ff137c4c21278489119c4310e7c3060a90236040c0d602480632bd8af72d6caf82d70b712be4b5d2d54abc2aecb4a2a88aa12a8cb6629d47431d1c7501d347531d387511d1874f1d587521d50a6d29c8b6a29c4b342988a662cb4a632d90b6c))) else (if page < 9 then (if page < 7 then 0x14d853514cc53112a44a5128c4a2128449f11dc47211c447011bc46d11b046a0cd43340cc432e0cb032b0ca83280c9c3210c80254094c252093424c092c24a0920247090c23e08ec7661a4c65318784aa11e0337096850f1dec7761dbc76a1da47621c9871b1c5470d1bd86e51b4c6bd else (if page < 8 then 0x1a28509142031403e40f80be42ea02282b70ad45270c442e503400c803180bc02e40a902a00a301700510140044010803f00dc03300b40382f80bdf2f7476b1d786db1b606d71a446901944650193c64e192c64a18ec63918e0636187461c186c6161850612184457115b456915a0539 else 0x285ca972854a892850a852a109c323d498d228c96220dc9c020a898a20a48ce231c8bd22e88b922d487321ac864218c85a216085320e082d20908222170823144c75c1d6849d18d049b1c40463119860c112c5fc1bcc6f00c1430218c83031ac86300b102c1182c2c21a7860917ec689)) else (if page < 10 then 0xd8c21714dc9d1279463e2cc09e4278c36b2cc4b581f887e61ff87cc08242081f9c975006c61024809ea221402301c80e327dc2d11a549f82b748a122380ee018885b219c55d221c9022128aa42be8a522954b222db4a352c08a1b2d94b692d8cb6025cc97025c8b0a25c4b442c24b42 else (if page < 11 then 0x1ba87740b3c76e18fcbdc15d0bdb1468bda11e44ac2f644ab2f507681b8067d195c620150047a0980bd3009009c29ec502187c6562bf452303d436d16f87d8238c212222c784171425c082c83e097499513dc37222fc72f234cb1711ec2d22b046f9152cbde0cd82241f3872828ec055 else 0x21fc87e2888a0c16c05b2281809323889222240099237887b2418893239c8e4235087d25d0ac02894aed255c903241495b22309f927f49fa2b08ac32b78b3827ec9962b84adf24d0a0d265ca4616c45b416cca0a25dc9d41954a7f25e48502124a4824a82c719e067b19d86771d606fa)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x5380451cd060f242474a225091a153884628bc9862450956217c86616a4abf27a45d5259c9470794076019443403906b9161858803981e717fc1f0019006a01e407a01f03f619bc3f503b40e9036406710c80741578af123f0b4727c487a22205af248c8b42254a472bbc958257099b else (if page < 14 then 0x1a5091b2a1ca9c07ac28327c033b07d41f40cfc0252a9436e165475f296867e2690ae726b89b023189b11ae0b3a22b88ad2c7c9b726e0ac82d00ad519b40ec1c6465a1a081f80e3422e0a6022209bc38e19f03d9087c21119742151c3041c0d781ad13704200da43851fec7fc1a58124 else 0x22002dd02c0a1e26608742c385750864210085807d0058014004400a19cc00400340211c0c12520c483c20e82740fec2a120d46cf09e09ef0a2c28f01b483b166001c253c14000b05b823741d019783ed0d7c1f6224847522943fd101837f06546992d306412c0c2461e987f216505d6)) else (if page < 16 then 0x2cc8b5f29bc8d61eb477c2d7866b18a832f19c01f91dd43f21ebc69703684c61a1891c27ac552223c3eb04840491aa43f929d079005d873f1fbc6e91f400780b400830f582870db04f617507931d201f2237c5561fdc3ec0df8a1811680940ffca1d212025613d04fd12d04f82f542cc else (if page < 17 then 0x42c14f05dc3430d589fc08dca0819b84ad1b6879f04f083f1e242d71fa47c51cc49db1af0aea2b9078e20307ac0898261250022d087021b247c79a2f60bd60b3864018845410cf033e0cf425f19607b81df478f1f7c7971e547c71dc87c61eac7ae1ec8b2c1ed08d71ec052b2c64a64 else 0xf183d5107861a1d087e30f8c2a007ec060075c9e8076015d065c11a1f906cc10349d21d2c34e203c58b15207c90da073e138404c052c6c10fc0a9f158c7a025144141e1c79810581f710486bf169c4d207f062909602571ee81c81eec5ae04ac1cb14b42e02a607491f2c4c319943a6))) else (if page < 21 then (if page < 19 then 0x16e8a6c0f9c3c905bc35815f83d32b684091e0406b1fe011b086054f1b2c9380af08fe0b503d81f641b61e280dc08d0238001839d08c05e824602200e708890e649421efc40406cc90a0ec89ec04743d1163c11f279c4d707b47200f485d31d04008152840015501e013505461030291 else (if page < 20 then 0xee83c20edc3cb138c1ca11341bf0aa82f205401490a986c21b106c50ab44500aaca231cd44011f28104041420d11a49171ba019c295c5c313287fa203436a1cc08091dfc81e1fd85552458379068854d06607d2252815805703c3274027a047011804ec1b41ce872d174059f1cdc819 else 0x12c47c419c87272dc0bcd0e3c9f207bc17f068c1de0e0c5450c342c60d5c4c9060c1730d9417805642050e90151054c54717246d205b41060ec01660eac4021abc14a0594161100c39206b018506201871a6003205d41861bb413e1a6c6e1061065f19a01b006bc28204401720f342f0)) else (if page < 23 then (if page < 22 then 0xc2042225044272a4c3381a0c8a602548aa244c84021048af2454a2121309cb28c49cf26a0a8a17e0aff1c88724063442d12a093b2964ae32b5093a1bfc617098803c1fc47780ea44b908fc40b0dc46870dc07bd1f044f3184c1fd1f70240043410e0428249041c24509409df288078d else 0x5a082605882ae24dc6be1a8c02a0d6438a0f108c8238079c168c342209429519fc7921ef8204043c1c3241c79e1e749431f8459d16885a41670ab11fa8a6a1e8c329063879116ac6c309900270ac845211540df1e848fd1438aee1f0ca9e278098e165c9102a807e8066486f0014780) else (if page < 24 then 0xf1c0c30d249001c8c80a0dd83401bdc7eb09d452016f480b0a506d60ab029323fc378144028e083c59913147b52a447cf08f03a01fb48121ec46521fc091112c0ab916b07aa2518ab2243c3ca1b1846e13c84ee13ac4ea13984e713bc4f01bec70e1d5ca7a140c5bc14005192cd81fe else 0xbe20f2039e0dd00001c94272)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x8b870f1f4430616d417d2ea80061f60093089c51e11940df2ea80f9040826905b4418164c37708dc1c605ec10d0a7470b0dd86fd0918299231cbaa10a0244237440e109c38302240000c7c3501c3887a0ba88f6010c0f8090c77419e020108781fa07e427f1c5c0d108b438609f8047 else (if page < 2 then 0x2ea83ff12d87501ed42cf17f86b727d0baa2ea8baa1694baa2ea8118197c03607bc24708c0705002429b1a584b804c4baa1a443d72ea858a0d581d31dc04bc0fe4022136039802347871b0083407f822f2ea8baa130808a06402cc05340441d9c4001b903be168094e29180320dc41ce else 0x5787b22ea86bc2ea85862ea845f1eb87f90a70baa1de8baa14747b0118824f2ea8baa163858c08f0baa29b45bb2ea81840e649140ff033d2ea84c40f40588051423b125825805f0baa13ac3600a34baa16545900df86551b60baa0720baa0df07582ea87142ea85b7001479f0a2c3c5)) else (if page < 4 then 0x2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea89c82ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea81c72ea8baa2ea8baa2ea858d0c94baa2ea8baa else (if page < 5 then 0x2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa else 0x2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa))) else (if page < 9 then (if page < 7 then 0x2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa else (if page < 8 then 0x2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa else 0x2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa)) else (if page < 10 then 0x2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa else (if page < 11 then 0x2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa else 0x2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa else (if page < 14 then 0x2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa else 0x2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa)) else (if page < 16 then 0x2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa else (if page < 17 then 0x2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa else 0x2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea826b2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa))) else (if page < 21 then (if page < 19 then 0x2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa else (if page < 20 then 0x2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa else 0x2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa)) else (if page < 23 then (if page < 22 then 0x2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa else 0x2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa) else (if page < 24 then 0x2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa2ea8baa else 0x2ea8baa2ea8baa2ea8baa2ea8baa)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x104072037014cdc23f37088f701c80dc0676603b01b80cecc06e035019f603701a80cf88104062011e20310148047880c405a011e204101880b78810406202fe203101780b65e11f9684a65a11f968447680b404a00df405a02b006eb01780ac017ac07602f015f602f015802f580bc05a02bbc05a02b005f602f01680ae52111d20290128027380bc04e007ce037017809f7017809c00fb80bc052027ca0350168097280b4052025d405a029012e102080840238408202100cc101080640238408202100ec101080740238408202100fc1010807c0230404201f00cc1010807c03b1f088fc036017007db01d807c0376c03e01b005d701b807c02f5c03e017003ee01f00b801f700f806402f3c03e00f003cf017803c0173c03e00f005de011007801ef008803c0173405a011006da011006802fa011006802e480a4022009a4032011004c9008802400f48044012007c8044012007,0xaad0a7f0a690a530a2509f609c7099a096c093e091008e208b408860870085a0844082e080007d307a50777074a071c06ef06c206ac067e0650062205f505c8059a056c053f051104e304b504870459042b03fd03cf03a1038b035f0331030302d502a7027a024d021f01f101c301960169013b010e00e200b400870059002c0000) else (if page < 2 then (0xb0847ec2111be057027807ef816c09e01ffa06102e80770817409a01dfa06102e8137e81740b601dfa05d02d8137081740b601dfa06102e816f081740b604df206102c806708164092019f206102c8127081640ae019f206102c815f081640ae049a785269e141a784de9e12fa7847e9e1119e04b023803e9a137da04d02280375813c09a04bb604f026812e92111b2049023802748164092047b204902381173813c08e007ae04f023801f3815c09e047ce049023801e7812408e007ce04f024811eb813c092047ca04d024811682137a084b682129a0847e82111c102080c40438204101c8087e810407a01dfa03d01d80b7e810407a03b8203d01d8076080f407602d8203d01d80d67611f9d8447d80ec06602bf603d01d80cfd01d80cc037e4082039014c101c80a4033c80dc052019f204101c80de080e406e019,0x9e809d209bc098e09600932090408d608a8087a084c081e07f007c2079407660738070a06dc06c606b0069a0684066e0658062a061405e605b8058a05740546051804ea04bc048e04600432040403d603a8037a0364034e03380322030c02dd02ae02800252022401f601c8019a0184016e0140011200e500b70089005c002e0000) else (0x17f0a6dfc2937f0a0dfc26f7f097dfc2537f08fdfc2237d0b0df423f7d088ff03d816c077fc0f606b01dff03d81ac0b7fc0fa07b01dff03e81ec0b7fc0fa07b035de42c3790a0de4277e40d205901cf903b81a4073e40ee06902cff03b815c06ffc0ee06701bff03b819c0affc0f207701bff03c81dc0affc0f2077033fd03a819406bf40f2075032f882040e2031f103881a4063e208103881a7c40e206d018f881c40da069f103881bc063e208103881bfc40e206f034f881c40de06de206f02780bff81c40de04fe206f033813f881bc0d604ffe07103781af881b409a02dfa07103680b7e81c40da04de206d03280b7881b40ca04dfa0710368197881b40d602de206d0358137881a4092029f207103480a7c81c40d2049e20690328127c81c40d2065e20690338127c81c40d2067b0853ec2149b08506c212f,0x9d909c309ad09970981096b0955093f0929091308fd08e708b9088b085d082f080107d307bd07a7079107630735070706d906ab067d064f062105f305c5059705680539050a04db04ac047d044e041f03f003c2039403660338030a02dc02ae02800252022401f601c8019a016c013e011000e200b4008600580042002c00160000))) else (if page < 4 then (0x1720b7059829eec16e0b3019dd82d4166033b705a82cc067760b705a82cfc41820b1048f882c4152091f106082c4153e20b10568247c41820b1056f882c415a0a9f105882bc123e20c105882bfc41620af054f882c415e0adef05782ac14f7a0ad0558236b41560a5046f582bc15608beb05d82bc157760af055822fac15e0ad055d782b415608bbb05782b4157ce0af053821f9c16e0af053db82bc14e087e705b82a414fce0af054829ebc1520a7043db82bc1520a7e505a82b414bca0b50548297841820a1048f08304142099e1060828413b820a104e8246ec13e09b045dd827c13a09bd705b827c12f6e09f04b821f3c15e09f047e682b412208dcd04e824411b5a09d04882373415a08d045e6824411a08bad04882341173a091046822f24152091044d48264122089c9048822410f52091044821e040e2061020c081e40e20418103c81c40c30207d0388106040fe071020c081fc0e20618103f81e40e30207f03e81c6fe179bf8586fe14f,0xb750b460b170ae80ab90a8a0a5b0a2c09fd09ce099f09700941091208e308b408850856082707f807c9079a076b073c070d06de06af06800651062205f305c4059505660537050804d904aa047b044c041d03ee03bf039003610332030302d402a502760247021801e901ba018b015c012d00fe00cf00a000710042002c00160000) else (if page < 5 then (0x1e20e906482a7e41e20e9064f883a41ca0a9f907883a41cbe20e907382a7f41c20dd04ef0837419a09dfd070837419bc20d90648267e41c20d9064fc83641ae0c9e106c835c193e20e10688247c41a20c9048f883841a20c9f10688334123e20e10688337c41a20cd064f8834419e091f1070834419fe20d10678327c41a20cf066ee833418a08deb066832c1179e0cd065822fac19e0cd065f283341920c580030417c0bc05c02c0141010608284083820b10508107041720a1020e082f4142041c105f8284083820bf05c81070417e0bd05cff82fc17609fff06082fc13f820bf05b827ffc1820bf05de082fc17609fc105f82ec16ffa0c105e8277f41820bd056e082f415a09dc105e82d415bfa0c105e82ef0417a0bb056e082f41760b5fb05d82ac137f60bb05982aeec1660ab04dfc8304172099f906082e4153820b90548267041720b5054dc82dc152099f906082e416f820b905b8267041720b7054dc82dc16a0a9c105c82dc16bee0b7059829edc1660a704bdf82dc1660a7,0xbe90bba0b8b0b5c0b2d0afe0acf0aa00a710a420a1309e409b509860957092808f908ca089b086c083d080e07df07b007810752072306f4069d066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1b2059d702be7813f3409b9604bc7023e28116e40736a035b1018d780beb405b5602ba9014d3809e840433e01f9b00dc880463c01f1a00d8b005c480261c00f0107883841830107c83c41830107c83c41c30107e83c41830107e83c41c30107e83e41e30107f83c41830107f83c41c30107e83ec1bbfe0f706b82dfe41ee0d705bff83e41ee0d7fd07a839416bf20f507282d7f41f20f505afe83e41ea0e58003c41dc0ec0740340161e20d105881c6020f105881c6020f106881c7c41d20d1038c041e20e9038f883b41a2071f107683a40e3e20ef05881c7c41de0d1038c041e20ef038f883bc1d2071f107783b40e3e20ef06782bffc1e20ef057ff83c41de0e7f107783ac15fe20ef075833fc41da0cd056fe83c41da0adfd07883b419be20ed07282b7f41e20ed072fe83c41da0eb,0x9850970095b09460931091c090708f208dd08c808b3089e08890874085f084a08350820080b07f607e107cc07b707a2078d075d072d06fd06cd069d066d063d060d05dd05ae057f0550052104f204c30494043d040e03de03ae037f034f032002f102c2029302630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0xb602a80db3816c04e01b6402d8090036ba05b00e806dfc0ac03f00b2b00aa02cce0560138059980ac02600b3201580480165b02b006c02cfe05401f8051500550146702a009c028cc0540130051900a802400a2e815003a0145b02a006c028ac05400b0051fc09e03f007bf013c07c00f7002780c001e9e02a807b3813c04e00f66027809801ec804f012003d7409e01d007ad813c03600f56027805801ea804f00a003df809003e0043e01200780084801cc0212005500867024009c010cc0480130021900900240042e812003a0085b024006c010ac04800b00215009001400427812001e0087c02140f10a055ce042813b2010a048ac04280b2a010a0289e042807a4010a010f106082cc0e2041019c04103fe07ffd03efd81efe40f3ee077ef037f681b7ac0d7d2069e5032f081877c0bfba05d,0x9ac098a095b092c08fd08ce08ac087d084e081f07f007c1079f07700741071206e306b406850656062705f805d605a705780549051a04eb04bc048d045e042f040d03eb03bc038d035e032f030002d102a202730251023c021a01f801d601b4019201700127011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0x2d8157d01a80cf901a80cee80f403b7403a00df403a00dba01d00dd901c8066c80640136403201784032017aa035d403ba8066580ac0172c03600bac03600bac01e00bd803c01758034017b006802fc01a00b8e027003c700b801e700b801e3803c00f3803c00f7007801e3802400f3802400fe009003d801f8b1c0f811bbf581a77f81f807e03e7f01f80e7fc0e003f0183e01c00780307001cc0c1f807c02afc01e00abfc0ce03f013bf019c07c0277c03380f004ece039813b8019c06002767015409dfc0cc03f0133300e604ce006601800999c0cc0270133f819007e0247e03200f8048c80398123801900600246401540919c0c802701233019004c0247f02e80fc03ae005d01800759c0ba02700eb2017404801d7002d80c0036,0x8ea08d608b60896087508540834081307f207d107b00790077c076907560735071406f406d406b50695067606580637061605f605d505b505960575055505370526050e04f604de04af048d045e042f040d03eb03c9039a036b033c031a02eb02c9029a02780249021a01eb01bc019a016b0149011a00eb00bc008d005e002f0000) else (0xf505a8297d41720b5b905a8297d416a0b3b50598296f416a0b3b905a82cf7417a09dbd04e823764172099b904c822684132097b5042da82767410b6a09999042e582ac1175609b045e582341175608d045cd82341171e08d045e3829c10f4e097043e3823c10f4e08f043e3822410f4e089043c7822410f8a085a5042c682162410b160878b042f3019fb039f7039fb03580afd81ac097b40d602bf606d035e7023809fb819c04fdc0ce047ea065012ed0328117a81b40cbd40d2065f605b00ddb025806fd816c097740b601bf605d02ddd02d812fb815c02f5c08e017ee057023d902b805fb81640af640ae047aa045b2055,0x79407720750072e070c06ea06c806a6068406620640061e05fc05e705d205bd05a805930571054f052d050b04e904c704a504830461043f041d03fb03d903c403af039a03850370035b03470333031f02fe02dd02bc029b027a02590238021701f601d501b40193017201510130010f00ee00cd00ac008b006a0049002800140000))) else (if page < 10 then (0x56027013002c010807eaa013c03e00fb602d015806d5fc1c20a104fff837c13f5fc19804ce106f833f841be09fdf067827ed40270130041010807ffc1be0cfff070837ed01380980426082d014209f0427083041680a10426082d0142091042554017804401f55003e011007f082d014209f0425a82bf8270131550014006f10688244098048ee068033c1940c60474001fe0c105d82e016a0b00507883241600a905302901114603b812008e0069401a006002901300900112c03600c005a02a0120032000e106e035c1a00a0b5057f00e0062bf8156000f7070835c1a00a08003f41e80ec06e02f2f81700b7059029813c098044f403941700b505802a41114c06601540a004a0065380dc05e028013c094007ee068033c194089043e8033c1600a9050024410f7804001e40d005501c7402e01600a90520222f814009f04d025811dac0b604c025c10d6a0afe0b5e806c03401920c606275832c157f60eb055fd83ac197f60ed075fb839c14fea0e5062f6839414bea0ed072f5839fac1cbce0e5f706b825f5c18e097df06b825f7c1ae0c7d906b825fdc1b20d7d906b831f7c1b20d7,0xd230cda0ca80c790c470c250c000bde0bbc0b9a0b4e0b2c0b0a0adb0a9f0a630a2709f509c309870955093008f408ab084707f107b4075d070606bc068a0672062805de057b052504db0484043b03e5039b0352030902cd02a8025f023d021b01f901d701b501930171014f013a0125011000ee00cc00aa00880066004400220000) else (if page < 11 then (0x1d08e060e607201980c9dac1fc07eb5009c04c0070031dac1f807ccbe0cc02669c32fe2305d00eb2f188efd82d0069888bf77e8ba20a80145d305600b2fd174efd174415802cb4c57fed60f803c6ef07001835883580ac054d3a0ce02765f06401231182d806d74c150028afc09000857e2aad54043021000d5501140840055d02d81680b3ba05b02cc0655fc190048afe0ce02772032018b6603b01aff033015807e0088036d415fc08202100fe00103fc1e20e106482d0122084ec06e03341940c4046554017807c01ff20f105b82c01520a60446c03401980c90630220109bbc1e20cd06082800f806002d8107c41920b0050021402155009e011007d7f042e802c01400850085f02f01760b2055026ab015007102080c6d3018404201fee06082ec1600af047022ff81c00c004081c7c41920b004c824411c08ce907283271102a00516980380188003e41ec0e806c02e3a11c5c1ca06a0335f80fe07102b813c082037ddc6b19e040807aaa013c05e00fc461a40708284122084f507881d40e30007f03e41e80f107302e016c0a9a701c40dc05e027812403e007,0xce50c990c740c350c100beb0bd30bae0b960b710b590b270b020aea0ab80aa00a7b0a560a2409ff09da09b50990096b0953092108ef08c00891086c08470825080307ba077b0766071006c70695063f05e90576052d04fb04e304a7045e042203f0039a035e030802e602c1029c0252021301bc01a401820150010400d500640000) else (0x3401600a00488238111a00b00500244118088f605f02e016e0b20537a02f01700b50590292f81780b805802800810005f02e01600a00207402e01600a905302921804c016007001a00aec06803341940c40467703781a00cf063023ba01a00c906303101114a035016809804b0057602f01600ad0550232c01400910470230111bc0be050027c13408ee806c03401920c40447603701a00cd0650233b01b80d00668310119a00b0050024411c08cd0058024411c08c04470030014209e04e0262000f907a03a01b00b8f607703a01ce0c60534001fe0f6077037817dbc0be050027c134096de05f027c1340960476f02f814009f04b023bd817c0b805b829812dd00b805802a414c0888003841b80d80680282000e106f03701b00a08003841bc0d80680282000f907b03d01b00b88003e41ec0f407402e2000fd07d03b01b80bc8003841bc0dc06c0342000e106f03701a00a0fa05e02ec1640aa04d4001fa0fa07a03b01790007e83e81e80dc05e70028413c09c04c0243d01d80e80728310149f40be05d82c815409afa05f02f01760b20554001780b805802800810005f02f01700a002040017c0bc0580280081d80bc05802b41540a4f806002e416c0b404c6082fc1680b304fe702e816c0b30277f830417e0b4059fc03641ac0c804c73035819c0c70436b02781300970436582e81580abdd04f026c11fc80b405602a00d0038018ae81c80b405602a5ec0e405a02b01528e07202d01580a94b03901680ac054e86072e8471707503980d4066,0x117e113510ec10a3105a10110fc70f7e0f340eeb0ea20e590e0f0dc60d7d0d340ceb0ca20c590c100bc70b7e0b340aeb0aa10a580a0f09c6097d093408ea08a00856080c07c20778072e06e4069b0651060705be0575052c04e30499044f040503bc0373033702fb02bf02830247020b01dc01ad0158011b00de00a10064004c0000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x4f01c40dc05e02080bc05402000f806801d9c09003701780a004f018008002e011003f883201760b405982bc13e09104201c6000e106f03401680a004201300910007c83a016e0b3053828013e08eff07e83d01e20de05f02f0176071f107503941a00cd0648318111fc0f707703981a00cf05b023af008003c81d80d005802080def816c0a004f826813008e0434001f20f407402dc1660a7f106482e01600a90530267fc1e20b705802bc14c08ee106482e01520a004c825bb81820b705802bc11c087d005802a414009f048821e000ff05b82c01520a00204001f20f607883841920b88003041760b705a82c0141e20c105d02d0166071020c001c20de0680280136097fd07883841ae0cd05002469c05e028013c0940460074a00d003801800a404c00888014006001100700300112c03600f006002d01500925806c01e00c005a0240065f010007d03d01d00d805cbe02000fa07a03601700797c04001f40f407403600f25806c01e00c005a02a0065380dc05e028013c08c00ea701b80bc050027812808d4e03701780a004f025003a20050010004401c00c0044400a0030010004401c008a401600a0049023011001148034014009204602200229006802c014009204600458010006102f01700a0020b002000c205e02e01600a16004001840bc05802800829806c02e014009a04a0065300b8050026812808800c88014006002000880380191002800c004001100600225006801c00c00520260124a00d003801800a4048008bc02000f20740340160071fe0f607883b81c20bef106482a41400910477f83e41e80e8070835ffc1c20dc0680304141a00b00500244116088c105a82b41520a60444001780b70580280081dc0de068033c19408eca055026811c08c045f403601a00c90630223e81dc0ec07583281550007f83e81dc0de05f5f02e016e0b2053025bd817c0b805b82c812df40be05e02ec16409a,0x15f3156914df146213f11380131012ad124a11e61183112c10d61080102a0fd40f7e0f270ed00e790e230dcc0d760d1f0cc80c710c1a0bc30b6c0b150abe0a670a1009b90962090b08b4085d080607af0758070106aa065305fc05a5054e04f704a00449040003b7036e032502dc02930249020001b7016e012500db009200490000) else (if page < 14 then (0x2d402d40abfc0f907b83b81a00cf05b023a000f907b03801ac0b5059e901fa0bd05aeb12aa05380dc05e02a014009e0490075540bf83380dc05e028013c060020008c001fe0f107703841a00c105f0282bf827803dac4aa814e03701ac0bc054028013c01dac4aa814e037019c0bc054028013c01d88813c01eaa80e806c03401920c6048801ad302d6d3010404201fe6040d62073ec075035c1980cb05e02c015bac41ae05a02a4001c20d606802801370007f83d81dc0d605f6b032c137be0d604deb027c13608bfb06b026f580b7be0dd06b6b82e813809b0456b827813809b0456f8358197c00dd06b8330139f80dd06b8330139fc0fb075035c175fe0fb075835bfc1f60d605dd8010006102f01540a14c03881ac0b8050026812801997c1f80cc03881b75885380fe07b03b81b80d605e02a014009fa7419c07f02f8153a11ac4aa814e07281b80bc054028013c01dac40c205f02a007ebf024009e00faa812805b82bc14e08403400e0060029008e7032009002f007cb00d803b01800b405401d008eb103f817c0a801fd6205a02b0152d3058010006102f014009a0490106702b803e00fce017807c01fac40fe05f02a013f3819804c00f803fe01900a803881a6d30184082021b002000fa06102d814004001fd6212f04001b80c2054028013c04000efe06701c40de02fb4c0900208086d4024008202100feb102f815009e01f8003e41c20de06802d01400848003f41c20de06802d0140084b4c0558801c4092030014808002200e,0x116a114510e2108b105b0fdb0f5b0eea0ec50e450dc50da00d3a0d220cf00cdc0cc40c610c2f0be50b9b0b790b570b280b060af10acf0a930a570a3509f909bd09810952092308d90875083607a9076a06dd069e066c05df05a3053f050004ce045b042c03fd03be03820346031402b0023001f401c20183014400e0007c00640000) else (0x7883841820b004882381116004001840ae050010007c0331002800c005a0200088038017da0b805a82b41520a6fa06082ec16e0b5055026bc41d00c906082dc152087f1072837019a0ca064e5e05d00eb380aa01f007da02b00bc03e00fb4056027807c01f9c09e0470140060014009a2802800d27005001a1a00a0035401a007003000a0037203501980c805a02b0153c81c80e206a0348060012006fe07703501900b4054005001a4c06601b00a004e006c104281a2aa04400a004d01800a40400110077c83a01820b00548217e41c20c9042f0835c19e0c9042dfc10a07f02800c004001f008d801c00d0064821410005e028008214062011a004781c20cf064030015e085e106783201800af042817e1404201f008ff83c41c20cf06082f81416a010a0410108046140c2021008d540b081a00b005002480c00400110047c03a01c00d00648217401680b0054824411c0840205a01d006c01a006f107083701ae0c1048e222aa04401d80e806082d4160050018008002200ec44554074030416a0b00088034012007d2040017c0b50580103b01820b505802b415408c9701c40dc04101d80bc05a00ed620e002f815009f6003081780aa0500106b10b002000c205c028008003fac429c07b03b81b80bc054028013c01dd00e106b83401920c40447f03e015008103880a2000f907b03a0132089cbe160070033019008002f01400416004001840bc0550106b108f81d80b405802a013c09203700ff42358955029c06e03201500a004f00f803b2f838019805d02b4001fa0f907b03c41ca0d8d620e002e815809bca0d806803341920c6ff05f82400740360087703b41d00e7068033c19208e0424001c20d006482d013e084f105f02e01680b005682a41220840388103c41820ba05b02cc0e2041,0x1487143113cd1369132012ca1274122b120611d7119c1161110c10e910c610a3105b10060fa40f420ef80ed60e630e1a0deb0daf0d4b0cda0cb80c540bfe0bcf0b790b3a0b0b0a8b0a4209df09a4095b08b4083407ea0794073006f106a7064105c1056b052204d80465041b039b030e02cf0278023901f001a7013700e000560000))) else (if page < 16 then (0x7883bc1c80cfff07883bc1c9e20ef07202bf401600af05002441195e09104782122810c084ea0730393a11c5c1ca071037813f0416008503881275c13c05a00f5802000fe07e83e41ec0f1072835c10006102f0143a11c5c29c0e503d81dc0dc05e028013c01d5c08503fe5f2d405801c00cc060824411c08904202000bc0570280082f81780bb059027c12e08f04262202ae9d0700338100071037015006002000880380195c02ed6210007403801ac0c805c02600fe07702a7f83c41a00cf06082f811dfa0f106082f81700b505802831185f81e20c105f02d41600a004001fc0e206e02f015009e037e8072830416a0b005482235885802020c104001840bc0540280082aa04400a003001680a40400110075202200680280124088030010004400f97c2000fe07883941c00cc05b01740b397c2c00e006082d01600a0048823810808002f01400410007883b81ca0cd06482c3c419a0b4058028012208e04262304001fc0dc06102f01500a002000f803bc41bc0cf065031811c071cf06082f816809f04274238181a80cc064f106783041680a90488212000e206e026812407003501800b4052008b500b500e0062d3058010006102f014004000d004eb10b002000fa07103081780a80490208082aa05fc0e206e02f013c082020008da805a810404201fc105a82b814007102080c70416c0b405981c4083e20c906082d012208e0427c03d41e20e405a01c69c07103701780b604f026803bc41ca0bc05a82c015a08cd620e106c81fc0ee05401bf883901a00cf04f82132f85801fc0d106782000a805001062307882000e205f02a00c403f980c5052e232aa02e816c02f015809e3c0b603f81780b4056010007c01c00acbe160078834419e08002f0140041e20e505c02c015a0a90537883981a00cf065032015e08e0436803041780b905802b41520a004c0244108010f1070830417e0bc05702800e2040018d702b0150071018d702a00e2031016e902000c1057028012008404001c40dc06c03400c71115ff1100d0038018,0x1757172816f916ca168116521630160e15c21586155714b214251403134212df12c7122d1218118b113510d210040fae0f2e0ebb0e3d0dbd0d090cb20c4f0bc20b6c0b230ae40a8e0a0409d2095f08d2085f082007ca0781072b06e2067e062805cf0586051304ad048b043203b4034102eb027b01e40167012b00ef004a00320000) else (if page < 17 then (0x197c34810006082f016e0b505802b813e09004001b80c205002780c0058020008003af81700b705902000fe06e02f00c005e02000f806801dac425e08003081500a002000f803b58955010007103081500a004f017808003fac4aa808003701840a8050027808003f0007d83dc1c20d005067027812000fe805c02dc1600af05482935885801c00d604001780ac050c440ac0164041e20c103f0183b81820bb05b82c015e08e0425540b081b80bc05002780c0040011007622042f8833c1820b40578244118084ba40b503e81840ba05600c65f0d203041760b705a82a813e084cbc1a408003fc1dc09f0488212000f1077033c19a0c905802381080718003fc1e20e405d827f8103801ae0cc02eff83f41e20e406f02fa000ff072034019e0bef106782d01520a00488238109dc0de068033c19a0af04278834019a0c405802b414009104782133812002f007e220480043401680b0054827c1235c090027803f3812001f007d7024003e00f8003fc1c80cf05f023b8417c0bb05a027c11c084ba45a9ba05a7afe09c04c0070031a7019804cd380c802465e05b00dae9169c13c01eba009e00f5a904f007aaa8240021ac019c04ed005f02d81600a004f825c122084d006402c01560a8048823810c084f106782d015a0a00488238109dc0de0678324122084de05f02dc1680a004f8238109dc0de068033c13608e0426802d015e0ad0500244109fe0f1072038417c0bb03f7883401920c405802a41400910424f824411e084cf048823c1099e09f0478213c41da0e6066e782bc11e084d006082bc14009104657827c11e084afe09c04c00d7c41d40e9064f883b41cc0ad,0x12f911ea113910c610390fb90f6f0f400eea0e840e5f0e220dbf0d3f0d270cc40c6b0bf80b920b140aca0a8b0a4209f80995093f08c20893086e082507f607c70798074e06f806e006c806890664063f061a05e805c3059e0579055404e40474041103c80365030f02b9026301f301c4019501660137010800bf0090005e002f0000) else (0x311058010006102f014009a04901a00835896a02c00fe07002d40e206102a01400920410107002d4120041010ff03801a20c8060827c0e2048ff070834418209f038f703781820b0057828013e084d6214f03f81c40c205002780831102bc15a0710188046aa05381980c803701780a004f00764016809e047003d5408f81c40bc05002780c005e00eff07083401820af0505540a704b80e205e028013c06002f00755408f03fc1de05e028013c06002000f803b11047816a05e02d807c01d55023c11002f014006002000f804401dfe0f107703841680b3050027c109a7419c09e03f817f2f05001800ba05602000e20208003fc1fa0ee06b02bc13f0007f83f41e20ee06082ec0e35fc2c0140077034018008003881780a0030010007e020ff07883b81bc0cf0578213f01740ac02080f7b5847c2000e106f034019208003e81e80ec06c0340104078037f106803341920c10568280122084dde5a8078830416008e044010404201ff105c02c01520a6050024411c087038e7027812005e02e81640a004e01a00c28206802f00e0060029013008003e016003d5409701c40dc041017806c02e00e8003a01ca0e006602e81700b504001fc0f8071037017a000fe07903881b80c205e02b81400410007e83941c00cc05afc038015006002080e7c41c80c105b82c015e08e04270827c12388819c0c101d00d8043e20dc06682c0140099048823c118084de05f02ec1680a004f823810988819c0c105f02dc13e05e01d00875884bc10007f03701780a8050027803b1100d00437e08083c41c00c103701800bdfc0b505802b814009e0206220a703f81c00d006702d41600a004881c40dc04f02000beaa05381c00ce06601c40dc06002f013c01dc5c1f00e603881a4093a407883001680b0057828013e09104200434017c0b405802bc14009f0488210021a00c105e82e01600ad054829813209104255409701c40dc03b01780a401d0006082f81660b0050027c1220848002d41600a00206220880140068030016808002200eaa812e03881b806e03001780b401d978180035b504f82000c205e02e81640a00410100067e41720b58003f41f20f106e03601780b805a81c6000fd07703941c00c105e02e01640b00508244109fe0d706082e814209f042010405d5fc1c005f027c0019c0c105e02d41600ae04f824010007103701840bc04f01b00c0058020,0x1b361ab61a0f19d31970192718c4185e1812179f176316f016a71627159a154114c11451141213ac135512f1124a11e611aa10dc106c0fec0f6f0ef20e670df40d420cc50c7b0c320bcf0bad0b610ae40a810a0e098e0969090508af07ee07610715068a060d0583051d04ac046f03fc0389036402da02b8023a0195012500f30000)))) else (if page < 21 then (if page < 19 then (0xd2040017c0ba05b02c00817e0afe846b1080830410007f03881840bc05402800832f98882c010007f03c41dc0e006782e016c0b0047021010007103081780a00340105fc23c07203701780a8050027808003e00ed6262204f02000fe06e028013c04001fd6265e0bf02d810007f03701780776007f03c41c00b0050024411c08404001f80e205e028013c0920410104001fa0ec06f835817997c2c00f1068824410005e0107883b81a00cf066032411c0880438212bc15609e04581c40a004d02080ec06002000f004401100078838419e0af0500212aa05040bc050018008003e01100748015403e00fbc01fc0f2074034010406fac413c08503f817fc41ca0c805c02d415e0a90486902c20c004001fc0bc037010005f241680b0050024411d888348140060020005a02000c65f0b0038019007102f01680a804101070833c1680910426b104001fc0e206102a013c04000ee105a02bc12208c0426b10d203001680ac03f81780a8050027813403e00f0067082d015e091046003f58033813c00f9c02e008003c014006fe070017c03f3c090042803e000fd07d03a81d20cd06583041780b00568107b81a00cf066031815608ef106082c403e00ffe067017c03fe20e505682a414c088e003f817c03f9783480f107702bc13e091f1077030415e09f04882137715f81de0af04802000fe06102800837702000fe06e030814009e0200077f83c41820be057828013e08ecbc140077030015e09f04001c406c0300104001fa0c105d82e016e0b00505540a783040bc050020808003e01100769c0a783441820b404f02100bc0400106b108003c41dc0af04f824011c071030814009e040aa809004581b80bc0500278124060026010004401d00076030417c0b505802b41540a0aa814e06603200dc05e028013c05fbb8aa814e03701780a004f024803bc419c0c105b82c011c08403f81c40df6a02c00fe070033816a07102a014009c0490208082000f6078830417c0ba05c02dc1600a605001c408388c1fc0e0068832018209f038e2307f03b81c00c105802bc1560a704701c40bc054028013c09804902080dc02200a0036230bf03f81dc0e006082c015e0ab053823810807102f015009e04101beb109482000fe06e030814004188c2fc0fe07703801820b005782ac14e08e04202000f606e03301580a8037aa80f1068832010007103701840bc05502780bc01dac4aa817f04001b80c205e028013c09202fd6217e07f038010006e02a00ec06f97c2c00fe068833c1000610106220608184042011,0x1cfc1ca51c901bf61ae71a5c19dc19691883183917d3175616a5164e15db15ac1555151614b3144213f91393131312d71264121b1167111e10ec10a4107510460fae0f580f1c0eed0ea40e750e1c0dc60d460cd30c700be30b7f0aff0a7f09d8093108c0084d07da075d06b6061105ab048f03a70341024c01a5011800a5003f0000) else (if page < 20 then (0x140060020007003001050018008001e00c00414004001040780380180082800c004000f0070020a0030010003c01c00c25c06e01800bc05400e9701b806002f015009a5c06e01800bc04c00e9b00e006e032013005a7407a01e00ec05401a8f017804001f00d003a3c05e010007c02c00e8f017804001f00d005afc08003f81d80dc05ebf02000fe07a037017afc08003f81e80ec05e9b01d8070037013005a6c07601c00dc0640269b01d806e032013005bd817c0bb05c02dc16a0a68003c41a00cf066832416009104201c75884bc10007f03701840a0020f1077037819e0c105002441096981e20ce06082780fe030017808403c0100075f81f40f107083041680a004f01fc09e03a01800bc03c01000778838416809e017807801fe20cf06082d012208401600a3b81600af055023b5881a80cc064f107283141820b505602a012006e01780a404000ef107283041740b505702b758997c1e20e106783341820800388150083ac410007f03e81e40e206c03401780a805001800be000e106f034019a0b40500213c41bc0d0067833415e084afe09c04c010404201ff1068033c19a0c90578238108071ee072037c19c0cb05802bc109e20e106f834019c0cd06482c015e0a60430213c41dc0e50678334192084ee068033c18209f0426b107281fc0f607702a00dfc41cc0d006783281900af053823b2f06901800b404001fc0e206e02f00c005e01f8f83b01800b0056823010006e01800bc04000ee8470337705f80fe07b03b81c40c804f02080df77188823c0b502f007c01de20ee06803341920bb05802bc122084cbc1a40708284123d08d6255407282000fe0710370150082030017808003e00ed205001e20e1067032418008003f81b80bc04e018008003e00ed205002020f1070833810004e01800832f06901c20a104fe5e010807c0235502c205e02800c004001f008803aaa04780de06102f014009e030010007c02200eaa811f03701780a004f018008002200ed621600a702000dc061028013c04000e8003fc19e0af04201c70415e081038ff03e0102071020e902000fd06082f816e0b00500210081e20e106082bc13e084038fc83d81e20e106f0324182084,0x191118c7187d182617dc1792174816fe16b4166a162015d6158c154214f814ae1464141a13d01386133012b2124c11e9114f1083102d0fca0f8e0f5c0eb80e620dd50d2e0cca0c740c280bb80b550abe0a680a1f09c6095608bc0824078a073106b4067505b404e8046a042b03f9038602ec026c01ec01a20173013700b900630000) else (0x3381800b403f81b80c204e01800b73c17609f04882128f0f0d2eb107f017c0a801f8003f41e20e106f834019a0c405069d0a7033813c07f037019c0a00490076b10b004781c0080028008003e00ec461a40a004b818008003700c005e02000774238b84b81ca07b03b81c40dc041017803b7785f81e20cd060828010007f03701800b604100feb10bf02000fe06e02f0150076037a0020008203801800b404001dcbc14005602000700300100070031ac4aa809e04001fc0dc054028013c04001fe847172aa05041ca06e028013c06002fc4655408f03fc1dc0de06081780a802000f803ba11ac4b4c06e032014009e02000f803b119698aa810007e83841a00bf05c02c012208404001fc0dc054028013c08002100feb1088838010007f02a014004001f00755408f01b80bc05002780c005e02000f803ac20fe070032418208500750018008003880dc0520208f01840bc04100f806801d88823c0c105082440bc01a0076ee0bf02000fe06e02f00ec06f7e07f01cc0e206e020ff038019c05faa811e02f012c08e02000f803ac009004001b80c2050010007c02000ed3a5a606702000fe06102800bc041ac4b5011e02f015007602000f803a800c004001c407602d0106b10a082000fe06e0308140041bb81ae05aaa812e03700c005e01b00b803b58955023c05e02a00ec04001f0076b12aa04780bc05401b808003e00ed6217e0b002000fe06e03081400417e04001fc0fa06e02d807f5882000fe06e03081500a004f010003b5884bc10007f037015004001f0076b10b082000fe06e02a008003e00ed6214f04001fc0dc054010007c01dbb80b40569b01d807003700f802400fbb8b4c11e027808003e00ed6214104001fc0dc054010007c01dc581c8064b4c1400880300100050018008002200eddc0d602b70207001835885f823c08003f81b80a802000f803b5885f810007f03b01b80a804fd6217e04f02000fe076037013e000fe06e030816c0a004f010003a000fe06e030815c0a004f010003b3812008003f81c40c204f017808002340088030010005002080c00320110075fc0dc05b028013c04001f0074001fc0dc06102f016c0a004d01d80827403c01d80c805401a,0x192a18ba187e187718701868185f182017af172f16bc162f15a214fb1488142413b1132412a4120a118a107b0ffb0f6e0f170ec00e690e030d9d0d530d240cbe0c400bcd0b5a0b030a9d0a780a12099f092c08b9086207e2076f06fc06890664060d05b40541051c049c0477045203d2036c03060296022601a9012b00c7004a0000))) else (if page < 23 then (if page < 22 then (0x2b807c02e816809801cce04f018409c021ff06082b813e091c4609e0480184043be0c105d82dc16bc20cf060821403dac41fc0e002f8153bc16c0a80538226380d803001700556027012008d0455802bc1540a60475402601200890436402601200890437502e81580ab0457702c015e0a60477702c015e0aa0537302d81500a70437f02fc1740b604f6f833818e0a7ff070828413ffc0fb055826efc17a0b6059d100c8048022f2033018bfc0e4067030015a084037e9d07f03380df4008f03000de05e010007c01d8009e0480087fc1c206f0167283301820b505802b41210007703a01ca0d005782b7fc1c80e1067030017dfe0e40708304177dc0ec06f034019e0cc06082d41600ad0550243f819c06f033ff033819006f02477038419e0b00578043a11c0cddc5540a701b80c805e027803800fc20cd06082d013e084dde0c0042020711850018008003c80c005a020be02000fa05502080b7700c005e02d01500435884b40fe06e0308082bf818404201fc460e106782b012208403f81531103040c202100fe7830415c09f0488213fc1760b404f82441094007f83841800b50186b106402780be04f0245540a703fc1c20c105a024410806e02f013c01d5501c20cf060824410955012006e01800bc05a02a008554097838419c0c104801b806002d008003aaa05382000e106f028012006e02f013c02000eaa812f080038412006e027807c02000eff070833c18209004081040215502fc11e06f033c1820ae04801b80bc02000f804001d2f067830413e09003700b40212f068033c18209f04801b802188c1fc0e0068833c18209fe506082d41600a905367830416a0ae04f824411c084,0x134212f812bc12801241120511c9118a114e111310d7109b105f10230fe70fab0f6f0f330ef70ec80e990e6a0e3b0e0b0de90d930d610cfd0cce0c9f0c490bf20ba90b6d0ad60aa70a6b0a220995094c091a08b4086a082207d607a4073e06ff06b6066d062305d7053d04f1048b03fe036402e4028101cd0169010500ac00630000) else (0x11e05b017807602000f803b8013c090042eb12aa02000fe079037015006e02000f803b2f02d80fe07d03c81b80bc038013005a000ff07703581820bb05a82c013c090bf03941b20d706482000fe06e030017b1184001c00be05c02d412c07f03b815f7017809e04d024809802c00e004001f58955029c11e037015009e02000fe230bf01fc0fa07903701780a801fa083f819c09e0480138060020ee067832017c0ab053827c117ca0d006703341780b00568233b81820b405982bc15208e0424001fe0e106802c01400840205540bf81b80bc030017808003f0107703841960c7057823810b2803401240820370148098023ac42fc07f03e81e40dc05e02a6803241820b4058024411c084d006402d01600af04f8244109a7425e0e006701fc0dc00eb004781c009e048004001d55025c06e01780b405200eee06f834019e09c04d823bb81820b705782b411c084ee07202c015e0ad0470213401820b405982c013e091c105d82dc16809f04b8212000be05802b41400840204001f20be05802801080408003b81600af05002380810005f02c01520a00420102000ff07703781820bb05bf7039016e0b0057827c1090007f83901bc0b405982bfb81c80cb05802bc11c084e406f833c1960c1020807b58969823c05e010007c01d9a0c9058028012208e0427e838417c0b005682800817e05b01fc0fa079037017b77155023c05e00f806402311023009802c00e004001ec207602f01600ae04600b5040ec06e034019c08c026bf81d80dc068033811804d7f02e00f004001d00d0033b81c80b705802bc11c084d005a02c015a0a0048823af407b035017407a033ff07e83e41dc0de05f6082ec16e09f0488213f41f20f6074030416bfe0ee073038418209ff907b03a01c20c104cc0016a0b005781f8081fe0e1068030413e08e8003e41d00e506c02d7b81600af055027c109ac4b4c11e030807c01ddc0b705802bc13e087b803c010007802800ddc0b0057829810c084,0x1695163e160f15821502148414061386130a1297122411c0115d10fa109710330fcd0f690f050e9f0e3c0dd90d800d290cd00c7a0c240bce0b780b220acb0a740a1d09c6096f091908c2086c081607bd0767071106ba0661060a05b3055c050504ae0458040203b8036f032602dd0294024b020101b8016e012500d9009000490000)) else (if page < 24 then (0xc4416004001840bc05b02480d00418882c00e006b82000bc04901a008003e01b005da82bf044016a09002480c004001fee072034019e0af048823bf819806fee072034019e0b0057821377834419e02100fe22077033c1980af00f76a07281c80d4066ee067833015e09f0425540a0817806002000f80472f02bc14e03901adb82d4081dc0e106782c015e084cbc0e10578084023fc0e006701bc0c13603b00dc06a02600b65e03080840239781c20b0055829c12208ed6265e072033815e0ab053823810e08003f8138082037016807f3816a0b302700cf2f033815e04e01080471196a0aa816108003b81c00df06b034019e0c905f02f01700b503f815004001f007c001820b405982c013e08e0420103fc1ac0c1057828413e09704200bb1183fc1c20cf06082fc11e0848003f81f20e8072838416c0b5e806683241820b405482441091e06702e812002000f804311050018008001680a4041c20d006082d016609f0427083781a00c906082d0109820bb05b82d413e08f04277034019e0be04f821009dc20d006082f816809f0424001dc0e1068033c14008ea0030010003501800b6000ff07203781820b78002f01600af0500103901bc0d00678238109dc0af05482941400918003fc1c80de05f02df841a00c105f027c11d40060020006a020d6209e03f81840bfe00e406903301900b405602a01200517f04001b80d806801853c10006e03601a00614104001b80d80680184bc10006e03601a00611104001b80d806801847c10006e03601a00616104001b80d80680185e410006e03601a0061da8e2e0e6039019bb51c5c1d407203576a38181cb0016580032b2020400196222e882d0069fe0ef067d381980c8037017809e00e,0x13c8135512bb124811f211d0117a113b10ef10b01067100e0fcf0fad0f640f250ee90e9f0e6d0e140d460d0a0cbe0baf0b3e0ace0a680a0409a1094a08f1089b084507ef0799074306ec06a20658060e05c5057c053204e904ac046d03f103a7035d031302c9027f023501eb01a10162012300fe00e900d400bf00ab007900570000) else (0x3581978c441a407f03c41dc0d0067033415e09104202000e206f02f01680a002000feee311058010006102f0124068020fe05a02440de01fcbc0ee06682bc04201fee068033415e0a00488213f819e06fc445a80880240092034018008003e011,0x30201f30180014400f800a200800000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1543 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3042 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x100000000000000000000400000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000004002400000016000000080000002001100028000440100000000000180000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3043 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3043 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3043 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3043 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3043 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3043 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3043 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3043 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3043 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3043 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3043 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3043 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3043 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3043 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3043 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3043 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3043 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3043 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3043 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<3043 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<3043 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<3043 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<3043 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<3043 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 7, refAt (1536+i.val)<3043 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1543) : refAt i<3043 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3043, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1543) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3043, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1543
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e5004ac09fc012b0b01004ac071c012b080d004ac1fcc012b05df004ac0abc012b01db004ac0c04012b0609004ac18c4012b02bf004ac21ac012b03b9004ac14ec012b088f004ac27f4012b009f03c04010614f20041853d8010614ee0041809480106025a004181db8010618060041855d801060afa004185f780106061e004185fb801060d1e004183ee80106159a004182ba80106180e004182b880106004a0041842480106026e0041842180106003e00418014801060c720041831380106012600418398801061276004183c1801060aa2004184c98010612ca004182b6801060ace0041841d8010610ca0041809a801060782004183bd8010607b2004182a78010610da004180f180106051600418567801061696004182258010615c2004180e88010603aa004183b8801060046004185c28010618020041841c801061572004183da8010604ba004184018010610d602ae8011c29dc00470a790011c04dc004701350011c150400470b890011c0254004709fb0011c0fec1401001f853b8007e14f6001f853c8007e1806001f85668007e0aea001f82b88007e004a001f84248007e1086001f81878007e17ee001f83478007e0fba001f86038007e1276001f83c18007e0aa2001f809b8007e11c2001f84f58007e13d2001f80688007e0082001f80968007e076e001f82be8007e171e001f81de8007e1656001f800f8008e14460023801180516028a016b800e8135a003f0a7b000fc007c02d7040d00b5c135c02d703e103294051614f601458011805160832014585778194a00830a790020c29ec00830a770020c300c0083068f0020c1f740083093b0020c0c3c00830bf70020c2b34008305750020c301c008305710020c0094008308490020c04dc008307830020c1544008308430020c259400830acb0020c079c008308e10020c05ac0083005f0020c27a4008309eb0020c1cc40083056d0020c159c0083083b0020c1f84008308650020c2aec008301310020c04d4008303ab0020c209c008301270020c295400830b330020c271c00830a3d0020c28c40083025f0020c138c008302cf0020c20e4008307710020c20c400830b850020c0104028b06cf00a2c1054028b041b00a2c131c028b027100a2c0ea4028b01450324401060f06004182a8801060fc200418432801060d460041800f801060a9e0041826b801060e6a004180e58010607be004185708010603a20041843680106008204c88398c29ec0e630a770398c29e40e63030f0398c2fdc0e630c030398c1a3c0e6307dd0398c2b340e6305750398c301c0e6305710398c00940e6308490398c04dc0e6307830398c15440e63093b0398c210c0e6309650398c15b40e6305670398c20ec0e6307e10398c25f40e6301350398c231c0e6303ab0398c209c0e630731048cc00a412330171048cc28f412330a31048cc2b2c123308e3048cc27ac123309e9048cc1dc412330831048cc1a8c123302dd048cc103c12330221048cc07dc123309e1048cc0c540c010731853c81cc614ee0731853d81cc618060731846381cc607560731809381cc615760731841381cc6138e0731818381cc605de0731856681cc60aea073182b881cc6004a0731842481cc610860731818781cc617ee0731834781cc60fba0731860381cc60ada073182b381cc61076073183c181cc60aa20731843281cc6026e0731831381cc61126073185fd81cc605ae0731843681cc61572073180f181cc605160731856781cc60e56073180ea81cc6100607308463c29e4118f0a770463c29ec118f02ef0463c300c118f0acd0463c15d4118f05710463c0094118f08490463c210c118f030f0463c2fdc118f068f0463c1f74118f0c070463c24ec118f056d0463c159c118f083b0463c1e0c118f05510463c2194118f0abb0463c04dc118f012d0463c04a4118f03b70463c15f4118f0b8f0463c2fbc118f03bd0463c268c118f00290463c189c118f08930463c2fec118f02d70463c21b4118f0ab90463c078c118f028b0463c2b3c118f072b0463c0754118f080303984231614ee08c5853c8231614f608c581778231608c208c5823282316026e08c5842182316132608c5816f82316026a08c58316823160c6208c5846382316132208c58014823160c4e08c5831c8231607ee08c581f7815ea004b0a770012c29ec004b0a790012c29d4004b030f0012c2fdc004b0c030012c1a3c004b07dd0012c2b34004b05750012c301c004b093b0012c0b7c004b05710012c1e0c004b05510012c1f84004b08650012c25f4004b0abb0012c04cc004b01370012c04d4004b02610012c07a4004b07f70012c3014004b0ae30012c2724004b099f0012c0b8c004b0be10012c3024004b04650012c1184004b05d70012c0094118b050d0462c1b84118b03bd0462c160c118b03bf0462c2e3c118b057d0462c04b4118b01270462c2464118b097b0462c1444118b08310462c1cb4118b0b4b0462c21b4118b0bd90462c1fd4118b054f0462c147c118b01db0462c0074118b07710462c1604118b00970462c071c118b05170462c01fc118b08c504fd4009614f20025853d8009614ee0025853a80096180600258566800960aea002581878009617ee00258347800960fba002582b88009610ca0025813080096180a002584cf8009605be002586048009608ca00258230800960bae002581778009617c2002583fb8009603d2002584e48009605ce00258603800961276002584be8009615760025809a80096104e002584a480096025a0025809480096076e002582be80096171e002585f780096077a002585a5800961346002584368009601fe00258049800960c6200258605800961572002584d0800960ee200258606800960d260025820980096004a09ed81dc827b613da0c0f81648303e012e072c8606c29d4181b0a7b0606c29e4181b0a770606c300c181b01350606c2b34181b05750606c15c4181b093b0606c0c3c181b0bf70606c1a3c181b07dd0606c301c181b08650606c09841819) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x410049c0eac012701270049c2aec012708270049c271c012703070049c0c3c01270bf70049c1a3c012707dd0049c2b34012705750049c301c012705710049c0094012708490049c04dc012708430049c007c012700290049c18e4012706270049c024c012b0731004ac24ec012b0783004ac1544012b0993004ac2594012b056d004ac159c012b083b004ac2194012b0135004ac0f04012b077b004ac0f64012b054f004ac21b4012b01e3004ac0a2c012b0acf004ac2d2c012b044b004ac2b84012b01d1004ac0754012b0771004ac008c012b0b85004ac3004012b0839004ac2ae4012b07b5004ac0974012b0803004ac2f84012b02cf01574010614f60041853b8010614f2004181878010617ee00418601801060d1e004183ee80106159a004182ba80106180e0041809b801060ae2004180128010610920041842180106003e00418014801060c4e0041804a8010607ae0040804ac29e4012b0a7b004ac29dc012b0129004ac04b4012b03b7004ac300c012b0abb004ac15f4012b0bef004ac0c3c012b0bf7004ac1a3c012b07dd004ac2b34012b0575004ac301c012b0137004ac15c4012b0025004ac2124012b0843004ac007c012b0029004ac189c012b02d7004ac18e4012b00d3004ac24ec012b0783004ac1544012b0993004ac2594012b0865004ac04d4012b054d004ac135c012b043b004ac0004012b03c7004ac0014012b0003004ac194c012b0ab9004ac145c012b02f7004ac0974012b) (ReplayFast.packedGroup 0 0x1270a790049c29ec01270a770049c300c0127))))
def a0 : List (Nat × Nat) := [(15,0x8f03f80de01f), (17,0xa004e80de03b01a80a804001a), (18,0x7f02440de01f), (32,0x7f01bc09e01f), (73,0xfe037807c03400b), (1122,0x16a0aa80ce05a82400de06102f008003e011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f8403800fe0f06003f82a8800fe17ee003f8099800fe026e003f8098800fe026a003f82a6800fe09ae003f821d800fe0126003f8522800fe17c2003f8043800fe1612003f8580800fe1696003f859d800fe05ce003f80eb800fe05c6003f80e3800fe10da003f8418800fe0ee2003f828b800fe0006003f801f80136009a0085802f802160ca2008583538021617d20085804281e0200170a770005c29e400170a750005c0254001700410005c300c00170acd0005c15d4001705710005c1a3c001707dd0005c0c3c0017001f0005c1bac001709350005c2124001707830005c1544001708650005c2fdc001701330005c04dc001701310005c04d40017000b0048c1534012304d70048c10ec012300930048c291401230be10048c021c01230b090048c2c04012302e70048c074c012301d70048c076c012302e30048c21b4012307710048c2cec012307f30048c20c4012301c70048c145c012300030048c00fc0123004d0048c017c012300910054c0294015306510054c008c015300850054c1a9c0f010095853c8025618060095855d80256060e0095804a802a6025a00a98094802a6076e00a982be82fba012b0a79004ac300c012b0abb004ac0eac012b0827004ac049c138d003f853a800fe14ee003f853d800fe14f2003f8601800fe159a003f82ba800fe0ae2003f8432800fe0f06003f82a8800fe0a9a003f8347800fe0fba003f800f800fe0dd6003f8187800fe026a003f809b800fe0266003f849a800fe1092003f8020800fe09ae003f85fb800fe0126003f8522800fe17c2003f8043800fe1612003f80eb800fe0ee2003f80e9800fe10da003f821d800fe1602003f8171800fe05ce003f855d800fe0262003f8001800fe0f9e003f8295800fe0756003f8413800fe024e003f84e3800fe060e003f801f80256167600958265802560b36009580318025617120095804b81932010f0a770043c29ec010f05710043c079c010f01e50043c078c010f053b0043c223c010f05170043c21b4010f00030043c2f14010f01030043c0294010f00a90043c18c4010f06390043c1894010f03f70043c0f2c010f07810043c021c0ca10093853a8024e14f20093853b8024e0ae2009384328024e100e009384be8024e132e0093812f8024e09e2009382e58024e0bc60093822d8024e0cae0093815582c2200830a770020c29e400830a750020c300c00830acd0020c15d4008305710020c1a3c008307dd0020c0c3c0083001f0020c1bac008309350020c212400830bdd0020c2f8c17c1000b853a8002e14ee000b853d8002e14f2000b86018002e159a000b82ba8002e0ae2000b84328002e0f06000b82a88002e0782000b82a78002e0d1e000b83ee8002e061e000b800f8002e0dd6000b849a8002e1092000b855d8002e026e000b80988002e026a000b800580106001a004180f38010603ca004180f1801060a2e0041843680106178a0041805280106015600418313801060a56004181ee801060756004184138010609920041809380106007e09c68006c29dc001b0a750006c29ec001b0a790006c300c001b0acd0006c15d4001b05710006c1a3c001b07dd0006c0c3c001b001f0006c1bac001b09350006c2124001b08650006c201c001b07830006c1544001b097d0006c2aec001b01330006c04dc001b01310006c04d4001b0b090006c2b8c001b0b050006c0b9c001b02e30006c0714001b04470006c073c001b04510006c113c001b08310006c145c001b000d0020c2ae4008300410049c189c0127052b0049c0eac012708270049c049c012709c70049c0c1c01270b4b0049c1fcc0127086d0049c07640127003f0049c166c012704c90049c2e24012700630049c01fc0c450041853d8010614f20041853b8010614ea004185fb8010604ba0041860180106159a004182ba801061062004182b880106003e004183758010610ca00418347801060fba004181878010616120041817380106100e004184be80106026e0041809880106026a0041807e8010600be0041805280106149e004184c180106148a004185f0801060c5a0041817f801060c160041838580106054a00418401801061696004180ec8010610da004183b88010612fe0041804b8190a001b0a7b0006c29e4001b05710006c2194001b00090006c1894001b004d0006c0294001b0b5d0006c293c001b0b870006c2e24001b00770006c1dc4001b021b0006c07ec001b04e502564002e14ea000b853b8002e14f2000b86018002e159a000b82ba8002e0ae2000b84328002e0f06000b82a88002e0782000b82a78002e0d1e000b83ee8002e061e000b800f8002e0dd6000b849a8002e1092000b84038002e17ee000b80998002e026e000b81ea8002e001a000b80058010607b2004184368010603c6004185848010616960041857180106160a004180e88010603aa0041817180106038a004182238010608a200418418801060ee20041828b80106004a0041855c801060d020041800480106009a0041804880106014a004183288010600460041804281e02004b0a770012c09740ce5001f853b8007e14f2001f853d8007e1806001f85668007e0aea001f82b88007e0d1e001f83ee8007e17ee001f809b8007e061e001f86038007e004a001f84218007e1092001f800f80106005200418313801060082009381eb8024a00830a790020c29d400830a770020c29ec00830c030020c0104012b03ab004ac049c012b0abb004ac209c012b09c7004ac0c1c012b030f004ac2fdc012b068f004ac1f74012b0acd004ac15d4012b0c07004ac04dc012b0571004ac0094012b0849004ac210c012b001f004ac00a4012b0627004ac0b5c012b0639004ac24ec012b0783004ac1544012b0993004ac2594012b0865004ac04d4012b054d004ac135c012b043b004ac0014012b0003004ac2ae4012b0517004ac0974012b01e5004ac09fc012b0b01004ac071c012b080d004ac1fcc012b02af004ac0944012b0999004ac177c012b0be1004ac0c040c61) (ReplayFast.packedGroup 3 0xb84248002e0082000b804a8002e0016000d82a68003609ae000d801f800360126000d83f980036148a000d85f08003603b6000d804382c2200170a750005c29ec00170a770005c29e40017000b0006c0104001b0c030006c2b34001b05750006c15c4001b068f0006c1f74001b030f0006c007c001b06eb0006c24d4001b08490006c1e0c001b05510006c2194001b01370006c04d4001b03c10006c0f5c001b03db0006c153c001b000d0026c189c009b01e70026c0794009b00a50026c145c009b0a4f0495400fe14ee003f853c800fe14ea003f804a800fe0082003f8601800fe159a003f82ba800fe0ae2003f8347800fe0fba003f8187800fe003e003f8375800fe126a003f8424800fe10ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6310006c0464001b03010006c14dc001b07730006c0bcc001b08330006c0014001b06350006c02d4001b00b70006c271c104d000b853c8002e14ea000b853b8002e061e000b809a8002e026e000b80998002e17ee000b86018002e0d1e000b85668002e0fba000b82ba8002e0ae2000b84328002e0f06000b82a88002e003e000b83758002e126a) (ReplayFast.packedGroup 0 0x6c29e4001b0a770006c29ec001b03070006c03f4001b00c50006c2e6c001b))))
def a1 : List (Nat × Nat) := [(5,0x1fc06f), (6,0xd38111076039419c0cd065023010006e03401840bc0300168080022007), (18,0x1d40e5066832418c088), (73,0x19781dc0e106682bc13e08b)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d8359802761456009d8358802760abe009d80688027601b2009d84c1802760c4e009d829d80276140e009d85d48027613fa009d81fa81e02012b0a7b004ac29d4012b0a77004ac1f84012b0865004ac002c012b04dd004ac24ec012b0993004ac2fac012b001f004ac0eac012b055b004ac209c012b0575004ac1434012b0093004ac0174012b0029004ac05cc012b0639004ac28bc012b09e5004ac278c012b02d3004ac0014012b0003004ac0e8c012b09ad004ac20cc012b0517004ac266c012b0831004ac082c012b01c302e34024e14f2009384c482ac201230a7b0048c189c012306390048c0b5c012300050048c00fc10650085853d80216104e008582ad802160ada008582b3802161076008583f08021605ce008580e98021603ae0085822e8021608ae0085843680216070a0085802f80216147a0085801f802160052008581c680216000a06388006c29ec001b08650006c0b44001b000b0006c2c04001b000d0042c1bac010b04dd0042c021401230be50048c202c012309450048c2724012309930048c0b9c012301d30048c075c012301db0048c11740123086d0048c1fcc012300870048c022c0123005f0048c0eec0123050d0048c1b8401230a6d0048c0ef40123055f0048c05cc01230b8f0048c28bc0af9005f82ba8017e106a005f802f81dc201170a770045c202c011702550045c26c41355005f853c8017e14f6005f80928017e001e005f83138017e0052005f802f8022e13d6008b83218022e01160091804b82e1a010f0a790043c26240a390085853c8021610ca008580058021612760085800f80216075600858413802160a1a008580428021e13120ab08042c29ec010b0a750042c29dc010b001f0042c156c010b05750042c209c010b0beb0042c1374010b09930042c0b44010b08650042c2c04010b07e10042c0174010b00290042c05cc010b06270042c18e4010b0a2f0042c2794010b02d30042c0014010b00030042c0e8c010b08330042c145c010b09990042c266c010b02630042c09fc010b01c30042c1cbc010b0bc10042c0abc010b08310042c2b6c010b080d0042c1e840a61005d853d8017609ba005d85098017602e208e0800fc29ec003f04dd000fc0b6c003f067d000fc263c13d1000d853d8003614f2000d853b8003605a2000d8432800361602000d83f0800360016000d85848003603a6000d80ed8003610da000d83f980036003e000d8006801760aea005d81dd801760ab6005d8286801760dc2005d829580176077a005d82c180176171e005d82be801760d66005d83588017601a2005d806c8017611e6005d8449801760abe005d84c18017615620ba88006c29e4001b0a750006c29dc001b08650006c0b44001b0b010006c2c24001b01db0006c1fcc001b001f0006c075c001b08070006c1dc4001b000d002ec0c6c00bb0989002ec14ec00bb0b8b002ec2e3400bb051d002ec261c00bb0077002ec265c00bb0279002ec19dc1061001f853b8007e12fa001f85b48007e13620bec8006c29ec001b0a790006c29dc001b08650006c2c24001b01d70006c1dc4001b01db0006c1fcc001b01d30006c21b4001b02e70006c201c001b02d10006c2c04001b000b0006c0034003f0139000fc0174003f001f0042c003c010b00850043c189c010f005f0043c0294010f01710043c190c010f08db0043c025c010f009d0043c260c010f0b870043c2e24010f0a450043c0234010f00770043c278c010f08310043c0ee4010f0be70043c0b2417a10085853d8021614f20085853b80216001600858295802160786008581d580216104e008583128021601fa008580528021602e20085846d80216145e008584c180e8a00bb0a7b002ec29dc00bb0a75002ec29e400bb02d1002ec219400bb0b01002ec2c2400bb000d002ec075c00bb0771002ec076c00bb07f3002ec115c00bb045d002ec074c00bb02e3002ec1f8400bb097d002ec002c00bb080d002ec024c00bb003f002ec291400bb0041002ec14ac00bb03ab002ec209c00bb03a5002ec0e3400bb03a3002ec28e400bb0583002ec044400bb0115002ec236c00bb03a7002ec145c00bb097b002ec085c00bb01c3002ec140c00bb0973002ec25fc00bb02b1002ec060c00bb07b301d44010614f6004185228010600160041802080176009a005d81d580176104e005d81c680176000a005d831c8017601fa005d80b8828ba009b0a7b0026c0b6c009b000b0026c2484009b08330026c0e5c009b0a2b01dd4010614f60041816d8010607460041849080e42001b0a770006c29ec001b01d70006c1dc4001b01db0006c1fcc001b01d30006c21b4001b04570006c1174001b02e30006c0b6c001b000b0006c0104001b001f0006c2034001b00930006c0034009b003f0026c2914009b03a30026c0e44009b052b04904007e14f6001f853b8007e14f2001f83f08007e10ca001f80058007e073a001f81cf8007e106a001f81cc8007e0b06001f83598007e0776001f800f801360a56004d837a801360736004d83588013614ca004d84c18013601b2092a8020c29e400830a7b0020c04940083000f0020c2e6c008306250020c0f0c0c4d001f853d8007e14f2001f81828007e0016001f81dd8007e0ab6001f82958007e1456001f829f81f7a001b0a770006c29ec001b03050006c2914001b01d70006c1dc4001b01db0006c1fcc001b01d30006c21b4001b04570006c1174001b02e30006c1f84001b02db0006c002c001b080d0006c00fc001b000d000fc0eec003f055b000fc14ac003f0a2b000fc2484072d000d801f80036060a000d852280036060e000d800580036001a001f84198007e000a001e801fc29dc007f025d001fc092c0bdd001f853d8007e060a001f85228007e0016001f831c8007e0c4a001f82958007e079a001f81d58007e104e001f84868007e003e003f85cb800fe17460a2e800fc29e4003f02e3000fc0464003f005d000fc271c003f04cb000fc145c003f01c3000fc20c4003f0973000fc053c1645) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa98295802a60aea00a98403802a60ada00a982b3802a6107600a983f0802a605a200a984be802a610ce00a9837a802a613ca00a984f1802a6086600a982c1802a60fd200a98068802a60c4e00a9831c802a605a600a98000802a6000a00a98001802a6106600a9828b802a6015200ab82af802ae0c5a00ab8318802ae141a00ab8505802ae05fe00ab81fb802ae0b1a00ab8305802ae0f6e00ab8447802ae0b2a00ab8244802ae091a00ab82728172a01530a790054c29dc015309830054c1c1401530b8d0054c11cc0975009d853c8027614ee009d853d802760fc2009d8432802760016009d81dd802760ab6009d8286802760dc2009d829580276077a009d8049802760b06009d85c7802760afa) (ReplayFast.packedGroup 2 0x62c29e4018b03b10062c160c018b0a150062c2cfc018b05cb0062c178c018b09a50062c1b4c018b01b101c0402de14ea00b78278802de132e00b782e5802de0cae05e28055c29d4015703030055c2914015709970055c172c0157065702f1402a614f600a981de802a6077e00a98432802a60126))))
def a2 : List (Nat × Nat) := [(6,0x31115501fc0ee07302c015e08b0180080022007), (15,0xaa80ce037017809e030010007c022007), (31,0x1d80e5066832819208c), (32,0xaa80fe070033819008b0400150060026010004401c007), (38,0xaa80fe064022c10006102f015009e030013008002200e), (46,0x358955023c08003f81b80bc054018008003e011), (47,0x1a701980ba02f00c005a02a010007c02200e), (66,0x18881d80e506702bc15608b02f013806002000f804401c007), (67,0x7f038015e081), (69,0xee073039419e0cd06502bc14e084), (72,0x1a702200ec0728334194030010004401c007), (73,0x37782bc108081), (74,0x6222aa03f81d00e506702c015e030010007c022007), (78,0x1a74c4455407f039419c0af04f80c0040011), (84,0x6ef34e1888aa810007403981ca0d006702c015e09f03f81b80bc04f0180080022007), (85,0x65e08003f81a00ce05f027c11c05f), (91,0x19782000e106802f813e08e), (98,0x1bb82fc100070037817c0b0054828013e08e04582100fe07b03b81900c004f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55f0093c260c024f04f10093c20f4024f0b8d0093c20740a950103801d8040e1202053a804ec29dc013b0a79004ec0104013b0001004ec22ac013b02ef004ec0b84013b0865004ec25f4013b000b004ec2f74013b0be3004ec223c013b03b5004ec157c013b0a15004ec0ec4013b07bf004ec160c013b0bd5004ec2914013b052b004ec0274020708310081c03840207014b0081c0ecc020702cd0081c2d0c020707ab0081c040c024f01810093c278c024f0a490093c0c54024f012700a2c1dc4028b01d702d54040e14f60103853c8040e14ee010382af8040e0a1a010381dd8040e0762010382c18040e142a0103848d8040e11460103855a8040e1066010384068040e04ba010381838040e04fa010383fd80aba01c30a7b0070c279401c301790070c060401c306410070c0f4c01c303d105ef4037614f600dd805d8037602a200dd832080376030209e4804ec29dc013b03bf004ec25f4013b0865004ec22ac013b02ef004ec1efc013b0807004ec22bc013b08b9004ec124c013b0307004ec2ad4013b0181004ec2794013b09e3004ec05a4013b0167004ec288c013b014d02c04010614f2004180368010611e2086c8000c29e400030a7b0000c29dc000307e10000c1e0c000308650000c0b440003097d0000c0b6c0003000b0000c0034000302970000c0a6c0003029d0000c0a54000302990000c1fec000300950000c1bac000308070000c0274000305750000c02ac000300b70000c021c000300410000c0e8c000303ab0000c209c000309310000c0ef4000303bf0000c03f400030001006ec0e3401bb0005006ec18e401bb03cb006ec0f3401bb03c9006ec037401c3055d0070c1a8c01c301030070c0384028b09e500a2c060c028b017900a2c18c4028b0bff00a2c03ac028b0bdf00a2c0ea4028b037d00a2c0aec0fd500e1853d8038614ee00e1800580386104e00e181d580386121a00e1851c80386013a00e182ba803860fc200e181888038601c20145841880516135a014584f180516030601458318805160fd60145807580ea201c308650070c201c01c301b100704040e14f20103853d8040e1142010381d38040e01c60103839d818b201c30a790070c29ec01c300e10081c070c020705170081c0454020706510081c0bc402070be90081c144c02070bff0081c0bfc0e7500e1853c8038612fa00e18575803860b9200e180e98038603ae00e181078236a01bb0a7b006ec29e401bb0a77006ec0e3401bb02db006ec22fc01bb00dd0070c0e9c01c3062d0070c2c9c01c3073b0070c0c4401c301510070c045401c3037d0070c145c01c301c30070c14cc01c3071b05734000614f60001853c8000612fa0001843280006100e000182ba80006016e000181d180006104e0001807e80006060e000183f08000605a200018000803860c4a00e1831c80386079600e181e48038601c2010380c18040e13ca010384f18040e135a0103818a8040e06fa01038081805160aba0145836980516117e014580a680516074e014584e38051602ce014580af805160ee2014581d48051603ae014582d58051605620145833582baa020708270081c26b40207037d0081c0c54020703070081c25f4020706dd0081c0584020701650081c05a4020703a90081c271c020707710081c051c020701b50081c075c020705ab0081c0e9c02070aeb0081c07fc020702b10081c09ac0ba900e1853d8038605ae00e1841380386074600e182ba803860c5a00e1831880386145e00e181808038607ee00e180bc8038601c20103817e8040e0e1a0103841a8040e049605dc8070c29ec01c30a790070c0bfc01c308270070c1f8401c3055d0070c165401c308bf0070c0384020704070081c129c020703a70081c1e0402070bdf0081c126c020705d50081c223c0207020f01be403f614f600fd807e8040e02e20a2e8000c29ec00030a770000c29d4000308270000c0e8c00030a390000c1f84000302d10000c0b4c000300010081c000c020705170081c0314020701830081c2794020709e30081c26b40207037d0081c070c020709390081c171c0207086d0081c082c12ad00c5853d80316104e00c581d1803160c5a00c583188031605fe00c58305803160bc200c582ca80316049600c5817e803160e1a03988048c29ec012301070048c0604145d0041853c8010614ee0041853d8010612fa004180068010605360041814e80106052a0041814c801060ff60041804a801060dd60041843280106100e0041804e801060aea0041805b80106010e0041805580106052e00418168801060016004182958010610ce0041802080246076e009182be80246076a009185c7802460c5a0091831880246077a009181808024602060091841980246018a0091817a802460b2a009183208024610ae00918068802460496009180488051608b205dc8081c29ec0207052b0081c00140207091b0081c03440c7100c5853d8031605fe00c581de803160c1600c583858031605a600c5842b803160c7200c5850b8031601a200c58202819020153048d02ca4010614f20041853b8010614f60041800680106052a004180058010612fa0041814d80106053a0041814c801060ff60041804a801060dd60041843280106100e0041804e801060aea00418055801060dea0041829580106016e0041804380106060e004183f08010605a20041805480106125e004184f28010613c60041850a801060762004182c180106156a00418068801060c4e0041831c8010605ae0041816980106078a0041800180106008200c5828b80316024e00c580a280316018a0103808181732028b0a7900a2c29dc028b09e500a2c1fec028b029900a2c0a74028b014500a7c285c029f06c700a7c0544029f014900a7c1834029f038100a7c0ecc029f01e102994051616ea014582448182a024f01b50093c1b4c024f07710093c05a4146d0103853b8040e13ca010382348040e02060127850b8049e0956012780a48049e03860127829980eca02070b750081c12340c15) (ReplayFast.packedGroup 3 0x14582f180516036a01458369805160ae6014580d88051600ee0556804ec29e4013b04d7004ec25f4013b0865004ec1534013b0041004ec0004013b08ab004ec0bbc013b0127004ec201c013b009d00a2c2624028b008700a2c14ec028b0b8d00a2c20f4028b018d00a2c150407110127853b8049e0206012784558049e0ada012782b38049e1076012784328049e05b6012783758049e1592012784ca8049e0d16012782ba8049e170e012785c48049e07760127803a8049e0a82012782868049e116a012782af8049e052a0be4804ec29e4013b0a77004ec0104013b0001004ec040c013b08ab004ec0bbc013b02e1004ec2194013b097d004ec201c013b009d0093c15d4024f03bb0093c1434024f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3bb00b5c21cc02d7055b00b5c237402d7001f00b5c1bd402d7035500b5c284402d709e300b5c1c8402d700d100b5c036402d70a1900b5c2ea402d7082f00b5c15bc0acd0145821c80516029e014584be80516100e014582788051609b6014480a7c2e34029f0b8b00a7c07ec029f01f900a7c15cc029f007702ab40516171a014585c5805160b96) (ReplayFast.packedGroup 0 0xb5c29e402d70a7b00b5c0b6c02d70ac900b5c14ec02d7018d00b5c01c402d7))))
def a3 : List (Nat × Nat) := [(0,0x1888aa80fe07302c015e08b0180080022007), (32,0x31102bc062011), (72,0x1ac429e08003f81b80c2020), (78,0x31115501fc0e605802bc02200a), (84,0xe6067031c12e086), (98,0x2c00e807303941c00d00670324110086040017809c020), (110,0x8003f81b80bc05702780dc01c007), (112,0x10007f03b01b80bc04f01b80d401c007), (126,0x1ac422208003f81b80c2020), (129,0x3110184042011), (147,0xc440b00578278042011), (162,0xc460e106002bc13e08b), (167,0x188c1800b5), (181,0xd3a554067030016809e03f81b8022007)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f82b0800be1686002f8588800be0146002f8019800be005e01758327805d610560175816b805d6001e017582bd805d60692017580e9805d6045205e68057c29e4015f0a7b0057c0444015f01470057c18cc015f06350057c1004015f00af00bac1a8c02eb016504e34038614ee00e1853c80386028a00e18168803860ae200e180b880386130600e182ba80386059e00e181708038612ce00e1846e803860ab600e1816d8038610e600e184c480386077600e18370803860a1a00e181de80386171e00e184be80386036200e1826080386098e00e180ff803860ab200e18134803860b8200e1824580386091200e18101803860ac200e1810b80386049200e182fa8038608e200e1805180386006e00e1834680386014200e1801980386005e00e184178038606aa00e18415803860ace00e183db803860af600e182b7803860cca00e181a380386022600e18070805d60aae01758301805d60b920175832c805d60d5601758112805d602ea021b85ad815e201c3014b00704085e14f20217853b8085e0ae2021782ba8085e0776021783708085e0a1a021781de8085e171e0217816d8085e05a2021781678085e05c2021780d88085e0982021784be8085e1312021780b88085e1306021784b38085e10e6021782ad8085e11ba021782638085e03fe021782ac8085e04d2021782e08085e0912021781018085e0ac20217810b8086e14ee021b810d808b6041a022d8235808b615be022d84d9814c204370a77010dc2ba404370531010dc26cc04370273010dc2b7c0437020702734085e05c20217816d8085e167e021781058085e0426021783468085e005e021782ab8085e105e021780a58085e0ace02178070815ba04070a770101c0b3c0407065d0101c09f4040702170101c086404070ae90305407fe14ee01ff853d807fe05fa01ff8168807fe0ae201ff80b8807fe05c201ff8167807fe0aea01ff81dd807fe0dc201ff8286807fe077a01ff85c7807fe000a01ff805a807fe0c8201ff806d807fe030201ff84f2807fe13c601ff80f0807fe168601ff801b807fe006601ff8017807fe105601ff83f6807fe0f6e01ff80b4807fe02c201ff82b9807fe0af201ff8112807fe04ea01ff8124807fe043204e680f0c29e403c30a7b00f0c15d403c303bb00f0c1b8403c3050d00f0c0ef403c30b8f00f0c0efc03c3056100f0c228403c3014700f0c18cc03c3063500f0c100403c306a300f0c2d6c03c3016500f0c15e403c309c700f0c09c403c300af02bb406c614ee01b1853d806c614f201b18168806c60ae201b180b8806c6130601b182ba806c6059e01b18170806c612ce01b1846e806c60ab601b1816d806c610e601b184c4806c6077601b18286806c6077a01b181df806c60dc201b182c1806c612fa01b18367806c603b201b1817f806c6036201e182ac8078611da01e18002807860c8201e1806d80786030201e18319807860c6e01e184f28078613c601e1808780786021601e1845080786080601e183d0807860afe01e1828880786168601e182ab8078602ce01e180af80786005e01e18107807860ae601e1849480d6203b305c100ecc1b340b8901b1853b806c614ea01b1853c806c6130601b1816d806c6059e01b18170806c612ce01b18439806c6131201b18370806c60a1a01b181de806c6171e01b184be806c604da01b18137806c60ac201b1805d806c60aba01b181f4806c60d0601b181aa806c6107201b18017806c60e5a01b185a2806c6176601b1859f806c60bea01b18273806c60ade01b182b2806c60ad601b18178806c6045a01b18036806c6022601b18258806c60af201b1809182e5201770a7b005dc02ec0363014900d8c19040363018104f2405c614f20171853b805c6087a01718221805c60eae017183f7805c60e8601718184805c60ab20171857a805c604c60171838f805c60b2a05ea80a2c15c4028b057500a2c0b44028b053b00a2c2e2c028b0b8d00a2c053c028b014500b8c1fd402e3016b00b8c05e402e3017100d8c1cfc0363083b00d8c159c0363056f00d8c01d40363054100d8c155c036301fd02b9405e614ee01798278805e608be01798195805e6171a017984be805e60d66017983a2805e6052a017980d6805e604b2017983a7805e615c601798307805e60dae017982e6805e6040604aa80b8c29e402e30a7700b8c0b4402e3014500b8c1fd402e3016b00b8c13c402e3046300b8c0cac02e3053b00b8c063402e3007100b8c2e3402e30b8b00b8c15c402e3057500b8c0eec02e3097d00b8c05c402f302d900bcc14ac02f3032900bcc0a5402f3025900bcc17b402f30ae300bcc272402f3060f00bcc2d7c02f304a500bcc1fcc02f3017900d8c2794036309e300d8c26b40363055700d8c07f40363020300d8c1734036306cb036b405e614ee0179812c805e6052a017980b9805e602f6017983a3805e60ea201798401805e6065a01798561805e6155e032480b8c29e402e30a7b00b8c29dc02e302d100b8c051402e307f500b8c10f402e3044100b8c14ec02e3018d00b8c01c402e3017900b8c05cc02e3017100d8c05ec036307b100d8c18e4036309ff00d8c0ca40363000300d8c0bc40363074700d8c0c8c0363027f0257405e614f20179853d805e606560179829d805e6031a01798038805e60ae2017982ba805e60776017984f2805e613c601798046805e6014a0179806c805e60c7201798390805e6000a01798194805e60ab2017983a7805e60ea2017982ae805e60292032c8046c2e34011b0b8b0046c27fc011b09fd0046c01e4011b008d00bcc155c02f301fd02b9405ae14f2016b853d805ae0656016b829d805ae031a016b8038805ae171a016b85c5805ae0ae2016b82ba805ae0776016b816d805ae0642016b8564805ae12be016b84a1805ae143a016b83a6805ae13fe016b84fe805ae13ca016b84f1805ae00f2016b8046805ae0aae016b80fe815ca028b0a7700a2c053c028b057100a2c15d4028b043900a2c051402d7016b00bcc0a5417c9) (ReplayFast.packedGroup 3 0x17182448165201c30a770070c29ec01c30a790070c29d401c302cf0070c1fbc01c300050070c02d401c306410070c034401c306390070c01c401c3072d0070c138c1685002f853c800be14ee002f853d800be09ae002f80a2800be059e002f84c4800be0ae2002f82ba800be0776002f8370800be0a1a002f81de800be171e002f8168800be12fa002f816d800be05c2002f80b8800be0a9a002f84c1800be12ce002f8439800be0ab6002f846e800be01c2002f8151800be053a002f8153800be04c6002f812f800be1602002f82ac800be11de002f82bb800be05c6002f8002800be016a002f806d800be01a2002f80c0800be16e2002f84f2800be13c6002f81f5800be081e002f8188800be015e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x171837a805c60c820171825b805c60e5a01718036805c6148601718271805c6168a03488070c29dc01c30a790070c29d401c3052b0070c0bec01c302cf0070c0b4401c302db0070c038402e3055900b8c1d4402e3017100bac0c4402eb09e500bac1ec402eb072d00bac138c16850171853b805c604da01718131805c60ea2017184c0805c60406) (ReplayFast.packedGroup 1 0x171853b805c614f60171853a805c614f201718295805c605f601718167805c602e6017180c0805c60f62))))
def a4 : List (Nat × Nat) := [(23,0x188caa80e607082c015e07f037008402200a), (70,0x311850018008003d81dc060020), (87,0x1ac429007f03d81e40ee056026812408c008), (93,0x8003f81e40dc05e02b813c01c007), (112,0x32f95501f20e6070830417c0b004001fc0dc05e0278080022007), (162,0x188caa80e607083001600af03f81b8022007), (181,0x188c18009e04281fc0dc011), (184,0xaa817f070830417c0b004f02100dc05e0278080022007), (188,0xd3a0e106002c015e09f04302140fe05f), (236,0x2000e106c03581a00a0), (240,0x32f85f82900f807303841ba07f03d81dc0dc05e02b012408c008)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x382b88000e0082000384138000e0a1a000380498000e0a8a000382a88000e07420003818c8000e0016000380018025e012e00db816c8036e100e00db831c8036e0dd600db80148036e14e6005c804bc29e4012f0a77004bc156c012f0575004bc0b44012f0b01004bc15c4012f0545004bc1544012f03c1004bc0274012f01cd004bc20c4012f0491004bc1534012f0041004bc0b6c012f0827004bc1434012f0093004bc0e84012f000b004bc2724012f0b4b004bc075c012f086d004bc1dc4012f059b004bc2e24012f0b8d004bc01fc012f0097006dc27ec01b7017b006dc2dac01b709830482400360082000d80e280036038e000d82a780036001a07f48065c29e401970a7b0065c0104019706810065c18e4019705170065c0014019701c502a7401be14ee006f84be801be05f6006f814a801be177a006f812a82fb2001f0a770007c0a54001f04dd0007c003c00df0bf10037c1bac00df02550037c13bc109d000f853b8003e14ea000f853c8003e14f6000f826e8003e052a000f80f38003e1016000f85718003e1392000f84be8003e0ae2000f806d8003e001e006f8248801be039e006f80e6801be038e006f85fa801be0a9e006f83fa801be068e006f812a801be0786006f828f801be00de00cb82bb8032e0ae600cb84b4825fa001f0a770007c29d4001f0a790007c29ec001f05710007c1374001f02950007c079c001f080b0007c2b8c001f09c90007c25f4001f000f0065c0d1c019701c50065c070c0197054f0065c1fd4019703c30065c147c019701db0065c1174019705730065c25fc019707f30065c022c019700710065c25a40aed000f853b8003e14f2000f853d8003e03ce000f84c48003e0016000f80378003e001e00cb812a8032e04ae00cb83ce8032e0aee00cb82ac8032e020a00cb80048032e022a00cb81ea8032e172e00cb826b8032e019607cc8007c29dc001f0a790007c29ec001f006f0007c1374001f02950007c202c001f0ae30007c2724001f0bf50007c0384001f085b0007c1464001f05770007c24fc001f0ac30007c1144001f03490007c153c001f000f009cc0f0c0c4900e1853b80386101600e182ac80386135600e180048038608ba00e181ea8153201b70a8505de4002614f20009853d8002600de000980048189201770a79005dc29dc01770257005dc216c12d5004b853c8012e14ee004b853d8012e0ae2004b82ba8012e0776004b82868012e0abe004b80f38012e1312004b83708012e0b06004b816d8012e0632004b80058012e0656004b83a48012e0eae004b83f78012e0e7a004b85be8012e15e6004b81848012e0272004b82ac8012e1552004b84bd8012e01fa004b80688012e0ab6004b814a8012e150a004b80d68012e0176004b81578012e0e96004b839c8012e1392004b826b8012e1002004b85288012e0ea6004b81738012e064a004b81ea8012e0646004b82648012e009606248068c29ec01a3073d0068c0cac01a303190068c002c01a3052b0515402ee14f200bb853b802ee14f600bb82b8802ee03ce00bb83f7802ee0ab200bb83ab802ee061200bb82ba802ee077600bb8195802ee15e600bb816d802ee16fa00bb8286802ee0abe00bb839e802ee0e9200bb84c4802ee052a00bb8542802ee055e00bb83a5802ee101a00bb8400802ee14a200bb82bb802ee064a00bb81e1802ee001e06248017c29dc005f0a790017c29ec005f009d0017c15c4005f05750017c0eec005f06e10017c1434005f03bd0017c2e3c005f057d0017c135c005f000b0017c0514005f09890017c00bc017700af005dc156c01770295005dc096401770be5005dc0cac0177043d005dc110c01770749005dc1d5c017707ef005dc2bd401770309005dc156401770a73005dc1d340177071f005dc1d44017709e5005dc15740177014902b0402be14f200af853b802be09ae00af80a2802be0ae200af82ba802be05f600af8057802ee0d6600bb846e802ee065609828057c29e4015f0a7b0057c29dc015f052b0057c00bc015f04d70057c0514015f09890057c15c4015f05750057c0eec015f06e10057c1434015f03bd0057c2e3c015f03bf0057c25f4015f00e10057c1584015f00bb0057c06c4015f05590057c1fbc015f00050057c02d4015f08a10057c260c015f06410057c05c4015f00db0057c0344015f09e50057c278c015f00af00f0c18d403c3063b00f0c078403ff057700ffc0bcc03ff02d700ffc203403ff025f02ee406c614f201b1853b806c609ae01b180a2806c6131201b18295806c60ae201b182ba806c6077601b18370806c60a1a01b181de806c6171e01b184be806c6005e01b18070806c60ac201b1805d806c604c601b180d8807fe065601ff821e807fe088601ff83ab807fe0aba01ff818481c7a03630a7700d8c29d403630a7900d8c135c0363014500d8c26240363052b00d8c15c40363057500d8c0eec036306e100d8c1434036303bd00d8c2e3c0363097d00d8c00bc036300e100d8c1584036300bb00d8c0bec036302cf00d8c15340363098300d8c05c4036309e500d8c278c0363014b00d8c0c540363055700d8c06c403ff04e300ffc1cb403ff007100ffc090403ff001f00ffc0d5403ff06a300ffc05a403ff057300ffc075c03ff01f702d4406c614f201b1853b806c60ae201b182ba806c6077601b18370806c60a1a01b181de806c6171e01b184be806c6028a01b184c4806c601c201b182b0806c6130601b180b8806c613ca01b180a5806c60aae01b184f1806c6062a01b180a3806c604c601b18295806c6017601b1817d806c6059e01b181df806c60b0601b180ba806c600e201b1800f806c606aa01b182ae806c60d4601b185ad806c604d201b180b4806c602ca01b182bc806c60b8201b182b9806c60b0201b18288806c603ae01b18147806c6050201b184da8182202eb0a7500bac15c402eb057500bac0eec02eb06e100bac143402eb03bd00bac2e3c02eb0b8700bac2e2402eb098500bac07f402eb057900bac058c0ae5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5750070c15c401c300410070c1f3c01c306810070c1d5401c3086d0070c20cc01c308350070c075401c3002505a54036e14f600db82b88036e008200db816d8036e063200db80058036e0dd600db84398036e14e600db802e8036e005200db80b98036e0f9e00db84b98036e10da00db80e881dc2012f0a79004bc29ec012f0a77004bc15d4012f0571004bc0104012f050d004bc024c012f0319004bc002c012f02d9004bc201c012f044d004bc112c012f0445004bc1bac012f0ae1004bc29cc012f005d004bc00a4012f0173004bc1f3c012f0681004bc1d54012f09e5004bc21b4012f0833004bc20d4012f0311004bc0754012f0025004bc200c012f05d303f94000e14f6000382ad8000e0aea) (ReplayFast.packedGroup 2 0x99853a802660ae2009982b6802660ace0099841d8026612fa00998396802660f6e0099803f8026613f600998531802660132014584368051603a20770809cc29d402730997009cc13c40b950105853c8041614ee010582868041601260105818c804160016010580528041601fa01058527804161306055e8070c29e401c30a7b0070c272401c3))))
def a5 : List (Nat × Nat) := [(1,0x3b819c0b005782100fe04e0148080022007), (4,0x220049014808002200c), (6,0x1888aa80fe07702c015e0a90538210040011), (7,0xaa811008003f81c00cf06082bc108054027008002200f), (23,0x2aa03f81cc0e105802bc02200a), (37,0x6232aa03981c00c105782140fe011), (55,0x6782bc13e084), (75,0xd6269c2aa03b81600af047821c10807f02a00a4040011), (76,0x65e0a0040016a0b005782ac10003701800a4040018), (87,0x188caa80e607082c015e07f037013c02200a), (93,0x100077033c1920b0047022010e084), (101,0xc4455408802bc14e084024808002200e), (104,0x358955010a08003f818409e011), (109,0xd6265e2aa033816c0af055827810007f02a00a4040011), (112,0xd3855408803b818c0b00578238110084014808002200e), (130,0x6b108882bc13e08403f80dc052020), (156,0xcbc0e105f027c12c08e), (186,0x188c2000c105f02dc1600a004201fc0f6040)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1398587804e609c60b3e806bc29ec01af0a77006bc1b8401af0583006bc20a401af033f006bc135c01af0713006bc1a2401af001d006bc041c01af00d3006bc035c027309e9009cc2d4c027302e1009cc2b24027302cf009cc187402730b3f009cc0c44027300a104ef402be0de200af8197802be0aa200ae806dc29e401b70a7b006dc1b8401b70583006dc143401b703bd006dc0efc01b707f1006dc034c01b70173006dc283c01b707e904f14025e14f60097853c8025e0fe6009783708025e0b06009782868025e077a009781df8025e0fe2009783448025e16fe009780698025e0c820097831e8025e0f4a009780648025e0d460097805c81602010f0a770043c2034010f025f0157401b614f2006d853b801b60fe6006d80f2801b6052a006d8037801b617ca006d806d801b615c6006d80e1801b60116006d80368021e06ae008783758021e15f2008780438025e09d6009784698262a010f06eb0043c15c4010f05750043c0eec010f03550043c142c010f035b0043c2bcc016d006d853b801b614f2006d853d801b6052a006d83f9801b603ca006d8571801b60116006d80e1801b617ca006d8037801b600da008781548021e1316008780058021e010e009784a28025e020a009782b88025e0ae6009782ba8025e0aee009781dd8025e0a1a009783708025e077a009782af8025e17e6009782c18025e077e009785c78025e1206009782be8025e012e0139807f804e6016e01398501804e612c607948036c29dc00db0a7b0036c29e400db02950036c1fcc00db01e50036c2b8c00db008b0036c070c00db0be50036c01bc00db04d30036c183c00db03030036c13ac00db04890036c021c00db01050036c15c400db05750036c0eec00db050d0036c1b8400db03bd0036c157c00db05830036c0efc00db0b8f0036c2be400db057d0036c025c00db00b70036c21bc00db04c30036c0cfc00db09630036c0dd400db05510036c01b413250105853b8041603ca010583c180416109201058093804160aa2000c806dc29dc01b70295006dc2b8c01b701c7006dc071401b7025b006dc176401b7019d03c7402de14f600b78370802de0a1a00b781de802de171e00b781df802de0b0600b782af802de0fe600b7818c802de001600b782bb802de012e00b78351802de0e2200b78501802de0c6200b781bc802de030600b784f2802de135a09e2804bc29e4012f0a7b004bc29dc012f0577004bc1fcc012f0319004bc002c012f08bf004bc1584012f0097005bc060c016f062d005bc18c4016f00f3005bc1f2c016f02c502bc4025e0632009780058025e13ca009784f18025e02a2009780a68025e06f2009780b38160200ff0a77003fc29e400ff0a75003fc29ec00ff0571003fc15d400ff03bb003fc01bc00ff0ab7003fc143400ff055f003fc2e9c00ff0319003fc002c00ff0a39003fc1b8400ff0583003fc272400ff0ae3003fc001c00ff097d003fc0cc400ff0369003fc155400ff035d003fc0d1c00ff025b003fc20ec00ff07c3003fc2fd400ff0491003fc01fc012f07f5004bc2b7c012f0823004bc075c012f045d004bc115c012f081f004bc26dc012f0573004bc134c012f051b004bc1fe4012f05d9004bc28ec012f0489004bc06dc012f0863004bc25ec012f055d004bc1364012f072d004bc081c012f07e5004bc1544012f024105e9401fe14ee007f812d801fe17ea007f8249801fe0922007f82b8801fe0aea007f81dd801fe00de007f85d3801fe0dc2007f8286801fe077a007f85c7801fe15c6007f84e4801fe0632007f8005801fe0876007f80e5801fe08a2007f8572801fe0aae007f8338801fe0bda007f8269801fe127e007f84d0801fe0d8e007f82ac801fe0902007f836e801fe0052007f80c1801fe13ca007f84d68278a00530a7b0014c29dc0053062d0014c1a4c005300e30014c15e4005305610014c0b140e1d0007818c8001e03a6000780e88001e03aa000783fa8001e038a000780e58001e088e000782288001e0a2e000781988001e06d2000781b08001e0aae000782b88001e0aea000781dd8001e000e00298539800a60d660029803780d1a000f0a750003c29dc000f0a7b0003c15c4000f05750003c0eec000f050d0003c0c64000f000b0003c2994000f01830003c25b4000f05d90003c17fc000f01ab0003c141c000f07190003c157c000f08030003c182c000f02ff03164000e14f60003853b8000e104e000382868000e0126000382ad8000e0aea000382b88000e0a8a000382a88000e07420003818c8000e0016000380208000e00060007828b8001e03ca000780068001e1602000785718001e15c20007821d8001e05b2000784038001e089a000782228001e0a9a000783758001e14e60007802e8001e0052000780b98001e0ef6000784f28001e10da000781888001e03aa0007849c8001e0fe60007813b8174a00070a790001c29dc0007055b0001c15d4000705710001c0104000702db0001c209c0007050d0001c024c0007097d0001c0c640007000b0001c000c000f02ab0003c0ab4000f01e70003c078c000f0b8b0003c2e34000f086d0003c2f5c000f0bc50003c29fc000f0b6b0003c157c000f0807005b4000e14f60003853c8000e0ab6000382ba8000e0ae2000380208000e104e000382868000e0126000381d28000e0b06000382a28000e0aa2000381d08000e12fa0003818c8000e0016000380018001e0a9e0007826b8001e012e000784e48001e15c6000780e58001e088e000782288001e089e000784188001e01b6000780828001e01c2000781ea8001e0012000783128001e106600078003801fe0272007f8522801fe0746007f851c801fe149e007f84bd801fe0132007f8272801fe11ea007f8256801fe1682007f836a801fe00fe0145836e80516028a01718436805c614c60a6080a2c29dc028b0a7b00a2c2724028b082700a2c1434028b009300a2c156c028b057500a2c0c64028b000b00a2c0744028b0b4b00a2c1dc4028b07c700a2c280c0731) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1db0052c1afc014b049f0052c15e4014b09c90052c0ae4014b04530052c1584014b072b0052c020c014b08d10052c27ec014b00a500adc02b402b7063900adc277c02b7015b00b8c288402e3001b00b8c271c02e3075d00b8c046c173d015b853c8056e02b601718084805c6164a01718337805c607de076880a2c29ec028b0a7700a2c29e4028b007100a2c0a4c028b04e900a2c25f4028b02c100a2c181c028b061d00a2c0c44028b01c300a2c0b8c028b01e500a2c09ec028b07d300a2c06fc028b095d00a2c0b4c028b026300a2c18e4028b02af00a2c01ec028b049700a2c17e4028b031d00a2c1c04028b09dd00a2c1af4028b008300a2c18640ac10139853b804e603ca013984be804e60a76) (ReplayFast.packedGroup 2 0x52c29dc014b0a7b0052c29e4014b050d0052c0ef4014b06e10052c2e3c014b03190052c10e4014b02c10052c04e4014b00710052c2624014b02930052c13a4014b097d0052c181c014b061d0052c0c44014b01e50052c10ec014b0b010052c071c014b02e30052c0b54014b02e50052c0514014b08170052c1fcc014b08550052c0c2c014b))))
def a6 : List (Nat × Nat) := [(1,0x77033815e08403f8138040011), (3,0x5802bc15a0ab053823810808003f80a0040010), (20,0x3b585801ec0e506c02000c205e02d812404001f), (54,0x75039819e0ca05d02bc1580a9047023010800a), (63,0x623077033c1600af054023810808003f80a0040010), (67,0x4001dc0e8073038419a0b0), (75,0x1ac41d40e605b015009e04d01d808003e00e), (82,0xd620ff07083041780b805a82bc15209004581b809e037010007c02200e), (87,0x31183981c20b0057827812007f037013c03c00a), (91,0x6b132f83a81cc0e006602e816c08003f81780a8020), (107,0xd620ff07702f81600a904f024010806e032013c06e02600f804001c00a), (109,0x6b108f839413c08003f817809e00e), (130,0x62207f03b815e0a90538278120084), (156,0x4001c20af05482100fc040)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb18804dc29ec01370a77004dc29e401370849004dc15c401370829004dc15d4013703bb004dc0cfc0137001d004dc1bdc01370559004dc098c013706ed004dc1bbc013709c7004dc0d0401370583004dc1ac40137050d004dc0ef401370b8f004dc154c0137031f004dc03bc0137057d004dc13a4013702c1004dc1ff401370a91004dc2b640137032f004dc28c4013700ff004dc029c0137016d004dc03e40137014f004dc2afc0137023f004dc0cdc0137061d004dc181c01370855004dc0c4401370315004dc0d140137011b004dc026c01f70645007dc1074119d00f9853b803e614f600f9853c803e60ffa00f98160803e609d200f98271803e6171a00f9846a803e6167200f9803481f7201df0a7b0077c20a401df033f0077c212401df05710077c15d401df03bb0077c007401df06ed0077c1bbc01df09c70077c154c01df00d70077c13c401df00ef007cc13e4152100ef853b803be14f200ef8424803be0ae200ef82ba803be077600ef819f803be058e00ef8165803be068a00ef81a1803be16b600ef8086803be028600ef80c28258201af0a7b006bc212401af0571006bc15d401af03bb006bc0cfc01af0829006bc297c065d00a5853b8029614f200a5853d80296068200a58424802960ae200a582ba80296077600a5828680296077a00a585c780296067e00a5841480296003a00a5817d80296059e00a580528035e0afa00d780c68035e0d6600d7806b803be152200ef8278803be14be032e806bc29dc01af0a79006bc0bec01af033f006bc212401af0571006bc15d401af0341006bc0eec01af050d006bc0ef401af0b8f006bc029401af057d006bc1acc01af018d006bc0b3c01af0553006bc0c7c01af001d006bc060401af0a25006bc284401af09e3006bc299401af050f006bc1bc401af0311006bc052c01af07a1006bc15cc01af06a3006bc13c401af0343006bc170401af05c3006bc08c401af0161006bc0ab401af02a7006bc15e401af07d5006bc2c4401af02750273402f614f600bd8358802f6030200bd8508802f6135a09e28052c29ec014b08490052c15c4014b05750052c0eec014b03410052c160c014b033f0052c20a4014b001d0052c01ec014b03070052c0204014b032f0052c1a24014b07130052c034c14610081853c8020614ee0081824880206059e0081818f80206046e008185898020613060081847b80206052e0081814f802060532008183ee8020617760081830b8020600d20081803e8020609a2008181108020604260081823d8020608fa00818198802060b5a008184e280206158a0081812981e8a00fb0a77003ec1f7400fb0829003ec270c00fb0337003ec0ccc00fb004f054a401ee14f2007b853b801ee09d2007b8167801ee0aa6007b855f801ee0ffa007b8030801ee0de2007b811b801ee11ee06f28030c212400c305710030c15d400c303bb0030c0cfc00c308290030c0bec00c306890030c2f1c00c300d305484007614f2001d853b8007605f6001d818780076026a001d8098800760016001d8096800760252001d809580076158e001d80978007609d2001d81608007605d2001d83ee8007612fa001d830e800760c0e001d818880076062a001d800e8018610ea0061812f8018604ce006181318018606760061818f8018610920061819f801860672006182b8801860aea006181dd80186138e0061818380186102e006185608018610aa00618468801861306006181a280186065e006185e38018602da0061832380186060200618077801860b860061817f81c52003b0a79000ec29d4003b012f000ec1f74003b097d000ec04ac003b0129000ec002c003b02fb000ec007400c301bd0030c267c00c30ac10030c15d400c303070030c271c0775001d853c8007614ee001d80058007615b2001d81878007609d2001d816080076025e001d83ee8007612fa001d830380076062a001d85638007605d2001d8095800760252001d809680076026e001d809880076026a001d817d800761092001d82a980076065e001d841480076067e001d82b8800760aea001d81dd800760d12001d84e3800761462001d81838007600c2001d80538007602da001d840b800761582001d842a8007611a2001d80dc800760376001d81a28007613f6001d8323800760c8a001d8040800760846001d841b8007607ee064a8002c29dc000b01e50002c0a4c000b04390002c2f94000b0ad90002c06f4000b08730002c0c64000b02c10002c04e4000b02410002c090c000b04e30002c0b84000b04e90002c25f4000b06070002c1874000b03110002c10ec000b0b010002c070c000b01c70002c0b8c000b02d50002c0014003b0335000ec2124003b0829000ec0cfc003b0571000ec135c003b0575000ec007400f703bb003dc035c00f70689003dc0c1c00f70a5b003dc1fcc00f7007d003dc1afc00f709df003dc0ae400f7008301a14001614f20005853b8001613120005818c80016087200058160800160272000581498001609d2000584be800160c0e0005830e800160622000580f28001617ca0005821d800161602000580e180016038e000581718001605aa0005803880016014a000581dd800160aea000582b8800161062000583c1800160fc2000582a88001609ae0005800e80016003e0005807c8001601f60005803d80016016a0005816980016000a00bd8419802f604fe00bd8131802f60fa600bd8157802f6093e07f2805ac29ec016b0b29031c401ee14f2007b853d801ee14ee007b8038801ee05ca007b805e801ee078e007b805a801ee11da007b831c801ee04fe007b8131801ee00f6014581578051613be014584ed80516061a0145824f8051601060145821b805161736014583f980516060e0ba48052c29dc014b0a790052c29ec014b03190052c10e4014b02c10052c04e4014b00710052c0a4c014b01e50052c10ec014b0b010052c070c014b00a500a2c155c028b037f00a2c1e0c028b068900a2c1544028b098f00a2c249c028b064100a2c290c0c79) (ReplayFast.packedGroup 3 0x81006cc0cbc01b30a5b006cc239401b30293006cc04ec01b3013f03c24018614ee0061806980186058200618274801861092006182b8801860aea006181dd80186067e0061841480186063e006185c580186171a006180a7801860136006183ee8018605260061846f80186065e0061803080366146200d980fe8155a01370a79004dc29d4013700d9004dc03540137006905354007614f6001d853c8007614ee001d81a0800761092001d82b8800760aea001d81dd800760a1a001d81de80076171e001d82c180076067e001d841480076063e001d800e8026e0d62009b804d803be156200ef80c6803be032600ef80c7803be014a00ef811f803be0afa00ef81a1803be0af200ef8274803be0ffa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6180698018601aa006180308036615b200d9819780366146200d984f480366178e00d984f580366146600d982ab80366118600d98384803660fba00d98149803660c3a00d9830380366057a06bc8030c29ec00c30a770030c29d400c30a790030c034c00c302c10030c13a400c3033f0030c20a400c308490030c0c7c00c30061006cc01ec01b3) (ReplayFast.packedGroup 1 0x18614f20061853b80186058200618274801861092006182b8801860aea006181dd80186067e006184148018605f6))))
def a7 : List (Nat × Nat) := [(2,0x1fe0e106082bc1520a104581b809e01f), (14,0x29c0e1048017809e04101b808002000e), (48,0xa783fc1c209004001b80bc04f020808002000e), (61,0x3fc1c80e1060828012006e027808002000e), (62,0xe506082e816a0ae04801b8060010), (64,0x7f83941c20c1050027c12006e020808002000e), (77,0x6230a7830010006e02080bc04000e), (82,0x1c20c1050024009e04101b808002000e), (90,0x4601800980400160088038010007), (94,0x3a11ac4aa80e504001fc0dc05e02a013c06e00e), (107,0x4f024010007f037013c040010)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13b8279804ee04b2013b80a7804ee059e013b81a0804ee0776013b8286804ee077a013b85c7804ee0b06013b819f804ee1052013b8233804ee12ce013b83d6804ee0b6e013b82e0804ee0e82013b83ee804ee1082013b82be804ee14e6013b85b0804ee00c2013b8514804ee13ca013b84f1804ee133a013b84fa804ee0f42013b818a804ee1762013b8173804ee0aae013b82c781dda02630a770098c29e4026304610098c1194026305530098c04d4026300fb0098c0cbc026309b90098c2124026305710098c15d4026300d90098c156c026304f30098c09640263014f0098c0b3c026303410098c0eec0263050d0098c0ef402630b8f0098c0cfc026308290098c25f40263023f0098c08cc0263022f0098c1f74026308410098c1eb4026305c10098c15f402630a730098c0cd402630b610098c0184026307a104f2403ee14ee00fb853c803ee109200fb82b8803ee0aea00fb806c803ee0ab600fb812c803ee026a00fb80a7803ee0aa600fb8233803ee00de00fb827c803ee0f3e00fb8407803ee0f5a00fb803e803ee04620baa806cc29e401b30a77006cc04d401b30849006cc053c01b30553006cc04c401b304f9006cc03ec01b300d9009dc0c7402770235009dc08c40a91013585f3804d6066a013585c3804d61712013580fd804d600ee03368098c29ec026302fb0098c21cc0263032f0098c0d04026308490098c15c4026305750098c0eec0263050d0098c0ef402630b8f0098c0cfc026308290098c154c026304610098c1194026309b90098c0074026300610098c297c0af900d9853c8036614ee00d9817d80366059e00d981a080366109200d982b8803660aea00d981dd803660a1a00d981de80366171e00d9819f80366105200d982a98036608ce00d9827c8036609e200d984c18036601f600d984228036608ea00d98239803660b4a00d981248036601b20131814f804c6055a01318548804c60de601318359815f201f70a79007dc29dc01f70465007dc0c7c01f70983007dc211401f707dd007dc0b3c01f704f1007dc0bec01f70341007dc212401f70571007dc15d401f703bb007dc143401f703bd007dc2e3c01f7033f007dc20a401f70b89007dc01a401f700d9007dc2a4401f706b3007dc15f401f70237007dc23dc01f706f3007dc2c3401f705b7007dc0a5c01f7029f007dc0a6401f707fd007dc01f401f7065b007dc088401f704d1007dc0cd401f707e3007dc11ec01f7047d007dc03e401f705cf007dc19d401f705ad007dc2a4c01f706db007dc0ccc01f706c3007dc094c0f4500d9853b8036614f200d9818f80366130600d983ee8036600d200d9842280366105200d984248036601aa00d984fa8036613e200d9806c803ee046a00fb811881e5a01b30a79006cc29dc01b3031f006cc260c01b30845006cc1f7401b30069006cc035401b309f1006cc0b8c01b309f5006cc0b9c01b302cf006cc20a401b30849006cc036401f70bab007dc03e401f70557007dc2efc01f70207007dc0cdc01f70729007dc226401f70333007dc0cc401f701eb007dc1de4123d00f9853c803e613e200f98171803e6105200f9818f803e6112200f98022803e6008600f98199803e60a9e00f98198803e6088a06128077c081c0bf500d9853b8036614f200d9853a80366063e00d984c180366108a00d983ee8036600d200d9806a8036613ea00d9817380366030200d981678036605f600d981a080366109200d982b8803660aea00d981dd803660a1a00d981de80366171e00d9819f80366054600d981568036611ee00d9848f803660afa00d98199803660d6600d980c6803660faa00d98394803660aae00d9842f815ca014b0a770052c29e4014b03110052c0354014b031f0052c260c014b08450052c1f74014b08490052c15c4014b05750052c0eec014b0ab30052c0cec014b00d90052c2e24014b00690052c029401df09f50077c27c401df05570077c10c401df02e30077c109c01df02350077c17ec01df09c70077c2eec01df020f0077c082c01df011d0077c098c01df069705d04036614f200d9853b80366063e00d984c1803660fba00d981678036609e200d9841480366178600d982ce80366055a00d9804080366167e00d985a280366066200d985a880cca01030a770040c29e40103059d0040c01a4010306590040c1eac010309f10040c2d1c010302e30040c173c010305c90040c06cc0103020d0273401ee12fa007b8403801ee1162007b840e8152a003b0a77000ec29ec003b0a79000ec29d4003b0061000ec2124003b0571000ec15d4003b03bb000ec1434003b03bd000ec0efc003b0341000ec160c003b033f000ec20a4003b0553000ec0c7c003b04e9000ec0b04003b001d003dc1a2400f706f1003dc13e400f7007b0040c2e340103014f0040c237c010302930040c0a74010307fd0040c0a44010307dd0040c1a1c010306850040c1c14010309bd0040c01a4010303390040c1adc01030a5d0040c228401030b9d0535401ee0aa6007b819f801ee1092007b82b8801ee0aea007b81dd801ee003a007b8344801ee0de2007b827c801ee0102007a8030c29e400c303410030c212400c305710030c15d400c303bb0030c143400c303bd0030c2e3c00c3033f0030c154c00c3031f0030c2ac400c3018d0030c065400c3057d0030c157c00c30a8d0030c0cf400c3001d0030c1a2400c306f10030c13e400c30081003d4007614ee001d853c8007614f6001d8424800760ae2001d82ba800760776001d8286800761052001d82a980076063e001d800e80186028200618558801860126006183ee8018611d600618529801860de20061827c801860102007a800ec29dc003b0a7b000ec29e4003b0a75000ec0b04003b04e9000ec2124003b0571000ec15d4003b03bb000ec0d04003b0583000ec0cfc003b0829000ec0184003b06b1000ec007401b30a91006cc155c01b30ad9006cc2eb401b30bb5006cc0cbc01b3097d006cc2a3c01b30b6f006cc1f7401b300a7006cc01a414d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf98279803e604b200f98167803e6068200f981dd803e60a1a00f981de803e6171e00f982c1803e6067e00f98414803e608ce00f983ee803e6108200f98034803e600c200f984e0803e6028600f9819a803e6028a00f982be803e6145200f984ce803e601f20bb080a2c29e4028b0a7700a2c13cc028b025900a2c0b3c028b046500a2c2e0c028b0b7700a2c1744028b08d700a2c1214028b06c302dc4050e0442014380fb8050e0286014582be8051617060b3c80a1c1a9402870a2900a1c21f4028709f500a1c0b74028702e70292404ee14ee013b853c804ee0262013b8230804ee08ca013b82a9804ee026a013b807d804ee065e013b84dc804ee1092013b82b8804ee0aea013b806c804ee0ab6) (ReplayFast.packedGroup 2 0x7cc212401f30571007cc15d401f300d9007cc156c01f30135007cc053c01f3013b007cc091401f300f90098c29dc02630295055b403e614ee00f9853c803e6109200f980a7803e6026a00f9809d803e6048600f98122803e6026200f98230803e608ca00f982a9803e601f600f98197803e6137200f982b8803e60aea00f9806c803e60ab6))))
def a8 : List (Nat × Nat) := [(14,0xff07082400dc04f020808002000e), (48,0x24010206e020808002000e), (61,0x3781680b3057828013e084), (64,0x12e07b03781820b4059828013e084037010405e00e), (82,0x29e0e106082d014009f04802000f6077037013c040010), (108,0x1c20b504801b809e010), (119,0x3d81820be05b82d41640a6), (124,0x1c20bb05a82400dc010), (125,0x1c20b504f82400dc010), (152,0xe106782c015e010), (154,0x5a8240080010), (162,0x3fc1c20cf066030417c0bb05a82c013c090)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d8424801f6029e007d82b8801f60aea007d81dd801f60a1a007d806c801f60abe007d809a801f611f6007d80ca801f601f2007d81a0801f6077a007d85c7801f60b06007d819f801f61052007d82a9801f608c2007d8232801f600b6007d8378801f600de007d8403801f6067a007d8441801f61456007d82be801f60586007d827b801f60526007d82e8801f60c0e007d8584801f615c6007d8251801f6093a007d83f9801f60d62007d8083801f60c62007d8316801f6111a007d841b801f601da007d807b801f60dba007d846c815e200b70a7b002dc29dc00b70a79002dc15c400b70575002dc0eec00b706af002dc21dc00b707c3002dc156c00b7057d002dc0b0c13150043853c8010e14f60043809a8010e1092004382b88010e0aea004381dd8010e0a1a0043806c8010e0abe004380ca8010e11f6004381a08010e077a004385c78010e029e0043819f8010e1052004381758010e00d20043803e8010e0086005b81978016e0d5e005b843b8016e1482005b85b08016e0f86005b82ad8016e01fe005b82be8016e09d60a8a8021c29d400870a7b0021c29e400870a770021c01f4008708490021c053c0087005b0021c0ccc008702270021c04d4008700690021c0bac008704670021c15c4008705750021c0eec0087050d0021c03640087055f0021c23ec008701950021c03e4008703410021c0ef400870b8f0021c0cfc008708290021c154c008700cd0021c0cf4008708830021c28ac008706910021c15f4008709f50021c27c4008702c30021c0b8c0087087f0021c2204008707970021c010c01f70859007dc2a0c066100cd853c8033614ee00cd803e80336109200cd80a78033600b600cd819980336044e00cd809a8033600d200cd8233803360ae200cd82ba80336077600cd82868033601b200cd82af8033611f600cd80ca8033601f200cd840780336015a00cd856280336038200cd81428033604aa00cd82d080336150e00cd8173827d200fb0a79003ec29dc00fb0849003ec053c00fb005b003ec0ccc00fb0227003ec04d400fb0069003ec0bac00fb0467003ec15c400fb0575003ec0eec00fb050d003ec036400fb055f003ec23ec00fb0195003ec03e400fb0829003ec154c00fb02d9003ec14d400fb084b003ec1bc400fb00ad003ec01f4019b0ac50066c0704019b07a30066c0a14019b02310066c0954019b05a10066c0694019b0a870066c0b9c019b07f50066c27cc019b02e30066c2a0c019b03310066c010c019b05570066c081c019b01f70066c06bc0c0900ad853b802b614f200ad83cf802b6055200ad8542802b6046e083e802dc29d400b70a77002dc29e400b70a7b002dc04d400b70069002dc212400b70571002dc15d400b703bb002dc143400b700d9002dc157c00b70195002dc23ec00b7014f002dc20a400b70553002dc119c00b70461002dc2a5400b70051002dc0b9c00b7004f002dc153400b704d7002dc15cc00b7043b002dc088400b700fb002dc0b6400b70535002dc212c00b703cb002dc0f2400b706f1002dc13bc00b7085f002dc06d400b70231002dc0cd400b7066d002dc149400b705cd002dc091c00b70243002dc11e400b7031d002dc12ac00b702fd002dc123c00b70487002dc123400b705bf002dc1f0400b70343002dc0bdc00b7024f002dc020c00b7033b002dc1c4400b709ef002dc049400b700cd002dc02b400b7062b002dc016c13f500fb853c803ee14f600fb8414803ee026a00fb8034803ee152a00fb8028803ee09ae00fb8424803ee0ae200fb82ba803ee077600fb8286803ee01b200fb82af803ee032a00fb847d803ee067e00fb807d804ee065e013b8357804ee1482013b843d804ee01fe013b84f8804ee079e09e8807dc29d401f70a79007dc29ec01f70849007dc04d401f70069007dc20a401f70a95007dc013c01f70573007dc0b9c01f70571007dc15d401f703bb007dc143401f700d9007dc157c01f70195007dc23ec01f7014f007dc0cfc01f70467007dc217c01f70335007dc224401f70691007dc2a240ab500f9853c803e614ee00f9853d803e6109200f982b8803e60aea00f981dd803e6067e00f98414803e60aa600f9814f803e6055a00f980f3803e603e200f980f6803e60fba00f98198803e6066600f9807c803ee0de200fb84d7803ee067a00fb8425803ee0d220b50807cc29dc01f30a7b007cc079c01f307dd007cc24f401f3087b05a84036614ee00d9842480366029e00d984148036601f200d9819b8036601b200fb8176803ee03ce00fb80f6803ee0fba00fb8199803ee009e0a94806cc29dc01b30a79006cc03e401b30337006cc118401b30465006cc154c01b30135006cc03ec01b3032f006cc26e401b30849006cc15c401b30575006cc03640277055b009dc13cc02770259009dc053c027702cf009dc0d04027703bb009dc1434027703bd009dc2e3c0277033f009dc20a402770467009dc04c4027707dd009dc210402770069009dc01840277007d009dc2704027707ff009dc2ec40277013b00a1c050c02b7023d00adc2f3402b7057d00adc28a402b709f500adc27c402b7072900adc226402b702e700adc0b8c02b7033300adc0cc402b70779055e4050e14f20143853b8050e00d2014382b88050e0aea014381dd8050e029e014384298050e0afa014385398050e1452014385b08050e13ca014384fa8050e13e2014381888050e05c6014383cb8050e040e0914809dc29dc02770a79009dc212402770571009dc15d4027700d9009dc156c0277014f009dc04c4027700f9009dc04d4027707dd009dc01a40277007d009dc1ffc0277033f009dc0eec02770461009dc119402770553009dc03ec0277032f009dc26e402770841009dc0184027709c1009dc0cdc027704f3009dc0964027702cf009dc0d040277050d009dc0ef402770b8f009dc20a40277023f009dc090c02770853009dc15f402770a29009dc27d4027709f1009dc1ca402770899009dc0b9c027702e3009dc0ccc02770331009dc1de41579) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x143807d8050e0afa014384798050e0aa6014384418050e077e014382c18050e067e0143809d8050e0306014384f18050e13ca0143835a8050e082e0143831f8050e084a014382888050e1172014383fd8050e066a014385848050e121e0ae2809dc29e402770a7b009dc065402770461009dc119402770631009dc18b4027700ed009dc2234106d00fb853b803ee0fba00fb84be803ee058600fb827b803ee052600fb8496803ee0ba200fb8303803ee161200fb8066803ee110a00fb8247803ee043e05cc8066c29dc019b07dd0066c25f4019b04f70066c0b0c019b02930066c181c019b092d0066c1b44019b0bcf02e6401f614f2007d853b801f614f6007d8021801f60fba007d84be801f608ce) (ReplayFast.packedGroup 2 0x50e14f60143853b8050e14f2014384248050e0ae2014382ba8050e0776014382338050e0086014383ee8050e00de0143819e8050e0a1a0143806c8050e0abe0143809a8050e11f6014381a08050e077a014385c78050e029e014380ca8050e01f20143803e8050e05b2))))
def a9 : List (Nat × Nat) := [(33,0xb504801b805e010), (45,0x76b31195501820af04202000dc06102a008003e00e), (62,0xb504801b802000e), (86,0x31183901c00cf060827c11c084), (102,0x3fc1ac0c104f823810802e), (108,0xe105a82400dc010), (124,0xc105882401080800370184040010), (125,0x7f830416009f047021008202e), (157,0x57f0b002d413e06102f016c082020), (161,0x16a09f04801b80b6010)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b807b8006e0ada001b82b38006e02b6001b83968006e05c2001b84088006e052a001b85718006e05c6001b81758006e05f6001b81778006e0ac2001b800d80086169a00218434800860386002182918008611a20021845d827ea00370831000dc020c00370b79000dc0f2400370027000dc00840037001b004fc251c013f0a23004fc1e04013f03d5004fc03c4013f009f05904056e14ee015b81708056e0592015b81668056e048e015b82bc8056e0ac2015b85c38056e1712015b85f38056e03f6015b85968056e0306015b80a18056e0702015b803b80e1a02870a7900a1c29ec028708bf00a1c18c40287062d00a1c039c10c1007d853b801f614f6007d853c801f608ce007d80fa801f601ee007d8170801f600de007d84c4801f60ae2007d82ba801f60776007d8286801f60dc2007d82af801f60b06007d85d3801f600fa014381648050e059a014382bc8050e0ac2014381238050e12f6014385f38050e0e2e014380c182cb201ef0a77007bc204401ef0295007bc272401ef0ae3007bc096c01ef07f9007bc17fc01ef0457007bc111c0fe9007d853b801f614ea007d82b8801f60aea007d81dd801f60a1a007d82af801f608ce007d8037801f612fa007d80fa801f60e5a007d803e803de011600f78018803de006a00f7801c803de105607b68045c29e401170a770045c29d401170a7b0045c25f4011701f50045c1cb4011705750045c0eec011704670045c01bc0117050d0045c157c01170ba70045c096c011708110045c0a5401170bf90045c2624011703190045c18c4011700f70045c081c011500f7853b803de14f600f7853c803de0aea00f781dd803de0a1a00f782af803de0c5a00f7817f803de0e4a00f78318803de092200f7812d803de08ce00f78408803de0ce200f783e5803de13ae00f782ac803de12aa00f7847e803de0052082a8045c29dc01170a790045c15d4011703bb0045c119c0117006f0045c14340117055f0045c2e9c0117025b0045c2044011702950045c2fe4011704930045c1244011701f50045c272401170ae30045c262401170b4d0045c198c011708690045c070c011705910045c208c0117008b007bc200c01ef0577007bc03cc1181007d853c801f614ee007d82b8801f60aea007d81dd801f608ce007d8037801f60a1a007d82af801f6174e007d812d801f61022007d814a801f617f2007d84c4801f603ea007d80c1801f613c6007d84f2801f601f2007d807b801f6135a007d803e8050e0aae014380b48050e10d20572807cc222c01f30207007cc158401f3014b02ab403de14f200f7853b803de0ae200f782ba803de077600f78233803de00de00f78286803de0abe00f785d3803de131200f780c1803de13ca00f78188803de02de00f7812d803de102200f7814a803de17f200f7807b803e60aae00f980a5803e6075a00f9813c803e6056a05bc807bc29d401ef0a77007bc29e401ef097d007bc07d401ef072d007bc096c01ef0467007bc204401ef0295007bc2fe401ef0493007bc124401ef09c9007bc2b8c01ef0989007bc2d3401ef0663007bc21a401ef01c3007bc164401ef0375007bc208c01ef008b007bc2ab401ef08030460401f60ae2007d82ba801f60776007d84be801f608c2007d84d6801f60dba007d8351801f60aae007d8103801f60cc6007d82c982dca00870a770021c29ec00870a790021c119c008704610021c1194008708490021c0cfc008703410021c15c40087014f0021c160c008705750021c0eec0087050d0021c0ef400870b8f0021c04d4008700d90021c157c008708fb0021c0654008700f90021c010c00fb07dd003ec25f400fb007d007bc0b6401ef00f700a1c0cbc0287087300a1c16bc028706af00a1c0a540287014300adc060c02b7016d00adc15f402b7097b00adc279402b7015b00b8c1b7402e306a300b8c22fc02e3015100b8c0d0c02e3055700b8c222c02e3066300b8c164c16e5016d853b805b614f2016d81618262a02b70a7500adc29dc02b706cf00adc25f402b7014f00adc119402b709e300adc28b402b7031500adc05a402b7057900adc15cc02b706f900adc1f5c02b7051f00adc11cc02b706c903004050e14f20143853b8050e14f6014384248050e0ae2014382ba8050e0776014382868050e01b2014382af8050e067e0143807b8050e065e014383578050e00fa014384398050e05b2014380218050e0fba014384be8050e026a014380ca8050e11f6014381a08050e077a014385c78050e029e014382a98050e08c2014382328050e0e46014383c98050e0c5a014383ec8050e0afa014385178050e02e6014380a18056e082a015b80768056e13ce015b81f6820da02870a7b00a1c29e402870a7700a1c010c028707dd00a1c01f4028700f700a1c21cc0287029500a1c119c0287084900a1c053c0287057100a1c15d4028703bb00a1c1434028700d900a1c157c0287013500a1c23ec0287019500a1c03e40287033f00a1c0cbc028706af00a1c1e4c02870bf500a1c124c0287034100a1c0ef402870b8f00a1c0b640287097d00a1c1f640287057d00a1c18b4028702ff00a1c1f44028706a300a1c2554028708bf00a1c200c02870b0b01a1403de14f200f7853d803de14ee00f7803e803de05b200f78021803de0fba00f78233803de109200f780a7803de0ae200f782ba803de077600f78286803de01b200f782af803de026a00f7847d803de032a00f7807c803de068200f781de803de171e00f782c1803de067e00f782a9803de08c200f78232803de00de00f7819e803de110600f7807d803de0afa00f78479803de12f600f780a1803de0d4600f7845f803de068600f78445803de029a00f780c1803de0c6200f78316803de12aa00f7817f803de111a00f7813e803de106e00f782ea803de01ee015b8159815e2029b0a7900a6c29ec029b0a7700a6c15c4029b057500a6c0eec029b050d00a6c0ef4029b03bf00a6c278c029b09e500a6c143c029b06b500a6c053402b7055700adc14441171) (ReplayFast.packedGroup 3 0x9bb0013c25bc004f05b30013c08740d81001b853a8006e14f2001b853b8006e0086001b80fa8006e0262001b82af8006e0632001b82338006e1022001b812d8006e052a001b85fc8006e15c6001b84c48006e01ee001b803e8006e0ada001b82b38006e00de001b83758006e126e001b80ad8006e12fa001b83968006e0486001b81208006e0042001b82b08006e0036002784f28009e145a002780a48288a00430a770010c09e4004302b50010c0abc004305bd0010c1264004306fd0010c08140bf1001b853a8006e14ee001b853c8006e0086001b80fa8006e0262001b82338006e00de001b803e8006e0dd6001b849b8006e0abe001b80b98006e1346001b80bd8006e062e001b84be8006e1312))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b814a8006e17f2001b85718006e12fa001b83968006e0486001b81208006e0042001b82b08006e05c2001b80458006e0286001a8013c29d4004f0a770013c119c004f01f50013c03dc004f097d0013c1cb4004f02410013c090c004f025b0013c2044004f02950013c2fe4004f04930013c2724004f08870013c22f4004f02830013c0adc004f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1b80fa8006e0262001b84c48006e08ce001b807b8006e00fa001b82b68006e0ace001b80378006e0dd6001b849b8006e02b6001b80138006e0af2001b84088006e04b6) (ReplayFast.packedGroup 0 0x6e14ea001b853c8006e14ee001b80218006e0632))))))
def a10 : List (Nat × Nat) := [(13,0x76b0b0033c1820b505781fc0dc010), (16,0x10007f03e41dc0e5068033c1780b805a82c014e08e), (19,0x10007f03f41c00cf06082d415e091), (33,0x5a82400dc010), (62,0xed6623070033c1820b505782440fe06e), (123,0x19e0b00578280122084), (124,0x1dacc460c105c82d40fe077), (161,0x17482c00b504001fc0fa07903701840bc020), (166,0x74231185f829c0c105802bc11c08404001fc0dc05e02b815009e041), (173,0x1dacba4101070030416a0a104001fc0dc05e), (182,0xff067830415e084)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16100b7c16cc02df050500b7c0adc02df061f00b7c1ffc02df030901574058614ee016182338058608ca0161814380586050601618362805860d9a0bb080afc29d402bf0a7700afc29e402bf06f900afc119c02bf05b100afc16ec02bf050500afc11f402bf02b700afc11fc02bf029700afc0a8402bf028100afc187c02bf07f300afc044c02bf011100afc1c1c02bf036300afc0dec02bf01c902f94039e14f600e7835d8039e0c6200e783168039e01ce00f480abc29d402af0a7900abc29ec02af0a7700abc01a402af06f900abc0b2402af046700abc060c02af063100abc18b402af030100abc038c02af00e700abc055c02bf05bb00afc12fc02bf02b700afc1ffc02bf0bb100afc0abc02bf096f00afc122402bf04d300afc2cd402bf04a100afc2d8402bf080300afc151c0aa10157853b8055e02f6015781868055e050e015781448055e1746015783888055e02ae015f84fd8057e07f20a60807ac29dc01eb0301007ac0c5401eb0435007ac104c01eb05bb007ac163401eb06a3007ac0a1c01eb00f500afc0eec10690143853a8050e14f60143853c8050e14ee0143837c8050e0592014384458050e01e2014380c18050e0c62014383168050e06020143817f8222201e30a750078c29dc01e30a790078c0acc01e306f90078c0b2401e309e30078c279401e303150078c0c4401e305b30078c0a8416290065853a8019614ee0065853c8019600d2006580c6801960df2006581648019605de00658233801960abe0065850a801960762006581ab801960a1a006581df801960b06006581dd801960aea006582b8801960f0600658455801960aa20065829a8019616c2006584d18019613c6006584f28019600ca00f1818a803c614d200f18188803c6176200f1801c803c60ac200f18159803c6162a00f18150816ca0073050d001cc0eec00730575001cc052c00730149001cc20c400730a23001cc2bdc0073016903b84009e14f20027853b8009e08ce002784088009e1502002783ee8009e03ea0027818c8009e05de002780c38009e0072002781668009e0ac2002780788009e0ada002783c18009e0fc2002783758009e1156002782b38009e0aa2002780ad8009e004e014384538050e0286015f80348057e16c208a88078c15c401e305750078c0eec01e3050d0078c157c01e300f100afc2e1c02bf0b8900afc2f9c02bf01fb00afc155c02bf007702b9403c614f600f1853c803c60dc200f182c1803c600d200f1801a803c613aa00f184bd803c6117e00f181ff803c6098600f181aa803c60e2e00f182a8803c60eda00f1807f803c613d200f1851a827aa00730a77001cc29e400730a7b001cc061c0073025b001cc119c00730811001cc07d400730319001cc022c00730069001cc03c400730567001cc15b400730571001cc15d4007303bb001cc14340073055f001cc00d4007309d5001cc057c007300ff001cc060c007309e3001cc279400730315001cc058400730311001cc058c00730573001cc00e402df00f900b7c027c02df055700b7c054402df06a300b7c0d5402df076d00b7c1e5402df09f500b7c0f7c13d5009f81108027e045e009f84ec8027e0b52009f81718027e05ce09f2801cc29e400730187001cc279400730311001cc027c00730561001cc07dc165900358018800d6006a0039801c805be105607b680afc29ec02bf0a7900afc29dc02bf06bb00afc15d402bf03bb00afc096c02bf07b300afc18c402bf055900afc03cc02bf09d702bb403c614ee00f1853c803c6063200f180fa803c6011600f18034803c6030e00f18373803c608c200f18232803c6107600f18417803c6095200f182a8803c60a6a00f18276803c6010600f185b0803c613c600f1818a803c602c600f180788057e040e015f80808057e0442015f81178057e03ee015f843e8057e05ba06008080c29ec020307710080c0e1c020305750080c28bc077500f1853d803c614f200f1853b803c6030e00f18373803c6105e00f18230803c608ca00f1841d803c6063200f180fa803c6011600f18276803c6095200f182a8803c600d200f185b0803c613ca00f18188803c613c600f180b1803c6145a00f18041803c60dfe00f1812d803c608ce00f18408803c605de00f18596803c60ac200f18445803c6013e00f18080803c601e2015f82b98057e0ee2015f84bc80e1a01e30a790078c29dc01e304670078c204401e3025b0078c057c01e300690078c2d8401e309e30078c0c5401e302210078c180401e3023f00784057e08ce015f82328057e169e081a8080c29e402030a770080c222c020302990080c1ffc020302b502de403c614ee00f1853c803c608ce00f18408803c603ea00f1812d803c60bfe00f182ed803c600d200f185b0803c613c600f1818a803c60a6a00f18177803c608ca00f184e9803c6169e00f182da803c605ce00f1822b803c613ea00f1833f803c60fea00f182a6803c6145200f180cc803c6096a00f181dd803c6106600f184aa803c60d8e00f182b882ff2013f0a77004fc29e4013f088b004fc11e4013f06fb004fc16f4013f05bf004fc120c013f0299004fc12040bd9008b853a8022e170e008b85c48022e17ce008b83968022e03f60adc8041c29e4010701010041c03fc010704a90041c1544010705350041c1184010704650041c01a4010704ed0041c27a401070a3504f54009e14f2002780c18009e02020027807f8009e0a6a002781778009e16da002785968009e1156002785f38009e13d2002784f58009e00d20a34800dc29dc00370a75000dc29e400370043000dc096c00370467000dc2044003701f5000dc0c640037097d000dc04c400370989000dc0a540037006f000dc2fe400370ae3000dc0c1c003700f7000dc01f40037056d000dc1f84003706eb000dc159c00370937000dc056c0037072d000dc090c00370241000dc008400370561000dc009c00370579000dc006c010701830041c291c010709e30041c279401070a2d0041c057c010701490041c051c0ebd) (ReplayFast.packedGroup 3 0x15d001cc02240073015f001cc038c00730153001cc2e5c0073030d001cc10ac007305bb001cc16cc007302b7001cc1ffc00730bb1001cc0abc0073003900aac25bc02ab03bd00aac122402ab06c500aac1ef402ab04d300aac275c02ab024d00aac250402ab011f01b74022614ea0089853c8022614ee008980a380226062a008980c6802260df2008981648022608ce008982328022602aa0089804480586172e01618186805860856016182dd805860b660161815b805860ffe016185d880586055e0161801c8058612de016181de80586091201618362805860f7a0161826980586049a016184a080586023e016183f98058604ee035c80afc29d402bf0a7900afc29dc02bf06f900afc057c02c3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa770013c29e4004f04670013c2044004f0a810013c1f74004f025b0013c07d4004f03190013c0bbc004f04650013c009c00730579001cc0b24007306f9001cc022c0073018d001cc01a400730065001cc00d400730143001cc1584007308bf001cc055c007309e3001cc279400730a47001cc0c540073014b001cc051c00730583001cc039c0073) (ReplayFast.packedGroup 0 0x4f0a750013c29ec004f))))
def a11 : List (Nat × Nat) := [(13,0x3b5833c1820b505781fc0dc010), (19,0xed60e0067830416a0ae04881fc0dc05e), (26,0xb504f0184082021), (65,0x2d4058416a06e02f010405e01f), (69,0x2000fe05a82c013c040), (79,0x9703e81ec0c105d82e016e0b505901b806002f), (120,0x17e07e83e41820b504001fc0dc05e), (122,0x2000fd05e01ec0c205d02b0150068018), (128,0x17e0b0038017408003f81b8074020), (161,0x1fa0f906082d410007f03701840bc020)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95900b3c0b6402cf081300b3c0d1c02cf068900b3c0d7402cf08cd00b3c15dc02cf00c900b3c18f402cf010700b3c034c02cf00d500b3c060402cf09f500b3c10c402cf005700b3c278c02cf057300b3c15f402cf022f00b3c088c02cf02c300b3c14e402cf05a300b3c29b402cf003102af4014e00a60aaa80b0c29dc02c301f500b0c099402c3077500b0c186c02c3019d00b0c1fd402c3045302fe4057e14ee015f81038057e08c2015f80fa8057e0ae2015f82ba8057e0776015f82aa8057e1076015f82548057e0aa2015f82848057e02ba015f806a8057e13ea015f84f88057e00ae015f802c8057e05c6015f82b98057e0a9a015f858b8057e03ee015f81178057e097a061480aec29ec02bb036900aec1b8402bb058300aec1c4c02bb06ef00aec0d1c02bb08b703934055e14ee0157853c8055e14f60157816d8055e03d2015780a98055e0fee0157807b8055e0246015785988055e04ca0157830d8055e12b2015782ed8055e0bfe015781b38055e06ca015781b48055e0aaa0157828b8055e03320157841d8055e0ae2015780a78055e0fea015782548055e0aea0157816a8055e08ae015782a88055e07760157826b8055e1392015785758055e138e015781498055e0536015785788055e0192015781b58055e0cb60157834d8055e06c20157825b8055e02ce015780c08278a02470a790091c29dc024701e90091c0b6c024701530091c03dc024703630091c15640247038d0091c15c40247012300abc20c402af015700aec2e2c02bb0b8d00aec223c02bb007700aec22ac02bb077100aec057402bf01fb033d4055e14ee0157853c8055e0ab2015784188055e03d20157816d8055e02a6015783fb8055e02aa015782b88055e01ee015781c68055e12fa015781758055e02ae015f81778057e1156015f80ae8057e116e015f807d8057e11f2015f84128057e0bb6015f83308057e095a015f822a81fd202bb0a7b00aec151c02bb055100aec20cc02bb03bb00aec0e4c02bb058300aec0e3c02bb034f00aec2a6c02bb04fd00aec1c4c02bb00d305184055e14ee015780f48055e05b6015780a98055e0fee015780aa8055e0ab2015782b88055e0ada015782b38055e1076015784198055e0776015782868055e0a8e015782a88055e01ee015781c68055e071e015783e28055e02ba015781a78055e1536015780ab8057e09fa015f82738057e1702015f80cd8057e01a6015f8465828c202bb0a7700aec29e402bb02db00aec07a402bb015300aec1fdc02bb097d00aec0bac02bb08b700aec227402bb00fb047c4055e14ee015782ac8055e0ae2015782b68055e0ace0157841d8055e1066015781dd8055e0a1a015782a38055e0aa2015781c78055e0fee015780f48055e069e0157854d8055e09fa015785c08055e01a6015785188055e1546015784658055e0abe015780cb8055e129e015780cf81fd202470a750091c29dc02470a7b0091c151c024705510091c20cc024703bb0091c1564024705710091c07a4024702db0091c054c024700f70091c0e34024703630091c0e3c024707f70091c048c02af01c300abc082402af020b00abc199c02af088f00abc227c02af039700abc22ac02af0a5f01a74055614ee0155853c8055612fa0155829d8055617120155859f8055601ce0155814d82d9202a70a7700a9c14b4064d0123853b8048e14f2012380f48048e064e012381b18048e10e2012380e18048e1192012385d78048e15d6012383fa8048e053a0123822b8176a01bf0a77006fc0d7c01bf061b01bd4031e05fa00c7817f8031e01be00c780638157a01cf0b890073c11d401cf047302fb4033e14ee00cf817e8033e12fa00cf81888033e029200cf82be8033e058600cf814981b62018f0a770063c0b3c018f026700ec402fe14f600bf8286802fe0ed600bf8351802fe098600bf81aa802fe0d7600bf8356802fe116e055e805cc033c0173042904f84019614f20065853d801960dc2006582c1801960a1a006581de801960302006580bf80196097200658314801960c560065835c801960c7e006583518019608420065805c81ef2002f0a77000bc29e4002f0a7b000bc06f4002f0267000bc07d4002f05db000bc0b5c002f077f000bc0b4c002f0571000bc15d4002f03bb000bc1b84002f0583000bc1434002f03bd000bc1acc002f055b000bc0c64002f08b7000bc0b3c002f008b000bc1eb4002f07dd000bc0634002f0465000bc1ccc002f06dd000bc0c04002f0065000bc15dc002f06c3000bc031c002f0123000bc05fc002f0181000bc18a4002f063f000bc02fc002f062b000bc1e94002f04b7000bc1084002f00170073c1d9c15a500bf853d802fe14f200bf80bf802fe0c5200bf8088802fe017e00e68091c278c024709e50091c05a40247014b0091c03e4024705730091c24a40aad00e7853d8039e14f200e780bf8039e02fa00e785d18039e0d7200e783198039e023a00e7805981ef200cb0a770032c29e400cb01bd0032c099c00cb01f50032c176c00cb05750032c119c00cb0b310032c019401cf011102ac402260b2e01d88032c29dc00cb0a790032c29ec00cb03bb0032c143400cb06b30032c156c00cb01bd0032c0c6400cb01f50032c22dc00cb02cf0032c022c00cb07ad0032c1f7400cb018d0032c0c1400cb04610032c119400cb01ab0032c14bc00cb0b5b0032c26fc00cb01230032c0d2400cb04ff0032c1a7414090039853b800e614f200398021800e603ea0039818c800e608ce00398230800e610220039812d800e6003600398013800e6059e003980de800e609e60039854b800e61772003983bf800e60b82003982ed800e61762003982a8800e6052e0039814c800e6051a00398261800e60f0600398552800e6044e003984e1800e60356003980d0800e60cb6003983fa800e61796003980cc800e60892003982cb800e60dbe07c08013c119c004f08110013c2a04004f03190013c009c00730945001cc0d54007306eb001cc2bcc00730571001cc0eec0ae9) (ReplayFast.packedGroup 3 0x16780f78149a02bf0a7700afc0b6c02bf005300afc15c402bf057500afc0eec02bf026500afc057c02cf053b00b3c2e2c02cf0b8d00b3c053c02cf01fd00b3c15cc02cf054100b3c15bc02cf016700b7c07cc02df061b00b7c067402df081500b7c17f402df061500b7c1fd402df044d00b7c112c02df060b00b7c171c02df04cf00b7c11b402df079900b7c06a409cd0167853b8059e14f6016783708059e0b06016781ae8059e0ad6016780f78059e163a0167841c8059e05b2016784098059e068e016783728296202bf0a7700afc29ec02bf02db00afc014c02bf057100afc15d402bf03bb00afc1b8402bf050d00afc0ef402bf0b8f00afc099402bf01f500afc058402bf036900afc057c02cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x51700b3c154402cf01f300b3c186c02cf019d00b3c205402cf016100b3c17f402cf061500b3c2e2c02cf0b8d00b3c1fd402cf01f900b3c0b4402cf044d00b3c112c02cf06e900b3c171c02cf04cf00b3c11b402cf079900b3c06a409cd015f853b8057e04ca015f816d8057e0ae2015f82ba8057e0776015f84e38057e00a6015f80af8059e064a) (ReplayFast.packedGroup 0 0xafc29dc02bf026500afc057c02cf086500b3c1e0c02cf))))
def a12 : List (Nat × Nat) := [(11,0xed6623070835c19c0c105a82b812208e03f81e40dc054), (19,0x76b070033c1820b505702440fe06e), (28,0x1dac19e0c105a81fc0dc010), (41,0xdc06b01800bc05a010), (50,0x1ac42fe0cc03701780b805a027813409400c), (68,0x8003e01c20d60680320140098), (92,0x9701b80ce04f025811c06002f), (95,0x358858010005e02d015809e00f), (99,0x1bbc1820a004881e40b2057), (103,0xed60c105781e40ee057), (111,0x2d8140091047012006c028), (115,0xbe05a82c0140040), (145,0x1d00c805782801220800370190090028), (169,0xb00500214090010), (170,0x2c015e0a90500238108040), (171,0x1d00af050024410006e0330190090028), (174,0x1ac4aa814e05402440dc06b032013c05000e), (175,0xe806482dc14009104001b80cc06402780c005e028), (176,0x7403241820b70548280122084)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8f0088c151c022305510088c1564022305710088c0e3c02230111008bc157c022f0113008bc0d3c022f01b5008bc045c024708ab0091c28ac0247057d0091c13dc0247023902f14045e14ee0117853c8045e03e6011782ac8045e05de011784478045e108e0117854f823e202270a7b0089c00c410ed0111853b8044614f20111853d8044605f601118354804460ab2011182b8804460ada011182b3804461076011182a3804460aa201118419804460776011180f980446116e0111813380446069e0111854d804460bb6011182ff8044611d6011180cf804460336011182768294a021b0a790086c29dc021b03630086c0e4c021b05830086c07cc021b08330086c0eec021b050d0086c0ef4021b03bf0086c037c021b00930086c0554021b01090086c0a64021b07fb0086c0c1c02450109853a8042614ee0109853d804261066010981dd804260a1a010982a3804260aa2010982ac80426071e010985718042613920109849a8042617b6010981a7804260abe01098018821da01bf0a79006fc0c3c01bf0129006fc04ac01bf012f006fc1f7401bf0ae3006fc272401bf01c5006fc071c01bf07f5006fc076c0b010057853b8015e14f2005784198015e0776005782868015e077a005781df8015e06c6005780f98015e0726005782c18015e008a005780af8015e02ce005782ad8015e053a005781338015e0abe005780c88015e00ae00df80978037e0fe200df85a581f7200af0a77002bc29e400af0833002bc0eec00af050d002bc0d8c00af0167002bc099c00af055f002bc0a9c00af029d002bc0aa400af015f002bc156c00af01f3002bc015c01bf0059006fc01a401bf07dd006fc048c01bf030705a54016614f6005982a3801660aa200598419801660776005982ac801660ae2005981c7801660a76005985c480166112a005985e880166069e00598551821da00af0a77002bc29e400af0a7b002bc20cc00af03bb002bc143400af0363002bc059c00af0267002bc157c00af015f002bc156c00af038f002bc1c9c00af04d5002bc098400af02a7002bc0a7400af02a9002bc151c00af0551002bc07cc00af0057002cc0c1c00b3011d002cc2d2c00b30ba1002cc24740fb90057853b8015e14f60057853c8015e14ea005784198015e0ab6005781c98015e0776005782868015e077a005785c78015e0a8e005782a88015e06c6005780f98015e0ab2005780918015e0fba005783548015e123a005784758015e01aa005780c08015e1742005784fa8015e13e20057808b8015e138e005782138015e0092005780238015e13ca0057826b8015e01be005782be8015e07be0057842e8015e0cbe0057852680d3a008b0a7b0022c29dc008b0a790022c29d4008b03130022c0b6c008b03090022c04f4008b013f0022c04cc008b01130022c0444008b01090022c0434008b01570022c1f74008b015d0022c0c9c008b038f0022c0d8c008b05590022c20cc008b05470022c0eec008b05510022c271c008b00530022c0dbc008b015f0022c156c008b06a90022c011400af08b7002bc204c00af0727002bc059c00af06ef002bc0aa400af029d002bc035400af0181002bc217400af09f5002bc0e5c00af043104f14011614f20045853d801160d5200458419801160ab6004582a3801160aa2004581dd801160ab2004582b8801160726004582c180116071e004581a7801161536004583898011611d60045806a8011614a6004584fa8011613e2004584558011600ae0045802c80116111e0045845a80116008a04d680b3c29dc02cf01f300b3c176c02cf05ff00b3c068402cf019703fa4057e14ee015f80f98057e1022015f812d8057e0966015f82ed8057e034207f480aec29dc02bb015700aec1f7402bb02db00aec099402bb015d00afc057c02cf052700b3c07cc0645015f816d8057e02fa015f84e38057e00a6015f80b88057e02ce015e80bec29dc02fb03bb00bec209c02fb057500bec204402fb057100bec186c0a2d0167853b8059e04ca016780b3805f61022017d81b3805f606e6017d80ce805f602c2017d82fe805f60c2a017d85c5805f6171a017d80d3805f60fea017d80fc805f609ce017d8225805f60422066880b3c29dc02cf026500b3c186c02cf05db00b3c17fc02cf035d00b3c066402cf01a103fa4057e14ee015f81328057e05b6015f80b38057e02de015f82b88057e06ce015f82ba8057e1022015f81dd8057e0bb6015f82ff8057e138e015f80cc8057e00a6015f83fa8057e0342035c80aec055c02bb07dd00aec0b6c02bb015f00aec059c02bb057100aec15d402bb03bb00aec271c02bb005300aec05c402bb015300ae405c614ee017180f7805c603e6035c80aec059c02bb057100aec15d402bb03bb00aec155c02bb016f00aec155402bb083b00aec057402e3055100b8c158c02e304a900b8c20e402e3017100bec15ac02fb0b8b00bec2e3402fb007502b7405760a12015d80ae805f601aa017d84fa805f613e2017d802c805f6008a04d680b8c29dc02e30a7b00b8c15c402e302db00b8c014c02e3035d00b8c099402e308cd00b8c15dc02e300c900b8c155402e3083b00b8c0da402e3057500b8c0eec02e306e100b8c143402e303bd00b8c2e3c02e307a900b8c0b6402e3081300b8c0d1c02e3068900b8c18f402e3010700b8c034c02e300d500b8c060402e309f500b8c27c402e3043100b8c015c02e3005900b8c011402e309e300b8c15cc02e304d700b8c15f402e3022300b8c154402e302c300b8c08cc02e3053900b8c168c02e3053d0536405be14ee016f8132805be0c36016f80ce805be102a016f830a805be0fea016f8226805be0896016f8305805be0b8e016f8267805be08da016f823d805be0f32016f85e48167a02cf0a7700b3c099402cf086500b3c1e0c02cf051700b3c154402cf01f300b3c186c02cf019d00b3c205402cf061500b3c1fd402cf02d100b3c113402cf044b00b3c1ba402cf05c700b3c133c02cf046d00b3c11ec02cf079900b3c2f240b3d) (ReplayFast.packedGroup 4 0x9f0a770027c29e4009f03630027c07cc009f08330027c0eec009f050d0027c0e4c009f03bd0027c2e3c009f01110027c151c009f05510027c1564009f05710027c0e3c009f00450027c0b6c009f00570027c21b4009f00510027c0e34009f025b0027c03dc009f04b30027c2144009f05db0027c1f74009f07f50027c0bbc009f04590027c068c009f00670027c22ac009f038b0027c0494009f010d0027c2aac009f004f002cc0e0c00b30a7d002cc0d3c00b30535002c40436061e010d86018043609d6060e802cc29ec00b30b99002cc2e5c00b30ba3002cc2e7c00b30a13002cc29b400b3057d002cc2a5c15390051853b8014614f2005184198014607760051828680146077a005181df801460a8e005182a88014606c6005180f9801460726005182c18014605b60051806f80146021a005183ee8014600ce0051855580146009e005180288016607060059802c8153202230a790088c0c6c02230ab10088c0624022301930088c2cfc022308950088c15f40223059905c44016614f20059853b801660726005982c18016603e6005984198016607760059828680166077a005981df8016601be0059808880166170e005985c48016603f60059839b801660552005981338016600b2055e8088c29dc02230a7b0088c0bec022306a90088c0e4c022305830088c07cc022308330088c0eec0223050d0088c0ef4022303bf0088c037c0223))
def a13 : List (Nat × Nat) := [(34,0x5002440f2069), (39,0x64028012208e04201e4090028), (111,0x3a11c5c1600a904702100de04f), (132,0x3b81900b0057824411c080037013c090041), (134,0xd0067832811c06f), (136,0x3b59bbc1600a90500210102079), (137,0x6b12aa02000dc06102a013c08201f), (175,0x19e0ad0548280122084), (179,0x34015a0a9050024411c084), (183,0xf8074032416c0b00548280122084), (184,0x588244058028)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a700aec08540f190157853b8055e0a76015780fa8055e167e015785c48055e0c22015781058055e0402015781148055e113604e6809fc29e4027f0a77009fc29ec027f0575009fc15c4027f0137009fc0504027f0b89009fc14ec027f0261009fc2474027f0181009fc2494027f09e5009fc22ac027f014b009fc15041169012b853b804ae14f2012b829d804ae03ea012b85c4804ae1026012b8099804ae0552012b844a82f4200d30a770034c29e400d3053b0034c07d400d30b890034c013c00d300690095c04ac027f0347009fc04fc02af07dd00abc25f402af093300abc0a6c112d013f853b804fe14f2013f8409804fe116e013f828b804fe0ae2013f81b4804fe03ea013f8027804fe05d6013f83c4804fe1542013f857d804fe06ce013f81b5804fe1226013f809e804fe035605da8095c29e402570a7b0095c29dc025701370095c05040257053b0095c07d4025700570095c04a40257057d0095c1f74025700670095c04ac027f013f00abc0b6402af081300abc204402af035300abc0d2402af06eb00abc1a6c02af06f700abc060402af0b5b00abc279402af057900abc052c02af02c900abc08ac02af061102ab404fe14f2013f853b804fe0a76013f80fa804fe00ae013f8094804fe0fba013f8033804fe0256013f85c4804fe0266013f8154804fe04c2013f812d804fe112a013f85e8804fe06a6013f8375804fe0ae2013f8133804f614ee013d853c804f614f6013d8286804f6026e013d80a0804f60abe013d8579804f601c6013d8483804f6123a013d84f2804f6020e013d80a4804f60e22062e8099c29dc0267053b0099c07d402670b890099c2e1c026707370099c059c02670be70099c07ec0267086d0099c0db40267007702b9404ae14f2012b83f0804ae06aa012b81ba804ae116e012b8409804ae122601668034c29dc00d30a790034c143400d3053b0034c07d400d30b890034c013c00d302df0034c045c00d300690095c0da4025700570095c15f4025701290095c1f74025708a70095c019c025707bb0095c0dd4025703a10095c24ec0257012b0099c1cdc02670133009ec157c027b02cf009ec2cfc027b078b009ec08ec027b0ad5009ec08a4027b0201009ec226c09cd0133853c804ce14f60133853b804ce0a1a01338095804ce00ce013381ba804ce077a013381df804ce026e013380a0804ce0dc6013382c1804ce0a76013380fa804ce0d7601338483804ce020e013384f2804ce13c601338477804ce0fd2013382a18213202570a770095c29e4025701370095c0504025702670095c24240abd0129853b804a60a76012980fa804a60fee0154808bc29dc022f053b008bc07d4022f02d9008bc13f4022f0535008bc1f74022f00f7008bc055406cd0069853c801a614f60069853b801a605be0069809b801a602820069829d801a603ea00698027801a600d20117828b8045e0f360117808b804a60f12012983c3804a60246012981b5804a6114e012984e5804a606ce0129837b804a60302012985ad804a613ca012982bc804a6029601298164804a604560129830880d7a02470a770091c2e240247053b0091c0b0c024708950091c166416890117853c8045e14f60117853b8045e026e0117829d8045e03ea011784be8045e0fee0117807b8045e01ce011783e28045e06ce011784778045e03020117808b8048e0afa012381498048e05860b40808bc29e4022f0a77008bc29d4022f0137008bc0504022f053b008bc2d6c022f09e5008bc15e4022f014b008bc0b24022f098501af401a614ee0069829d801a603ea006980348045e0fba011783fb8055200d30a770034c29e400d30a7b0034c14ec00d301f50034c015c00d30a730034c15f400d302df0034c143400d301370034c050400d306e30034c160c00d302eb0034c019c00d308a70034c1eec00d30069008bc0b3c022f02c9008bc157c022f0579008bc25ec022f0b5b008bc241c15f90069853b801a614f20069853d801a600ae00698539801a60afa0069816f801a60a1a0069809b801a60282006985c4801a6170e0069829d801a6167e006980348045e022e0123837b8048e0302012384f28048e13c60123802c8048e0292012380a58048e0aae012383518048e03fa012380b4815ca022f0a77008bc29e4022f0b89008bc14ec022f055b008bc0dcc022f0afd008bc15d4022f055f008bc15c4022f078b008bc22ac022f0223008bc150407090069853b801a614f20069853d801a614e6006982be801a605be0069809b801a60282006985c4801a6170e0069829d801a614be006985bd801a606e6006981be801a60c22006980fe801a60456006981c2801a60af200698519801a602e60b5a802bc29dc00af0b89002bc14ec00af02c3002bc225400af0599059f4013e14f2004f853d8013e14ee004f81c98013e071e004f81b18013e0ab2004f84198013e0a8e004f80f98013e0ae2004f81dd8013e0aa2004f82868013e077a004f85c78013e0222004f80278015e05b2005784098015e0fee005784088015e069e005783ee8015e0ab6005780978015e00ae006980348045e0a76011785c38045e17120117808b8048e11560123843c8048e12ea012382be8048e10d6012382af8048614ee0121813382d8a022f0541008bc01d4022f0383008bc07f406f50057853d8015e14ee0057853c8015e1066005782ad8015e025e005781c78015e0776005783448015e0726005782868015e077a005785c78015e0a8e005782a88015e0ab2005782b88015e008a005784758015e14a6005784558015e05de005784478015e1546005782af8015e04ce005781678015e00a20057802b8045e03020117802c8045e0afa011782748045e0cf2011783428045e02420394802cc279400b309e3002cc052400b3014b002cc1a8c00b30169045a4015e14f20057853d8015e025e005782a38015e0aa2005784198015e0776005781c78015e11ce0057854c8015e115a03968028c29e400a30a7b0028c04bc00a30b9d0028c2e8411cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x13f81f2804fe07ce04c48034c29e400d30a770034c04dc00d301410034c14ec00d301f50034c2e2400d30b870034c1b8c00d30069009fc0eec027f0575009fc15c4027f07e1009fc145c027f0057009fc04a4027f057d009fc1f74027f0067009fc21b4027f015f009fc209c027f0509009fc04ac027f06eb009fc229c027f093b009fc04fc02c7015700b1c0b2402c7057900b1c05f402c701fd00b1c1dc402c7054100b1c058c030f08ab00c3c278c02ff0a7b00bfc05cc12ed017d853d805f60ae2017d83f0805f61712017d85c3805f60dc6017d8418805f6165a017d803a805f602e6017d8455825da02af0a7700abc14ec02af01f500abc2e2402af02db00abc2cfc02af015700bec2b5402fb) (ReplayFast.packedGroup 2 0x12b853c804ae0252012b80958058e00ce07dc80afc158c02bf083900afc155402bf056b00afc20ec02bf04a902b7404fe05f6013f82b1804fe1072013f8261804fe0dc6013f80bf804fe05b2013f834f804fe12fa013f80aa804fe01ce013f82aa804fe0ad6013f841d804fe0ade))))
def a14 : List (Nat × Nat) := [(39,0x32014009104201e4090028), (40,0x55404001b00d005e02780c005e00e), (43,0x1fe0b00548280108040), (44,0x35898882fc0ce06082000fe07903701780a8021), (52,0xed6554064028012208403c8100062028), (139,0x2aa028012208402000a003e00f), (144,0x8003fc1c20b00500244108040), (145,0x1fe0b00568280108040), (148,0x15e0a90500244108040), (149,0x2a414009f0488210080031), (153,0x6802a4140091047021008002c), (158,0xd6265f2aa03f81c00cc06401fc0f2054027812406202f), (159,0x2bf85fc1600a004201b80bc04f02000a004001f), (171,0x10006802d015a0a90500244108040), (174,0x3401820bc05c82c015a0a90500244108010), (175,0x2bf82a0068028), (191,0x17f03901b80bc054027808003e00e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19983208066614de0199821680666154e0199805880666138e019982af806660aba0199808d806660caa05788047c29dc011f09e50047c278c011f0b6d0047c052c011f008f00ccc15e40333055700ccc15cc033302c900ccc082c12510195853c806560aea019581dd806560a1a019581de80656077e019580228065600a20195808b8065613ca019584f180656028e0195821580656138e0195828880656023a0195808f806560a86019582bb8065602fa0564808bc29e4022f0a7b008bc05dc022f01810473401d614ee007580c8801d60a76007580fa801d61712007585c3801d60f060075828b801d6170a007582a8801d600ae00758094801d60f76007582a0801d600ea011780348045e022e01958005806560fba0195849d80656116a019582ba80656026e055a80c8c29dc03230a7900c8c14ec032301f500c8c2e2403230b8700c8c225403230be700c8c039c032301fb00c8c11dc0323047300c8c0b0c032302a900c8c0a6c032302a500c8c0b3c0323097d00c8c2b740323000b00c8c26bc032307dd00c8c2f5c0323007700c8c1e0c0323051700c8c22940323055100c8c17cc032300d500c8c1424032302e304f8401de170e007785c4801de03f6007785f3801de0aae0077803b815ca030f018900c3c20bc030f06eb00c3c159c030f016302b7404be14f6012f853b804be0a76012f80fa804be170e012f816d804be0ac6012f8341804be0dce012f80c3804be025e019182a8806460312019182b8806460a16019181a3806460aea0191802b806460252019183dd806460776019182ad806460016019181ad806460fba01918286806460a120191834d80646115a019184e8806460dee019184fa80646147e019180c0806460abe019184f180646062a019180478273a031f083900c7c1b9c031f018900c7c20b4025f012f00c3c061c031f03e500c7c0f9c0a290189853b8062614f20189829d8062603ea018985c4806261026018985e88062605520b488097c29dc025f0a790097c29ec025f05710097c15d4025f03bb0097c1434025f05630097c1544025f06e70097c1a0c025f053b0097c07d4025f01170097c0624025f012f00c7c156c031f081100c7c2a5c031f07c500c7c157c031f036500c7c1abc031f019100c7c1484031f06a100c7c03fc160d012f853b804be0ac6012f82a8804be022e012f80c4804be0ae2012f82ba804be0776012f8286804be0dce012f829d804be03ea012f8022804be025e018f83ee8063e12fa018f80498063e0fee018f83e28063e031e019581498065605860b4080c7c29ec031f0a7900c7c0d94031f068300c7c15d4031f03bb00c7c1a24031f02df00c7c1b8c031f050d00c7c0ef4031f0b8f00c7c158c031f055100c7c002c031f057d00c7c1bdc031f0a5f00c7c2e84031f052100c7c1adc031f012500c7c157c031f0b2f01ae404be14f6012f853b804be14f2012f8341804be0ae2012f82ba804be0776012f8344804be0ac6012f82a8804be022e012f80c4804be0dc6012f8286804be077a012f85c7804be0a76012f80fa804be1712012f85c3804be0626012f80978063e11d6018f837b8063e160e018f806a8063e0302018f82af8063e13ea018f81338063e059e018f85b18063e0afa018f838e8063e13ca018f84f18063e0296018f80478063e0aae018f80fe815ca03130a7900c4c29dc03130a7b00c4c1b8c0313057100c4c15d4031303bb00c4c1434031303bd00c4c2e3c0313056300c4c1544031306e700c4c1a0c0313053b00c4c07d40313005700c4c04a4031307bb00c4c04440313000b00c4c15f403130a7300c4c1f740313055b00c4c23ac0313014100c4c1bdc03130b0700c4c06040313055f00c4c2db4031309e500c4c099c031302cf00c4c15e40313014b00c4c2cfc03130a5700c4c082c0aad0187853b8061e14f2018782b18061e0aa2018783738061e0d060187829d8061e03ea018785c48061e170e0187828b8061e11560187802b8061e0252018783dd8061e0016018783ee8061e030e0189837580626022e0189849d8062616c2018980a080626104e018981d5806260312018f84f18063e16f6018f85148063e06fa018f84fa8063e03fa018f804780e12030f0a7700c3c29e4030f053b00c3c07d4030f0b8900c3c204c030f0bd100c3c0aa4108d014182848050600160141849d804de14f20137853d804de11d60a528033c29e400cf0a770033c29ec00cf053b0033c07d400cf06e30033c013c00cf01370033c019c02830b8f00a0c0ef40283050d00a0c0eec0283057500a0c15c40283078300a0c145c0283055100a0c015c0283012900a0c04ac028308a700a0c1bac028307bb00a0c045c0283093b00a0c209c0283091b00a0c034c0283006900a0c22ac02830b8500a0c20e4143d006985c4801a6170e006982a0801a600ea006983b8801a603fa08308033c29e400cf0a770033c14ec00cf01f50033c01a400cf05510033c130c00cf05630033c1e0c00cf08390033c15c400cf05750033c058c00cf015f0033c04a400cf07dd0033c019c0283005700a0c04ac028308a700a0c15f4028306f100a0c15bc0283056500a0c0504030f07bb02ad40506025601418094805060ae2014182ba8050605f60141834f8050611ba0141853c8050614ee0141817d805060a76014180fa8050600ae014180958050602520141845380506026e014180a08061e1712018780c38063e0aae018f82a58063e0296018f81118063e13ca018f80c08063e1702018f81308063e0356018f80be8063e16ce054280c3c29e4030f0a7700c3c14ec030f01f500c3c015c030f012b00c3c04a4030f08a700c3c15c4030f057500c3c0eec030f013700c3c0504030f0b8900c3c2e1c030f020b00c3c07f4030f070300c3c15cc030f020100c3c1e44030f054300c3c05f4030f0b8100c3c0604030f09e500c3c278c030f014900c3c05a40d45017d853b805f604c2017d842681f1202c70b8900b1c2e1c02c7054100b1c01d402c7057300b1c07f40aad) (ReplayFast.packedGroup 3 0x8f80be821b200eb0a79003ac29ec00eb042d003ac24ec00eb000b003ac0b7c00eb03bb003ac156c00eb0a6f003ac140400eb063d003ac271c00eb03e3003ac107c00eb0765003ac25840eb10067853d8019e14f20067853b8019e009e006780228019e0a76006783718019e170e006780fa8019e0b0600678033801d6031e00758097801d60322007580c4801d6030e0075803a8023e0ae2008f80b18023e0aea008f82b78023e0776008f82b58023e0a1a008f802b8023e0252008f83dd8023e077a008f80058023e0fba008f834f8023e1276008f82ad8023e171e008f80888023e0afa008f80ca8023e0aa2008f82618023e115a008f84fa8023e011e013f80c0804fe1746013f809f806661702))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1170097c2d84025f08270097c00ac025f002d0097c1edc02530a790094c29d402530a770094c15d4025305710094c1e0c025305510094c10b40253093b0094c002c025309a90094c07d40253008f0094c271c025300490094c011c025304d70094c01541169008f853c8023e0aea008f82b88023e060e008f808e8023e023e008f82a18023e106a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4f003ac011400eb0185003ac05dc00eb0181003ac2e8c00eb09f5003ac27c400eb00750097c15d4025f05710097c15b4025f07830097c159c025f05510097c20ec025f) (ReplayFast.packedGroup 0 0x27c29e4009f093b0027c002c009f00670027c064c009f))))))
def a15 : List (Nat × Nat) := [(39,0x2fe0fe067032014009104201fc0f203001780a003e00e), (51,0x32014009104201e4080028), (52,0x1978080035), (59,0x188c16a040), (71,0x69c06402d01600a004882100da065), (139,0x15502fe05e02780c005e00e), (148,0xd6269c07f03381900b4050024410808003f81b406002f015809c04201f), (155,0x554037017809e030017808003e00e), (160,0x2aa03f819c04f01800bc04001f), (177,0x188c080035), (190,0x6683101680b00568280122084), (195,0xb4e0b4048821008001e), (196,0xb404f8244108040), (202,0x3a1197cbf45d12aa03201680b0050024410808003f81e40dc05e02780c005e00e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa750079c29dc01e70a790079c0c0401e702f50079c20cc01e704cd0079c099401e703c10079c17a401e702f90079c03cc02970ad100a5c15e4029704a700a5c1be4029702c900a5c0a840b750149853d80526134601498069805260c820149831e8052608160149820b8288a028f0a7500a3c29ec028f093b00a3c0b7c028f02e100a3c002c028f03bb00a3c156c028f050d00a3c0ef4028f0b8f00a3c15f4028f013f00a3c157c028f01bd00a3c141c028f0ab104ba404fe14f2013f853d804fe09fa013f8479804fe0316013f8320804fe0c7a013f84c6804fe01fe0a428058c29d401630a7b0058c29e401630a770058c1184016304650058c24ec016302df0058c0b84016305830058c002c016305750058c20cc016305710058c267c0163056d0058c1f84016305d70058c159c016301f50058c20ec016300b1009fc209c027f03ab009fc0e8c027f050d009fc062c027f03bd009fc25ec027f0b8f009fc022c027f0243009fc245c027f0183009fc289c027f09e5009fc0b64027f069f009fc047c027f06a3009fc1b74027f0149009fc0544027f07db009fc1584027f0831009fc0a64027f0279058f4047e14ee011f84f18047e13ca011f84138047e0a1a011f81de8047e077e011f85168047e02ca011f81d48047e01e2011f81d38047e0296011f80a38047e1062011f8288822e201630a770058c29e401630a7b0058c1184016304650058c0b7c016305d70058c07d40163056d0058c159c016307e10058c0bbc016302e10058c002c016304fd0058c02c4023f0107008fc034c023f09a3008fc238c023f0a4b008fc0ef4023f055f008fc2e3c023f057d008fc062c023f0a0b008fc18b4023f0631008fc23fc023f058b008fc0394023f0861008fc0fcc15fd00b1853d802c614f200b1853b802c609fa00b18230802c608ca00b1816f802c60bae00b18170802c6001600b1848d802c60c8200b1831e802c6077a00b182af802c60162011f85218047e171e011f807f8047e0afa011f80c58047e02b6011f83168047e0c62011f80458047e05fe011f80718047e01ca011f81808047e10c2011f81208047e0486011f82b08047e11120578808ec29ec023b0a75008ec29dc023b0a79008ec204c023b0571008ec1e0c023b0551008ec1f14023b091d008ec1f74023b0935008ec0a7416ad00d5853b8035603ea00d5816d8035600720048802ac29e400ab0a7b002ac29dc00ab02df002ac10dc00ab0b8b002ac07d400ab000b002ac1b8c00ab0a47002ac060400ab0177002ac05cc00ab06e1002ac209c00ab0949002ac24ec00ab08e7002ac23bc00ab0641002ac18f400ab07dd002ac290c00ab07f7002ac1ebc0f890049853b8012614f2004982ba801260ae200498408801261042004983e28012610da00498092820d2008f0a7b0023c29e4008f0a770023c24ec008f000b0023c0b7c008f03b70023c15f4008f03ab0023c0e5c008f0b8f0023c0ef4008f050d0023c0eec008f09490023c15d4008f05710023c1e0c008f05510023c246c008f01070023c034c008f00d50023c2e84008f09a30023c011c009307dd0024c07a4009307f70024c1f140093039f0024c0494009303770024c2064009302670024c28540093003104b84011e14ee004785c78011e077a004782868011e0776004782ba8011e0ae2004783c18011e0aa20047816f8011e1292004780058011e0282004784fa8011e13e2004784558011e085a004784478011e03ea004780478011e0236004780248011e008e0055826b8015600aa08b4808dc2fbc02370a1b008dc2e4c0237049505c84013e14f6004f853c8013e14ee004f849d8013e0016004f80338013e0326004f80228013e0626004f816d8013e009e011b84f28046e13c6011b80a48046e0296011b80a38046e023a011b85558046e13ea011b80b88046e01aa011b85ce8046e0856011b809f8046e0776011b82ad8046e16aa011b84e38046e115a011b85c08046e04ce011b808d8047e06d2011f81ba8047e075e011f832a8047e04e2011f80b38047e0356011f81638047e11660088808ec29ec023b0a79008ec29dc023b0067008ec064c023b000b008ec24ec023b004f008ec278c023b0315008ec2794023b0147008ec0524023b0a47008ec0114023b02e7008ec10c4023b0169008ec0eec023b055b008ec1434023b09c7008ec0ef4023b0307008ec2e3c023b0543008ec047c023b0551008ec130c023b0783008ec2db4023b0721008ec1574023b0579008ec2894023b0ba1008ec00c4023b011d00c2c157c030b0655027a4047e14f2011f853b8047e14ea011f81838047e1276011f80058047e0326011f80228047e0626011f80a08047e00a2011f80188047e061a011f808e8047e023e0185808d806160abe018580b8806160af20185813380616058e018580c28063e08ca018f82308063e0df2018f827f8063e0b66018f823f81682030b0a7700c2c29e4030b0a7500c2c0b1c030b07a700c2c1a14030b05b300c2c29c4030b057700c2c0dc4030b022b04d4405a614ee0169853c805a614ea0169849d805a6001601698033805a6032601698027805a613ca016980a3805a60296016980a4805a6008a016982ba805a60ae2016983c1805a60fc20169828b805a60aa2016980f9805a6027e016985cc805a600a201698413805a60d4601698509805a611c60169802c826a2027f0a79009fc15d4027f0571009fc15b4027f0567009fc20ec027f0783009fc1544027f07e1009fc002c027f093b009fc278c027f0a47009fc01d4027f0827009fc0504027f08ab009fc1ebc027f088f009fc023c027f08b5009fc05a40ebd012f853c804be14f6012f8280804be0c7a012f81f18135a00eb0a79003ac29ec00eb0a77003ac0c3400eb0575003ac15c400eb056d003ac159c00eb083b003ac1f8400eb09e3003ac143400eb09c7003ac1a8c00eb011d003ac047c00eb008f003ac104c00eb0835003ac21b400eb07af003ac238c00eb0083003ac1c8c00eb0a67003ac06ac134d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd30053c18b4014f06310053c27a4014f09eb0053c0fb4014f03f303db401e614f60079853c801e609fa00798177801e61156007983f0801e612a2007981dd801e6141a00798505801e60ada007982b3801e6077e00798320801e60c7a00798521801e601fe00798053801e602e600798316801e60c62007984f2801e613c600798219801e6084a00798217801e60b06007985c7801e60b0e007982c4801e60b0a00798288801e600f2014b80798052e0086014b84c78052e1412014b802081f7200f30b8b003cc2e3400f30b1b003cc07e400f309f9003cc01e409f500f384f1803ce085e00f3818a803ce05fe00f384f2803ce01e6014b80718052e01ca014b82b08052e10c2014b8078815e201e7) (ReplayFast.packedGroup 2 0x29e14f600a783168029e0efa00a781f68029e017e00a7820a8279a00f303f3003cc03b400f309e7003cc10240d450031803c800c60ae20031803b800c60aea003180188029e027e03ba803cc29ec00f302ef003cc13f400f3056d003cc22ac00f30567003cc20ec00f300790053c041c014f))))
def a16 : List (Nat × Nat) := [(24,0x1c0caa80ce05a82000fe06e030817809e01f), (35,0x7f03381900a0048821010007e034010406001f), (36,0x34e033c1680b0050024410806d), (39,0xfe067032014009104201fc0f203001780a003e00e), (42,0x16a0aa80fe067032014009104201cc06001f), (58,0x6b134e05f81900b0050024410808003f81b80da06a03301780ac04101800bc03e00e), (60,0xd6211e03081780ba05902a008003e01d), (83,0x358858023c08003081780ba04f010007c03200f), (88,0x1a70aa80fe067032016a0a104882100e401f), (106,0xed669c067830414009104201fc0dc06d), (121,0x76b34e17482fc14a0a303901820b504882000fe06e03081780ba05a02c8158096047), (141,0x76a03901a80cc064), (142,0x32f05381900b4058028013e09104201b80bc04f), (143,0x74232f05f819c0c105a82c015e08e04202000fe06e02f016c09c01f), (151,0x5540a701b80bc04f02480ac03e00e), (159,0x6b12aa01fc0dc06102f013c04001f), (163,0x69d2aa03f819c0a104882100e401f), (164,0xddc62205a81ec0ee06e02f013c03e00e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x18d001bc0c64006f000b001bc15d4006f0559001bc15dc006f055b001bc2374006f0033001bc1544006f04c3001bc25340de10033853c800ce14f60033829d800ce0302003380bd800ce09fa00338416800ce069200338092800ce00d6003385d1800ce176e00338085800ce021e0033808a800ce0ade003384e3800ce0ad600338064800ce032e0033825b8153a00270a770009c10f40027043f0009c1f9c0027031f0009c07a40bc90011853c8004614ee0011801d8004600660011801b800460abe001184c1800460fba0011826f80046002200138009803060aa200c1826181d8201670b8b0059c0ff4016703fb04fb401c614ee0071853c801c614f600718180801c611e600718096801c614720071807e801c605b60071826b801c60aa200718286801c6077a00718370801c6171e007182c1801c60d9e00718075801c6082600718208801c601d200718076801c60af2007184f1801c60c7e007180c1801c60c5a00718083801c612f600718038802ce0ff600b3807f802ce027609228038c29e400e302ff0038c0bd400e304d70038c154400e304f50038c1d8c00e305710038c143400e303bd0038c0efc00e306e10038c160c00e3013f0038c156400e300b30038c039400e300c10038c030c00e305110038c1d8400e301190038c01c402c50119853d8046614f2011985d1804660c4a0119808c817c2027f0a77009fc09740e150107853c8041e0a76010785d48041e00e2010783b08041e07e209fe807fc29ec01ff0a79007fc29dc01ff04d7007fc154401ff0529007fc1fec01ff0b1f007fc155c01ff0b37007fc2b8c01ff0b4b007fc2c2401ff04f5007fc0a1c01ff0305007fc0b6c01ff097d007fc15c401ff0319007fc1b8401ff0583007fc25ec01ff04e5007fc248c01ff08f5007fc244401ff048b007fc156401ff04ad007fc097401ff045b007fc2b5c01ff05df007fc16ec01ff046f0576402fe14f200bf853b802fe14f600bf82b8802fe0aea00bf81dd802fe11e600bf8182802fe05f600bf809f802fe0aa200bf8261802fe0a5200bf83e1802fe05b200bf800c802fe002a00bf834f802fe108600bf80f4802fe01a600bf805f81c8a01a70a7b0069c29dc01a70a750069c15c401a705750069c0eec01a7050d0069c0ef401a703bf0069c1b8401a705830069c0c6401a700ff0069c060c01a709e50069c278c01a706b50069c034c020f06cf0083c105c020f041b0083c0bf4020f063f0083c279c020f04250083c1444020f07fb0083c2c7c020f0ae30083c2724020f05570083c242c12b500d3853b8034e0ae200d382ba8034e077600d383518034e0eb600d380a88034e060e00d382ab8034e0ff60b1e805fc29dc017f0a7b005fc0bec017f0843005fc1a7c017f01e9005fc0054017f0019005fc0b64017f0575005fc0eec017f013f005fc1544017f0529005fc130c017f0a39005fc0c14017f0a2f005fc18b4017f0173005fc01e4017f00a7005fc1d84017f0ba9005fc13840f91) (ReplayFast.packedGroup 4 0x55b000cc157c00330575000cc099c0033077f000cc23a400330571000cc2024003302d3000cc002c003308ab000cc0bbc00330069000cc2d64003307c5000cc2c74003300a1000cc028c0033038d000cc1a6400330373000cc1ee400330517000cc065c0033019b000cc1fd40033019f02734005614ee0015834f800560126001581708005605b2001583c180056154e001582af8005604ce001583bf80056059e001584748005610120015800580056002a0019803b80302002b0a77000ac29e4002b02d3000ac0b84002b069f000ac2024002b0545000ac0054003300190015c1dbc005702d90015c0284005700a30015c00b40057002b0061c14f4018707610061c20ec018702ef0061c2d64018707c50061c2c74018705470061c1a64018705690061c1ee4018705550061c065c0187019b0061c1fd40187019f04024030612fa00c185d9803060bea00c182378030608d604e68019c0bbc0067014f04554004e14ee001381338004e05b20013816d8004e0026003384a9800ce006e00338035800ce03d2003384ac800ce0f8a00338019817fa00d70a770035c1f7400d7069f04e6400de14ee003780f782c7200670a790019c15dc006705590019c15d4006709530019c23740067055b0019c0eec0067053b0019c0634006703190019c002c006700370019c00cc00d702d70035c154400d7094b0035c1a7c0de1003b82b8800ee111e08aa801bc29e4006f0a75001bc29ec006f0949001bc14ec006f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x56f0016c00b4007b0349001ec0744007b01a7001ec2d2c007b01df001ec0774007b034d001ec139c007b05ad001ec0924007b0073001ec1414007b0219001ec2804007b0561001ec0564007b00e3030f400b614f2002d8092800b6007a002d8321800b600c606228015c29dc00570a790015c1bac005705710015c1f14005705770015c2564005705590015c2024005705ff0015c2c74005702d70015c0b4c005703490015c0494005700190015c0d1c0057003d0015c04540057064b0015c018c0c41001980cb800660336001983fa80066033e04e6800ac29dc002b0a79000ac2524002b050d000ac21cc002b02e1000ac0b64002b069f000ac024c002b0015000cc1544003304fd000cc2bf40033) (ReplayFast.packedGroup 1 0x5b00a10016c1a54005b034f0016c0d44005b0b030016c0d2c005b082f0016c0454005b03db0016c159c005b))))
def a17 : List (Nat × Nat) := [(8,0x6ef060827c10804101a008402200f), (9,0xcbe17f07083001680a004f02440fe00f), (10,0x67030416009e042008403e00f), (12,0x1680a90488234112084), (21,0x3401820b405802bc14009e048823810803c01c00d406001e), (22,0xed610007883b81d80e806603201880c105f02d81680b005782ac14009e048823811a08404001c40c204101e00c005c02a014809804201e008003c018006), (25,0x30016a021), (27,0x1a00b4056828012208e), (29,0x1978180021), (53,0x1c20ce05a02b813c00f), (56,0xd6262305802bc13e08e04001fc0c205e02e816c0a804f0100044014006), (89,0x140060020006a030), (95,0xc460b404001fc0dc06102f013c04001f), (96,0x10005a02c015e0a00468224108040), (105,0xc461610a703801600af047021010007f03701780a804f010007c014006), (131,0x2800c004001640a802000e0044014006)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1544 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1544 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1544 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1544 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1544 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1544 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1544 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1544 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1544 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1544 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1544 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1544 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1544 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1544 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1544 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1544 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1544 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1544 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1544 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1544 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1544 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1544 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1544 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1544 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1544 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1544 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1544 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1544 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1544 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1544 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1544 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1544 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1544 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1544 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1544 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1544 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1544 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1544 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1544 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1544 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1544 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1544 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1544 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1544 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1544 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1544 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 42, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1544 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<2986) : outRef i%2≠0 → outRef i/2<1544 ∧ newAt (outRef i/2)=i := by
  by_cases he0_23 : i<1472
  · by_cases he0_11 : i<704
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
      · by_cases he5_8 : i<512
        · by_cases he5_6 : i<384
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
        · by_cases he8_9 : i<576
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
    · by_cases he11_17 : i<1088
      · by_cases he11_14 : i<896
        · by_cases he11_12 : i<768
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
      · by_cases he17_20 : i<1280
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
        · by_cases he20_21 : i<1344
          · have h := routePg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · by_cases he21_22 : i<1408
            · have h := routePg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · have h := routePg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
  · by_cases he23_35 : i<2240
    · by_cases he23_29 : i<1856
      · by_cases he23_26 : i<1664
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
    · by_cases he35_41 : i<2624
      · by_cases he35_38 : i<2432
        · by_cases he35_36 : i<2304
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
      · by_cases he41_44 : i<2816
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<2986 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<2986 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<2986 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<2986 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<2986 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<2986 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<2986 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<2986 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<2986 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<2986 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<2986 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<2986 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<2986 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<2986 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<2986 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<2986 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<2986 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<2986 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<2986 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<2986 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<2986 → wantedMask (newAt (1280+i.val))=get4 s18 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<2986 → wantedMask (newAt (1344+i.val))=get4 s18 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<2986 → wantedMask (newAt (1408+i.val))=get4 s18 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<2986 → wantedMask (newAt (1472+i.val))=get4 s18 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 8, newAt (1536+i.val)<2986 → wantedMask (newAt (1536+i.val))=get4 s18 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1544) : newAt i<2986 → wantedMask (newAt i)=get4 s18 i := by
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
