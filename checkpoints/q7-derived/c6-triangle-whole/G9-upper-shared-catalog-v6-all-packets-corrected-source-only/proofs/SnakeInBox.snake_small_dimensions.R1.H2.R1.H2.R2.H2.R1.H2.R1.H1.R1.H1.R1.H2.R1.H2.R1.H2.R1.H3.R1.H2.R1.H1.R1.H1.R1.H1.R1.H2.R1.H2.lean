import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x18dc6fc3e2072310e443c11146b110e06e610ec6ad17ac6e30f4c5e71b9c6e20ef465c0ef05bd19683bb16f039a166c3941ac86a71964363155c656194832c0c705970c885e31818f593d1814904205b73d145220c3cf4410943af018c05303e826f04f013803880b402bc0ad0104040 else 0x18c0866191086024d8645218486325449352510613212884621205ee17cc59d16887ec2440faf3ea8fa43e6cf7a3db8f603d38453210045e20f83db205c3d922fc39e1fa03a022a87e60cf87e40cf08311f88f9a3d7cf4d3d3011304400761ec8f7f3dd8f6a3d70f4a1c984ed18e06cc) else (if page < 3 then 0x3504d3634d4c283038ce33048c602d4cb523284b512b40c622b38acd2b30c572b2cb162e28b0d2fa4be52fc4ac42f98b8b2e1cb3e2cf4b3c2c64ab42ac4ab01de477f23d478023d897723dcfb93e7cf643d48fb83ec86ed1bbc8c73ee8fb73e74f703d408b019d0fb63ec0f7b3dbcf4f else (if page < 4 then 0x1e3478e1e6078f1e507903340cca3824dab3930ccd36b0e07365ccaa37e8cae3654c893604c843814e1f321cd7e3804c653598c6337e0c6437d4d6337d066137b8c2e30c4c323704d76369cbf62fe0d5e2fc8d5d3570b96364cb5b363cb583638b283580ad72b58d5b2b54d5a2b50d59 else 0x3cf8f3f3cecf3938f8e403904f0838c0e2f38ccefe3cc0e0f3838f27376c98b263c99626309932634994266c98e265499c266099a3748dd83754dd736e0ed53b48f253610d893ae8d863c88d873caccd8334cc8e3244c903ad4c4b3110eb3311cecc3ac0ed63ac8eca3a64e8e3438792))) else (if page < 7 then (if page < 6 then 0xac02aa273c9ba26a48ed22748281f5c6de1a8c5d3161c4030b3053514c0de419389e727709c526c49582524938245c90023848d022e88b221c48521fec7c11eb47401c0c6f01b486c219e064b18a05c4157c51011b43dc0f1036b0d142a3054c115030407939f8e823a0cf3d3a10f19 else 0x20808031ff87fc1f507d31f387cc1f287c81b746dc1b6c6da1b646d61b546d41b4c6a21a8469f1a7869c1a5c6951a4c68f17485cd17245c61714585161058015f857b15e857915cc57215883fe0ff43fc0fec3fa0fdc3f00fb43ec0fa43e80f883e10b182c50afc2bb0ae82b60ad42b1) else (if page < 8 then 0x31e8b5d2d5cb552d34b4b2d14b422cfcad92b44acf2b20ac62b0cab52ab8a8e2a04a7329c4ab929c8a70197c92814e43c10da87bd22b03681eec89223188af224c6540f541450ecc39c0d6035704180e4038007101440493f5cfd63f48fd127189b926a08eb23a48e722708262094824 else (if page < 9 then 0x2c74de204bce0816206c42be41a12ebcaa33850bcb38909503a18d9d3b18d9b35b0ea835a8f2c352ce943534e933c98f233c90f2131b4ea431b0ef83a8cc6b3bd8ef4351ce0637c8d4537c0def2e54b943324cc72e48ca33228b212c80c8131fcb1e316cc5a3164a8d3330a7c3218a7b else 0x26f88d309c8a981a68c9418f84481b7cb4929dc834113843d25f0b65162c3800160e3728a017f3f4c4000a44a36164c9763848a4c26742811a60fd8341cd0634149ad3b64f122904a442964a3409c0a45008486b28d479d3864af72d3858c1e0cd0c0244d182c7037f2284d193544e5e)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x31d0aaa2cdccdf2a68cc039208790d3c350047c088022c03600d09a126883c90e203893f548a83f5080a3f406e03f3c6673f3866616245d63f345d53f30fc73cf097523c88f3220c82c1f6c6a516282d639ecfc600bc0d337947da3a3466f04fc46f1dc4a2702acbd12decafc1f64cd5 else 0x2bd4d292de8e882f84b042dd464f2b90aac2ed8bd22f3409f2a70b072dfcb7c2b985b331b813438d8d572f3cd5239d4e713138bb12eccc522bf4c51346cd1c38e0e39397cedf2db8e633980f0a1d74bff3000d2d1520c9636287701da8b732dc0d2b31c882a3710e1a386cef031d4c77) else (if page < 13 then 0x2b4ce34342c7852f0c251025407c2d406c612145f9123048304906f8234448208c41250880255096c3e306b408106883461c4c71613204c7049c11701f44c527a86c51524a5e39d0bb23938ae32aecb440330b3a3a1cb09362ce7039c8c9832f0c4f314cc9b32ecaea3554d2c1d9c769 else (if page < 14 then 0x171c3002e18b1222146f6220885c086420d25148670a282b424dc86812dc4c605ec4f107501b32c2886521b084308581b51a5834013e41be114848a06409cc270008201f849e100458608a818f056ca5d0b4865e2c20cb72954a621d5c6b92cc4a9f3594bc23208bce2804abf2aac5ff else 0x97c40c19ec5f41d249ab3bf48883934e6b3664d1739a8a4232cccb52d50ca432d88c92d58ca832d0eea3bb0c9d2cd0b393b04cbf3bcce433910efc3b08eee3bc8e55214c947234888d196c4e537a8d5f098cdc237a03171a4045c10584bb106421a0a7831a20843f3105cd58385c2e7))) else (if page < 18 then (if page < 16 then 0x10741ce12e422f2cd48d72368b22133cbbd1d0468706184b82ee016c135c1c305f4d491d7086d3480e51071c4b422980803c00e2e38ace9511c0af43ab00c81a1068e1a0068512cc6361a2c6810de062e19a491b3a308a0274c75b09603f539b4479085c4061c943de34444081288260 else (if page < 17 then 0x3ab48390378b321b8444b11f8447072c2820064013002400d24c4a9224b834408501782a18a8c13347eb14103313898a8214144ae29e8a782a14a8823304c909887501d3c7481dcc99f008869120b4aa432b4e203410e03064876f0b5c88e08e083c2e40f4207a44b213404af0740456 else 0x13388b81bcc72a0a6c4b63768eae27f4ee905888862f6429f241c4d412584ba2ef037e125c40f26240ac37d84140c28c8b1e10724280017e32f49910970b760870a6506eca95278448723e032b0558649353cbca294c76409508693f203791118a0b0e3018403bcd5012a420b2b680f3)) else (if page < 19 then 0x8546b30fa86ac212ce6c13b850702347281ccc72b067821b083073f1cd07301c9c71c1c887ed1c807291cf472e08a47311cc875a123c50f0c545a42a1c73e28b47531d487210210a60275447d0674a2607b48a3084cc1105e8118129860028f4d0d38089ef025888412f44a7378c174 else (if page < 20 then 0x2920a4613a067c384c9800ab8a4a107cdca37a458e2990a1333e02d80a20dc6281c8903f2cfc9202c7dc1a98409102c40a20b8a2a28aca232748a0a27a4a042940a140b50a330fb8e2738949f83b4ca202db0a1d3ae4db63c78dd328689e8146451b3c707361cbce2c168c450113471f else 0x3f7000111247351ce46f237f871e03c473b1ce857f093c1760990737175c0eb03b04631cb472c2fb844c1cf042611286861ce00e9282419105ac44f057c4331c74b6a2a64a06)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3dd8f762ad0f760f38f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f76330c00010089e315c0c5926c872d1fd8cbb24a492613a020007a044e1e405710bdc54510301e717344b011b41e636e44ac2c604600f2c54218343791000c380ff867110101b1100c61010286ed else 0x3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd84a43dd8f762d68f763dd846a3dd8f762910f763dd8f763dd8f760fd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f760a449993dd8f760cd8f763dd8f763dd8f763dd8f763dd8b49) else (if page < 3 then 0x3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd800a3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8cd43dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8ba13dd8f76 else (if page < 4 then 0x3dd8f763dd8f763dd8f763dd8d9f3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8c623dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f76 else 0x3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f7633203cd3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f76))) else (if page < 7 then (if page < 6 then 0x3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f76 else 0x3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f76) else (if page < 8 then 0x3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f76 else (if page < 9 then 0x3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd83d93dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f76 else 0x3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f76)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f76 else 0x3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f76) else (if page < 13 then 0x3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f76 else (if page < 14 then 0x3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f76 else 0x3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f76))) else (if page < 18 then (if page < 16 then 0x3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f76 else (if page < 17 then 0x3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f76 else 0x3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f76)) else (if page < 19 then 0x3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f76 else (if page < 20 then 0x3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f76 else 0x3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f76)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x8203f01c80c70408203f01ecfc2670207f02080fff80fc06e01ffe03f01d807ff810407e01ffe04101f80de080fc06e01ffe04101f80ee080fc07601f8203f01d80dfe810407a02dfa04101e80ee080f407601d8203d01d80b7f81ec07e03b8203f01e80efd80ec06601bf603f01d80cff01d80cc037f80ec06602bf603d01d80cfd01d80cc037e80ec06602bf204101c8067c8104072029820390148067f81dc07e0378203f01c80dfb80fc06e033fc06e03300bfe037019809ff01c80dc0676603701a80cf88104062011e2031014804788104062029e203101680478810406202de204101880be5e11f968447680b404a00dec05a02b005f602f01680ae52111d405a029012e102080840231f088c101f808403fd807c03a01bae01f00b801e7807c01e0079e01f007802e7807c02200f9a02d0088036d00e804401b6804401a00b9202900c8026480a4022009a4032011004c9008802400f48044012007,0xafc0ace0a9f0a890a5a0a2c09fe09d009a209740946091808ea08bc088e08600832080407d607a8077a074d072006f206c50698066a063c060e05e005b205840557052a04fd04ce04a004720444041603e803ba03a4038e03600333030602f002c30295027f0251022401f601c8019a016c013e011100e400b60088005b002d0000) else (0xb802000e206e03601a00a0030f104081c40a3e207103480c7c40e2069028f882040e2069f103881b4063e20710368147c40e206f028f882040e206ff103881bc0d3e207103781b7881bc09e02ffe071037813f881bc0ce04fe206f035813f881b409a02dfa07103680b7881a4092029f207103480a7c81c40d2049f20710348196c214fb08536c2149b08506c212db084a6c211fb08446f815c09e01ffe06102f813f0817c0ae01fc205f02b813fe81840ba01dfa06102e8137081740b601dfa06102e816f08164092019f206102c8127081640ae019f206102c815f081640ae049e20610288047881840a2049e20510278047881840a204fe205102781269e141a7847e9e111a68446d813c09600b9e04d025802eb813c08e007ae04f024811e8212fa084b682129a0847e82111c1040810407f8204101f80870408203f018e0810407e039,0xa2c09c80999096a093b090c08dd08ae087f0850082107f207c407960768073a070c06de06b0068206540626061005fa05e405ce05b805a2058c05760548051a04ec04be049004620434040603d803aa037c034e032002f202c402960268023a0224020e01f801e201b401860158012a011400fe00e800d200bc008d005e002f0000)) else (if page < 3 then (0x7282d415a0a5e505682a414b6a0ad0548297841820a1048e0828413a091e1060828413f820a104f82477c14209f04bdd827c13608bbb04e826c1177609f04e826e7c13a09b045eb82dc12e087d705b827c12fae09f04b821edc13e097043db826412e087b704f826412f3e09904b821f44142091044e8828412208da10488234113a20a1048823e8413e091047e782bc13e08faf04f823c10f5e09f048823f3415a091046d6827412208dcd04882341175a091046822e7412208d045e482a4122089c904c822410f92091044821ea4122089043c081c40c20418103c81c4083020790388186040fa071020c081f40e20618103e81e40e30207f0388186fe161bf8506fe11fbf8446fa161be853ff81ec0b603bfe07d03d80eff81f40f605bbc85c6f2161bc8506f2129bc8447f81e40ee057f207503280d6e2161b8853ee212db884a6e2111,0xa2b09fc09cd099e096f0940091108e208b308840855082607f707c80799076a073b070c06dd06ae067f0650062105f205c3059405650536050704d804a9047a044b041c03ed03be038f03600331030202d302a4027502460230021a020401ee01d801c20194016601380122010c00f600e000ca009c006e00580042002c00160000) else (if page < 4 then (0x1820b10508107041720a1020c041820bd020e082f4142041c105e82e4083820bf0508107f41820bd04ee082f415a09dfd06082f416b820bd05a82b7f41820bd05de082f417609dc105e82ec15b820bd05d82d7ec1760b3055dd82cc15609bfb05e82ec1677a0bb059826ef41760b3055fc8304172099f906082e4153820b90548267e41820b905afc83041720b7c105c82dc133820b905b82a7041720b705afb82dc14e097f705b82cc14f6e0b3053825fdc17e0b7059dc82dc14e097f705c82dc167720b7059829efc1720b7059db82d4166033bb05b82d4167e20b10548247c41620ad048f882c415e091f106082c415fe20b105782a7c41620af056f782bc14e08fef05782ac11fde0af055829ebc1560a7047df82bc1560a7b105782ac14f5a0ab0528237ac1760af055dd82bc15608beb05782b41575e0ad055822eec15e0ad055f482a414e089bf05b82bc14fce0af053821edc15e0a7043f382dc1520a7b7054829c10fce0af054829ebc1520a7043db82bc1520a7,0xbc10b920b630b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x4041fe0f9078c041fe0fd078ff83ec1ee0efff07e83ec1d7f20f706c82e7e41ee0e905cfc83dc1ea0b9f907b83d41b3fe0f706b82dfe41ee0d705bff83e41ee0b7ff07c83dc1affe0f907b839ff41ea0e505afc83d41ca0b5fd07c83d41cb0007883b81d80e806802c3c41a20b1038c041e20b1038c041e20d1038f883a4162071f107483440e3e20ed05881c7c41da0d1038c041e20ed038f883bc162071f107783440e30107883bc0e3e20ef07481c7c41de0ed038f883bc19e0afff07883bc15fe20ef07382bfc41de0eb057fe83c41da0adfd07883b419be20ed0728337f41e20ed072f883a41920a9f907883a4153f20f10748327c41d20e5054fc83c41d20e5f1074839c153f20f1074839ff41c20dd04ef0837419a09df906c8324133f20e106c8267e41b20d704cfc83641ae0c9f10708344123e20d10648247c41c20d1064f8834419a091f1070834419be20d10668327c41c20d1067f8834419e0c9f1068833c19bae0cf064831f9419a0c9062c001820be05e02e01600a0808304142041,0xc170be70bb70b880b590b2a0afb0acc0a9d0a6e0a3f0a1009e109b209830954092508ce089f086f083f081007e107b207830753072406f506c5069606670638060905da05ab057c054d051e04ef04c0049104620433040403d503a603770348031902ea02bb028c025d022e01ff01d001a101720143011400e500b6008700300000)))) else (if page < 7 then (if page < 6 then (0xa804800a00213c09000f0043f810a07ef804281e2140e7c00850304281573810a04ec80428122e810a03ab604280dab010a02ca804280a27810a01e900428043c41820a5038810404be20b305281c4066025d982cb66032808207fc0fff607bf703bf781bfb40dbd2069e5032f081877c0bfba05dd902ceb815f440a39e04fcb025e3811f1408b7e03fbd01edd80eee40736e037b501ad880c6bc05f5602ba7013d080867c03f3a01d9b00dcb805e440231e00f8d006c5802e240130e0078083c41c20c18083e41e20c18083f41e20c18083f41f20f18083fc1e20c18083fc1e20e1,0x71006e106b20690066e065906370622060005de05bc059a057805560534051204c90480046a0454043e0429041403ff03ea03d503c003ab03960381036c03570342032d0318030302ee02d902c402af029a02850270025b02460231021c020701f201dd01c801b3019e01890174015f014a0135012000f000c00090006000300000) else (0x7003380c004efe06601f8099c00cc03001333819804e0267f03200fc048fc06401f0091c00c80300123200aa048ce0640138091980c80260123f817407e01d7e02e80f803af805d01e00757407301d7002e80c003aba02a80eb3817404e01d6602e809803ac805d0120075fc0b603f00dbf016c07c01b7c02d80f0036b603980db8016c06001b5b015406d9c0b602700db2016c04801b5d02d8074036fe05601f8059580550166402b009002cba05600e80596c0ac01b00b3f815007e0147e02a00f8028e00540180051500550146702a009c028cc0540130051900a802400a2e815003a0145b02a006c028ac05400b0051fc09e03f007bf013c07c00f7c02780f001e9e039807b8013c06000f4f015403d9c09e027007b3013c04c00f64027809001eba04f00e803d6c09e01b007ab013c02c00f54027805001efe04801f8021f809003e004380120060008660240098010c804801200217409001d0042d8120036008560240058010,0xb4b0b1c0aed0abe0a8f0a600a310a0209e009b109820953092408f508d308a408820853082407f507c6079707680746071706f506c6069706680639061705e805b9058a055b052c04fd04db04ac047d044e041f03f003c1039203630334031202e302c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 8 then (0x9d04ce582ac1179609b045d5826c1179608f045cd823c1179608d045d582341173608d045e3829c10f8e097043d3825c10f8e08f043d3823c10f2e08f043d3822410f1e089043e282169410b1a08589042c5821e2c10b0e085e6033ee06f033ed0328096e816c037dc0ae017ee057023f702f815ec815c02f640ae047b2055e605be6057b6055f406a033ba03d00edd00e8036e807403764072019b201900bf201900bcb00d802f600d005f80340171c04e007b803c00f6007e2c703e046efd886b1d6069dfe07e01f80f9fc0f803f01e3f80fc073fe07001f80c1f80e003e0183e01c00780307f01f80abfc0ce03f013bf019c07c0277c03380f004e,0x7e407cf07ad078b076907470725070306e106bf069d067b06590637061505f305d105af059a05850570055b05460531051c050804e704c604a50484046304420421040003ec03d803c403b00390036f034e032d030c02eb02cb02aa028b026d024c022d021c020401ec01d401bc018d015e013c010d00de00af008d005e002f0000) else (if page < 9 then (0x2f81700b7059029813c098044ef835c17c0b805b82ca980cc03601540a000cd982ec16bb305a82a00517804001e40d005501c7402e01600a905202223c05e010007c0340160075f028013e09a04b023b5816c09804b821ad415fc16b7c0b005782a814c08ed982ec16fd08e2e0ea07301fc0e206fe806c03401920c60627d83ac157f60eb065f683ac157ee0e7053fb839c18fd20e7053fb83a41cfca0c5052fa839418bda0e5052f6839418bea0ed072fa83a41cbd60e5e7072fb835c12fee0d7063ef835c12fee0df06bef835c18fb20d704bfb83641afbe0d906bde82d414bea0b905afa82d41676a0b3052de82d4167720b5059ee827411b7a09d046ee828413b7a0a104ed0827411b4209d04dec82e4133b2099044dc8264113b20a104cdc828413342099044ec826412f7209904bd0826412f6a085b504ece8216d413332085,0xa1209af0966091c08f908c9087f083607df0796075a073506ec06c906700627060505e305c1059f057d055b0539051704f504d304b1048f046d04580443042103ff03dd03bb0399037703550333031102ef02cd02ab0289026702450223020101df01bd019b017901570135011300f100cf00ad008b00690054003f002a00150000) else (0x1b307c02e816c078ce03f81840bf55009e011007d7f042ff038016c05f02d80daf81780bb05902a8135580a8038810406388c36604101f807ebf82e8075dc0c105d82c015e08e045f0028413c090042f002400e2051027e002d407e01fc005b00fc07601ffe0700300102071f106482c013209104702331102a0051698038018a401a00b0050024803c00f0007c83d81d00d805c5b828413e0910425a62aa04400e2050014808002200eddc6b19e040807aaa013c05e00fc461a40708284122084b802000e206e0360134092030014fa83c40ea071c461b305ac001c20d006082f816809f0426941e2071aa804f00f803ed80b405601b740381ff837c13fc20df04fef833c13ff80f507202d00e9fe0df067ff83841bf6809c04c0213041680a104f8213841820b40508213041680a10488212aa007c02200fe105a028413e084aa800a003700338198071028f082d01420910426cc1e20c1020fc03dc1cc0d605b7402c01520a605202230417c09f04d025812208bc405a029fc07c02040e20418003fc1820bb05c02d41600a09401a006002901300900110007083701ae0d00506b027812e089b5057f00e0062bf8156000f7070835c1a00a0f107282e016a0b0054829a000fd07a03b01b80bc,0xe6d0e300e010dcf0db70d6e0d250ce90caa0c850c2f0bf30bb70b880b4c0b100aba0a950a700a1909cf09930920090808e608b4086807f707c807a3073f071c06ea06bb06a30681065f063d060105df05bd058e0552051604da04a8046c0447040b03cf039f0363031a02c402a40268020401ad01630134010200ea00a0004a0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x7003641ac0c804c73035819c0c70437503381980cb0457f03801be0ce04f6402a01300890437e03801ba0cc04e7f03f01f60ea05d4fc0e405a02b01529e0d603b01780b0057023005ac20d603b01780b0057023005ac209c02e00f004001d00d00322209802c00e004001900b0022c209802c00e004001900b002252086023009802c00e004001e22086023009802c00e004001fb51d040e5d0c0e569813801cb5057f04c0062d30260031c50ddbbb8d8a0d602b6ec362e5f06601334e197f1182e8075978c477ec168034c445fbc445f905a00d2fd1744150028ba60ac0165fa2e9dfa2e882b00597e0ba3698affa40786900e1c08dda0e00306ef07001835883580ac054d3a0ce02765f06401231182d806d74c150028afc0900086c83480c0afc555aa8086042001aaa022810800aba05b02d01675fc190048e40640316cc076035fe06602b00fc011006da60a0030010003e01d80c0052020c00205a028413e0910425a62aa012402200d004f702dc1600af055023bb01b80cd0650310119f20f105b82c01520a60446cc1900ba05b0122000e106f03601a009d,0xcdf0ca30c670c2b0bef0bb30b770b3b0afe0a9a0a3609d2096e090a08a60842081d080507e007ae07890771073f0727070206ea06c506ad06880670063e060c05e705cf059d0585056d05570541050f04ea04b80493046e0449042403ff03dc03c4039203600331030c02ea02c8027f020c01f701bb016f012600dd0087004a0000) else (0x1700b00548298148088e805c02c01520a605276034019a0ca0620233b01b80d00668328189dc0de068033c18c08ee8068032418c0c40447602f01600ad05502326407201d00d8068033b0050024411c08c04463029812c08e044021f7817c0a004f826811ddc0be05802bc15408eee05f02bc1540a604754026012008904300233813c090047822810dd00d80680324188088ec06e034019a0ca0467603701a00cd0620233401600910470230111d40ba05602ac11402ae0060028413c09c04c6602b013808d0450032000f907a03a01b00b8f607703a01ce0c60537702f81600af053023bb817c0b005782a814d0007f83e81ec0ee05f4001fe0f6077037817dbc0be050027c134096de05f027c1340960476f02f814009f04b023bd817c0b805b829812dd00b805802a414c088f605f02dc1640a604b4001c20dc06c03401410007083781b00d00504001f20f607a03601710007c83d81e80e805c4001fa0fa07603701790007083781b80d80686e02f014009d04d0232000fd07d03d01d80bc8003f41f40f406e02f2000fd07d03d01d80dc8002f81700b004e81038014209e04e0260121c00c00508270130090f407603a01ca0c40527302d81500a7043009be817c0bb05902a8135f40be05e02ec1640aa8002f81780b80580102000be05e02c0140040ec05e02c015a0a40465e02c015a0aa0520233b01780b005682a8149f00b905b02d0150098ce05d02d816604eff05f82d01660aff807b83981ac0b6fe07b83981ac0b6fe07c03dc1cc0d6f806c8358190098f807003641ac098,0x11f511ac1163111a10d11088103f0ff60fac0f630f1a0ed10e880e3f0df60dad0d640d1b0cd20c890c400bf70bae0b640b1b0ad20a890a3f09f509ac0963091a08d10888083f07f507ab0761071706cd0683063a05f005a6055c051204c90480043703ee03a5035c031202c8027f023601ed01a40168012c00f000b40078003c0000)) else (if page < 13 then (0x7702f816e0b0057827c10f0007c83d81e20e106482e2000c105d82dc16a0b00507883041740b405981c40830007083401820be04f823a9c05e028013c0940460074a00d003801800a404c0088801400600110070030011a00cd058028013e091045de010007903b01a00b0038a0030010003e01c00c00413e03f010007e03a01b00ba800c004000f807803001050018008001e00e00600209601b007803001680900197c04001f40f406c02e00f2fc08003f81e80ec06e02f50018003e01e00e00600209701b807c03001780a801d2c03600f006002d01500325c06e01f00c005e0260075380dc05e028013c08c00ea701b80bc050027812801d3e03f010007e03a017007a3c05e01f008003e01a0074400a0030010004401c0088f017804001f00d005801d1e02f00f804001f00d005afc08003f81d80dc05e01f5f810007f03d01b80bc03eb002000c205e02e01400416004001840bc05802800829806c02801340940440064400a0030010004401c00c88014006002000880300116004001840b80580280083b817c0b0057829810c084bc02000f20740340160071de0b6054029c112026e405b82bc1560a70427f83d81e20ee07082fb6417c0a004f825811dfe0fd077038417c0bbd0058028012208b0446802c0140091046021ef81780bb05902341171a02d00e803801b0056502a813408e046022fa01b00d00648318189d00d8068032418c088fa07703b01d60ca0557f83e81ec0ee06f02fa000ff07d03b81bc0befa05f02f01760aa04d7e030017a0ba05a0272f81700b7059029812dec0be05c02dc164096fa05f02f01760b204d7e030017a0b40560273401600a00488238111ec0be05c02dc1640a6f405e02e016a0b20525f02f01700b00500102000be05c02c0140040,0x145313fd13a6134f12f912a2124b11f4119d114710f0109910420feb0f940f3d0ee60e8f0e380de10d8a0d330cdc0c850c2e0bd70b800b290ad20a7b0a2409cd0976091f08c80871081a07c4076d072406db06920649060005b7056e052504db04920449040003b7036e032402db02920249020001b7016e012500dc0093004a0000) else (if page < 14 then (0xd982b00fe04101f80b3589698aa808003701840a805002780c005a020008d602ac142090046d4029c142090044eb12d301e40c205d02c8152f808003f81f40d806102d80f35881680ac054ce04801c40c2051d6217f04001b80c2054028013c04000ed6208003f81b80c2054028013c07c0200076602b00fa071036e70320120071028e702b803e00fd982400740360087c0320150071034e70330120071028eee362858010006102c014009e020b001f40c205e02c014004169822005001800a40400110075a60308104043bb8d8a5a608f013c07c02000f803b771b1422208003701840bc050027808003a00ee807203601920c60447e038019c07c03881474e838019c071028f4238183900e206f032013f5884bc10006e03081500a004f010003aaa01b80bc05002780f8056027010007c01dc00ce05b01c40a2036e006701c40a2011b4c0900208086d304bc18008002f00f806002000f803b58817c0a804f00fda60a0030010007901f00ec060020b4c1100388124060020008803ba083f00f9d041f0078c105402400d005002080fc05202600880380112005802800e006e03000f806402200e0044001fc0dc06102f016c0a004d01f00ec0417c0b9055829c14009f047021810801eee074030416e0b005782a411e08401455409701b807c03b01800bc05200eb4c5540880140092030010004401d55022005001800b4040019008803bb817c0b805b82c81600af0530213641a00cc05802b01320910468043c41c80b405982a014a08403880cfc41d40e506803341920c60444001f80e106c03401980a004e4001c20de06803241680a00427f83b81d00e705b82c015e08480036417c0b805a02c0108040bc02000f20760340160082037ec075034019c0cd06202301157c0b6050027c134098047021a000f907a03a016e0b3053c001fe0ee05b82cc13e08ef106482e01600a90530267fc1e20b705802bc14c08ee105b82d013e09a0470213b81820b705802bc11c087c1058027c12208c044021fb81820bb05782b411c02e,0x1758170e1667162b15ef15961532150014c4144413b7137b133f131012d31297125b11e81191112b10f910860fec0fa30f5a0f1b0ec20e420db50d6c0d300cfe0c7e0c3f0bcc0b660b410b1c0a8509fb097108f4087708040791071e06ae063e05ce056b050704a3044003dc0378031502b2025b020401ae0158010200ac00560000) else (0x1ac4aa814e037019c0bc054028013c01d88813c01ec461b301afe03300e206d016f30206b1039ff03f01f60ef06beb106b81680a9b307f83e01dc0e606f035817c0bb8003fc1ec0ee06b02fb5c19c0cb055c001f60e106b03401410007f83c41d60de06b02fa000e106f03581a00c105a0260109ac0cb04def8358137ac09f04d822f5817609d04dfd8358137ac05bd605d826c117ac0bb04f826f741ac09bdf06e835bec1ba0d6fa06f03701ac0ca04d6b82e813809b04575035c19c0cb0456f8358197f80dd06b8330139fe0fd07d835bf01f60ea06b82ebf81f60ea06b82ebf81f80fb075035fec1ac0cbfb06f835bfc1f60eb06b7f83ec1ac0bbb002000c205e02a81432f83f0198071036eb107f02780fe072030817f4e83380fe05f02a5f010007d036017007e03b019f80083fc1fa0fb07b83b81c20be05a02ce000ff077037817c0b405982ac14fd08d625540a703940dc05e02a014009e00e8003fc1f20cf05f02d01660af8003fc1f20ee06f02f81680b39401a009204101b80c0052026008e230d980e806dac40c205f02a007f58858010007d03081500a004d024808003fac4b4c16004001e40c205e02a0140041ac4b4c16004001f40c2054028008003fac42c014e07002000dc054028013c04000eafc090027803eaa04a016e0af05382100d003801800a4023f80ce06601c40da04ece04f02400e205100f6b12d3058010006102a014009a049010007f1c16c0a8053fc03dc18e0b69601b007603001680a803a011,0x114910c910a4107f1043102f10170fdb0fa90f380eee0ebf0e750e1e0dad0d8b0d690d3a0d0b0ce90cd40ca50c760c540c320c100bc70b8b0b4f0b2d0af10ac20a860a4a0a0e09ec09ca099b096c092208e3088a084b07e707d2076206f106640600059c052b04f904ba042d03ad032d02a0026e01e10198014f00c2009300640000)))) else (if page < 18 then (if page < 16 then (0x1ac42c008003081700a002000fd5409781b80bc05002780f804001f0076b12d3058010007d030814009e0209701c40dc03e01780b405400eba050827813608ad8a0fe07003380e405fd8a0e006701fc0bf0007c83d81d0099044e5f0b003801980c804001780a0020ef06f831c17c0a004f823b4a03fd983e00f003a01b5a62aa04400a0041016808002200ed8a5a60b003f81f808003f01c80c205e028013c041f00be05e82e41680b3054028013e09d0475a60b081780a0030010007c02200eb002000c205e02a80835896a028208003081780a003e01d808003e00ecbe5a808803c41a2030014808002200e8003e41ca0d805c0296000be05e02c0132040e00660320120051fc06002f41680ac050c001fa0fa07a03701820bbaa811e02f012c08e03e010007c01d97cb5057f0b0033010006102f014009a020cbe0e006601740ada00b0050024811806002000880380110007e83e41ec0f107283636610007f83f01dc0ea06f035c16f0007f83b81bc0d706082df941b00d0066832418d8882800c004000f80760300148083c41d00ad0548298148088f107283701a00cd0650326d015007403400e006c03000ad98144074036d982d4074036d9832009003a01b6cc1c006001d00db5896982c008003081780a80500268083660ba03880e806c031d98214074036d9833809c03a01b62206000d0038018b801fc0e206c034014009e0410185e010007903b01a00ca03801af4038a83940d4066cc0640316d402d40abb307f02e816c07e8003c41c00be05e02e013c09c04c010358955029c06e02f01500a004f024803bfc16809e048814403d0007f83e81dc0dd05f50018008003880f807602d0106b10a082000dc06102a014009e0200077202c413c01ec461b303f810407fb30a0030016209e01f008003d0007f83c41dc0e1068030417c0a0afe09e00f6b10a082000fe06e030814007c020d625540a701b80d605e02a014009e00e,0x163115cb154b14d81474143813ec13ad136312f0129a1284124711d4112d10a310300fe60f4c0ecc0e820e380dfc0db30d5c0ce90c5c0c1d0ba10b4a0ad90a820a3909c60970091a08b808880858081b07de075e071406e406a7066805f7059305540532050d04d0045203d20389033f02db025b022c01ed0189011800f300800000) else (if page < 17 then (0x1e20e506e03341940c9e407103781900b405602a013e9807d03881700a004f02680300179809c048023411597817403acbc07f01f807e800c004000f006e0330180083660fe02080fc03fac410007203701840a805002780f804001f00767015403e00f9f802800d1b005001aa00d0038018005001ad0158014006b0038010a068ff07703a41c20d606482170410a068ff07c8324182085008e902c014e03081780ae050027812804000eaa81100280134060029010004401df20e806082c0152085ff07c03801a00c906082cc10b60070034019208504001780a00208503401270415e085030808614062011ff07e83c41dc0de05f02dfa015e0a905302170010a061010da80b0021410006102f0140092020cf057824410b820af04f824410bb308003fc1d20e605f02ec15e0a9042f282ec1600af0568217b01a008503e81840bb6a02c008504001f40f206102f014004197caa814e074034018808803701780a8050027803b401680b0054824411c0840207f03f01dc0e006c033818c0be05d02e01680b005782ac13a08e0458210081cc0e406782f815e0a804201c4081b20205a907f01f80e56807401b006801b2f06cc074036d600ce0276c827812e086fe07d835c15609b8003fc1dc0de06082f81760b78003fc1ec0ee060827e000f907403941b00b805ae222aa04401d80e806082d4160050018008002200ed2040017c0b50580103110240021ac41fc0e002f81525c071037010407602f016803b5883800be054027e602b013608dd283ff58969823c0e001f008003e00eddc6c52d3058010006102f014009e04d01065f2d305801c00cc04001780a0020ddc6c52d3058010006102f0140092020d8a5a60a7838010005002780f804001f0076c5070017c09e01f,0x143513ec138a131912dd12b81286122211e5114b111c10f910d6108e106010300fda0fb80f6f0ee40e710e280dc50d540d320cf60cd40c7e0c420c130ba00b710b350ab70a6e0a2509a508fe089b07a90739072306f106b60684065f063005f40590054604ef044803fe03d9039a033602f702c802b2024c01bf014c00cc003f0000) else (0x65f0b003801a209104001780a0020cbe10007f03c41ca0e006602d80ba059d6217c0bc04001fe0ee05f02dc10007d03c81b00d00650308150079e20c906082d013e09104201fc07f5f81e20cd06082d0160084027803fa1197caa80e0066032010007103701580a80500278082000f1077039419a0c90587403941b00d6068033819a0c9f106682d01600a00488238109fe0fd07c83c41ca0dc06b74108804001fe0b404201e00e206102e814004001d008803b5883fc1ee0b703081640a90007f83c41a00cf05f023abf03401680b0056828009e00fe8470303501980c9d08d6208003f81f40f207103781840bc0540106b104001f40f207103701b00d006102f01500a00300106b10b002000fa07903081780a80500106902000ff07702d014009f0475a805a807003188cb4c1b306002000fe06e03081780a00300106b12d3047c18008003081780a003e018008003ffa0fa07882d01600ad054828413a091038da60b002000c205e028008001a0098003e41d00d805f82dc167ac4b4c16004001c40c2054024810404001faa817f03881b80bc04f02080800230007c83d81d00e106082670416c0b405981c408388c1820b404f823810807f02080ffc41920c105a024411c0848801c4092029010004401d0007e83d01d80e006602f0139f00f50788390168071a701c40dc05e02d813c09a00ef107282f016a0b005682334e84441c00ce04001c40dc054010003b1186901fe0f1070833c15e084aa811e03701780a004f01f00c005e02000f803bd01d80e807282177783fc180084040e2207f830010203e01c80c0041dace820f105a0210102071030e2206082d815e07101b00c4023fc0e006702d813c09004001c80dc050010004001d820af05682a4063e20e505c02c015a0a90537882f01600af05682a81520a60474001e20e1068033c15e0a00424001820bc05a02c015e0a002076b3a11c5cd3a14e080030416e07103001780a004f023003b2f95f82000f107003401820b003881471115ff1100d0038018ba05b010407e01fee072030416e0b005782381096004001840ae050010007c0336a0aa811004e02600a0030016808002200e88014006002d010004401c00bed05c02d415a0a90535800e206102f015c09204101065f2bf04401e20e106881400600200077883a01920c105b82a410fd04e2e6b108883fc1f80ea04001840ae050027808001c00b,0x1b5f1aec1a6c1991192118ae17fa17a3174016dd168715c6156d151614b0147113d7132312a3123f120d117310d9104f0fdc0f850ef80e850e2e0de50d720d1c0cc50c610c180bb40b5e0ade0a7809de09a2096308fd08970831078d075106fb068b062705c305020482046a043803fc0399033502a8024401fb0197011700c10000))) else (if page < 19 then (0x3a1197cafc10007703941c00c105a02c010808003c81c40c205e02b01500a004f010003b5c07e037ef04f02400fe07603081780b603f00f7e03b01bf4238b83940e206f027c001fe0fa077035c17dbbcb500ff060827810803f010da804f02400c2021b4c0e004f023c0fa03f018008003c008c004281e409203fd7067830417609f04200fe020c105d828012208e04200ff6298882000fe06082ec16c0b304f81f80dc050027810407e0110076ee36296a02220b504001b80c205e028013c04000eaa80fe06082ec13e09004201f80de03f01e008001d9781740b601fff835c17609f04200fffc1ae0ba058027c13808401fff835c1820ba04f823808203fff04f82100fc04001feb82ec13e08e02000ff0416008503881275c17609f042010007fae05a01ffb030416e0a904b00ff341680b0050024410803fafc11006082d0142084038814005a0290074001fe0e605a027c10803fd705d82dc13e08401fc001dc0be05802bc14008e0205a60d9850018008003e814407c030010623070030013c0219e0308084023c208503480a70416e0a9042d700ff0417c0bb05b827c1220848002f81680b005682801080408002f81680b00548280108040f905a02c014008402000ffa11ac4aa808003881b80d006402f01500a004f01c00c005202400700230417a0b905a02cc152084e820fe03f50018008001a80cc060020d3a55406702000fa07903881b80c2054028013c082030008803b781a00be05b02c014009f04882135895502c20ce04001c80dc06102a014009e02000f803b11015758955010007903701840bc054028013c09202000768030417c0b4058028013e091cbe5a808803b01ca0dc06802300e205001800a404001100769d070033810007103701500600200088038019ac4b4c1a40b004001fe0b404202000c205e02a014009e0400105700bbfc1e20cf06082f8122084fd078830417c0b805a82c0141be0c105f02ec16e0b5de05f028013e09104702341120849401e40e204101800a404c008d625a805a81e40c205d02c81535885802020c104001840bc05402800835896a02c00b503881840bc0540280124082020df06b02f81780bb059554088014006002d014808002200e,0x19521836181417971777172b16e1167b163c15bc1580152a14c613eb1344129d126b122211bf115c111310ca108e104510230fda0f840ef70ea00e570df30d730d340d050cd60ca70c920c3c0bd80b740b1e0a3609e009bb0964089608260772075a06b30650058f04f50427041203bc0359031002a0023c01d6015600bc00730000) else (if page < 20 then (0x77039017c0b705802bc13e084ee05f02c015e0aa04f8213110240082034010e5e0d980d72f06cc16b0007883b819e0cd06482c011c084038e9016809e0480184042010cf06082dc16809f0425a60b0033010007d03081780a002000fff83901c20c105b82bffc1e20e407082f81680b3b405602a014a02d014f703781a00cf06682bc109e20ee06f033c19208e0424001fe0f107202dc13f888120010ce048007c01f0007f83f41ea0e405f02ec16e0afe105f02ec16809f0470213620152e916a6e8169f4e0330099a70190048cbc0b601b5d22d3827803d74013c01eb5209e00f6b0067013b401680b0054827c122084d006402f81680b0057827c122084d005f02d81600a004f825c122084ff07883901c20bb05781fbb81c80be05b82c015e08e0426803201600ab054024411c0860426f02f816e0b4050027c11c084ee068033c17c0b604f8213b81bc0d0067833411c084d006482d01600a00488238021a00b405782b414009104277034019e0be04f823810804e00f7f83c41c80e105f02de000ff07703901bc0be05bff82dc16809f0488238109e20ed07303373c15e08f04268030415e0a00488232bc13e08f0427883a81d20c9f1076839815bfe0f10778393c41de0e4057d7824411e0848a0430212d01580a80528093901680ac0528093a81cc0e4ee06382c014c08401ff7035c16e0b3058025c10803f8003e41ec0e806c030416f0007f03d81b00c105b81f80e2069014e2307f00fc03ffc08501f807ffc1820b4048821008003f,0x1173111010ba107b105610310fb30f5c0f130e930e4a0df40dab0d550cff0cb50c900c610bf00b9a0b820b6a0b520b2d0b080ae30ab10a8c0a670a4209ec097c090c08b6085307e30780072a06d40671061b05ab0562050b04b504860457040e03df03b003810352032302f402d20296025a023801ef018c013500b7008500560000) else (0xd620f107703241820b705802bc10a07203881a40c205401f80a70416e03f00fff03580ac03f00fc001c20cf050021007ffe0d6067830416e08401fc001f40f406102f01540a003cd203f01f00f505a77030416e0b4048821008003fd204401ca0dc06502b0150050018008002200e005fd03dc1760b7053826811e03fc105d82dc15208801feb02a00ac028e806c52aa05381de05e02b814009e03f00755408803f81820bb03f014007e030014808002200ee806c52aa05381ca06e02f015c0a004f0077783581780bb05b82c814e08401fe2205600b2fd044015808003081780a0030010007c02200e005dfa0b082b00bc050018008003e011007002f5819c06102f807f581780bb05c02dc1640b0047821007f700b705902c015608f04200ff5c13c09c04d823e000d706082d810803f00fff83b81c20c104880ff5c07e02100feb818407e01fd202040c203a01b6783041760b704200fe280a004a01800b405402000d004401c00bee06082ec16e0b005782381095502c206e02f014009e030010004401d6106002000bc05001f80c004001f008803b5c17403f00fe9d311038019c0c003881b80c205902a0140066030010007002200ed6210106002e80c205e02a014007e03000ff703401820b705a024410804001fe802c014009f0488233110217041760b705a027c11c084,0xf780eaa0e7b0e3f0df50d9f0d3c0cff0c9c0bf70b940b4b0b1c0a8f09e8095b08eb08c6081f0792075606d90676063a05e3059a056b053c04ff04b6042c03c9034902be028f01b4012700b7006e00560000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1320 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4060 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400000000202008180000000002000060202001000008000020000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4061 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4061 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4061 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4061 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4061 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4061 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4061 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4061 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4061 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4061 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4061 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4061 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4061 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4061 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4061 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4061 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4061 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4061 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4061 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<4061 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 40, refAt (1280+i.val)<4061 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1320) : refAt i<4061 ∧ rawSeed i=rootMask (refAt i) := by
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
    · by_cases he15_18 : i<1152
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4061, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1320) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4061, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1320
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73d825e81cf613b2073d823581cf60cee073d81cc81cf60a42073d81c681cf60fea073d82aa81cf60a3e073d805281cf6012a073d832081cf60ada073d806a81cf6073e0a328351c021c0d4700850351c086c0d470a4d0351c1fac0d4705370351c24e40d4701af0351c14d40d4702b50351c01b40d4703170351c0d840d47035f0351c21dc0d4704ef0351c26840d47054f0351c14840d4706770351c0e540d47072d0351c147c0d4708990351c0d8c0d47052f0351c19040d4700950351c03540d47056d0351c0e7c0ca90629849c818a6056a062980cc818a60eae062980f2818a6036e04f48138c06a404e302710314c086c0c5309950314c0b0c0c53016d0314c24e40c5307eb0314c14dc0c5302430314c26640c5305350314c092c0c5302450314c09040c5302d10314c07440c5302890314c29340c5301af0314c0ad40c5306970314c02140c53007d0314c021c0c5300830314c08740c5302030314c1a8c0c53006d0314c1bac0c53077d0314c1e140c53031f0314c0c740c5303170314c152c0c5305210314c07a40c53054f0314c12bc0c5303950314c1cb40c5304190314c087c0c5302210314c14bc0c530629039ec0c840e7b0899039ec0c640e7b0887039ec09b40e7b00d503cb41bae00da06eb83f581bae0a6a06eb852681bae043606eb816881bae0a6e06eb849c81bae048206eb812181bae010a06eb804381bae010606eb810e81bae049606eb80d781bae056a06eb84d081bae098a06eb848e81bae118a06eb817b81bae140206eb84dc81bae087206eb837881bae112e06eb81af81bae058e06eb832081bae0a4206eb8387828420d4702c30351c086c0d470a4d0351c1fac0d4705370351c24e40d4701af0351c14d40d4702b50351c0ca40d47038f0351c0e1c0d4709a10351c13140d47091d0351c18b40d4709d90351c26e40d47038d0351c1bc40d47030f0351c05740d4701c90351c1fd40d4707510351c1d1c0d4707390351c19040d4704af0351c15fc0d4704690351c16a40d4707bb0351c03340d4701f10351c0a940d4703930351c1bac0d4705130351c1964068d01a9810d806a6132a01a98161806a602da01a9849c806a60fd601a9829b806a6048601a984cc806a60a6a01a98123806a6048201a98168806a603a201a98144806a6149a01a980d7806a6056a01a982da806a604c601a9834b806a6010a01a98043806a6010601a9810e806a6040601a980d481a8e065206a384d081a8e0c5a06a383af81a8e140206a384dc81a8e02ba06a3833c81a8e0e8e06a3825781a8e0c0e06a3821281a8e034a062080d4c1fac0353053700d4c0a24035302b500d4c07440353093900d4c06bc0353053500d4c29340353021b00d4c0b440353024100d4c090c035302c300d4c26640353024700d4c16d40353026300d4c1a5c0353008500d4c021c0353008300d4c08740353020300d4c092c0353006d00d4c06a40d4704390351c13140d4708c90351c0c5c0d4701e90257410e606c604398190810e613420a0080d4c1fac0353053700d4c24e4035301af00d4c0a24035302b500d4c086c035301d100d4c26640353053500d4c091c035305b500d4c098c0353069700d4c01b403530a4d00d4c0b440353024100d4c090c035302c300d4c02140353008700d4c020c0353021d00d4c0b24035304fd00d4c06a4087306f1021cc1284087309970477406a6059201a983f5806a60a6e01a98144806a6056a01a980e8806a6127201a980d7806a60a6a01a98526806a6043601a98168806a6048201a98121806a6058601a984cc806a6048e01a982da806a604c601a9834b806a6010a01a98043806a6010601a9810e806a6040601a98228806a602da01a9811f806a60afa01a98125806a60c8201a9806a806a603520439821c81a8e05ee06a3818f81a8a05ef021b017bc1fac05ef0537017bc24e405ef01af017bc0ad405ef09a1017b41a8e0fd606a3829b81a8e127206a384cc81a8e03a206a3814481a8e0a6a06a3812381a8e0b6a06a3822881a8e04c606a3812181a8e049606a3816881a8e043606a3852681a8e0efa06a383c281a8e063a06a3841281a8e05fa06a382a581a8e0a4206a3841b81a8e129e06a384cb81a8e118606a383f8815da08730939021cc1fac08730537021cc090c08730535021cc092c0873021b021cc2934087301af021cc0ad408730295021cc0bdc08730785021cc0c7408730317021cc09b4087308e5021cc23dc087301e9021cc268c087306a3025740bde140202f7848e80c120353093900d4c1fac0353053700d4c090c0353021b00d4c29340353029700d4c06a405ef0295017bc09b405ef0a01017bc13bc05ef070f01af409b60f0a026d838780c72035300c700d4c24e4035307eb00d4c14dc0353024300d4c14d40353024700d4c092c035302d100d4c0ad40353064d00d4c0a3c035305f500d4c15fc0353040f00d4c1704035301a90136c18b404db07850136c0c7404db0521050840876095a021d8254808760956021d83c280876063e021d819480876063a021d8384808760642021d817e808760a42021d84ec808760fe6021d8387808761422064080b6c1fac02db053700b6c24e402db023d00b6c266402db053500b6c091c02db024100b6c074402db028900b6c086c02db01af00b6c0ad402db026d00b6c262402db05b500b6c10e402db021d00b6c098c02db026100b6c170402db060f00b6c12bc02db069700b6c1cf402db018b00b6c069402db067900b6c07a402db099500b6c05b40c29021b83f58086e0a6e021b849c8086e035e021b829a8086e07a2021b81eb8086e07ba021b842f8086e12aa021b81778086e1276021b81668086e05ce021b806d8086e05f2021b817b8086e0496021b811f8086e0486021b82fa8086e0bc2021b810d815f205ef02f7049ec217c127b093b049ec0b9c127b093d0527c0bd4149f02f30527c280c149f054b0527c153c149f03950527c1fac149f05350527c14dc149f09390527c06bc149f09550527c293c05dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2718161809c602da027183f5809c60a6e02718121809c613320271829a809c6048e02718125809c60482027180e8809c6051202718526809c6035e0271815a809c608060271840c809c604c6027182da809c605a60271813880a660efa0299818f80a6606460299819480a66063a029982a580a660abe0299803680a660a9e0299818b80a66072a0299839680a6603ca0299833d80a66036e0299826980a660a5e0299830280a660c220299823f80a6607320299822980a66053203eb81f5815be0736056f825e815be0bea056f82b0815be0afe056f818c815be0592056f80bc815be0146056f8049815be04da056f82b78226a04e307eb0138c14dc04e309390138c266404e302630138c0ad404e302890138c06bc04e308190138c100c04e304070138c06a404e3018b0138c0f5404e3016d0138c08f404e305350138c091c04e3024b0138c091404e301d10138c086c04e309a10138c058404e306770138c11a404e3062d0138c184404e3057f0138c0a9404e301f90138c05cc04e301b70138c10b404e305d90138c168404e308b90138c081410f101a98161806a602da01a9849c806a60fd601a9829b806a6048601a984cc806a60a6a01a98125806a6048201a98168806a6051201a9810d806a6149a01a980d7806a6056a01a984ca806a6035202718169809c604e206a3840c81a8e010a06a3804381a8e0c5206a3835181cf60652073d849581cf6071e073d81c381cf6105a073d81c281cf61342) (ReplayFast.packedGroup 0 0x9c61272027180d4809c60316))))
def a0 : List (Nat × Nat) := [(182,0x1f20ef06b830416e03f), (212,0x3e41de0d906082dc10c03f), (269,0x6082dc10a03f), (270,0xfe06703041680a104202000e206e02c00c004001e), (310,0xce04f024003c00f), (312,0x3e41de0d906082dc16a03f), (379,0xd006082dc1680a004f80fc074010), (540,0xe006082dc1680af042018007401e), (788,0x3581820bb05b82d411603f), (885,0x2000ef06082dc16809f03f816008203f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa13014cc265c053302fd014cc0a5405330a17014cc06a405330083014cc02140533077d014cc152c0533054f014cc1e1405330521014cc13440533031f014cc074405330289014cc14d4053302b5014cc071c05330637014cc1734053303d5014cc064c053301db014cc147405330313014cc080c0533000b014cc12ac123102718117809c609a2027180e8809c605120271833e809c6131202718190809c6058606408110c23040443009d03cb407c6020a01f180e8807c60fd601f1829b807c6051201f1829a807c6127201f1815a807c604d601f183b6807c60b9201f1821a807c608fa01f184c4807c60b6e01f1833c807c6045601f18264807c613ba04b480d4c04f403530a4d00d4c1df40353054b00d4c153c0353039500d4c134c0353039900d4c0e6c0353032300d4c157c0353010500d4c0744035307eb00d4c14dc0353028900d4c14d40353093900d4c0ad40353016d00d4c0ca40353026b00d4c1db4035305c900d4c12cc0353043500d4c11f40353031d00d4c16dc0353067900d4c25dc035304c900d4c27740969016d810d805b6149a016d83f5805b60a6a016d8073805b600da016d818e805b6142e0316809ec2934027b077d009ec152c027b054f009ec0e54027b04d1009ec0c7c027b0105009ec0744027b07eb009ec14dc027b0289009ec086c027b0939009ec06bc027b0535009ec0ad4027b082f009ec2904027b0931009ec1a5c027b05a7009ec0b74027b077b009ec0bf4027b02a1009ec12ac027b04af009ec1524027b0321009ec1044027b053f009ec02ac027b09cd009ec04f402db031100b6c00dc02db01a900b6c0a5402db09a500b6c05b403e306db00f8c0c7403e300c700f8c039c03e3081100f8c245c065101a98082806a60fd601a9829b806a6051201a9810d806a6127201a980d7806a6056a01a982e7806a6137a01a980e3806a60456098880b6c1fac02db053500b6c00dc02db093900b6c0a5402db09a500b6c22dc0db5013d83f5804f60a6e013d849c804f6030205048082c0744020b07eb0082c14dc020b02890082c086c020b0a4d0082c0ab4020b09390082c06bc020b05350082c0b44020b02410082c091c020b09990082c090c020b01a90082c2074020b09890082c0b4c020b0105009ec1df4027b031f009ec1344027b0329009ec0c74027b054b009ec153c027b0395009ec1cb4027b013d00b6c20bc02db093100b6c0b6c02db071b00b6c0a8402db04a900b6c12ac02db005900b6c09b402db070900b6c0c8402db06ef032f404f6149a013d8082804f61272013d83f5804f60a6e013d80d7804f603a2013d829a804f6048e013d84cc804f60512013d80d4804f60fb2013d810f804f60622013d83be804f60a96013d82a7804f609a2013d818f804f60f0a013d840e804f60486013d8122804f605a2013d810d804f6010a013d8041804f6027a016d80fc805b60952016d8255805b605fa016d8136805b60e12016d845b805b61232016d84a5805b60526016d82ca80c4a027b0a4d009ec0414027b07eb009ec14dc027b0939009ec0904027b0329009ec01b4027b0317009ec06bc027b01d1009ec14d4027b0247009ec2664027b0289009ec06a4027b07d9009ec087c027b0311009ec0c7c027b016d009ec1df4027b054b009ec153c027b0395009ec14bc027b0243009ec1cb4027b05d3009ec0984027b0327009ec0c74027b04d1009ec1e14027b0451009ec2074027b023f009ec092c027b02d1009ec086c027b02b5009ec080c027b01e9009ec079c027b04af009ec0c4c027b00df009ec07c4027b0319009ec1784027b061f009ec04f40af901f18041807c60fd601f1829a807c6014601f180f88088601ba00fe810fc06040bf901f183f5807c60a6a01f18051807c6010a01f18290807c6043601f18526807c60a6e01f1849c807c6035e01f18084807c6020e01f18443807c60f2e01f1821c807c611ee069c8082c1fac020b05370082c24e4020b09990082c0744020b02890082c14d4020b02470082c06a4020b05d30082c0984020b04510082c1f64020b09890082c2074020b016d0082c090c020b024b0082c0914020b02410082c0b44020b021b0082c06bc020b02b50082c12b4020b09a10082c1314020b091d0082c24c4020b02030082c2804020b09b90082c0214020b007d0082c021c020b00830082c1d44020b07610082c1d1c020b07ed0082c11bc020b05f90082c118c020b015d0082c0724020b04af0082c17f4020b04690082c07c4020b02a50082c087c020b03bd0082c04140443006d0110c0d7c044308770110c13bc044302f70110c0d74044303410110c153c0443070f0110c003c12310105819e80416061e010581c98041606fa010582898041606ee010581a38041601be0105826580416020a0658810fc1fac043f0535010fc24e4043f0537010fc090c043f024b010fc086c043f02b5010fc1314043f04a1010fc12b4043f09a1010fc26e4043f02c7010fc020c043f0087010fc0214043f0241010fc0b44043f06eb010fc0cf4043f038d010fc0e4c043f037d010fc0ddc043f0347010fc1b74043f00df010fc0424099501a9849c806a60fd601a9829b806a6048601a98120806a605a201a980e8806a6051201a9810d806a6149a01a980d7806a60a6a01a9815a806a6058601a980d48087e04e2021f834b8087e010a021f80438087e0106021f810e8087e043e022184d08088602c2062c810fc1fac043f0537010fc0a24043f02b5010fc0744043f0939010fc06bc043f0535010fc2934043f021b010fc0b44043f0241010fc090c043f02c3010fc09c4043f0697010fc0214043f0087010fc020c043f021d010fc080c043f024b010fc1df4043f0785010fc0c7c043f0329010fc152c043f006d010fc153c043f0317010fc1cb4043f01e9010fc079c043f01eb010fc12bc043f0313010fc0c9c043f0419010fc087c04430221014cc037c05330a3b014cc0c8405330899014cc0c6405330311014cc1b74053300dd014cc042401fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x72d0138c0a5404e309970138c0bf404e307090138c284404e302990138c09c405ef0319017bc088405ef0311017bc08c40d590299852680a66063e029983be80a660a96029982a780a66027a029980f880a6606520299810d80a6600da0299818b80a66142e0299839680a660fd60299829a80a660f0a0299829080a66010a0299818e80a6603520299849c80a66020a0299829b80a66035e0299850980a66132e0299817e80a6611960299826880a6603a20299815a80a6605a60299832f80a6605aa0299814c80bde0d4a02f780c580bde147a02f781fa8265205330a4d014cc24e40533021b014cc0414053307eb014cc14dc053301af014cc04f4053301f1014cc0ca40533006d014cc0c5c0533) (ReplayFast.packedGroup 2 0x27b0a4d009ec1df4027b054b009ec153c027b0395009ec1e14027b0521009ec0c7c027b0105009ec086c027b07eb009ec14dc027b0939009ec06bc027b0535009ec04f40353008500d4c020c035301a900f8c07c404e303290138c01b404e303170138c285c04e30a130138c0c7404e3))))
def a1 : List (Nat × Nat) := [(130,0xf9077830416e03f), (158,0x1f20c105b82d013c03f), (182,0x30416e09e03f81bc08203f), (271,0x3a01700b705802bc1520a4), (272,0x6b12aa01c40dc05e02a014009e049014808002200e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9980808026602460099832a802660ca6009983c0802660efe0099832f80266078a009984718026605a600998297802660de60099806b8026613160099804c809c601fe027184a7809c60946027181e5809c6062202718000809c60742048e8131c04f404c70a4d0131c1df404c7082f0131c1dec04c705490131c14fc04c709cd0131c086c04c70a410131c0bf404c702dd0131c1e1404c705210131c1fac04c705370131c24e404c701af0131c0ad404c701a90131c0a8404c706010131c24cc04c709350131c073c04c701bd0131c0c4404c703130131c156404c706370131c001404c703d50131c19c404c7000b028e406a6149a01a983c2806a60a4201a9810d806a60fd601a9829b806a6127201a980d7806a60db601a98354806a6062201a9818c806a6046606ac8087c2934021f013d0087c1df4021f054b0087c153c021f03950087c0c8c021f055f0087c1e14021f05210087c0c7c021f01050087c086c021f07eb0087c14dc021f09390087c06bc021f05350087c0214021f00810087c020c021f006d0087c05b4021f03170087c285c021f0a130087c0c74021f072d0087c0a54021f09970087c0bf4021f07090087c06a4021f02250087c043c04c708bd0131c112c04c707230131c112404c7009d0131c221404bd0225852680896063e022583be808960a96022582a78089604360225803680896062e0225850b808960e5a0225818e8089602da0225804180896010a022581ca8089609a6022581cc808960646022582af808960f0a0225829080896020a02258192808960fd60225829a8089603ce022580f5808960626022581938089601be0225811180896013a02258080808960f02022583bf808960f4a0225806b8238a04470a4d0111c1e14044705210111c1934044709010111c0a3c04470a3b01884043e0436010f82558043e149a010f818f8043e0efa010f82a58043e0a9e010f850b8043e0e5a010f818e8043e072a010f83c28043e0a42010f80828043e064a010f82688043e0fd6010f829b8043e1272010f80d78043e0a6a010f815a8043e0406010f80e68043e039e010f81888043e095e010f806d8043e0442010f818c8043e042a010f834d8043e03a2010f80878088e0ea2022381118089612a20225818d808960e620225845d80896020e00fe8087c1234021f05bb0087c14bc021f075d0087c0b0c021f010d0087c16bc021f066d0087c0a4c021f010f031e40746044a01d18246807460e7207d080d4c1e140353052100d4c0c7403530a1100d4c1df40353054b00d4c153c0353032300d4c157c0353032500d4c13440353031f00d4c14d40353053700d4c0c840353092700d4c19040353064300d4c0c9c035300af00d4c0b14035301eb00d4c25fc035307cb00d4c22f4035302390240404f6020a013d810d804f6149a013d83f5804f60a6e013d849c804f6035e013d829a804f6056a013d833f804f613fe013d84d0804f613fa013d84f8804f6095a013d84ca804f60c6e013d8509804f611b6013d8357804f60c02013d8101804f61372013d80ca804f607f2013d80c0804f6010a013d8040804f6010e013d8041804f60cf2013d8163804f60972013d8237804f608fa013d80ae804f60392013d8257804f60b02013d80f9804f60212013d8462804f600da013d8490804f609be013d8517804f606ce013d81af804f610ee013d81b1804f606d2013d806d804f601ce013d82a7804f6014a013d806f804f611be03948084c24ac021303870084c0d1c0213033d0084c0e34021303850084c0e4c021303910084c12f4021309d90084c261c021300a50084c037c021303990084c154c021305550084c155c021300af0084c1904021301150084c0424027b066d009ec03fc027b03cd009ec038c0f410105810d804160fd60105829b804161272010580d7804160a6a0105815a804160512010580e880416020a013d809e806a60cfe01a984ff806a6134201a984fe806a6132a01a9831b806a6088a01a98115806a6142601a98152806a6032a01a981fc806a6030201a980d48098e13e2026382568098e1292026383438098e1262026381018098e1372026382378098e010a0263803e8098e010e026380418098e058e0263821f8098e02ba026380e48098e095e026384c48098e03e6026381618098e0afe026384798098e1186026383708098e04c6027181a3809c6061e027181c6809c60a26027183bc809c60c82027180668196204c707eb0131c14d404c706e10131c020c04c700870131c021404c709390131c268404c708c50131c01b404c708970131c248404c704df0131c278404c7035f0131c21dc04c7035d0131c148404c700e70131c1c3c04c7054f0131c22dc10b101a983f5806a60a6e01a9849c806a6035e01a9810d806a6056a01a98082806a6027a01a984fe806a60cfe01a984ca806a607f201a980ca806a6134201a98509806a613fe01a98115806a60c6e01a980e8806a6051201a9829a806a6080601a9840c806a603e201a98131806a6103a01a98042806a600fa01a98043806a6010601a982da806a60d1e01a98161806a6086e01a980e4806a60c5a01a9824b806a60b8a01a980fc806a602ea01a98163806a6096e01a983a8806a60e7201a98302806a60afe01a982d5806a605c201a98227806a611e601a98370806a6035202718036809c606c2027181af809c60a9a0271843b809c609de02718182809c601ce02718387809c60a9e02718290809c6116e081a80d4c0d1c0353030f00d4c0e340353051300d4c1de40353064100d4c03340cc5013d8082804f603a2013d83f5804f60a6e013d8144804f6149a013d849c804f6035e013d815a804f6027a01a9840c806a603520271818b809c600da02718194807c604d601f183b6807c60b9201f1821a807c608fa01f18217816da0353013d00d4c101c0353010500d4c07440353021b00d4c1fac0353053700d4c24e4035301af00d4c0ad403530a1300d4c0794035301b700d4c289c03530a2500d4c288c09e9) (ReplayFast.packedGroup 4 0xd809e80036149a000d83be80036021e000d8417800360ef6000d82a4800360a7e000d84e6800360436000d85208003605fa000d816e8003605ae000d82a5800360a9e000d81ca800360f0a000d829080036020a000d81928003609a2000d818f800360fd6000d829b800361272000d80d780036056a000d802c80036052a000d82f4800360b9e000d834280036128a000d80c080036037a000d84ca800360a3e000d8150800360956000d8188800360b4e000d80ca800360002000d819080036102a000d82ae800360626000d838a80036001a00998063818ea00b3013d002cc293400b3077d002cc043c00b3082f002cc1dec00b30549002cc14fc00b309cd002cc086c00b30a41002cc0bf400b302d7002cc152c00b3054f002cc0e5400b30105002cc0c9400b304d1002cc0c7c00b307eb002cc14dc00b30939002cc06bc00b302b5002cc0164013305cf004cc251401330181004cc0a84013304ab004cc0c4401330321004cc2054013306db004cc031c0e290059815680166149a0059809e801660efa0059808780166105e0059838d8016605b60059802c802660436009985208026605fa0099816e802660a96009982a780266072a0099826980266073200998191802660abe009983c2802660a420099808280266064a0099826880266063e009983f5802660a6e0099849c80266035e0099829a80266134a0099818e802660e5a009980738026604c60099801180266013a))
def a2 : List (Nat × Nat) := [(6,0x100077030416e0b403f814007e030), (130,0x7c830416e03f), (132,0x10007f03f01f00f607283801b00d6067030416e0ac05402000fc07102f00e0060020), (135,0x8003b81820b705a01fc08203f), (158,0x4001dc0c105b82d013e03f), (212,0x5a608803b81820b704f023c0a003f018008002200e), (232,0x2000fd07a03841be0d006082ec14009d), (248,0x8003fc1f20ee05f02e016e0b5), (273,0x8803041760b704f014007e030016808002200e), (274,0x1820bd05b82780fe05002080fc02200e), (305,0x8804001dc0c105b82d011e05002000fc06000e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1af009ec0ad4027b0601009ec19e40c0d0123806b8048e12720123810d8048e1342012383f58048e0a6e0123829a8048e001a012381248048e035e0123815a8048e034a0098806bc24e401af021b006bc268401af02b5006bc12b401af09b9006bc280401af07eb006bc14dc01af0535006bc003401af0249006bc06bc01af0165006bc11bc01af0169006bc12bc01af01cf006bc180401af0679023e40266095a009984dc802660ec2009983a38026608de009983108026602ba009980e080266095e009982128080a001b01050006c086c001b0a4d0006c1fac001b05370006c24e4001b01af0006c0ad4001b000d004cc0a0c01330287004cc0a2c01330099006bc19fc01af09ff006bc268401af09fd006bc27c401af04ad006bc265401af0637006bc111401af0a13006bc1abc01af09b9006bc0fe401af03f1006bc11bc01af043f006bc057401af0751006bc15f401af04af006bc160401af05af006bc07ec1065009983f5802660a6e00998006802660516009981438026605060099816c80266020a0099810d80266149a0099829a802661272009983be802660f0a0099818f8026613920099819180266064a0099819480266064e00998190802660a9600998290802660abe009982a780266072a0099840a80266013200d7817e8035e12e200d7802c8035e015600d784838035e11c200d780688035e052a00d784d28035e1422031c8068c293401a3077d0068c152c01a3054f0068c0e5401a301050068c0c9401a3031f0068c086c01a307eb0068c14dc01a309390068c06bc01a305350068c0ad401a305e90068c173c01a306850068c060401a309950068c0c4401a301950068c036c01a303130068c037c11bd00998526802660fd60099829b80266001a009981418026606520099829a8026604b20099810d802661272009980d780266132e009985038026614260099803680c5a001b01050006c086c001b0a4d0006c1fac001b05370006c24e4001b01af0006c14d4001b02b50006c04f4001b077d0006c1e14001b031f0006c2724001b03230006c1344001b03250006c152c001b05210006c157c001b054f0006c0e54001b04d30006c0e64001b039b0006c003401330329004cc25cc013300990068c042c01a3031d0068c035c01a309970068c287c01a304a90068c23bc01a308c30068c26f401a306850068c0c8401a308110068c0c6401a307ef0068c25dc01a3051f0068c02cc01a300d90068c0344024704db048f4042e0436010b82598042e0f860a46806bc04f401af0a4d006bc035c021703210085c0bf40217000d0085c0ca4021700990085c086c021709c90085c1df40217054b0085c153c021703950085c134c021709730085c0414021703250085c13440217031f0085c1fac021705370085c24e4021701af0085c0ad40217031d0085c09b4021708110085c048c0217010b00d4c031c035308dd00d4c19040353064300d4c0c9c035308e900d4c02bc035300b300d4c1f2c035305cb00d4c0c640353023900d4c09e40353099f012f4042e149a010b809e8042e0efa010b82a58042e0a9e010b81ca8042e01ae010b818f8042e063a010b84088042e04da010b81908042e05fa010b802c8042e001a010b81948042e0132010b810d8042e1392010b82698042e12e6010b81918042e0abe010b80828042e064a010b82688042e0f0a010b83f58042e0a6e010b849c8042e035e010b829a8042e056a010b83268042e051e010b8085806a611ba01a98320806a6064e01a98161806a611d201a98057806a6016601a98425806a60eda01a982e5806a612fe01a9818c806a6087601a9813c806a6133e06d28085c29340217013d0085c09b40217000d0085c0ca4021700990085c0bf4021700590085c086c021709c90085c1df40217054b0085c153c021703950085c134c021709730085c19340217028f0085c035c0217031d0085c048c0217031f0085c2044021703210085c0e640217039b0085c0c8c0217055f0085c1e14021705210085c0414021703250085c1344021707eb0085c14dc021709390085c06bc021705350085c0ad4021701150085c048402170a110085c03ac021700ed0085c25dc021708910085c1b34021709ab0085c098c021701a90085c01f4021700810085c2734021708fb0085c14fc021703270085c1524021707a30085c042c037b02d300dec18d4037b076d00dec172c037b02c300dec02cc037b043b00dec09e4037b031900dec267c0c39012385268048e0efa012382a58048e0a9e012381ca8048e063e012384088048e00b2012382698048e0732012381cd8048e0646012382af8048e0f0a012382908048e020a012381928048e13920123810d8048e0fd60123829b8048e1272012380d78048e0a6a0123812a8048e021e012380638048e1422012383ed8048e12ee012381888048e0d5a08908087c0c84021f077d0087c152c021f04d10087c1904021f06430087c02bc021f00b30087c1f2c021f020f018c4035e149a00d7809e8035e05fa00d7802c8035e001a00d781948035e013200d7810d8035e139200d783be8035e0a9600d782a78035e072a00d782698035e12e600d781cc8035e073600d781918035e0abe00d780828035e064a00d782688035e0f0a00d783f58035e0a6a00d7829b8035e127200d7815a8035e095600d7845a8035e13da00d782588035e0f0e00d7818e8035e04da00d784258035e042a00d781088035e110a00d784bb8035e063200d783988035e020200d7806c803fa01330a4d004cc1df40133054b004cc1e140133021b004cc1fac01330537004cc24e4013301af004cc14d4013302bf004cc1e5401330709004cc22d41131000d852680036027a000d83be800360a96000d83c2800360436000d83f5800360a6e000d849c80036035e000d829a80036021e000d85208003605fa000d802c80036001a0099815f802660e120099844c802660956089e802cc1fac00b30535002cc24e400b30033002cc00dc00b30313002cc22940621) (ReplayFast.packedGroup 3 0x23d006bc14d401af0249006bc086c01af01af006bc0ad401af09a1006bc12b401af0a01006bc26e401af00d70091c26540247018b0091c0584024704690091c11bc024702a50091c1764024707610091c24d40247043d0091c19e40b7900d7849c8035e043600d784d08035e056a00d782568035e137200d780828035e0fd600d7829b8035e035e00d7806b8048e0ea2012383b08048e08de012380ae8048e095e01238091804f608d2013d81f8804f60b5e013d809e805a6039a016980fb805a60fc60169816e820ba027b0123009ec1fac027b0537009ec24e4027b000d009ec0904027b0105009ec08fc027b00d7009ec1614027b021b009ec2684027b0a01009ec12b4027b0535009ec0924027b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12382a58048e0a9e012383968048e0646012382af8048e0f0a012382908048e063a012382688048e0a6a012381258048e0492012381688048e0436012380d78048e056a012381608048e12a2012380b38048e0b7a012381698048e090a012381908048e1132012384bd8048e11de01238461823d201af07eb006bc14dc01af0939006bc003401af) (ReplayFast.packedGroup 1 0x123849c8048e0316012385268048e01ae0123818f8048e0fd60123829b8048e001a012381208048e0652012381218048e0efa))))
def a3 : List (Nat × Nat) := [(6,0xee06082dc16803f), (44,0x18209e01f80c403c011), (76,0x10006b030417c0b705a02c01540a704f8238116084), (104,0x1dc0c105b827811c08003e81b80c205e02800fc060020), (107,0xc105b82d013e03f), (133,0x4001fe0ee067830416e03f), (135,0x2c00f1070034413c07902f014004001e), (145,0x1ae0c105b82d01640a0047021c07e020)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10b018e4035e127200d7810d8035e132e00d783f58035e0a6e00d780d78035e0a6a00d7815a8035e049200d7812c8035e0bd200d783428035e134600d781f88265200530a4d0014c0034005307eb0014c14dc005309390014c06bc005301cb0014c0ad4005309110014c0c9c0053077d0014c131c0053082f0014c020c005300850014c152c0053054f0014c0e54005301050014c0c94005304d10014c0c7c005305350014c19ec005302030014c0c5c005301ed0014c01b4005303130014c0ca4005300df0014c09040053010b0014c287c0053031d0014c0c84005308110014c1b3c11bd000d8082800360436000d8526800360fd6000d829b800361272000d80d7800360a6a000d815a80036001a00298168800a6049200298125800a601ae00298268800a6064a00298091800a6132a0029801480386132e00e182548038611de00e1846180386134600e1830480386136200e1818d80386063200e181f880386028200e1814780386062600e180708040e08d2010382578040e0546010380c08040e039e010381888040e0c020103824a8040e0996010380818242a00530a4d0014c035c0053031f0014c1fac005305370014c24e40053000d0014c0904005303290014c090c0053077d0014c152c0053054f0014c1cb4005303950014c0c8c0053055f0014c1e14005305210014c0c74005309990014c14d4005302470014c0924005302d10014c086c005301af0014c0ad4005302fd0014c1c240053026d0014c0164005307230014c027400530029009ec0c44027b0181009ec0734027b05bf009ec0a3c027b064d009ec0a84027b00850499400a60fd60029829b800a6127200298006800a6133200298121800a6149a0029829a800a601ae00298384800a6063e00298120800a60652002983be800a60a96002982a7800a60e5a00298168800a6072a002983c2800a60a420029818e800a60646002982af800a604da00298391800a6020e0029804e800a605fa0029802c800a6043600298091800a60a3e00298082800a6064a00298268800a6059600298124800a6035e0029815a800a601b600298000800a601fe00298338800a60c9a00298150800a6010a0029849a800a60c0200298189800a6055e00298014824ba02470a4d0091c035c0247031f0091c1fac024705370091c24e40247000d0091c0904024703290091c090c0247077d0091c152c0247054f0091c1cb4024703950091c1e14024705210091c0c74024701050091c0c94024704d10091c2724024709990091c14d4024702470091c092c024702450091c0b440247021b0091c048c027b02a1009ec12a4027b04ab009ec0bf4027b0709009ec09b4027b0321009ec22dc027b0059009ec2844027b091f009ec190c027b063d009ec1c54027b0319009ec0b14027b0293009ec2734027b0883009ec246c0a4d0123849c8048e0316012381ea8048e149a0123806b8048e063e012383f58048e0a6e012380068048e0482012381948048e0486012383be8048e0a96012382a78048e0e5a012381ca8048e0646012382af8048e0f0a012382908048e063a012380828048e064a012382688048e047a012384cc8048e0a6a012381258048e0492012381688048e0436012381568048e035e0123815a8048e0246013d8417804f61266013d849a804f60c02013d82cb804f605b6013d8233804f60e36013d8188804f60626013d80e7804f600aa013d806d804f6092a013d8257804f60bb2013d80f9804f6084a013d8234804f6064e013d8313804f6052a013d806f804f60e12013d8391804f6020e00fe8091c24e40247018b0091c2934024707eb0091c14dc0247000d0091c0904024700d70091c0ca4024709990091c14d4024702470091c092c024702490091c0914024701050091c086c024701af0091c0ad4024700850091c020c0247006d0091c0c5c02470123009ec04f402bb046900aec064c02bb01e300aec076c02bb031300aec080c02bb01cd00aec073c02bb031100aec27a402bb04af00aec057402bf08ef00afc230c02bf09a300afc1e7c02bf042700afc168402bf05b3052140576149a015d806b80576063e015d83f5805760a6e015d849c80576001a015d8120805760652015d8121805760efa015d82a5805760a9e015d839680576072a015d8191805760abe015d83c2805760a42015d818e805761332015d8168805760a6a015d817e805760e12015d8136805760446015d804e81c8a027b0a4d009ec035c027b07eb009ec14dc027b0939009ec0034027b0241009ec0ca4027b006d009ec0c5c027b0083009ec0214027b031f009ec090c027b077d009ec152c027b054f009ec1cb4027b0395009ec0c8c027b055f009ec1e14027b0521009ec0c74027b023d009ec2664027b0535009ec092c027b02d1009ec086c027b0295009ec265c027b03df009ec0f9c027b02fd009ec1c24027b0a3b009ec1c8c027b0311009ec0274027b0221009ec2164027b0319009ec1a7c0635012385268048e01ae012383f58048e0a6e0123849c8048e001a012381208048e0652012380368048e062e012380428048e03160123818f8048e0486012383be8048e0a96012382a78048e0e5a012383c28048e0a420123818e8048e09a2012381688048e04360123829a8048e056a01238091804f6052a013d84cb804f6034e013d81f1804f605fa013d8384804f60b7a013d8465804f6044a013d8169804f60cbe013d816a8166a02470a4d0091c035c024707eb0091c14dc024709390091c0034024702410091c0ca40247006d0091c0c5c024700830091c0214024707850091c14840247021b0091c0f540247051d0091c062c0247077d0091c152c0247054f0091c13440247031f0091c090c0247023f0091c14d40247024b0091c0924024702d10091c0414024701af0091c0ad4024704690091c064c024703130091c048c027b0585009ec16f4027b0607009ec122c027b015f009ec07dc027b0609009ec240c027b02fd009ec09b4027b0765009ec002c1231) (ReplayFast.packedGroup 3 0x6cf0068c204401a300d10070c0c9c01c302650070c08d401c308bf0070c084c01c308f304dd4035e149a00d783be8035e0a9600d782a78035e072a00d782698035e073200d781cd8035e001a00d782638035e105e00d781918035e0abe00d7810d8035e0fd600d7829b8035e127200d780d78035e0a6a00d7815a8035e05a200d780b68035e137a00d781948035e12ee00d7808580c72005309390014c086c005309970014c29340053077d0014c152c0053054f0014c0e54005304d30014c0e640053039b0014c0034005304c70014c20bc005303230014c157c005307eb0014c14dc005301af0014c14d4005302b50014c035c005300290070c0b4401c3016d0070c26f401c303290070c25dc01c3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7eb0068c14d401a301050068c0c9401a303110068c036c01a300290068c080401a300d70068c05e401a303210068c07e401a300830068c021401a3054b0068c153c01a303950068c134401a3031f0068c101c01a305370068c06bc01a302b50068c284c01a305e90068c26f401a306850068c0c5c01a3006d0068c0ca401a3010b0068c0c7401a3) (ReplayFast.packedGroup 1 0x1a309390068c086c01a309970068c003401a30a4d0068c1df401a304c70068c20bc01a3))))
def a4 : List (Nat × Nat) := [(6,0x6082dc16803f), (20,0x30416e0a004f02440d003f), (104,0x3b81820b7054027812203f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1af0065c27fc019704450065c19fc019709950065c27f4019703f90065c0344019700d70065c173c019701810065c065401970a130065c0034019701cb0065c100c019705350065c032c01c302c70070c12e401c304b70070c0384020701ef0081c10ac020702dd0081c11f40207082f0081c1604020700850081c0204020700870081c020c020701fb0081c04240207006d0081c0d84021500e1801480386019600e1825b80386097200e1815a80386020a00e1849c80386043600e184d0803860fd600e1829b80386035e00e184ff80386088a00e1833f80386132a00e184fe8038607f200e180688038601ae00e182e780386030200e180ca80386142600e1800680386039600e1829a80386020600e18237803860c1e00e1815080386037200e182178038605b600e1841780386010200e1804380386010600e181008038601c2011184a880446076e011181dd8044602160111803680446105a011181c880446061e011181a380446067a011181c28044608d6011183628044601b601118387804460a420111838680446004609008085c0dac021708770085c13bc0217032f0085c0d8c021703410085c0c140217035f0085c153c021705210085c02ac021700e70085c1c3c021708b70480403860fd600e1829a803860ea200e1839c8038601c2010b82d58042e00da010b81b38042e06c2010b843b8042e09de010b81b18042e060a010b81af8042e06d2010b82a78042e0a42010b80558042e01ce010b83878249a020700290081c032c020704b70081c12e4020700d10081c086c020707eb0081c14dc020709390081c06bc020702b50081c19fc020709950081c27f4020703f10081c0ff4020709a10081c173c02070a130081c0034020701cb0081c0414020705350081c10fc020701710081c1d44020709110081c080c020706030081c0b640207024f0081c0964020700850081c0204020700830081c177c020700e10081c1b840207006d0081c0d9c020703610081c21dc020704ef0081c0d8c020703050081c0d7c020703690081c153c020705210081c039c0207070f04934032e01a200cb849c8032e043600cb80148032e134200cb83f58032e0a6e00cb80d78032e056a00cb82e78032e030200cb833f8032e132a00cb84fe8032e07f200cb85098032e001a00cb80828032e0a6a00cb82e28032e0bd600cb80b28032e038a00cb81508032e02ea00cb816e8032e105e00cb80408032e010e00cb80418032e01c200cb80368032e06ce00cb81b08032e10ee00cb82778032e065e00cb81b18032e060a00cb82a78032e0a4200cb806d8032e015600cb81ca8032e0e1a00cb840a8032e0a5e00cb80658040e015e06408070c24e401c301810070c1fac01c305350070c24ac01c3038f0070c0e1c01c3082d0070c0e4401c3030f0070c0cf401c3038d0070c12f401c309d90070c11ac01c300db0070c02ac01c303990070c148401c3070d0070c155401c301110070c032c01c300af0070c190401c303c303364035e0b0a00d782218035e087a05c48068c086c01a300290068c1fac01a305370068c24e401a301af0068c0ad401a3067f0068c265401a309fd0068c0fe401a309a10068c173c01a304bb0068c0a0c01a3081f0068c07240b8900298006800a6039600298201800a6080e0029810d800a6149a002983f5800a60a6e0029849c800a6035e0029815a800a60efa00298263800a6105e002980148034601a200d7806b80386062e00e1803680386065200e181418038601c2010383528040e0856010381018040e0206010b84d681692020704470081c24e4020707eb0081c14dc020701af0081c0344020702b50081c0384020705cd0081c086c020706370081c0f54020700d70081c0a94020705d90081c29340207000d0081c1df4020704c70081c20bc020703170081c01b4020703290081c0a0c020700290081c072c020704030081c101c020701050081c080c020705a50081c18bc020704b10081c09bc020706170081c1d3c020708b90081c21e4020708f30081c08440207058302d840386149a00e180148038601a200e183f5803860a6e00e18006803860efa00e1826380386105e00e1806b80386062e00e1803680386065200e1814180386021600e18136803860a6a00e183848038605fa00e183c2803860a4200e1808280386064a00e1810d80386127200e1815180386031600e180c0803860a3e00e181888038601b600e1800081ad201af00d1006bc003401af01cb006bc101c01af021b006bc1fac01af0537006bc24e401af01af006bc0ad401af0a13006bc079401af01b7006bc289401af0a27006bc288c09e900d1852680346005200d1817e80346001a00d183be80346098e00d1841780346010600d18042803460a9600d182a780346072a00d18191803460abe00d183c2803460a4200d184e480346063e00d1820180346080e00d183f5803460a6e00d1849c80346035e00d1829a8034605a200d1812080346133200d1812180346065200d1818e803460e1200d18136803460e5a00d1839180346044a00d1804e803460c7a00d1844680346052600d1845c80c4a0053000d0014c072c0053021b0014c1fac005305370014c24e4005301af0014c0ad4005309970014c00a401a301810068c173c01a3048304cc400a6001a00298526800a60efa00298263800a6105e00298082800a6064a002980e5800a60fd60029829a800a60a6e0029849c800a6056a00298188800a601b60029801480346040200d180bc8034603f200d180688035e048200d7811f8035e065200d780368035e062e00d780db8035e01ae00e180c5803860c2200e183038038602ce0584806bc003401af01b7006bc1fac01af0537006bc24e401af0999006bc14d401af024b006bc091401af0241006bc086c01af0997006bc100c01af0407006bc06bc01af02b5006bc265401af0629006bc066401af0625006bc13d401af059b006bc176c01af03fb006bc1dcc01af0577006bc099401af08bf006bc08140bf5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1050068c05cc01a309370068c281401a306090068c244401a302030068c243401a301ed0068c10cc01a3042b0068c0b1c01a3021f0068c11f401a305850068c160401a306070068c042401a3018b0068c01b401a309950068c0d9c01a303610068c21dc01a304ef0068c0cbc01a303630068c0da401a3066f0068c153c01a307310068c226401a300db0068c237c072900cb849c8032e043600cb80148032e134200cb80068032e080600cb83f58032e0a6e00cb80d78032e056a00cb833f8032e13fa00cb82e78032e132a00cb81f88032e030200cb80658034602e600d18502803460bde00d1810b815da019702b50065c0414019700290065c24e40197021b0065c2684019707eb0065c14dc0197) (ReplayFast.packedGroup 2 0x40c1fac010302b50040c0034010305370040c24e4010301af0040c14d4010300cb0040c0924010308190040c020c010300870040c020401a300850068c086c01a300290068c268401a3024b0068c19dc01a302430068c08fc01a309990068c091c01a302410068c0b4401a301cb0068c100c01a3))))
def a5 : List (Nat × Nat) := [(20,0x6082dc13c03f), (64,0x6082dc12203f), (101,0x77030416e03f), (107,0x7f03e01ee0e605f027c13408e), (133,0xfe07003381740ac054024010007102a00e8060020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d8070801f60206007d8150801f602ea007d803e8025e132a009780cc8025e07f2009780ca8025e0692009784b08025e06c2009782a68025e09de009781b18025e060a009781af8025e0682009784be8025e0a9e009782a38025e0a42009780558025e0066009783878025e08da009781ca8025e0a7e009782e28025e13ae0097825d8025e111a009781b58025e018e0097804e8025e02560097807381c4200fb0103003ec05d400fb02a1003ec00a400fb00e1003ec24e400fb0409003ec268400fb07eb003ec14dc00fb01af003ec0ad400fb05cf003ec27f400fb02a7003ec14d400fb03e9003ec0f8400fb03ed003ec063400fb0183003ec025c00fb05c5003ec041400fb0479003ec079400fb0681003ec066c00fb082f003ec263c00fb0201003ec01f4021702bf0085c1b840217069f0374401f60106007d8043801f600fa010b825d8042e001a010b815a8042e0212010b82a78042e0a96010b84e78042e112e010b84908042e13c2010b84be8042e00e2010b82908042e13b2010b84818042e070a010b827d8042e12c609668084c1fac021305350084c0e540213052d0084c134c021307750084c0e640213055f0084c0e6c021304bd0084c25dc0213092b0084c01c40213034f0084c14a4021303030084c0cb40213033f0084c225c021305210084c1c3c021308b7048040416127201058204804161342010583f5804160a6e010580d780416056a01058014804160b9e010581f480416012e010582e280416097601058163804160306010580818041602ea010581508041601c201058006804160a6a010581a48041612c2010581b08041609de010581978041606c6010581828041606be010581b5804160a9e010582908041601560105801b804160e1e010580388041602560105807380416072a0105840c8041614220906804bc24e4012f0409004bc2684012f07eb004bc14dc012f01af004bc0ad4012f0029004bc173c012f0183004bc0634012f03d5004bc040c012f0175004bc0a84012f00e1004bc27f4012f0407004bc0034012f0535004bc0a6c012f0105004bc2584012f0361004bc0d94012f04ef004bc0cbc012f0363004bc0c14012f035f004bc1d2c012f054f004bc157c012f0521004bc02ac012f0037004bc1c3c012f0753004bc1d8c012f0395004bc1474012f04d3004bc2044012f0399004bc0e6c012f00970084c07b4021301970084c263c021309770084c22e4021307230084c0a4c0213009d031e4025e09de009783878025e060a009781508025e054a0097837d8025e0682009782ec8025e142a009782238025e08ba0097804b804260aa2010982ef804260a0e010981078145a020b01030082c05d4020b02a10082c00a4020b00e10082c24e4020b04090082c2684020b000d0082c0a9c020b07eb0082c14d4020b04790082c1a04020b07550082c20bc020b09510082c25f4020b095f0082c021c020b00830082c0edc020b09cf0082c14a4020b034d0082c0d64020b06c70082c0c0c020b032d0082c0cfc020b054f0082c225c020b00e70082c1c3c020b05210082c22dc1201010380148040e01c20103849c8040e0812010384d08040e0fd60103829b8040e035e0103815a8040e0b9e010384fe8040e0556010382038040e001a010381538040e0a6a010380658040e07aa010381f48040e0306010382378040e0b86010383b08040e09720103825d8040e12a2010384be8040e0e96010381db8040e139e010382948040e069a010381ac8040e0d8e010381818040e065a010384a98040e0d02010382a78040e112e010384548040e13f6010380738040e0e1e0103803c8040e067e010382908040e116e09008070c24e401c304090070c268401c307eb0070c14dc01c301af0070c0ad401c305cf0070c27f401c304070070c003401c302a70070c05cc01c300cb0070c0f5401c303e90070c0f8401c3046f0070c170c01c306830070c1d8401c3074b0070c1a0401c306090070c084c101d00cb82048032e080600cb84ca8032e07f206908040c0a8c0103025f0040c1824010304570040c0644010303e102cf400a6127200298204800a6134200298203800a6001a002983f5800a60a6e002980d7800a60a6a0029815a800a605a200298120800a6048a00298124800a6049600298123800a610320029833b800a6010a0029803e800a6010e002980148020602e6008184e080206124a00818502802060c120081823780206058e008183b08020607de008184a88020612fa008183a580206132a008181db80206139e008182948020606b2008181a8802060d8e008180f28020607c20081809d802060a9e008182a380206040600818234802060696008181ca802060a7e00818218802060326008184118020613ae008182d680206067e008184828020606ae0081809080206016e0081808c8020601be06608014c020c005300870014c02140053000d0014c1fac005305370014c24e4005301af0014c14d40053010b0014c01c40053034f0014c273c005305290014c0d34005306c70014c0c0c0053054f0014c225c0053070f0014c22dc00530521040d400360fd6000d829b800361272000d80d7800360a6a000d815a800360436000d808280036001a002980e5800a60052008184d080206019600818168802060482008181228020604920081812580206048e0081811f8020604860081840c802060cee0081804280206010e0081804180206010200e180858038600da00e180818038603ca00e18070804220217092b0085c0e3c021703870085c20b40217030f0085c0e34021703850085c12f4021709d90085c11ac021706c50085c1c3c021703990085c1fd4021705210085c134c021709650085c0e540217081b0085c153c0a950109815a80426128e010980db804260b0a06068081c14d4020705370081c0d840207054d0081c21dc020704ef0081c0c140207035f0081c153c020708990081c14840207070f0081c22dc103500e184a380386036e0a308068c0d840215) (ReplayFast.packedGroup 3 0x57f0088c085c022305f50088c113404bd010b80068042e12fa010b851080c52020b01e50082c100c020b04070082c1cd4020b06170082c12c4020b09030082c1694020b04290248401ce00e6010580378041600e203288039c0d6400e70073018a4040e1272010380cc8040e001a010383f58040e0a6e010380d78040e056a010381208040e0506010382f48040e07ea0103830a8040e0e6a010384be8040e14420314804bc0034012f07eb004bc14dc012f0939004bc06bc012f02b5004bc0c5c012f0349004bc224c012f0077004bc2064012f028301b5401f60812007d8201801f6080e007d8006801f60fd6007d829b801f61272007d80d7801f60a6a007d815a801f61342007d8014801f613fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x403003ec102400fb007d0088c025c022304790088c07940223082f0088c01cc022302410088c0a0c022301030088c26540223010b0088c1cd40223076d0088c0414022306170088c265c02230a1f0088c240c022305e90088c173c0223042f0088c10a40223019b0088c0f84022303ed0088c06340223098f0088c16240223022b0088c174c0223) (ReplayFast.packedGroup 0 0xfb000d003ec1fac00fb0537003ec24e400fb01af003ec0ad400fb))))
def a6 : List (Nat × Nat) := [(6,0x30416e03f), (20,0x1de0ce06082d413e03f), (57,0xfe05b027808203f), (62,0xce06082d407e03a), (64,0x4001e20ee076034016c0b0053828012208e), (75,0x1820ba05a827807e03a), (101,0x5f02d816a0ab050027c11c086), (104,0x7f038019c0ba05602a012008003880e8060020), (112,0x1dc0c105a827c12203f), (129,0x7f83041780bb04f022c10803f), (130,0x4001fe0ee06b030417c0bb05a82c013c090), (132,0x1a741fc0e5070033816c0ac054024010005002080fc060020), (133,0x2000d7060827810803f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x983b6800260b4a0009820380026001a000980d780026083a00098210800260136000982d3800260b1e00098133800260276000984178002605ba0009828d800260336000984c7800260326000981398002603c600098211800260fa2000981468002607aa000981588002605b6000980078002600f6000980108002600160009801f800220137000d004dc0ad40137080d004dc14d4013708c7004dc004401370893004dc0c5401370979018b401ee051e007b837c801ee0822007b82f2801ee07be05ce8011c11540047022f02c440086101a0021829b800861272002181208008605060021815a800860eda0021800680086035e0021829a80086082a002182d2800860b020021820380086083a002182108008604ee002182cc80086118e002180088008611260021818a8008612f203168008c1cd40c19000b80068002e069a000b81818002e062a000b80088002a001302b50004c2034001305370004c0a0c001309390004c09040013076d0004c0034001304450004c1624001305d30004c074c001301fd0004c20bc001302dd0004c1c7c001307470004c0b1c0013051b0004c0ac4001302db0004c0764001302af0004c00ec001300410004c15240011000f8382826320017082f0005c0b6c001707770005c01f40017000d0005c24e4001702a70005c2034001705350005c0b5c001705290005c0c0c001706690005c1b1c0017033f0005c0cb4001703570005c225c001708a90005c01ec0017086b0005c037c0017094b0005c17c40017000b0007c00ac001f03b50007c00840cc50009829f800260fd60009803e80026105e0009809e800260a6e000981418002612720009812080026056a000983b680026001a000982c48002611da000981508002602460009825780026053a000983bb800260eb20009816b80026035e00098153800260a6a000980048003e0f0a000f818f8003e139a000f83848003e05fa000f81368003e0ca2000f81908003e0626000f81888003e1296000f82ac8003e0ae2000f80028003e016205688004c14fc001309d70004c0b2c001307590004c14d4001305370004c277c0013000f0004c0afc001302510004c1684001302b70004c002400470023004dc0bfc01370339004dc150c01370331004dc0cac0137033b004dc04bc013709d5004dc23cc01370033004dc1f8413dd0023815f8008e13be0023829f8008e13ae002383ac8008e0a6a0023829b8008e0046009b804d8034e061600d382928034e102e00d381868034e060e00d380978034e0dba00d383218034e0ab600d382a58034e11e600d3805881f2a013702bf004dc14d401370537004dc00dc0137009b0069c11c401a7001d0069c28fc01a707db0069c147401a7054b0069c225c0a41009b81658026e0eb2009b829a8026e0a6e009b84158026e02c2009b81d38026e0c7a009b804d8034e013a00d3806e8034e11e600d380698050601d60141832981c2a01a7063f0069403760a6a00dd81b98037606e200dd81b7803760ca600dd842d821f201a7047b0069c0dec01a709d30069c0de401a703950069c216c0a5d0023829a8008e0192002380698008e0c96002384158008e02c2002381d38008e004600dd801b828aa004705350011c14dc004708170011c0c34004703010011c0c1c0047054b0011c037c004708f30011c18fc0aa1000984ef800260a6a000980118002606160009829280026061a0009817f800260ab60009809780026001200dd805a803760ace06408011c1d64004705350011c05040047064b0011c20ac004701610011c0e9c0047015d0011c031c00470023006ec027401bb015f006ec00dc01bb00dd00b2c001c0ce5015f819c8057e1472015f842d80cd202bb063d00aec230402bb003301954050601920141800e8050611820141819c8050614720141819d80506015a06dc8007c277c001f05350007c14dc001f025f0007c1874001f02cf0007c269c001f07d50007c0504001f015f0007c0574001f082b0007c11c4001f001d0007c2304001f032b0007c003c0665015d80ae805960c7a01658460805960066032a80aec031c02bb009b00aec007402bb047b00aec192c02bb016100aec057402cb082700b2c0dfc02cb037900b2c0e0c02cb012f038b4058610d2062280afc0c2c02bf052500afc205c02bf030d00afc0c2402bf02ff00afc156c02bf054b00afc04bc02bf07cd00afc002402bf00b502b3405760136015d800e80576013a015d823d805760c96015d81d3805760cea015d8329805760126087c80a0c1f540283030700a0c14640283037300a0c0dbc0283036d00a0c0dd40283033100a0c0d0c0283052100a0c003c028300bb00a0c00dc0283090100a0c14740283009b043d404f605ba013d816d804f60a6a013d829b804f605be0992809dc24e4027702b5009dc17a4027703e502e64040e056a010383f58040e0a6e010381418040e1272010381208040e0e6a0103830b8040e0ec2010383b68040e001a010380d78040e0a6a010384ca8040e0c6e01038081804ee0332013b8151804ee08b6013b80f4804ee03d6013b82ce804ee0b3e013b82c4804ee095e013b8463804ee03ae013b8499804ee0462013b820a804ee0822013b82e9804ee08e6013b8264804ee0fb204b48091c1fac024705370091c0a0c024709390091c09040247000d0091c06bc024702b50091c0f44024703d30091c0bac024702e50091c13ac024705e30091c01bc1289011983f5804660a6e011981418046612720119812080466056a011983b680466035e0119829a804660222011981e88046607ae011981ee8046610be011984aa8046605de0119816680466042e011982fa8046608b2057c8088c0ad4022307eb0088c14dc022302830088c24e4022302410088c1cd4022306170088c1d840223000d0088c06bc022302a70088c14d4022309970088c12a40223094d0088c2604022304ed0088c173c022306810088c231c022309950088c0f840223060d0088c17bc022301e90088c0a4c0ba9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x980c98002603b6000982cc800260012000b80eb8002e0306000b824d8002e0b9e000b82228002e0452000b81ef8002e0932000b816f826420013080d0004c14dc001302830004c0ad4001309390004c06bc0013000d0004c20640013082f0004c0b740013051b0004c09040013010b0004c040c0013013b0004c076c001305990004c1f5c001304ab0004c26040013076d0004c00240017027502c740026101a0009829b8002605060009808580026001a0009849c80026035e0009815a800260b4a0009820380026083a0009821080026013600098417800260b4e0009816e800260b1e0009828d800260e420009808180026101a0009829b800261272000981208002605060009815a800260216) (ReplayFast.packedGroup 2 0x5c2034001705370005c24e4001702410005c0ad4001707610005c1d6c0c2d00098406800260a6e0009849c8002604820009814180026056a00098085800260eda0009800680026035e0009829a80026105e0009840c8002605b60009816e800260a3600098081800260276))))
def a7 : List (Nat × Nat) := [(4,0x3fc1820a104f021008003f), (5,0x10007f835813603f), (7,0x3b818e0b605802a010803f), (8,0x3fc1ac0be05e02ec16409a), (17,0x1ee0f107483581920b6), (61,0x7702f81600af0540284120089), (77,0xff06b03041780b404f026808203f), (129,0xff06b03041760b404f021810803f), (136,0x7f83581820bb05a024410803f), (140,0x7f835819c0c105d82d012203f), (145,0x7f838019c0c104f024010a03f), (157,0xee05802a810e03f), (158,0x3661a405a02b01500a5), (176,0xb403a00e006c014006)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73850d801ce0fd60073801f801ce021e00738006801ce020600728041c1fac0107003f0041c043c0107077d0041c0ca40107012f0041c00340107008300394043e0fd6010f829a8043e0a6e010f849c8043e056a010f814a8043e0136010f81218043e0222010f83be8043e063e010f81918043e09a2010f81948043e05ca010f817e8043e064a010f82a58043e0156010f82a78043e072a010f83978043e021e0133808a804ce025e013380d7804ce001a01338005804ce0b9e01338069804ce062a01338417804ce0a5e013384bc804ce008e0133816d804ce015e0133818b804ce007a01338336804ce09da0133806d804ce132a013380c180c42025f07eb0097c143c025f078b02914043e0efa010f82a58043e0a9e010f81ca8043e05ca010f82688043e063e010f849c8043e0fd6010f829b8043e0486010f81648043e0a6a010f815a8043e021e012f806e804be0c82012f8321804be0a5e012f8161804be0166012f83e5804be01a6012f818c804be040e012f83e0804be0f1a09bc8088c2614022308970088c27840223052102534040e001a010380058040e105e0103816e8040e0a36010383f58040e0a6e0103849c8040e035e010381218040e007e010381538040e0a6a010380418040e1306010384c28040e1496010384d28040e0a8e0103844b8040e13c2010380608040e09da010383408040e0a42010380558040e0a3a010385178040e0066010385158040e01ba010381aa8040e00ee0390806ec04cc01bb00af03204020e001a008380058020e105e0083816e8020e0a360083816d8020e0eee008383f58020e0a6e0083849c8020e035e008381218020e007e008381538020e0a6a0083818a8020e0efa008383c28020e063e008382688020e0652008381728020e05fa008381928020e00b20083801d8020e0a96008382908020e134a008380558020e0a92008382a78020e09da008383408020e0a7e008381ca8020e0a3a008381898020e139a008383978020e11160083806381c5200e700730041c143c010700d30041c0b24010700870041c026c010500d384be8034e14360314804dc277c04d90087818e8021e069a0087803b80e12010707eb0041c00fc0107000b0041c20bc010702dd0041c0b6c0107000d0041c14d4010705370041c13a4010700830043c0ca4010f03590043c0c3c010f03910043c2614010f0a4b0043c28a4010f003d0043c010c010f003b0043c04cc010f00af0043c1514010f06410043c14ec010f01150043c2754010f066d0043c03ec0fc1008383f58020e0a6a008382748020e007e008380068020e0016008384178020e05ba0083828d8020e05620083816d8020e0eee008380958020e09fa008380738020e114e008380418021e062a008783be8021e0f0a0087818f8021e064a0087802c8021e0076008782a58021e0a42008785088021e0a92008782a78021e0c82008783218021e0a7e008781ca8021e139a06f68041c1fac010705350041c039c0107012b0041c0034010709390041c261401070a4b0041c01dc010708970041c22a4010707e90041c148401070a110041c02bc0c81003f849f827ca000702b50001c24e40007000b0001c20bc000702dd0001c076c000707eb0001c14dc000701af0001c17a40007013b0001c2654000703f70001c265c000709a50001c0a54000705cd0001c0084000701df0001c07ac000701e70001c07a4000701dd0001c11e4000702b10001c0034000705350001c24b4000709330001c0614000706970001c0a84000704ab0001c161c000705790001c1d34000702c50001c15d4000709a70001c186c0007098f0001c23cc0007022d0001c1ba4000704d90001c000c007f0785001fc1344007f0329001fc0c74007f02fd001fc0c84007f0521001fc13f4007f00e7001fc0164007f0a1103214000e0fd60003829a8000e0dd2000384178000e0eee000384c28000e14960003844b8000e1242000385178000e13c2000382908000e13b2000380198000e0a3e000383fa8000e007e0003803b8000e070a000381c68000e06ee000381c88000e012a000380018020e015a0083806c81f22007f09cf001fc0d64007f07a9001fc1ec4007f034b001fc1fa4007f054f001fc04ac007f00e7001fc247c07290021800580086105e0021816e8008603be002180ed8008608f200218006800860fd60021829b800861272002180d780086056a00218120800860506002182e5800860b9a0021809d8008612ea002181518008608b6002182cf800860206002182c480086107e08568005c0034001707eb0005c14d4001705370005c24e4001702b50005c0214001700870005c020c001700730005c0084001700690005c0904001702830005c034c0017006f0005c0d3c001709cf0005c0bac001705290005c153c0017010b0005c00fc001705470005c225c001703950005c002c01370735004dc0444013708c7004dc026c01bb0103006ec148401bb04d3006ec14bc01bb0617006ec167401bb0525006ec079c01bb01eb006ec0f5401bb0399006ec0b1c01bb04b1006ec12cc01bb019b006ec129c01bb06c5006ec147401bb039b006ec12f401bb0351006ec14b401bb088105164034e0fd600d3829b8034e001a00d380398034e050600d3849c8034e048200d380348034e004200d380418034e010e00d380428034e0a6a00d3815a8034e062a00d383be8034e0f0a00d3818f8034e05ca00d384be8034e0a9600d382908034e007e00d380058034e0e6a00d380888034e0a9e00d384638034e013600d380818034e0c2e00d382ce8034e05fa00d381ca8034e03ce00d380f58034e07aa00d382588034e096600d380cd8034e0d8a00d382698034e0a5e00d381898034e0a3a00d381908034e063a00d381368034e073200d384458034e073600d38440812f200d300210034c224c062d003f8406800fe0a6e003f8141800fe0216003f849c800fe035e003f8120800fe056a003f803e800fe012e003f848980412004300690010c01ac0629) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd30081c01cc020707eb0081c14dc020702890081c24e4020701af0081c00fc020705350081c0ad40207077d0081c1e140207031f0081c0b94020702fd0081c0164020703150081c152c0207077b0081c1484020700ab0081c00f4020700410081c153c020705490081c0e540207053f0081c14bc020709cd0081c040c021f02950087c026c021f02430087c17a4021f05cf0087c13b4021f01db0087c2654021f051d0087c1f5c021f01830087c0e8c021f05590087c0c44021f00050087c02c4021f0569031d4040e0a7e010384e68040e063e010380418040e001a010380698040e0efa010382a58040e0a9e010381ca8040e0a5e010380058040e105e0103816d8040e062a010380208040e007a010383f58040e0a6a010380558040e0f0a010382908040e00b2010384e58040e05ca010381948040e09a20103816e8040e0a6e0103849c8040e035e010381538040e056a010380818043e0486010f84d28043e0bd2010f82e78043e09da010f83408043e03b6010f84ca8043e0a3a010f829e8043e0fae010f80c18043e1116010f82ac8043e0622010f80028043e016205688081c020c0207000b0081c1ddc020703950081c1cbc020707eb0081c14d4020700ab0081c0034020702c90081c021c020700e70081c2844020708b70081c2464020708d103264020e0fd6008382878020e0a46008384388020e0efa0083809780ca200e707eb0039c020c00e700730081c143c020708710291401ce0106) (ReplayFast.packedGroup 0 0x81c020c0207000d0081c002c0207082f0081c0b740207051b0081c0b6c0207))))
def a8 : List (Nat × Nat) := [(1,0x2000ee06b030417a0bb054827810803f), (5,0x60827808203f), (16,0x1fe0c105e82ec13c03f), (31,0x3480b404f02400c2021), (52,0xba05b027808203f), (57,0x3f81f00b404f02400c203f), (65,0x7f030013c03f), (67,0x1fc0ce05b027809c03f), (77,0x67027812000f), (105,0xd705b02780c203f), (110,0xb001e40e206102f015c0a0020), (129,0x3f816809e048018407e01e), (136,0xfe04800fc03e00f), (151,0x31183000fe03f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x735004fc1fac013f0523004fc0b6c013f0529004fc010c013f054b004fc153c013f0395004fc0084013f031f004fc14bc013f04d3004fc0e64013f04bd004fc0b94013f0537004fc24e4013f0241004fc00fc013f0535004fc0ad4013f06b7004fc01dc013f04b3004fc2694013f0619004fc185c013f0703004fc09640bed00778057801de0a6a0077817e801de007200778055801de0f0a00778290801de026e0077829b801de01360077818e801de017e0077806e801de022a00778508801de01da06948039c1fac00e705370039c24e400e702410039c12cc00e709a504f2400de0fd60037829a800de0a6e0037849c800de035e00378006800de001600378004800de105e003784aa800de05de00378171800de02460037816e800de10ba0037810582152004307eb0010c143c004304f10291400761436001d83f5800760a6e001d849c800760006001d812080076007e001d829a80076056a001d844b800761242001d84f0800760a42001d805580076094e001d800280076003a00218526800860a1e0021829180086026e002180358008608ce0021843b800860a9e002181ca800860e3200218507800861412002183208008611d2076c800ec0014003b0a03000ec286c003b0759000ec0024003b050f000ec01a4003b006f000ec12fc003b050f000ec01bc003b09cf000ec153c003b07eb000ec148c003b02dd000ec14d4003b0137000ec1394003b0897000ec1484003b04a7000ec02ac003b0537000ec24e4003b02b5000ec0304003b0a0f000ec0374003b0887000ec14ac003b0355000ec09fc003b001d0010c1c840699001d83f5800760a6e001d849c800760482001d850d80076056a001d813f800760eda001d8133800760a46001d816e800760e3e001d83a380076045e001d829a800760a1e001d809b800760156001d806080076112e001d829080076094e001d8507800760c86001d8162800760c82001d81e080076111e001d806e800760772001d82af80076072a001d8269800760732001d825e800760736001d839a8007605b6001d8501800760a8e001d800e8008607aa0021828e8008600420037809d800de04a6003780d5800de0c3600378516800de131e0037847682202004307eb0010c14dc004309390010c090400430a1b0010c0ad40043027f0010c1db4004302670010c0304004304d30010c0e64004304bd0010c0e6c004305350010c02ac0043019b0010c064c0043098f0010c28b4004308ed044040076057a001d828780076026e001d844b800760a42001d8253800761242001d8501800760eb2001d84ca800760afa001d8148800760042001d800e800de011200378325800de1252003781d781ee2004302bd0010c0b0c004303950010c134c004303990010c12f40043039b0010c02ac004309210010c280c004302c90010c1934004308eb0010c0a3c00430a0b0010c25dc0da5000983f5800260a6e0009849c80026056a000980d78002600160009814180026001200218417800860b2e0021816e800860042051a8002c280c000b07eb0002c14d4000b05370002c0ad4000b02a90002c00e4000b00330002c143c000b0a2f0002c0a0c000b0009049a4000e0fd60003801f8000e05920003829a8000e0a6e0003849c8000e00e6000380418000e001a000380058000e0512000380698000e0206000384c28000e0222000385258000e13c2000380028000e010e000382bc8000e000600378019800de006e00778517801de114a04de8001c1fac000705350001c02ac000709850001c2484000709d90001c225c000705210001c020c0007000d0001c034c00070a4b0001c0304000709830001c002c0007082f0001c0b740007051b0001c1ddc000705370001c0a24000709390001c06bc000702b50001c000c00ef02d1003bc091c00ef0999003bc284400ef010f003bc027c00ef009d003bc193400ef028f003bc01dc026704df0099c075c026704730099c1a5c0fb1007783f5801de0a6a00778055801de0c7a007784c2801de112e00778290801de018200778508801de00ee01338251804ce146a013381d2804ce025601338238804ce078206408087c0b44021f07eb0087c14d4021f05370087c28dc021f06550087c1584021f08ab0087c0efc0c810077804a801de00020077832a801de013a064c8001c1fac000705350001c02ac000708970001c1484000705370001c24e4000701af0001c002c000709310001c00340007082f0001c0b740007051b0001c034c000702890001c0ad4000700770001c1474000704a30001c0f54000700170001c0254000706370001c0a8c000700030087c137c021f00010087c158c0c99000383f58000e0a6e000381448000e00160003849c8000e035e0003815a8000e0006010f80eb8166200ef07eb003bc14d400ef00ab003bc225c00ef0521003bc030400ef0547003bc20bc00ef02dd003bc24e400ef02b5003bc0e7400ef051f003bc04ec00ef01e3003bc078400ef01db003bc064c00ef07d7003bc28bc00ef0a2b003bc12bc00ef088b003bc108c00ef009d003bc1d3400ef02bb042d400160fd60005829a80016130a000584f08001601560005844b800160a4200058060800160a8e000580888001613060005800680016105e0005816e800160a3600058158800160eee0005829b800161272000580d780016054e0005815a800160486000584d2800160bd2000582e78001609da000583408001603b6000584ca800160a3a00058517800160fae000582cc80016031a000580c18001600660005825780016055e000584188001609be0005851580016053a0005803b80016097a000581cc8001609a6000581ca800160a9e000584148001613f20005844a80016000a010f805881aca00ef0983003bc24e400ef09a5003bc1fac00ef0537003bc090c00ef00c1003bc0b7400ef051b003bc0ac400ef02c9003bc14d400ef0561003bc22ac00ef092b003bc190400ef0643003bc01dc021f08750087c02b4021f08fd0087c27d40f65) (ReplayFast.packedGroup 3 0x45829080116063e0045816d80116079e004582af8011605ba0045809b801160a6e0045849c8011604820045801f80116056a00458069801160a5200458034801160a5e004580228027e0082009f80218027e0e6a009f804f8030604fe00c1838f803060e4200c183b6803060f2600c18163803060e8e00c1804d80306063a00c1813380306012600c1818c80306045e00c1805f80306100e00c1806380306019e00c18508803060fce00c1831e803060cca00c184bb80306062600c1814980306056600c183c680306032600c184ce817ca017f09a7005fc21fc017f078d005fc083c04bd009380568024e012600bf82b68221a013f0003004fc034c013f02c9004fc00dc013f050f004fc01a4013f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6bb004fc1994013f0977004fc0c44013f028f004fc0c64013f02af004fc1e34013f0181004fc08cc0b7d004582a5801160a9e004581ca8011609a6004581cc801160736004581648011600060045801b801160042004583f5801160a46004583bd801160a920045829f80116139a00458287801160a6a0045817e80116007200458055801160f0a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7eb004fc14d4013f0039004fc1e14013f0521004fc148c013f02db004fc0f3c013f055f004fc14dc013f0939004fc031c013f00cf004fc2844013f06db004fc1934013f) (ReplayFast.packedGroup 0 0x4fc143c013f))))))
def a9 : List (Nat × Nat) := [(1,0x1fc0b404f02400c203f), (2,0x18881fe0b404f00fc062011), (4,0x3fc1820b605a027810803f), (14,0x188816809e048018407e01f), (16,0x311830007e01f), (27,0x3fc1c00c105a027812003f), (34,0x188c16c0b404f02400c203f), (57,0xff067832410803f), (59,0xd2033813c09003c81d80c205702080dc04001e), (73,0x3580ec07103081780ae04f0248104040016), (79,0x38b96982c20c005b827810005e028013c07e03c010007802200e), (95,0x4001e20ee07403981b80cd065032413c01e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b50000c092c000302150000c17340003013b0000c1b8c000302a30000c147c000300170000c0254000300010023c15940ce500058004800160fd60005829b8001612720005815a800160482000581408001609620005830b80016000a004783158011e141a07428002c12c4000b07eb0002c14dc000b02b50002c24e4000b02410002c18bc000b02810002c0b5c000b00090002c0074000b02db0002c0f3c000b055f0002c14d4000b00470002c2544000b097d0002c2834000b0a1d0002c09a4000b026f0002c10dc000b04410002c0edc000b09cf0002c0bac000b03030002c0d54000b03570002c0ac4000b04790002c26fc000b05290002c153c000b0005002cc04b400b307b7002cc225c00b30395002cc148400b304d3002cc129c00b30399002cc0164013f039b004fc16c4013f0501004fc1d14013f09e7004fc08dc013f07c1004fc1ea4013f034b004fc1afc013f0977004fc0884013f04df004fc06b4013f022d012f4011e056a004783f58011e0a6e004781408011e1272004781208011e09620047830b8011e00120047800e8011e05ba0047816d8011e0e6a004780238027e0372009f82148027e0856009f82738027e00d2009f80d781662008f02b50023c1fac008f05370023c0a04008f09390023c0904008f04b10023c185c008f074f0023c1cec008f07350023c1d9c008f062f0023c0b74008f05350023c27ac008f071f0023c146c008f02ad0023c2934008f01c70023c06fc008f050f0023c0084008f001b0023c124c008f006b0023c225c008f09210023c2784008f08770023c1eb4008f03670023c1484008f054f0023c129c008f03950023c14bc008f0047004fc0164013f0769004fc015c0b61005982a780166072a00598269801660732005981cd801660f6e0059816d80166079e005982af801660a6a0059829b80166041a0059801e8016612ee07a8802bc10540b050047843b8011e0a9e004781ca8011e09a6004781cc8011e07360047844b8011e0a42004782538011e0f6e004783f58011e0a6a004783d68011e1242004785018011e05b6004781e78011e0abe0047829b8011e1272004780398011e10fe004784cf8011e0f52004781ae8011e018a004784bb8011e0e460047804e8011e10b2004783268011e09be004781478011e035a05be8004c000c0013001d0004c0b74001307eb0004c14d4001305370004c24e4001302b50004c1df4001307850004c0c8c001304d10004c0b94001302fd0004c0c840013054b0004c14840013055f0004c153c001303950004c134c001303990004c0e6c001304bd0004c131c0013077b0004c15240013053f0004c2734001300090023c143c008f00830023c00e4008f06c30023c0904008f02810023c18bc008f08b50023c12c4008f09eb0023c1c7c008f009b0023c0c74008f07090023c185c008f04450023c111c008f09770023c1adc008f07270023c00f4008f00450023c011c00af049b002bc1dbc00af074f002bc071c00af01bf002bc0c5c00af05b1002bc017400af0415002bc156400af004d002bc199400af0089002bc1a9c00af06db002bc0c4c00af0311002bc06ac1145004783f58011e0a6e0047849c8011e0482004784be8011e0f8a05288022c12140ed1003d829a800f60a6e003d810a800f60422003d8442800f60a56003d8398800f60202003d806c803fa0013077d0004c0074001304c70004c1dec001305490004c152c0013054f0004c0e54001304d30004c0e64001304bd0004c000c001303210004c0bf4001309cb0004c0b94001304d10004c0c7c001302dd0004c0b6c001307eb0004c14d4001305370004c24e4001302b50004c06bc0013000d0004c002c001300590004c0a2c001304ab0004c227400130009001ec0c54007b051b001ec24d4007b0931001ec042c007b0933001ec2924007b01eb001ec0ca4007b0047001ec00f4008b053d0022c1adc008b052f0022c0c44008b00870022c026c008b07090022c1cb4008b03270022c039c008b00df0022c036c008b00ff0022c045c008b01070022c19b4008b03bf032a400760fd6001d841780076001605228001c1fac000702c90001c000c003b0407000ec100c003b05a5000ec0074008b05230022c139c008b04c703be400760fd6001d829b800761272001d815a80076035e001d800580076105e001d816e800760852001d82158180a00070003000ec00740ef9000383f58000e05920003800180116006e004582918011605ba0045816d801160a6a0045828780116026e0045829b8011612720045812080116007e0045815a801160a9600458010801160ef6004582a78011605ca0045817e801160a92004581ca8011601560045829f8011609a6004584e68011607320045825e80116008a005781568015e0e360057802e8015e00ae009f804f802ee109600bb8193802ee018200bb835b802ee020600bb83fd802ee063a00bb84d2802ee00e600bb8295802ee016600bb831c802ee0176010f818d8043e041209b48081c143c020707eb0081c14d4020700390081c1e14020705210081c04dc020702c90081c14dc020709390081c033c020706650081c0abc0207004b0081c0134020703110081c1564020704dd0081c0604020701ad0081c0ffc020700bd0081c1a2c020706890081c15ac0207052b0081c142c12dd00c183f5803060a6e00c1849c80306048200c1815a8030604fe071e804fc0b24013f0003004fc00dc013f050f004fc1fac013f0523004fc0114013f02ad004fc1c6c013f005d004fc152c013f054f004fc0e54013f04d3004fc0e64013f039b004fc0084013f077b004fc1524013f053f004fc2734013f0535004fc0bf4013f00ab004fc0b94013f031f004fc04dc013f0537004fc24e4013f0241004fc00fc013f02b5004fc0b1c013f04b3004fc026c013f031d004fc027c018307150060c1904018307fb0060c0c94018302c30060c23a4018303270060c09fc018307c70060c172c0183078d0060c09e40183098f0060c089c0d31) (ReplayFast.packedGroup 4 0x380358000e003a000380378000e1052000382a78000e072a000382698000e07320003825e8000e0736000382788000e12420003850d8000e0a5e0003838c8000e0fd60003829b8000e1272000381208000e0002000380d88000e056a000383d58000e132e000382e78000e0bd20003844b8000e0a42000383db8000e14320003800d8000e093a0003816d8000e079e000382af8000e05ba0003829a8000e0eda000383928000e038e0003822d8000e0966000383a88000e00d20003824d8000e0f52000380cd8000e0326000382608000e131e000385178000e11da000384bb8000e00620003835c8000e0f1e000384918000e1252000383218000e111e0003805e81e9a0003001d0000c000c000300090000c0004000b05310002c134c000b03950002c153c000b08750002c27dc000b038d0002c00dc000b050f0002c01ac000b006f03d84000600120001800e8000605ba000183f5800060a6a0001829b8000612720001815a80006000a0001804180006130a000180888000610e2000184c180006035e000180068000605160001844b8000613c200018085800061032000182908000614960001828d8000609560001849a8000612620001852480006113a00018499800060c020001851780006010e000180ed8000609be00018157800060b1e00018019800060836000180008005e0b72001783a8816ea000307eb0000c14d4000305370000c24e40003))
def a10 : List (Nat × Nat) := [(0,0x27812003f), (1,0x8003fc16809e030810407e01f), (14,0x6c813c03f), (30,0x65f2bf06901f80e106882000f206e02800c004000e), (34,0x2000fb07b83841a00a0), (43,0xf806c83581900a1), (96,0x1fe0f906f02d016603f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x383f58000e0a6a0003809b8000e0592000382918000e055a000380008000e1272000380018002e000a000b84d08002e0012000b84958002e025e000b80368002e1242000b83db8002e102a08dc8004c1fac0013000d0004c148c001302dd0004c0004001305350004c14dc001309390004c09040013068d0004c096c0d11000583f5800160a6a0005849c8001610c6000581668001601b60005842480b9a0007000d0001c143c000707eb0001c14d4000701370001c0b24000705230001c0b6c000702dd0001c06e4000709390001c068c0007018b0001c0604000701c50001c000c000b08630002c036c05cd000380008000e0fd60003829a8000e056a000384ca8000e07f2000382378000e0b8a000382868000e058e0003825b8000e0fbe0003837882372000307eb0000c14d4000305370000c24e4000302b50000c0074000300010001c06c4000700030002c1df4000b04d10002c0b94000b054b0002c131c000b077b0002c265c000b054f0002c1524000b03950002c14fc000b09cd0002c0014001303210004c00240017050f0005c020c001709410005c0904001707950005c17a4001705cf0005c002c001f03110007c00d4001f000f000bc0964002f027f000bc09f4002f0325000bc0c9c002f004b000bc005c003702ad000dc062c0037071b000dc26ec0037005d000dc01cc00370665000dc0c74003700cf03fd4005e0fd60017829a8005e0006001780058005e0622001780048005e01060017829b8005e001e0017813f8005e064a0017806d8005e04fa001781938005e0a1e0017801a8005e056a0017849c8005e0002001781728005e132e001780d88005e0482001782f48005e0efa001780028005e1282001781908005e0a96001782a78005e072a0017800e8005e098e001783bd8005e0a92001784e58005e09a20017818f8005e05b6001780348005e062a001780698005e0326001780218005e0a5e0017829e8005e015e001780338005e0d2a00178089821ca001f000b0007c24e4001f00010007c000c001f02e50007c265c001f07eb0007c14dc001f01b10007c0ad4001f00090007c020c001f02410007c173c001f05e90007c1df4001f00050007c2504001f050f0007c0c84001f054b0007c153c001f03950007c0074001f04c70007c0c7c001f02dd0007c0b6c001f05350007c1c94001f02c70007c12cc001f031d0007c005c001f00690007c0c54001f00d30007c003c0037019b000dc066400370041000dc010c0037052f000dc1db400370995000dc024c0037045b000dc0f8400370319000dc263c00370589000dc085c0037022f000dc17d40037044d012f4005e056a0017849c8005e0002001780018005e05ca001784cb8005e0fd60017829b8005e0362001780048005e0106001781208005e0bd20017800e8005e05ba001783be8005e098e001782e78005e0e4a001781638005e0a6a001782878005e0016001781888005e006a001783ca8005e000a001784a08005e0642001783bd8005e0a920017829f8005e139a001782a58005e0a9e001781ca8005e09a20017818f8005e055a001782338005e038e001784de8005e0e36001783b68005e0b96001782238005e00ba0017821a8005e0e82001783e38005e064a0017838a8005e00960017806781992001709390005c0004001700030005c0b94001709970005c1fac001705370005c06c4001702b50005c0024001700830005c0904001705cf0005c17a40017050f0005c0604001701830005c01a40017019904ca400261272000980008002600060009817280026132e0009800e800260efa00098263800260fd60009829b8002603620009816e800260a6a0009815a80026001a0009800580026118600098254800260a36000984988002611de000984b4800260f3e000984a280026113a0009849980026126a0009812280026048e000984cc8002603d60009809e80026148605a08002c24e4000b00010002c000c000b02e50002c265c000b001d0002c1df4000b04c70002c1fac000b05370002c06c4000b02b50002c0864000b04cd0002c1824000b00050004c020c0013000d0004c002c0013028b0004c20d4001309310004c18040013041702c7400160fd60005829b8001612720005815a80016048200058140800160c5e0005825880016008a06168001c0004000707eb0001c14dc000709390001c0ad4000700050001c0904000700030004c287c001302190004c0a040013062f0004c12c4001304e70004c0084001306170004c280c0013049f0022400160fd60005829b800161272000580008001603620005800e800160a6a0005815a80016010600058438800161306000584cb80016000a0009823c800261186000982548002611de000984988002612d2000983cf80026128a0009844e8002612660009849a80026048a00098123800261332000980f580026027a0009852181682000b00830002c0034000b001d0002c0b74000b079b0002c146c000b0075004b4000e003a0003816e8000e05b6000383f58000e0a6e0003815a8000e0006000582038001608060005823c80016037200058214800160856000582738001600d20005814181e62000700010001c0074000702dd0001c24e4000700030002c143c000b09810002c0034000b02f50002c210c000b00d30002c04640a35000383f58000e0a6e0003849c8000e0482000380008000e03620003800e8000e0a6a0003815a8000e093a0003800d8000e00d6000380378000e09e2000383d58000e0f62000384148000e0f6e000384908000e132e0003850d8000e0a9e000382f48000e0b9e000381ca8000e09a60003838c8000e0a5e000381cc8000e097a000380018001604b20005813f8001604fa0005835b800160d720005806e80016019a00058002800260f5a0a088002c0a94000b09390002c265c000b07eb0002c14dc000b01b10002c14d4000b01990002c064c000b09950002c28bc000b03e10002c00c4000b00df0002c019c000b06590002c0a4c0bb5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4bb0007c12dc001f092b0007c01b401a1000582698001607320005825e80016001a00058287800160fd60005829a80016026e00058164800160a460005823380016055a00058000800160a6e0005849c80016056a000580028003e1342000f80048003e1256000f80978003e00da000f84908003e1052000f83db8003e102a000f83218003e01ba000f83208003e058a000f83e58003e0a5e000f80598003e06b6000f81078003e0016000f82e78003e1332000f81218003e0ed607ba8005c24e4001700010005c26840017029f0005c1fac001705350005c14dc001702b50005c0934001701ad0005c06ac001701b10005c0344001702bd04d74000e09a6000381cc8000e097a000380068000e0a1e) (ReplayFast.packedGroup 2 0x1f07eb0007c0034001f05230007c0b74001f01c50007c24e4001f01810007c062c001f01a30007c143c001f05350007c04dc001f02c90007c0b6c001f01b90007c119c001f00010007c0ad4001f09950007c0fe4001f01950007c11bc001f05c50007c1434001f))))
def a11 : List (Nat × Nat) := [(0,0x13c03f), (1,0x6b10b002dc15607d03c818407e020), (2,0xd6216005b82ac14c07903080fc060020), (4,0xff05b829811c03f), (5,0x3f81c00d005d02c410808001f80e8060020), (7,0x74105b82ac14e08403080fc060020)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d90002c2484000b09d90002c225c000b05210002c24e4000b00010002c280c000b09a10002c119c000b08770002c01b4000b05350002c04dc000b05370002c0ad4000b09fd0002c19fc000b09bd0002c173c000b09950002c0604000b01c50002c0014004303f90010c0ff4004304df0010c12f4004305c50010c11bc004303990010c0b1c004304bb0010c12dc0043050d0010c0c3c004303850010c1bc4004304fb0010c1354004300c70010c2024004308050010c190c0043037d0010c2744004302c5043f4000e0fd6000380068000e0a460003816d8000e05ba000380dc8000e0a1e000380008000e0a6a0003829b8000e12720003815a8000e09a6000381cc8000e097a000380018008605420021800f80086108e002184d08008613720021825d800861256002180978008613c2002180d8800860016002181258008613fa0021833f800860b9e002184ca80086038a002181fc811ba001707eb0005c14dc001709390005c06c4001700010005c2684001702b50005c26cc1385000382698000e07320003825e8000e001a000382878000e0fd60003829a8000e026e000381648000e0a460003816d8000e05ba000380dc8000e08ce000380008000e0a6e0003849c8000e056a000380018002e001600218120800860976002180078008610960021835b800860d720021800d8008605e6002182028008607b6002181ec8008609f200218501800860c2600218290800860ef6002182a4800860a7e002184eb80086004200338284800ce0b9a003382c9800ce052a003380a7800ce0296003380c0800ce05d200338279800ce05e200338378800ce05c600338173800ce120200338408800ce018e08388010c1fac0043000f0010c0034004305230010c0b6c004302dd0010c06e4004305370010c0ad4004309390010c0904004300010010c12ec0043084b0010c290c004305350010c094c0043025b0010c095c004308b104f14006e0fd6001b829b8006e1272001b81208006e001a001b82918006e05ba001b80008006e0a6a001b815a8006e1342001b84fe8006e04b6068c8005c000c001704d30005c0e64001704bd0005c00340017050f0005c1fac001705350005c04dc001702c90005c148c001702db0005c0b74001701b90005c119c001702ad0005c0004001705370005c24e4001702b50005c24ac0017012f0005c01b400170a030005c2484001708290005c1edc001707ad0005c2684001708150005c153c0017000b000dc27f4003702d1000dc092c00370243000dc1ea40037001d000dc0a5c003704d7000dc26cc1385000b83f58002e0a6a000b829b8002e04ba000a800bc1fac002f0535000bc14dc002f0939000bc0ad4002f0469000bc09340bcd000382698000e07320003825e8000e001a000382878000e0fd60003829a8000e026e000381648000e0a460003816d8000e05ba000380dc8000e08ce000381568000e00020003829b8000e12720003815a8000e00060017835b8005e001e001784958005e025e001780368005e1406001784908005e1052001783db8005e0f5a001784d08005e000a0017840a8005e0a9e0017800b8006e0f52001b80738006e003a001b814b8006e0362001b826b8006e0b9e001b800d8008611de002181258008601aa002184d981fba003b0897000ec1484003b0921000ec143c003b0137000ec0b24003b0525000ec1c3c003b0919000ec2844003b0643000ec1904003b03b105054005e1272001780008005e13420017814f8005e0fd60017829a8005e0a6e0017815a8005e057a001781218005e135e0017812e8173a001f07eb0007c0034001f05230007c0b6c001f02dd0007c06e4001f00010007c12ec01810005849c800160302000580c580016001a00058287800160fd60005829a80016001e000584ca80016032a04f28001c134c000703990001c12f40007000d0001c143c000707eb0001c14d4000701370001c148c000702db0001c0b74000701b90001c119c000702ad0001c0004000705370001c24e4000702b50001c0014000702a90001c03d4000700fb0001c00e4000700350001c01fc000707ad0001c01b40007092b0001c0904000704bb0001c19fc0007084b0001c1ae400070003000bc0454002f0121000bc11d4002f072b000bc02dc002f06f3000bc02bc002f066d000bc0b4c002f05c9000bc093c002f0259000bc20ec002f09a1000bc26a4002f0637000bc060405fd000582698001607320005825e80016001a00058287800160fd60005829a80016026e00058164800160a460005823380016055a00058000800160a6e0005849c80016000a001780678005e01aa0017800b800760cca001d802e800760f56001d81b0800761342001d8007800760012001d840a800760036001d812e8002a003707eb000dc003400370523000dc119c003704ef000dc148400370939000dc0004003702ad000dc1eac003709a1000dc0d84003707b7000dc0b6c003703cf000dc157c003702dd000dc06e400370535000dc14dc003702b5000dc173c003702d1000dc092c00370999000dc090c003707a9000dc1c8c0037070f000dc13ec003704d7000dc26cc1385001780068005e0fd6001782918005e05b6001782878005e0a6a0017809b8005e000a001780678005e1252001782698005e07320017825e8005e05ba001780dc8005e055a001780008005e0a6e0017849c8005e056a001781578005e00960017800b8006e0036001d84d0800760012001d849580076025e001d803680076112e001d84908007609be001d82a2800760f6e001d829080076035a001d829d800760b9e001d84ea8007605a2001d8125800761332001d812180076138a001d8451800760f52001d8292800760dfa06fe800dc1fac00370537000dc24e4003703db000dc0f5c003702e7000dc06b40bfd0017849c8005e0302001781738003a000b04d30002c0e64000b04bd0002c0b24000b07eb0002c14d4000b09390002c0014002f0181000bc003c002f0863000bc036c05cd) (ReplayFast.packedGroup 3 0x378036800de14060037829a800de026e00378164800de079e00378000800de0a6e0037849c800de05a200378120800de048a00378125800de048e003784cc800de047a00378121800de0fea003781c2800de014a00378010800de0066003784f0800de09ae000a8019c00e4006704fb05084008612560021825e800860732002181c2800860a9e002182a5800861242002184ec80086101200218402800860c86002183208008606fa002184e880086058a0021816180086040a002183dd8008611e2002182ee8008607e607488002c0034000b050f0002c000c000b03950002c153c000b054b0002c1fac000b05230002c0b6c000b02dd0002c06e4000b09f90002c1514000b053b0002c2754000b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f50015c1c3c005709010015c00ac008f00890023c1994008f00490023c1374008f06d50023c03ac0e0100378006800de0a1e00378001800de072a003782a7800de0a96003783f5800de0a460037816d800de05ba003780dc800de13f2003782a2800de0a76003784ea800de0db200378490800de13b20037844b800de0a4200378233800de10ee) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x54b0015c225c005705250015c02ac0057050f0015c1b64005709210015c2764005705210015c04dc005702c90015c148c005702db0015c0f3c005705370015c271c0057) (ReplayFast.packedGroup 0 0x15c14d4005703950015c153c0057))))))
def a12 : List (Nat × Nat) := [(1,0x35882dc0c203f), (2,0xee05b82c00c203f), (5,0x3401680a0048821007e010), (7,0x7f83e416e03f), (11,0x55029811c03f), (13,0xff05b82a810803f), (14,0xd3a622067030012007103701840bc05002780cc060020), (16,0x69c2d305801fc0f107603a81d00e5068033810007e03081780a0020), (21,0x1bb8d605a60d203f819c0c0048018407803b01800b4054029), (25,0xaa816103881b80bc0500278104040011), (27,0x7782dc0c203f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa030023c2104008f085f0023c0ba4008f06910023c11b4008f05210023c152c008f077b0023c0b8c008f00f70023c03ec008f00ed0023c03e4008f02a10023c05d4008f05c50023c153c008f05490023c12dc008f053f0023c0bc4008f09d70023c1c3c008f08b70446400de00020037815a800de132a00378256800de07d2046e800dc00ac0037050f000dc006c105d002b8004800ae0006002b84b0800ae0a9e002b81ca800ae09a6002b81cc800ae097a002b8495800ae00da002b803880d2200370009000dc000c00370961000dc153c00370395000dc134c00370399000dc12f40037092b000dc1dd40037055f000dc0004003707eb000dc14d400370537000dc0ad4003702dd000dc12740037051b000dc1024003704c7000dc10a40037042b000dc206400370921000dc180c003702d9000dc096400370287000dc0a2c00370289000dc14bc003702a1000dc26dc003706b9000dc14c400370815000dc1b3c003704ff000dc01f4003708dd000dc23840037010d000dc017c00370129032f400360012000d8001800360002000d83f5800360a6a000d829b800361272000d815a8003612a2000d84be80036076e000d81dd8003605d6000d81ac800360a52000d84e7800360abe000d844b800360a9e000d829080036072a000d80068006e13fa001b82e78006e0036002b81a4800ae00da002b8287800ae105e002b816e800ae0a36002b8214800ae0856002b840c800ae01c2002b8301800ae05b2002b812c800ae050e002b8145800ae0512002b8292800ae0542002b84db800ae06ae002b827b800ae06a2002b8367800ae09fe002b8454800ae0a5a002b846e800ae11c2002b83878284200370003000dc25f4003709cf000dc153c00370395000dc134c00370399000dc0e6c00370529000dc225c00370521000dc2544003703bb000dc157c00370009000dc0d64003702eb000dc0edc003702c1000dc0004003707eb000dc14d400370537000dc24e4003702b5000dc0ac400370957000dc066c00370193000dc066400370079000dc0cfc00370995000dc00c400370163000dc063400370183000dc11940037098f000dc003c00370523000dc02140037096b000dc01f40037052d000dc276c003704ad000dc1b3c00370109000dc23e4003708ef047a4003e0fd6000f829a8003e0006000f849c8003e0326000f819f8003e0062000f80048003e06b2000f803c8003e0562000f84e78003e0a9e000f81758003e0002000f815a8003e05ba000f823c8003e0f6e000f80f08003e13b6000f82e28003e08de000f825b8003e0542000f828680422001b00030006c25f4001b09cf0006c153c001b05290006c225c001b00090006c0d64001b02eb0006c2544001b03b70006c0004001b07eb0006c14d4001b05370006c24e4001b02b50006c0aa4001b025d0006c06bc001b01b10006c26dc001b050f0006c148c001b05250006c14b4001b072d0006c01b4001b02db0006c029c001b00e70006c1ed4001b03490006c276c001b03510006c007c003900098001800260002000983f5800260a6a0009829b8002612720009815a8002605ae0009812080026097600098004800361342000d84ac80036001a000f84be8003e12be000f82948003e139e000f81a48003e12b6000f844b8003e0a9e000f802e8003e0a46000f82908003e072a000f816e8003e09a6000f828d8003e0a2a000f84578003e080e000f84ae8003e0552000f812d8003e04ba000f80d68003e0356000f80d88003e0b92000f84738003e08ee000f819f8003e0a4a000f84fd8003e04d2000f82c68003e09fe000f80538003e0e1e000f80258003e1202000f804481992001b09390006c0004001b00090006c2684001b04bb0006c1fac001b05370006c0904001b00030006c0ad4001b000d0007c1cdc001f075b0007c1714001f05eb0007c1cd4001f040b0007c11b4001f03d50007c0fa4001f05e70007c173c001f02a50007c06ac0bb1000d849c800360002000d8004800361342000d825d800360fd6000d829b800360482000d8001800360a6a000d815a800360c2e000d830c8003604b6000d813f800360936000d822d8173a001300010004c12ec001307eb0004c14dc001309390004c0904001300030004c0ad4001304050004c1004001303d10004c280c001302eb0004c25e40013097d0004c1534001307550004c1cd40013046d0004c185c001305c50004c171c001302830004c0a040013014b02d14000e0fd60003829b8000e1272000380158000e0482000380158000e001e000380008000e097600038001800260fd600098006800260a460009816e800260a6e0009849c80026056a00098425800260012001b81e88006e07ae001b81ee8006e1406001b817a8006e05f2001b82a58006e135a001b81408006e12da001b82228006e088e001b83468006e0f8a001b82958006e029e001b82be8006e10c2001b810a817d2001307eb0004c14dc001302b50004c00ac001300010004c12ec0013084b0004c0034001305230004c119c001302dd0004c24e4001309a10004c006c00130009001bc18c4006f01c7001bc0714006f0447001bc1864006f05c5001bc1d040eb5002b83f5800ae001a002b8291800ae05b6002b816e800ae0372002b8000800ae1272002b815a800ae000a002b8015800de134200378252800de097209b88015c000c005707eb0015c0034005705230015c119c0057050f0015c0d8c0057006d01c64001614060005809780bea000707eb0001c0034000705230001c0b6c000702dd0001c06e4000704670001c143c000700010001c0a7c000705350001c14dc000709390001c0ad4000700030002c0e54000b054f0002c152c000b09f90002c21dc000b0a030002c1514000b006d0002c0174000b00550002c2684000b053b0002c2754000b00370002c0014005702a90015c096c0057025d0015c06b4005701ab0015c06c40057068d0015c137c00570a2f0015c24ac005704bd0015c0e640057002b0023c0af4135d) (ReplayFast.packedGroup 3 0xf82878003e000a000f84ca8003e13b6000f81f48003e031a000f80c18003e09c6000f82e28003e08de000f84c78003e09e6000f81638003e096e000f83a88003e0e8e000f81508003e0a1a000f80078010600e2004180208010e00860049801d80126071a0049849580126070e004981a380126070a00498187801260de20049825e8012613b200498084801260732004982a7801260aaa004982a58012601260049844b801260a8a004984e8801260a4200498387801260a760049843f801260a3a004984458012613aa004981be80126018e08088023c000c008f00010023c1fac008f05350023c14dc008f09390023c0ad4008f00370023c0bcc008f04050023c1004008f03d10023c13e4008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf83aa8003e0332000f8007800de105e00378291800de0082003784ca800de006e004381f48010e00fa0043825b81712008300090020c000c008302eb0020c01c405f5000f849c8003e0332000f80c98003e0336000f80008003e0eaa000f80048003e0006000f83f58003e0a6a000f829b8003e056a000f816d8003e05ba000f823c8003e008e) (ReplayFast.packedGroup 1 0x3e001a000f80008003e1272000f83f58003e056a000f82f48003e0b9e000f800d8003e0562))))
def a13 : List (Nat × Nat) := [(1,0x16e03f), (2,0x7f030010a03f), (4,0x1fe03f), (6,0x77035c11c03f), (7,0x7702c011c03f), (21,0x2e808203f), (32,0x21408203f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7829b8001e0a6a000780078001e001a000781268001e04960007849c8001e0486000780148001e056a000782568001e123a000780038005e04920017833b8005e047e001784cc8005e048e001781688005e0012001780018005e06a6001781ac8005e0a52001784e78005e069e0017819f8005e06a2001781818005e069a001783638005e0abe0017844b8005e0a9e001780958005e0186001784548005e0a42001783878005e072a001782698005e0e46001781cc8005e023e0017825e8005e002e001f81598007e03d2001f80f58007e095e001f835c8007e01be001f837a8007e12a2001f82c38007e0eaa001f82378007e081a001f82078007e0c02001f826c8007e124e0354800bc24e4002f07eb000bc14dc002f000f000bc0034002f0243000bc000c002f034d000bc0004002f0535000bc0934002f024b000bc00a4002f02b5000bc12b4002f091d000bc14a4002f0897000bc1c3c002f0999000bc0b44002f0521000bc0024002f0359000bc0924002f0677000bc0d44002f00c3000bc0d3c002f0353000bc157c002f06c7000bc273c002f054f000bc0e54002f0723000bc0274002f00d5000bc0c0c002f08a9000bc04ac002f0007000bc0cfc002f0203000bc165c002f0085000bc0424002f0919000bc190c002f088b000bc0754002f0293000bc0b14002f051d000bc12bc002f016f02d74001e056a000783f58001e0a6a0007829b8001e001e000780068001e0496000781248001e00020007833b8001e1272000781218001e00520007811e8001e1332000781268001e048a000780018001e003e000782568001e126a000784d88001e0056000784638001e0326000780f38001e0b360007800b8001e0b220007827a8001e0406000782f98001e0546000780be8001e02d6000780b78001e0eb60007843c8001e0e0a000783198001e095e000784be8001e0d3e000780ec8001e0a52000781968001e0606000781a68001e0d8e000781a58001e0dc60007844b8001e11ee0007800381ad2003f07eb000fc14dc003f0939000fc003c003f000d000fc2664003f0535000fc0934003f0003000fc0bac003f083d000fc25e405d9000f80048003e0006000f80008003e0fd6000f829b8003e1272000f84d08003e07b6000f81ec8003e1406000f81758003e000a000f84bc8003e035e000f82a68003e001e001f81748007e0326001f80f38164a001f09390007c0004001f09a10007c1024001f0a030007c0104001f082f0007c1dec001f05490007c14fc001f09d70007c000c001f02eb0007c25f4001f09790007c1534001f07550007c0534001f04010007c11b4001f054b0007c153c001f07eb0007c14d4001f05370007c0024001f00050007c217c001f00f70007c13e4001f05210007c053c001f02f10007c052c001f02e30007c029c001f084d0007c0bec001f00e70007c1014001f02f30007c0a54001f02b50007c003c003f05c7000fc12e4003f02f5000fc213c003f08b704464003e1272000f80008003e1342000f82048003e1406000f80208003e105e000f83bd8003e0a92000f829f8003e13ae000f82a58003e0a9e000f83f58003e0a6a000f829b8003e0012000f80028003e10be000f807b8003e09f2000f82908003e029e000f81788003e0296000f81718003e014e000f84268003e05f6000f80738003e0802000f82028003e05e6000f814a8003e0542000f80ba8003e116e088c8006c0024001b00030006c0004001b07eb0006c14d4001b05370006c24e4001b02b50006c003c001b02a90006c094c001b025b0006c0974001b01ab0006c06bc001b01b10006c143c001b05230006c0014001b002b0006c0b6c001b02dd0006c11e4001b09b70006c0f3c001b09db0006c138c001b000d000fc179c003f0199000fc076c003f01e3000fc006c003f0071000fc00ec003f038d000fc24ac003f0387000fc0d1c003f0385000fc0c3c003f06f1000fc007c006f04bd001bc2764006f0399001bc1fd4006f04d3001bc0e54006f054f001bc152c006f0897001bc1514006f0521001bc1c3c006f053b001bc1474006f088b001bc2754006f00c7001bc190c006f07e5001bc0b140b65001b82878006e0056001b81588006e0fd6001b82918006e0012001b80018006e06b2001b83d88006e09fa001b82878006e0056001b81588006e0fd6001b82918006e05b6001b80048006e0006001b829a8006e06b2001b82948006e139e001b83db8006e0f62001b83728006e0f52001b82a78006e003e001b807380072001b00010006c0034003707eb000dc14dc00370939000dc003c003701af000dc143c0037002b000dc1d5400370523000dc11e4003701ab000dc06b400370535000dc095c0037025b000dc094c00370003000dc0ad4003702a3000dc067c0037001b001bc167c006f0445001bc116c006f00370021c11b4008703ff0021c10340087040b0021c103c008704d90021c17ac008708bd0021c1ce4008707510021c16a40087060b030a400de000200378287800de0056003783aa800de0fd600378291800de08f200378004800de000a0037829a800de0a6e0037815a800de0b8a00378237800de0e72003783a8800de0c2a003783e9800de0842003782d4800de095e0037845e800de08260037820a81362003707eb000dc14dc00370939000dc003c003701ad000dc000c00370705000dc067c003702a3000dc0024003701af000dc14d4003702b5000dc143c0037002b000dc001400370001000dc148c00370479000dc276c003704e3000dc003400370755000dc0ac40037025d000dc26dc003702db000dc06c4003701ab000dc095c0037025b000dc094c003702a9000dc0fa4003703e1000dc0634003705c5000dc11bc00370739000dc1d4400370747000dc0a8400370615000dc186c003702b3000dc1f4c0037098f000dc16a400370261000dc1144003705f5000dc1ba4003706e3000dc04240037054f000dc27440037054b000dc20a4003704df000dc205c00370873000dc02340e39) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5000bc0004002f000f000bc148c002f0479000bc276c002f04e3000bc0b6c002f03cf000bc0b74002f0939000bc14dc002f000d000bc090c002f023d000bc2664002f0247000bc092c002f0245000bc0b44002f0071000bc00ec002f038d000bc24ac002f0387000bc0e14002f00a5000bc12f4002f09d9000bc0e64002f07f5000bc134c002f0395000bc153c002f054b000bc225c002f0545000bc1484002f053b000bc2754002f06d9000bc0084002f0033000bc2784002f050d00054001e1272000783f58001e0a6e000780078001e001a000781218001e047e0007829a8001e048e000781258001e049a000780018001e0002000780148001e002e000780038007e07a2001f81eb8007e07ba001f85018007e05d6001f84aa8007e0a96001f84be8007e0a56001f82be817d2002f0003000bc00ac002f051b000bc0b74105d000780078001e001a0007849c8001e0fd60007829b8001e0486000780008001e0052000782568001e0a6a000781268001e0492000780018001e056a000780038005e12fa001783aa8005e0bd60017800b8007e095e001f80f48007e0b2e001f84638240a002f0007000bc25f4002f000f000bc0ad4002f000d000bc24e4002f07eb000bc14dc002f0243000bc0004002f0029000bc12b4002f0755000bc17ac002f0739000bc11bc002f0535000bc0934002f0249000bc000c002f015b000bc1034002f0995000bc1804002f0199000bc231c0b39000780008001e0fd6) (ReplayFast.packedGroup 0 0xbc0024002f0007000bc1fac002f0535000bc0ad4002f050f000bc00ac002f))))
def a14 : List (Nat × Nat) := [(3,0x18203f), (6,0x3b811c03f), (7,0x11e03f), (11,0x7e037), (13,0x38019c0c004800fc06c030)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b80128006e01de001b82718006e115a001b83fc8006e0122065c800bc0004002f0897000bc1484002f050d000bc1df4002f02a1000bc1ca4002f00fd000bc03c4002f04a1000bc005c00370091000dc006c004f01b50013c06c4004f04df0013c2454004f06e703554006e0942001b81508006e0e52001b82618006e0a46001b84908006e0a1a001b83be8006e112e001b82908006e0006001b801b8006e13a2001b81028006e0a9e001b84fc8006e0a8a001b829d8006e13aa001b800d8009e01fa0027800b8009e011e002780488009e01160027811b8009e01e2002780798009e13b2002780148009e145e002780158009e0072002781498009e028a0027832c8009e004e051c801cc0a8400730729001cc1384007305dd001cc108c0bad00378054800de0146037e8015c0a54005709970015c204c122900298000800a6054200298394800a6046e002980a4800a6003e00298210800a6095e002982ae800a608220029800c800a60bb60029814a800a6101600298327800a6100209c6800fc111c003f0595000fc17cc003f0453000fc1a4c003f03fd02fd4006e0542001b83948006e046e001b81598006e00c6001b80308006e0aba001b85178006e028e001b82118006e0366001b82ca8006e08a605dc800bc0004002f0729000bc08dc002f0791000bc1efc002f0667000bc28bc002f04df000bc0acc002f01b3000bc0524002f017d02ca40016000200058394800160986000582918001612420005844b800160a4200058001800160a9e000584fc800160a8a0005829d8001613aa000584ec800160aa60005816d8001600360005807e8001601e20005825080016000a001782608005e1002001780528005e0146001783608005e0a62001782998005e13a20017836b8005e097a001780458005e0f22001784a18005e0f7e001783358005e0cce0017835e8005e145e001783688005e09be001781578005e0566001780278005e0d6e001780d98005e0476001780a48005e04620017809f8005e0cb6001781428005e0be6001782df8005e122a001780d28097a000b00010002c006c000b04a10002c1ca4000b00f10002c03f4000b04c30002c148c000b09210002c225c000b05210002c000c000b054f0002c27e4000b05450002c14ec000b09d50002c0b6c000b08270002c0dfc000b07190002c02a4000b09d10002c0014002f06c1000bc202c002f008b000bc1e44002f0943000bc1efc002f066b000bc199c002f06bd000bc28bc002f0383000bc137c002f02af000bc0acc002f004f000bc0e04002f01b3000bc08ec002f0149000bc08c4002f013f000bc196c002f0285000bc17cc002f05bf000bc2454002f01a5012f40016000200058394800160986000582918001605ba0005816d800160dce000580028005e070a0017800b8007e0116001f80928007e0cce001f802981912002f0001000bc1ca4002f06e7000bc06c4002f0295000bc209c002f0921000bc130c002f0523000bc0b6c002f0017000fc199c003f0127000fc1914003f0647000fc0474003f005b000fc1bcc003f03c703244006e0002001b83948006e0986001b82918006e1242001b844b8006e0a42001b80018006e0a9e001b84fc8006e0a8a001b829d8006e13aa001b84ec8006e05b6001b81e78006e05ba001b80068006e09c6001b83fa8006e0016001b80d88006e132e001b84cc8006e0a12001b84de8006e0342001b80e18006e001e001b84138006e06fe001b80048006e11aa001b800b8006e0cce001b80678006e0e2a001b84668006e0e26001b83208006e0702001b84e88006e0706001b81618006e050a001b81178233a002f0001000bc225c002f0521000bc0b74002f02db000bc1ca4002f02b3000bc0194002f0051000bc018c002f0061000bc0e0c002f0649000bc1574002f0a2f000bc0e7c002f0147000bc08ec002f051f000bc1654002f05db000bc04e40d41000f80008003e09c6000f84908003e13b2000f844b8003e0a42000f82608003e1006000f80078005e01ce001781c68005e12560017825e8005e07320017836b8005e0192001780458005e0dbe001783218005e0cd6001783338005e075a001781d982252001f00010007c225c001f05210007c1304001f07290007c2664001f04c30007c148c001f02db0007c194c001f06550007c0ae4001f07cf0007c022c001f01250007c1e44001f06670007c1af4001f0a2f0007c014c001f01970007c1914001f098f0007c0e44001f022702e8400360002000d84ec800360e52000d8261800360a46000d816e80036000a000d848a800360dce000d80058003601de000d809b80036115e000d81bf800360dae000d840080036005a000d832b800360d92065a8005c0004001706e70005c2454001709d90005c0024001708010005c03a4001706c10005c196c001706c9032b40026000200098413800261016000981bf8001e00020007838c82352000b099b0002c162c000b01b10002c265c1379000380008000e05b6000381e78000e0abe0003816e8000e0e52000381ca8000e0a5a000383678000e09a6000382608000e0732000382988000e07360003825e8000e026e000384378000e05a2000380748000e01ce000384bb8000e122a000384958000e0b16000380d88000e132e000384de8000e0bd2000382e78000e0a36000380cd8000e0332000384c78000e031a09948000c1fac000300010001c000c000b00090002c001c000b050f0002c148c000b00050005c00ac001704790005c005c001705290005c0034001709e10005c14340015000d800b80036056a000d8003800360a1e000d8015800360012000d8002800360002000d8007800360fd6000d82918003608f2000d84ed800361272000d829b80036001a001b81218006e0a6a001b814b8006e0072001a8005c000c001700170005c14a4001700070005c143c0017002b0005c1fac001705230005c11e4001700090005c0014001705350005c14dc0017000f0005c00340017024b0005c002c13c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2d8405800b6138e002d8400800b60caa002d83e78194a005300010014c225c005305210014c2484005307290014c130c005305230014c0b74005302950014c1b9c005304c10014c209c0053037f0014c134c005307190014c04dc005303990014c12f4005300270014c033c005307830014c1c54005307130014c24ac005303810014c0e0c005306890014c09f40053022b0014c09840d1d002780008009e0e52002783c88009e0f7e002783358009e145e0027826f8009e055e002781168009e02fa021e8012c0004004b002d0012c202c004b09c70012c20040ff9001b80008006e112e001b82908006e1242001b83948006e0366001b80d88006e145e001b848a8006e0dce001b80058006e00c2) (ReplayFast.packedGroup 2 0xe6000200398150800e60e520039801c800ee05b2003b809b800ee026a003b8098800ee09c6003b8456800ee0712003b81c5800ee0cba003b8130800ee046a003b8159800ee00c6003b8240800ee0846055c801cc225c00730521001cc2484007300270005400b60002002d8045800b60142))))
def a15 : List (Nat × Nat) := [(0,0x3f), (1,0x69d2aa06cc1c00ce05a024410807102a010404001f), (2,0x31103901c00d0067030016e0b404882100e204101d80c004001f), (3,0x1ac4b4c11f06002000c205402800c004001f), (4,0x2d3038019c0c004001500a004e018008003e00e), (5,0x5a62aa038019c0c005702000e205402800c004001f), (6,0xb4c55407f83901c00ce06002dc16809104201c40a805002080c004001f), (7,0x1888b4c0fe07b03901c00c005782ac14c07102f014009e03b01a00c004001f), (11,0x18881ca0e006803381800b405082441080710288104076030), (13,0xc445a607003381800b104881c40a004101d80c004001f), (15,0xec072834019c0cd05e02c015a08c), (18,0x1b14b4c554097838019c06e028008003e00e), (19,0x31105001ca0c005b82c015e08003880ec060020), (20,0x6222d303941c00ce06002dc160071037014008203b018008003e00f), (21,0x12e048823c108071037010407602d), (22,0x1b14b4c5540a0838019c06e028008003e00e), (27,0xe006701c40a2049), (28,0x31116982800e507003381800b705802840e205002080ec06001f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41824c8010603760041812380106045a09bc801cc0c4400730543001cc0cdc00730003001cc27540073053902904006607b6001981eb800661406001981758006610a2001981738006605d2001982a5800660a560019811980066030207bc8006c0004001b02a10006c1ca4001b04c30006c148c001b00190006c0034007302f3001cc1014007303db001cc1004007303d7001cc0f6400730a03001cc1eac007302f1001cc0bd4007305d7001cc152c0073077b001cc029400730137001cc05440073054f001cc152400730395001cc14fc00730811001cc275c00730029001cc033c00730791001cc199c007302e9001cc0acc007301b3001cc16540073025102ed400a61406002982a5800a605ea00298422800a611fe00298429814aa00330001000cc0a8400330729000cc130c00330523000cc0b74003302db000cc131c00330479000cc27dc003301b9000cc10bc00330429000cc151c00330921000cc16340033054f000cc0d44003306c7000cc14fc00330395000cc04dc003309d7000cc204400330017000cc033c00330905000cc190400330643000cc140c003302c3000cc2424003304ff000cc08bc003305d3000cc09fc00330359000cc039c0f05001780008005e0542001783948005e0986001782918005e098e001782a38005e0a7e001784eb8005e05ba001782158005e085a001782148005e0f6a0017816d8005e03720017823c8005e0f22001783df8005e0cd6001783338005e067e0017823b8005e00ca001780318005e0366001781ab8005e11b20017811d8005e009a001782ca8005e09fe001780aa8005e046204728006c0004001b02a10006c1ca4001b04c30006c148c001b02db0006c0034002f054b000bc14a4002f071b000bc1dec002f054f000bc1524002f0395000bc14b4002f06cf000bc14fc002f0397000bc134c002f09d7000bc14c4002f0137000bc005c00330801000cc004c0033086d000cc1ccc003307dd000cc032400330667000cc01440c9d001380008004e072a001382968004e0d9e001382698004e0a620013809b8004e072e001384008004e002600198394800660986001982918006605b600198001800660a420019824480066002a0019806480066019e00198335800660cce001981d48006600a20648800ac0004002b0641000ac1ffc002b088f000ac0eb4002b03ab000ac1bcc002b066b000ac0f24002b008b03244004e00020013800c8004e00c6001383338004e019e001380458004e0fba001383208004e0ffe001383248004e00260015800a800a60172002981e082192002f0001000bc1434002f054b000bc0a84002f0729000bc130c002f0523000bc1dec002f00170014c153c005303950014c134c005305310014c04dc005305490014c14fc005306cf0014c14b4005304670014c0c7c005309cd0014c20440053001b0014c033c005308070014c1904005306430014c1c54005307fb0014c0b0c005302c50014c0c94005303270014c0a14005302390014c00a40073029d001cc02e4007304af001cc1dc4007306f3001cc104c007300ad001cc0c640073022f001cc23c4007304d9001cc1e340073026b001cc097c00730329001cc0b440f0500298150800a60e520029811c800a6050a0029818f800a60aba0029826e800a608420029820f800a6016a00298058800a60902002982d9800a60bbe0029818c800a60a5e00298130800a608be00298117800a60e7e002983c6800a61336025e800dc000400370137000dc1ca4003704c3000dc148c00370789000dc1e4400370667000dc1444003706bd000dc0c4c003702b3000dc019400370063000dc0c4400370325000dc0c9c0037055d000dc08c400370285000dc08ec00370147000dc097c00370595000dc0b440037017d000dc235c0037099b01944005e0002001782a78005e072a001782698005e0a620017809b8005e0a920017829f8005e0d9e001782968005e0542001783948005e0986001782918005e05b60017812a8005e04a20017812e8005e0426001780ab8005e02b2001782a88005e001e0017818f8005e139a001784088005e0f5e001780678005e0f22001783358005e0cce001782888005e0626001781578005e0566001780328005e00c6001781888005e0b2a001782f98005e064e001782ae8005e0b7e001784698005e0312001782308005e02fa098e8007c0004001f054f0007c0e54001f03970007c14b4001f08010007c23fc001f00c90007c033c001f066b0007c199c001f00510007c018c001f064f0007c1924001f00130007c0054001f086d0007c0ea410cd000d8000800360a1a000d8150800360e52000d8261800360a46000d816d80036079e000d816e80036112e000d8490800360efa000d82908003613b2000d8001800360a9e000d84fc800361052000d84e7800360a8a000d829d8003613aa000d800280036057e000d81258003604aa000d812e80036042e000d81098003602b2000d80a98003613a2000d84e980036002e000d80068003e09c6000f83fa8003e0016000f84de8003e0a12000f80c78003e0376000f80e18003e0b7e000f80078006e09be001b84138006e06fe001b82888006e019e08cc800bc2484002f09d9000bc225c002f0521000bc0a84002f0729000bc130c002f0523000bc0b6c002f03cf000bc157c002f0039000bc033c002f003b000bc1304002f0029000bc209c002f037f000bc03bc0e0d00058150800160e5200058261800160a4600058490800160a1a000583be80016112e00058290800160006000582a78001613f2000582a2800160a76000584ea8001613b20005816d80016079e000582af80016000a0017800b8006e00360041801c80106019e0041801d8010609820041801480106104e004181bf8010605a200418077801060e320041838980106119a0041838a801060f5e004181c18010613a2004181c08010606f200418142823ca00770001001dc022c0077002d001dc202c007709c7001dc1b5c00770977001dc0e6c0731) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8890025c17fc0097015502ca40126112e0049829080126124200498150801260a1a0049800181df2008f02a10023c1ca4008f000d0023c03ec008f00350023c00c4008f002f0023c2454008f00190023c0aa4008f04c30023c148c008f04c70023c14a4008f077b0023c1434008f05490023c00e4008f00430023c0c4c008f053d0023c0d14008f00030023c2754008f053902904010e0302004384cb8010e0542004383948010e0986004382918010e05ba004380218011e0082004780be8011e1332004784de8011e0a12004780dd8011e033a004782df8011e04aa05da8021c265c008702a10021c1ca4008704110021c04e4008705d70021c2654008704210021c06541141004180c0801060bfe) (ReplayFast.packedGroup 2 0x4781508011e0e52004780068011e01f60047801a8011e0062004780178011e122a0047800c8011e0552004782618011e0a460047816e8011e008e004d826f80136145e004d8024801360852004d8216801360856004d802580136030a004d80c180136133a004d84ca801360b2a004d81f8816420097))))
def a16 : List (Nat × Nat) := [(2,0xc440e006803381800b705a02841220840388104076030), (6,0xe00670300142091038810406c030), (7,0x197c1c00d10670300122080028010407603401980c004001f), (9,0x1a74b500e0067030016809104201c40a804101d80c004001f), (10,0x358858018008003081780a8050018008003e019), (11,0x2800c005a8284122080038810406c030), (12,0x3c415e08503400d8058028), (13,0x31196982800d0060027812207103081780a004101d80c004001e), (20,0x5a80b0038012208504001780a0020), (28,0xd3a5fa0d9838019c0b405402781220840388104050020), (29,0x7423629698aa8141072838019c071028008003e00e), (32,0x3c416e0b305802bc1520a40470220108071), (33,0x70030016e0b005782b41520a104f0244108071), (35,0x69d07003381800a104881c4082036), (36,0x1a74c441b307003381680a104882100e2041), (37,0x1780b805a82c015a0a90530290142091)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x395002ac14b400ab06cf002ac0e5c00ab04d3002ac1dd400ab0399002ac14c400ab055f002ac0e6c00ab04bd002ac04dc00ab0047002ac013c00ab09d7002ac272400ab0541002ac200400ab0053002ac265c00ab004b002ac014400ab0245002ac266400ab023d002ac15e400ab092b002ac22e400ab017f002ac050c00ab0149002ac164400ab0551002ac15ec00ab004d002ac064c00ab0575002ac1ae400ab0573002ac153400ab07f7002ac019400ab011b002ac1d3400ab06b1002ac29140ee1005380008014e0eea0053848a8014e0dce005384378014e090e005383998014e0a4200538064822ca009f00010027c153c009f052d0027c0e54009f07750027c157c009f04d30027c0e64009f039b0027c011c009f05310027c1b3c009f04a90027c05cc009f02a10027c1ca4009f079d0027c11ac009f05210027c00bc009f03130027c013c00a706ed0029c1b2c00a703290029c014400a709150029c1aac00a7065b0029c195c00a703170029c0a9400a702a30029c06dc00a7090f0029c181c00a7059b0029c09ec1041005184cb801460482004a8027c0004009f02a10027c153c009f03950027c14b4009f06cf0027c134c009f05310027c1dd4009f055f0027c0e64009f039b0027c011c009f002f0027c2044009f04bd0027c12a4009f01730027c05dc009f07290027c0a54009f04cf0027c2454009f004b0027c0914009f09990027c0904009f023d0027c22e4009f017f0027c15e4009f092b0027c050c009f01490027c1644009f05510027c15ec009f01930027c0c5c009f07f70027c1ac4009f07710027c0134009f05750027c15cc0e99004d8132822fa009705090025c1a140097019504ca400be0002002f83ba800be0982086e800cc00040033000d000cc12a4003301fd000cc05cc003301f9000cc07d4003301ff000cc0a84003300190017c153c005f03950017c14b4005f06cf0017c134c005f07750017c0e64005f05310017c157c005f039b0017c04dc005f002f0025c14a4009700470025c00c4009709d70025c27340097046b0025c1484009704c10025c1e7410dd00318293800c6006205408023c0b44008f00e90023c25dc008f09150023c265c112100318150800c60e52003180bd800c60096003180c4800c6030e003184ce800c6132a003182ca800c607e205908017c0004005f07750017c0a84005f08970017c2484005f04df0017c28bc005f077d0017c1484005f017b0017c1304005f004b0017c21bc005f02d10017c03a4005f09150017c265c005f01830017c17a4005f019504ca40066054200198394800660a96001984e78006609be001985178006602f600198025800660312001980c380066133a001984ca800660b2a001981f881642001b02a10006c1ca4001b04c30006c148c001b000d000cc0aa4003300fb000cc00bc00330035000cc00c400330915000cc0064008f00470026c153c009b054b0026c27dc009b09cf0026c137c009b0a2f0026c14340085) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x54f002cc04dc00b30395002cc00bc00b304d3002cc0b4400b300e5002cc038c00b30399002cc17a400b305cf002cc238c00b30195002cc065c00b302cb002cc265400b3018d04c740156132e005582548015602e6005580bb801560542005583948015600960055802880156048a005584cc80156047a005582bc801561172005580bf8015602aa005580a1801560292005582c880156132a005582bd80156009a005580c980156034a005582ba801560ae6005583fb801560e9a005580b3801560b8200558220817b2006b0001001ac00d400ab000d002ac12a400ab01fd002ac05cc00ab0177002ac080400ab01f9002ac07d400ab01ff002ac0a8400ab0729002ac152c00ab0529002ac153c00ab) (ReplayFast.packedGroup 0 0x2ac015400b30353002cc273c00b3034d002cc0d4400b306c7002cc157c00b3))))
def a17 : List (Nat × Nat) := [(6,0x7003381800a104881c4082036), (12,0x169c1c00ce050824410807102080d8058028), (23,0xd6255404001b80c2054028013c04001f), (24,0x174c1780b805b82d41600a10488210058028), (26,0x188c1c00ce050824410807102080d8058029), (35,0xe8471706082dc16009104201c40de04f), (37,0x77030416e0b005782b411c084), (38,0x10007e83b01ca0e006602f016a09c), (39,0x197cb5010007003381820be05e02e016e0b0050824410808003880c0058029), (40,0xff078830416e0b005782b4122084), (41,0x358833815c08003701840bc05002780c004001f), (42,0x554080038019c0c105f02f01700b005782b414209104702100e205402080d804001f)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1320 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1320 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1320 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1320 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1320 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1320 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1320 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1320 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1320 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1320 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1320 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1320 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1320 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1320 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1320 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1320 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1320 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1320 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1320 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1320 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1320 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1320 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1320 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1320 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1320 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1320 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1320 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1320 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1320 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1320 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1320 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1320 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1320 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1320 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1320 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1320 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1320 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1320 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1320 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1320 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1320 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1320 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1320 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1320 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1320 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1320 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1320 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1320 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1320 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1320 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1320 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1320 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1320 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1320 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1320 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1320 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1320 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1320 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1320 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1320 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1320 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 54, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1320 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3958) : outRef i%2≠0 → outRef i/2<1320 ∧ newAt (outRef i/2)=i := by
  by_cases he0_31 : i<1984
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
    · by_cases he15_23 : i<1472
      · by_cases he15_19 : i<1216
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
            · have h := routePg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
        · by_cases he19_21 : i<1344
          · by_cases he19_20 : i<1280
            · have h := routePg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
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
      · by_cases he23_27 : i<1728
        · by_cases he23_25 : i<1600
          · by_cases he23_24 : i<1536
            · have h := routePg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := routePg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
          · by_cases he25_26 : i<1664
            · have h := routePg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := routePg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
        · by_cases he27_29 : i<1856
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
            · have h := routePg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
  · by_cases he31_46 : i<2944
    · by_cases he31_38 : i<2432
      · by_cases he31_34 : i<2176
        · by_cases he31_32 : i<2048
          · have h := routePg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := routePg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := routePg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
        · by_cases he34_36 : i<2304
          · by_cases he34_35 : i<2240
            · have h := routePg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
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
      · by_cases he38_42 : i<2688
        · by_cases he38_40 : i<2560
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
            · have h := routePg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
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
            · have h := routePg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
    · by_cases he46_54 : i<3456
      · by_cases he46_50 : i<3200
        · by_cases he46_48 : i<3072
          · by_cases he46_47 : i<3008
            · have h := routePg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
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
            · have h := routePg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
      · by_cases he54_58 : i<3712
        · by_cases he54_56 : i<3584
          · by_cases he54_55 : i<3520
            · have h := routePg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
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
        · by_cases he58_60 : i<3840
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
            · have h := routePg61 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3958 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3958 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3958 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3958 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3958 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3958 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3958 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3958 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3958 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3958 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3958 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3958 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3958 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3958 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3958 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3958 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3958 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3958 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3958 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<3958 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 40, newAt (1280+i.val)<3958 → wantedMask (newAt (1280+i.val))=get4 s18 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1320) : newAt i<3958 → wantedMask (newAt i)=get4 s18 i := by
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
    · by_cases he15_18 : i<1152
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
