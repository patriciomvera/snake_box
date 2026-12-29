import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x1795345c4130d20b582db4a642df0bc83a80e8f0c14d081204d353374cd932d4cb068837986a020c482f3ba07df1f770d13e38ee409f427f0a14c000a1c39f3bac1c5073844d079c8330dfc37e13e036616d836c0da85c118105c316f85bb0dd439d0e603970e103820e043780ddc376 else (if page < 2 then 0xc587156c4f312fc4230d643bd753447910d441120372456cc6aad6ad5ab1c895b1daa56a816ab3c4db743e34f8c52fd9773d5548d65c4f543dd54aa6a20f74652f155c4bb107c354d0a342cd24343536c4daf12dc41b0d465d0c0f304cc1665fb10515052f915d055b18045e7179934e else 0x34e0d3bc6cf1a0c60715ac432381317cc627a789522540911805491024c09067fc8944243600424ae15e7fbb164c564587164862018af19ec5ff163c563131c4284ab13684c1823a08cc5fb130c4270d7804c3480cf20100f01e677bddef97b91ee37b79edc7b6c0487a41e7e79dde75)) else (if page < 5 then (if page < 4 then 0x5eb97a75f571e69ae95eb5c8d6fd5c8a2675bf26b85c822655c5a25f98a9719898667b542555c8129557811a60f5566048c7351b6c46d0834221087894e44388ff126411a19b8e4e17c85ee195c630e19402e0353f2e3833fe0fc6807601c400602a8dd601bc60b15bc43643834d8d48 else 0x9a031f3c7531cfc6df1a4c617169c57b144c4df110c37a46e6d65b486cfe65e921a487923665c6b8a4566b29ad491267e06b7e45598b9ada9e199c567bd9c467ae3a9670d9d98e6a7b267a63a8985d9e58e8e783c7ab1d3c73b1bdc6db1a3c613168c577143c4db10fc3757978a6d7b7) else (if page < 6 then 0xb1a6a5da972c63b1887461d2c7791d44987263c98d26285a6195ac00193eac51946bfb1932abfaafab317759dba7739dd1774f1fac7d71d6c61f16bc44a51c71b1c63717dca372a9c9f72c1ca0729dca194d9cae9aef1f9c7d31ecc7571d0c6e3186c57f111706dc0f70264fe9a0a681 else 0x592564fb01ac05b012b005059419507d57c561957bacb9580560edd0b73939fab7139db73eada4e72dcbab66dcab4f11dc48ed234b08d237b352c1bb402c1fb322d11b086ccbb35aaf53a18e873b08e8b3a88e9440d502b353cd54ab46caaab36accb29aca5ab2ec683204c83a986a5e))) else (if page < 10 then (if page < 8 then 0x74a1d4b74c9d2b77a9df0779dde877b9df377a5defbb39cbeb456e2eb8c2e8b7312d1972f6e31b451cc0ba36d16b8b6e2fba29b636e840016e6acdd6e7adebb36ecdfb7aadeeb372ce1b7b6cdeb7a6e67691da52b2d6cb4b2cae5eb2dedd9b1598f764c98f864157f7b956e545915678 else (if page < 9 then 0xbc3a2e08b86fc1bf02faf8a9e2cd8b5ec388b46c30bd2ec33bdfaf458b56c36be6af47bdea219880af33854e132849a1c28716f6d8202081bda6f687f6dfae7ec9fbe7ee206381b606cbbfeefbacdaef47c89f1b7c82ae2ab86f2b7979eb57aedeb4a9c9eb9a9c5eb8a9c2ef8bbded2a else 0xbeaed47b502fadb50efa9b522d46c08a5219546d21952afa19536ff2be77008be7eff0c0464da94465179442d08be16513b42afd9be07006be0efd792aa4709266498928ecee9272ce7bd4ecebb3aaf4eb3b2f51bf46fec901e4089052cc2b2f6f3b8d2e3608d36357b216f12b20ef0f)) else (if page < 12 then (if page < 11 then 0x9fd2e969fd6e97c1f279e9efe7c0b9dae789f32e74b9eae449d367419d227449dd277a9dd6778bec3048c1270479abe6cd9b466d5b8dee359b52e369b6ae3cbe9efa3c10afa59a1a671990e63f98e663d98f2df6b7d6df3b7e2df7bd56df4b7eadf9bd5e5be96865b096aa5a79692d45 else 0xc2628a7c21e7d8c1eb06fc08700fbfea4318dce2e78abef797f8ef297542ecd6daae8565158025a1ade3b726d32b318d5d3222c16afd835da7d2edabb7302bc0b6eddc0b302ec0bf088a7629d3a74aed1a58a95ea57695ca5f68c4c193078a1fa876a1c2873a1ca7d09fb2e92ba52e90) else (if page < 13 then 0x2e24b792dc8b552fdcb492cd0af02b8cab829e0bf5291c9cd1a18bee10b9db27639d67754dab955bd56e55a954753894e153814df53754dc53514d152d14b052b54a1524537a3f4cfaf3eb8f9f3e04f773d88f5c3d60f263c94f193c5cf163c40f0023ac86c21607fc1fd07e4a7df0a5 else 0x99e20b8571d37f4e4939198b278e9a0e61865fdc2665f48a15f2889f51e484e51dd69a21dd698515a69770ed7db146dc3314352ed14212e55f192db5724509570d2d857295b94bbd2e24b552d12ea0b2027fc9fe2e14adb26a49a514704fa2fbc184031f2772fa8be32f40bc12ec4b97)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0xb9c2d02bb0ae6fb9baeb5b982de8b0aade7b792bd5afc2ec7afa2dc7af92dc3b93ebe7b922dbeb886be5b876dbdb862e17b856dc2a9a6a68b6ead1ab00ac01b2c6cb0affec75adfabe2af7ebdda94ead2ab42ac6ab12ac1aab6a62a952a4aa922a45a906a0ca88e78286ba1ad9a32614 else (if page < 16 then 0xa85475b890eb48a9fd8c86456b07a642b0b3ae4e4d39f177b3d4cc4a9b12b90b81a2546aa834caec4351448c8259cdc94c59b8300750595c854ae62b993077b98efcdc1d6f8abe1f03bbe27066c0e6f88c17af78bddeddebd06ddfc10303ebc53037c0d6d95c18f034c026f74c01f005 else 0x4fea72bac3140fa542b8f5015d4a84de9700af4e9ead1ea825dc425d509dfd8452ad265d91d091d3475331057a2b1615ad0c3430e3c461ee0cdc884aebd4fb933025a4941bf3ac2aa1f57357fbabb635c848002c9db98dc634116f6362b091d0dfc99d6eb086f844e4a656d6659f531f)) else (if page < 19 then (if page < 18 then 0xc83c7c008a93b23990c755d8a00b75e57726c44908aa0e73a3d991b57e39d22595812188393f1a882579225c7ed9688f8931a25a39d3cf3e5124c533179c12413271c84a848c5dfe6049e0574ba6e593b64d695f50ace8095e87fba8f29d57666583ae7c2461dce71fb8fc5fe0869401 else 0x9bf470055d6188a892d9c5b416885be16cb3480e67a8ad40e5928e5c1db2b54b604e90ad405677e9dfa07ed5ab25d79b2ca44458215fe8e3a39d8e47480fcc6c19b9510517ef567d5aa4aec48e125e5fa8b6425c95dc78496207db043dad01fa456d95f258921466441fc2bcf9eaa58f) else (if page < 20 then 0x6d69f873ac5412ac09d98b332bda30fdc08a66de6e4825eb23a90e70959db33aa5dc0ba8d271964c2a809eb04b06c65aa3ae56a3da9446997e99fa41da8e4ea8cce9858e59366ceaa2da436166626d0d69d0a9098fb166b7cc9b1fa4fea311c7db05aa7c742722298d3132d981b806de else 0x47024da70d1e0a54a9c8966dae007edfed3ce82cc7e961041da67225d957b8897835b3af259c4fe50cb9d02d5b25369d167322075e4ce53852629d592e5f797f2956082c30cad3abbc42d10ee1f8073b7d68c2139fce54b6845691a5c69c9b2e6ca0c6ab651dc67255152755addea3e))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x6c6c8f77dea915382d0bb5991ace8fcc6ac3ac1f9c50b240e50d02521298e048cd63322349fcea9ead6c907d62650e25995d8ea637f517b59cccec474326203b14e2774226497415fd2a8b8757a4e69949872c191d00ebe5ec4e2f74f5d8d1c39d06673c77c3af4874aa1ce797e52e42 else 0x97875608e073939d97e05bc96090b06ae7077df7b5bdd0e4a5286e769cd46f5dc02418d25e6c1b8593363f9f991aa42e9a421fcd4d842156442d253539f8a8e4692daaa6a4fa05e916a92c25443a4ed74fc18904336b57a8dada3a4be9b04466564aade8503dcd661ad3e5b73922377) else (if page < 24 then 0x2e40a734388bbf2c9113a04a0bca2860bc42910aac2e78b8f28e4a7042c9a4f15a8bf42768abf2f9cb072990a842710d3119b0ad6723dc902b88a833170a9f1d9cbed34d0a4b29209b729f0127534a1282148c300a801e384f82c40b1c2cd77559be39bce732214e7d24e97b37d92a40 else 0x196c9cf1a109ef278c67d2f609db27508242d447ef2f2c7012b20a772c509f92af09fa349ca6211706e228bc67e2c2cbe12a64bdc31e466909b8ab02a90bb71e3c5012cd5add2b5ee3e3c2cbe02d5078b2d4cae934a10e72f007b32bd8ac626b07b83124a382f1cd45096c7b42f6cbbe)) else (if page < 27 then (if page < 26 then 0x2fe86792f989f429ae4f716c4adf2bf0b292b84a012970bc62c54bb52cb8bd429b46826498b572cccb253abcb3119fcaed26d8be27458a943834d4b31743132fc0bfd2cc0bdd2a6cac92e9c789b48ca2319c89cb2cbcaf726b466b29b8b1c2b1cb522bb0b0e2dac6801a0cad82b04a72 else 0x2ee8b099824abd1f989f111a4b02676ca9c987cbfc28c0b0d1e589b023307b21e5e5901ee866f2c60ae45d543072c68a7468e0a6a2a44b5f97f4a96aaa14e75d4831242cd30a9ed4a4631c8acc298085d208cb2d29d4ab629d867c299ca71293cb162998b052d90b5b2c18bd93150bf9) else (if page < 28 then 0xae65d1109ccba52e50acd08989bf6c84b8c287c9c82de89cc27d4b502e1a6211e487b707dc9c7269022508a0aba2f15b42270259a697825f2cdca0720587a82c6481c1e607a709d8219270ca132dc079a2bccb9220c0b76bd40bda11a0a522830a0d9618aab206ca2597fcb3ca09ca06 else 0x331a2b94baf2fc4bb42ed8bf22b10aeb2f44b5628dcbe92bc8ab22266bab1ea8b6e3bc68132d08bb916ba9251e847b51e7d760a0f47a329649c62d78a8709dc21208f8aa91e9022f2a2145b1ef0bb85a58b712724274)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x1ea833a28c42269890b600a1da6872c601c81148f32290b762b20b3a45469b323c8c942010803a030c592abc0001f2945b9b5450f20d012755dc7fb04a8a2b28ccb202f08aea11f0c33afcc7e41786c9645acb25324d7df28c811ca9c4b392c8e710284262331347e128b47cd3130b24 else (if page < 2 then 0xd03b40e1415f0cd03822bd03b40ea41ca549e0d82514e542980007fed039cafd03b40ea2b59405f54bcbaa8161fd03917731187c620042742cd4b8c294e3ec2864be90a2340e9039bdf2e3cbde647a6c61502b642b3c7faa9c87f932bc9fd73607df605ccae1f2ca17185033f1ff0276 else 0xd0391b93ce028d2da5ab1d038b0bd03b40e814340e0dcc7cc0e5f40ed038c56294b40e2ec97f62f8340e210ec6b9b48ba016c1db228df40ea29c8ea5f517bc71e1dc729967842b6b40e08b82e478e2b65134f40e281883330ec6ab1a8448a84d97691fb06a5d039629ae1b40e2f0f40e)) else (if page < 5 then (if page < 4 then 0x1aa740e9d760812cdc28e5e669b416f8b092ad0275d03b40e29c44d5d03a7bf1fe340e64f987b2e28c2ea9d06a8a7602ef2a91ca9af9cb8987d428a881665a98824bca9f9179d03b40ed0391e07c19f7bd03993fd03915ad03833cd03a741d03b40ed038f3b8f94b361f719b2d038dab else 0xd03b40ed03b40ed03b40ed03b40ed03b40ed03b40e91fb40ed03b40ed03a1a72c2340e16c57dcd03b40ed03b40ed03b40ed03b40ed0385afd038f360986a8bd03b40ed03b40ed03b40ed03b40ed03b40e9936648467b40ed03b40e917b40ed03b40ed03b40e1bbf40ed03825ed03b40e) else (if page < 6 then 0xd03b40ed03b40e284f40e2884a25d03ab92232c6ac289dbc46f1b40e2fd9967d0399bdd03b40ed03b40e2f5c82ad039b341360273d03b40ed03ab96d039aebd03b40e2024f162cec8321def40ed039c73d03b40ed039374d03a1de727340ed03b40ed03b40ed03b40ed0396c2d03b40e else 0x6c4340e2b38694d03aca6d03ae5ed03b40ed03aaf915b340ed03b40e2b28aebd03b40e134b40e84d67f029b340ed03b40ed038eb4d03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed039fe0d03b40ed03b40e9b58c53d03b40ed03aa708fa740e8d2a621d03b40ed03b40e))) else (if page < 10 then (if page < 8 then 0xd03a195d03b40e1a6f40ed03a1efd03b40ed038a8ed038a0e1fcf40ea20740ed03b40e1a80bbed03b40ed03b40ed03b40ed0387cf2b0dffe2a1f40ed039159d03b40ed03adbfd03b40ed03b40ed03b40e80e740e1af740ed03b40ed03b40ed03b40ed038a91d039351d03b40e178340e else (if page < 9 then 0xd03b40ed03b40ed03b40ed03b40e446340ed03b40ed03b40ed03b40ed03b40ed03b40ed038371d03b40ed03b40ed03b40eb2207f4d03b40e08b340ed03b40eb8646965c2b40ed03b40ed03b40ed03b40ed039e18d03b40ed03b40ed038300d038a1f90b740ed03b40ed038b2dd03b40e else 0x2dd740e6eb740ed03b40ed03b40ed03a5ded03b40ed03b40ed03b40ed03b40ed03b40ed03b40e2f9f40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40e135340ed03b40ed03b40e98e59d3d03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03a3e3d03b40ed03b40e)) else (if page < 12 then (if page < 11 then 0x76f4a04280f40eb33f40ed03a9c3d03b40e601f40eaac740ed03b40ed03b40ed03b40e60f740ed03b40ed03b40ed039804d03b40e6cc740ed03b40e44c740ed03b40e9930c07d0382d1d03b40ed03b40ed03a6c5d03b40e5fd740ed03b40e1f4340ed03b40ed03b40ed03b40ed03b40e else 0xd03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40e98fe6412c7d7fb2d2e63e0a10b8b1fdc6a309ff40e9974285d03b40ed03b40e0c5740ed038b2bd038c13b39b40ed03ace8d03b40ed03b40ed03b40ed03b40ed03a7fa32cca0b2b6f40ed03b40e08a740e) else (if page < 13 then 0xd03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40e2b5024fd03b40e4fc02dbd03a6cdd03b40ed03b40ed039117d03b40ed03826ad03830ad03b40ed03b40ed03b40e2c7265cd03b40ed03b40ed03b40ed03b40ed03914f9b7740ed03b40ed03b40ed03b40e else 0xd03b40e25811b7d03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed038a6ad03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed038937d03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40eafdb40ed03b40ed03b40e0cbb40e)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0xd03b40ed03b40ed03b40ed03822509982830a0b40ed03b40ed03b40ed03b40e08a0a7e51cd48ca6c340e1f3b40e0cab40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40e else (if page < 16 then 0xd03b40e99db40ed03b40ed03b40ed03b40ed038b65d03b40ed03b40ed03b40ed03b40ed038c04d03b40e2100feb30a9baad03b40ed03b40ed03b40e29b740ed03b40ed03b40e6ea340ed03b40ed03b40ed03b40ed03b40e08ab40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40e else 0xd03b40ed03a674d03b40ed03b40ed03b40ed03b40ed038a62969b40ed03b40ed03b40ea7c340ed03b40ed03b40ed03b40ed03b40ed0387f2d03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40e1fa14a0d03b40ed03b40ed03b40ed03b40e23bb40ed03a675d03b40ed03b40e)) else (if page < 19 then (if page < 18 then 0xd03b40ed03b40ed03b40ed03b40ed03b40ed038805d03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed038adc2b5740ed03b40e2fd740e else 0xd03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40e) else (if page < 20 then 0xd03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40e else 0xd03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40e))) else (if page < 25 then (if page < 23 then (if page < 22 then 0xd03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40e else 0xd03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40e1f6740ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40e) else (if page < 24 then 0xd03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40e else 0xd03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40e)) else (if page < 27 then (if page < 26 then 0xd03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40e else 0xd03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40e) else (if page < 28 then 0xd03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40e else 0x340e9a0f40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40ed03b40e)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0xfc05e027007ef01780ac04f2908cca42232803400e006002901300900112805400e006002901300900112805401a007003001480980492805401a006002901300900112805401a00700300148090011a4052027004d202701280264e10fa905380a404f26053019806c02e013808800d4e037017809e9c06e029013e701b80a404f9c05e029013ee02f014809e400a0030008403c01c00c0042400a0030010004201e00e0062400a0030010004201e00e004284082021008e1020808402342041010806684042019008c1010806402319088f902c80e40330407202100cc600b0038010006402c014004460130038010006402c014004460130058010006402c01400446013005801c008003201600a46013005801c006402c0140044c81640320099902c80840331004800c0040011007003001110048014006001100700300111004801400600200088038019100480140060020008803001122051010804644042011004d101080440132202100880361008803401344042011007d1008803c0130804401e009a204f008803e3c09e02f007c7813c02200f8f017804401f3c05e011007c2019008802624092019004c480a40320099202900c802624092011004c480a402200992029008802624032011004c900c804401348064022009,0xef80ecb0e9d0e870e710e0d0da90d450ce10c7d0c4f0c220c0c0bdd0b790b4a0b1b0aed0abf0a920a2e09ca09660937090908da08ab087d08670839080b07a7074306df067b061705e805b9055504f1048d042903fa03cb039d036e0341031302e502b8028a025b022c01fd01cf01a201730144011600e700b8008a005b002d0000) else (if page < 2 then (0xa084de82135a084be82129a0846682111a0020008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f0060020a0030010004101f00e0060020a0030010004101e00e00600208203f01e80870417e04101fdf81fc07e02fbf03f80fc06f7e03f01b80bff80fc06e02fbf03f810407ffc08203f017df810407e037fe04101f80de080fc06e02ff20390148066e40f204101cdc8104072019f204101c8067c8104072029b903c80e406be407203500cf901c80d4053e408203901ac101c80d4033e407203700cf901c80dc053e408203901bc101c80dc033e407203701acdc26b37094cdc23337088cd80ec03e01c00dc06402600b4d816c03e01c00dc06402600b4d816c07601f00e006e03200b4d816c07601c00dc06402600b5b80fc06e027ee03f01b809e6a1299a84666a111f207501c80d66807401e00e006a0320120052680b401e00e006a0320120052680b403a00f006a0320120052d40ea03d01acbc2332e05700f806002f015009801d2e05701b807c03001780a804d2e05701b807c03001780a801d2e05701b807c030017809801dbc07e02f007d780bc04e00fde02f013803f780fc05e027,0xd9c0d860d700d5a0d440d2e0d180cb40c500bec0b880b240af60ac70a980a690a3a0a0c09dd09af09800952092408f608c70898086a083c080d07df07b107830755072706f906cb069d066f06590643062d061705b3054f04eb04870458042a041403fe03e803ba035602f2028e025f024901e50181011d00b9008b005c002e0000) else (0x2ac0d603b01600ae052023005aac0d603b01780ae052023005aaa14daa8526aa141aa84d6aa119f207502c8156a80d402e01600aa0520220052a80d403a01600aa0520220052e81640aa045d10388144023c40c2051008e88144092011d10388144093c40a2049008f102881340234409a049008f10288134093c40a204f008d10278124023c40a204f024d10278134023c40a204f026d102781340934f09bd3c26b4e06701b80a004f025011801d4e06701b80bc050027811801dbc09e047007ef027812c01f4d0a4d342834d09bd3426b4d094d342334c06601b00a004d02501100194c06601b00b805002681280194c06601b00b80500268110019740a204d025eb0278134097490a0d242534908cd24223c40d2051024d2019006802c014009204600452019006802c01400920440046481640a2049b204902380268812408e045be057027811f1c0ae04f023e3815c092047ce057024811f1c09e049023e7027812408f5c09e049023d1018806402a012008a04200262815409a045c502a812408b8a04d0248116a8134092045,0xc7a0c160bb20b9c0b860b700b5a0b440b160ab20a4e0a2009f109c3099409650937090908db08ad087f0851082307f507c707990783076d070906a5067706490633061d060705f105db05c5056104fd0499046b043d0427041103fb03e503b7035302ef02c0029202640236020701d801aa017b014d011f00bb008c005d002e0000))) else (if page < 5 then (if page < 4 then (0xb803c010007103701b00a0030b803c010007103601a00a0030f103881a40636f0aff883bc0e206fb703b80fc06f035019809c02eef03f81bc05ffc0de04f017f781c40de02fef03881bc09fc40de04f017f781fc0e206ffe07103780bff81c40de04fe206f03380bf881bc0ce04ffe071037819f881bc0d602fe206f035813ff81c40de06bf206902480a7c81c40d2029f20710348127c81a40ca029f20690328127c81c40d2065f206903380a7c81a40ce049b08556c00e004001840b80580280082be121af03780c005f02d015809c01eaf03780fc06002f81680ac01eaf03780fc06002f816809c01edf03f817c09fbe07f02f815ff817c0ae04fae849eb80dc03001740b40540260073740fa05d026ee81f40ba055dd02e815409bf40ba055026fd030817409b590a2d601b006002c81580a804800c6c81e40b2019d903c8164093e40b204900cec81e40b2055f205902a8066c8154092019f205902a8127081640aa049f205902b8067c81640ae049f205902b8156c815c0aa049ab8506ae135ab8467c81dc0b2057ab03580bc05802b814808c016ab03580ec05e02c015c0a4016,0xd200cbc0c580c290c130be40b800b510b230af40ac50a970a680a3a0a0c09de09b009820954092608f808ca089c086e0840081207e407b607880772070e06f80694063005cc059d056e0540052a04c6049704680439040b03dd03c703630334030502d702a8027a024c021e01f001c20194016601380122010c00f600c800640000) else (0x7f03e81ec0d7790b8de42af790aade429b790a4de42837909bde426b79097de42537908cde42237807c02000f207603a01a00b17807c02000f207603a01a00717807c02000f207603401600717807c02000f20740340160071f207903a81a7c81d40d2059f20770348167c81dc0ea059f207703a81a7dc0f207701bfb81e40ee057f207702b80dfc81dc0ce037f2077033815fdc0fe07903bff03c81dc06ffc0f207702bff03c81dc0cfe40ee07301bff03c81dc0e7ea07502a80d7d40fa07501afd03a815406bea07903a80d7d40f207502af903a815406be40ea06501af903a81940abea07d03c81d7e81e40ea035fa07903a8157e81e40ea065f207503980d7c81d40e6055fa07903a81cee2161b8855ee2155b8853ee214db88526e2141b884dee2135b884bee2129b88466e2111b802000e206e03601a00a0030b803c010007103701b00d0050b803c010007103701b00d0030,0xaab0a7d0a670a510a3b0a250a0f09f909e309cd09b709a1098b0975091108ad084907e507b60788075a072c06fe06cf06a006720644061605e705b9058b055d052f050104d204a304750446041703e903bb038d035e0330030202d402a60278024a0234021e020801f201dc01c601b0019a0184016e01580142012c00c800640000)) else (if page < 6 then (0xd505a826412baa09904a8216d4132095042ea8274132095b504e826412b600a004882381180880086802c012208e0460220021a00b0050024411c08c0086802c014009104602200214209104480474412208f008d0824411e0119104782340239c09e048023c1140860076782bc11e00fcf057827c11f9e08f043803f3c15e08f043d7824411e00fcf057824411f2208f043803ebc12208f043cf824411e087e906482a41130104081c4083020710308106040f2071020c081f40e20418103f81c40837f0bcdfc2e37f0abdfc2837f09bdfc2337e07f02000fe07a03b01b80bd7e07f02000fe07a03b01b807d7e07f02000fe07a037017807d7e07f02000fe076037017807dfe07f02f80fffc0fe06f01fff037817c07ffe07f03b80fff81dc0be03ffe07703780fff81ec0be03ffe07b037817ff81ec0ee03ffe07b03b81befa179be85c6fa161be855efa155be8536fa141be84d6fa119be03f010007d03d01d00d803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfa07b03a8177ec0fe07b035fd81f40f606b,0xc780c490c1a0beb0bbc0b8d0b370ae10a8b0a350a0609d709a80979092308f408c5089608670838080907da07ab077c074d071d06ee06bf06900661064b0635061f060905f305dd0579051504b1044d041e03ef03c1039203640336030802da02ac027e02680252023c0226021001fa01e401ce01b8015400f0008c005e002f0000) else (0x7702c015e0aa053023805ddc0be05802bc14c08e0177782bc14e08fbf057829c11f5e0ab053823fa01700b00548298148088b805802a414c0a404400a3a01700a90530290110028e805c02c01520a404400a3a4152089014f482e4152029b90548224053720b10548227a41520a5014f482a414e029e905c82a414f720b7054829edc15e0a7013db82bc14e087b7054829c04fce0b7054829edc1520a7043d782a414e027e705782a414f5e0a9053821edc15e0a9053c041c20c1050e0028413c09c04c0240041c20c1050808784142091010f08304142091e10508264043c20c1050826784142099048f0830414209de10508274123c20a104e8267841820a104ff0828413e091e1050827c133c20d90508267601700a004c8258128088b8050026412c09404400636014009904b0250110018d805c028013209604a00636017009904b0250110018d805c02801320960440063601700a004c8250110018b90508264033420990448066d813c09804b824810c016d605b027812e092043005b5c16e097043eb82dc132097d704c825c10f6e09904b821f5c13e09904bdb827c1320979f04c825c10f720b504c82575013809804a8248108014d405a027012a09204200535416a095042da827412a085,0xe7f0e290dd30da40d750d460cf00c9a0c440bee0bbf0b900b610b320b030ad40aa50a760a470a1809e909ba098b095c092d08fe08cf089f0849081a07eb07bc078d075e072f070006d106a206730644061505e60590053a04e4048e043803e2038c035d032e02d802820253022401f501c6019701680139010a00b4005e002f0000)))) else (if page < 10 then (if page < 8 then (0xc105f02f01700b00500102000c105f02f01700b00204001820be05e02c01400408003041780b805802800810106082840830106082e4083820b905081070417a0a1020e082f417204180830417e041c105f8284083820bf05c8106020ff06082fffc17e0af01fff82fc15e09fff05f82dc15ffe0bf05d82bffc17e0bb05bff830417e03fff06082fc13f820bf05780fffc1820bf057e082fc15e09fc105f82dc07ffe0c105f82df0417e0b704fe082fc16e0afc105f82ec15f820bf05d82dfe01800b905b02d0130038f905c82a4073f20b905482670417209901ce082e4152099b905a82a4073f20b905a82a6e416a0a904ce082e416a099c105c82d4153f20b905b82a6e416e0a904ce082e416e099c105c82dc153720b705a8266e416e0b5054e082e416e0b5f605c02dc1640a604b00dbd817c0b805b829812c036f705b829c12f7e0b7053825edc1660a704bfb82fc16e0b3bf05b82cc12f7e0b7059829fd01780b805a82c8148094bc05c02d41640a404a00d3d01780b805a82c8148034f405e02d41640a404a00d3d01780b805a8290128034f205d02d81660a204900cbcc16e0b5059dd82dc16a0b3be05802bc1540a604700bbb817c0b005782a814c02e,0xe100dba0d630d0c0cb50c850c550c260bf70bc80b980b690b3a0b0a0adb0aac0a7d0a4e0a1f09f009c1099209630934090508d608a708780849081a07c4079507660737070806d906aa067b064c061d05ee05bf059005610532050304d4047e042803f903ca039b036c033d030e02b80262020c01b60160010a00db00ac00560000) else (if page < 9 then (0x1ba0d50698317c81b40d40698308124052f206d03581a60c2049014bcc1ae0d5069ed835c1aa0d38083c41c20d1f0070034419c0c80480143841a2091028f883841a2051f10708344123c20d10648147841a20c9048f883841a20c9e10688334123e20e10688337841a20cd064f0834419e051e1068833c123e20e1068833f841a20cf064f0834419e0cdee06f034019e0ca063013b781a00cf065031811c04edf067832c18fd80dc06803341940c40267603701a00cd0650230099d80dc068033418808c0266e833418a04ddd066832c09bda0dd066832fa81b40cc065830811404aea06d03381960c2045012bac19e0cd065ed833c19a0cbe806c03401920c60620123601a00c90630310110048e806c032418c0c40440123a01b00d00648318110048e806c03401920c40440123a4192089024f48364192049e90688324093d20d90648317a41a20c9062e8832418e089d9064831c18bae0cf063811f2418e087023eb832418e047d7064831c10f9e0c9063821f5c19e0c9063f203501980c806283080899a0c504281175419a0c5022e4831410a045e5064831410baa0c90628117541920c5042e6832418a045cd064831410bca0cd06483175419a0c9062c001820be05e02e01600a0,0xe590e2a0dd40d7e0d4f0d200cf00c9a0c6b0c3c0c0d0bde0baf0b800b510b220af30ac40a950a660a370a0809b2095c092d08d70881082b07fc07cd079e074806f206c30694063e05e80592053c04e604b704880459042a03fb03cc039d036e033f031002e102b20283022d01fe01cf01a001710142011300e400b5008600570000) else (0x4041c20d9068c041c20dd050f083741a20a18083841ba0d1e106e8364143c20dd06c8346020e106f8287841be0dd050c041fe0e106fff037c1b40d606702780bdfe0e106f817ffc1c20df04ff0837c19e05fff070837c19fc20df06b817ffc1c20df06bf0837c1ae0cfff070837c1b7c20df06d833f841be0db06bc041fa0e106efe03741b40d406602700b9fa0dd0668177f41c20dd02ef0837419a05de106e833413bfa0e106e8337841ba0d502ef083741aa09dfd07083741abc20dd06a8337f41c20dd06df083741b60cde106e836c1abf40de06e036c1a40ca02d7c03641ac0d406402600b1f20d904c8167841b209902cfc83841b2059f90708364133c20d90648167841b20c904cfc83841b20c9f906c8354133c20d906a8267841b20d5064f083641ae099e106c835c193c20d906b8357841be0d906bef03601ae0d206302580adec0d806b834818c09602b7b03781b00d706302580adee0d7069825f5c1a60c704bef835c1a60c7dc06c03541a40c404a0153d01b80d806a8348128054f406c03541a40c404a0153d01b80d806a8310128054dd06a831412bea0dd06a8317541a60c504afa83541a60c5,0xd730d430d130ce40cb40c850c560c260bf70bc70b710b420b130ae40ab50a860a570a2809f909ca099b096b091508e608b708880859082a07fb07cc079d076e073f071006e1068b0635060605d705a80579054a051b04ec04bd048e045f0430040103d203a3034d02f702a102720243021401be0168011200bc008d005e002f0000))) else (if page < 12 then (if page < 11 then (0x3fc1ee0f303bff83dc1e60b7ff07c83dc0effe0f907b82de020fd07c83d7f01f00f507903901a8074f506a82d40ebea0e505a81d7f41ea0d505afe83d41ca0b5fd07c83d40ebea0f306a82d7f41ea0f305ac001e20ee07603a01a00b08003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e1e20e906881c6020f107481c7c41da0d1038f883b41d2071f107683a41a30107883b41d30107883bc1d3e20ef07683a7f81e00ef075039819c06eef06782bc0dffe0ef05781bffc1de0cf037ff83bc19e0afef075833c15fe20ef06781bfc41de0cf057ff83c41de06fff07883bc15ffe0f1077833fc41de0e7067ff83c41de0e7f107783ac19ff80f007683a81c80cc0367d03b81d80eb06502a80d5f00f007483981c80c80347c03c01d20e607202a00d1f00e907303901900a80347c03c01d20e606402a00d1f00f007483901900a80347c83a41920a9f10748324153d20e506482a7e41d20e5054f883a41ca0a9f10748394193d20e706482a7e41d20e7054f883a41ce0a9f1074839c1930007083781b80d80680183841bc0dc06c03401400608003841bc0dc06c02800c10007083781b80d00500182000e106f03601a00a00304001c20dc06c03401400608083841b20a1,0xeda0eab0e7c0e4d0e1e0dee0d980d690d3a0d0b0cdc0cad0c7e0c4f0bf80ba10b4b0af40a9d0a6e0a3e0a0f09e009b109810951092208cc089d086e083f081007e107b207830754072506f606c706980669061305bd0567051104bb0465040f03e003b103820353032402f502c602970268023901e2018c013500de008700300000) else (0x7f41f9fb03d7e41f1f703b7d41e9f107877c1bddd06e7641b1d702b7540a9d30297440a1cd066724091c7063704081bf05f6e4071b705b6d4069b30196bc05da905469c14da10506641319700b6540299104863c11d890044041fc0fc07c03c01800808083c41c20c18083f41c20c18083f41e20e18083f41f20e18083fc1c20c18083fc1e20e18083fc1f20e18083fc1fa0e18083fc1fa0f98003fc1f40f607702f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83ec1be0bf8003f41f40f407602f00f90007e83e81e80dc05e01f2000fd07d03b01b80bc03e4001fa0f4076037017807cfd07d83740fbfe0fd07d81effc1fa0fb075ff83f41f60f38003e41ec0f407403600f10007c83d81e80e805c01e3e41ec0f407403601700788003e41ec0e806c02e00f10007c83d01d00d805c01e3e01ee0f2073035816c076ff07b82dc0effe0f706b82dffc1ee0e705bfb83cc1ae0b7,0xad70ac10aab0a950a7f0a690a530a3d0a270a1109fb09e509cf09b909a3098d09770961094b0935091f090908f308dd08c708b1089b0885086f08590843082d081707c0079007600730070006d006a006700640061005b90562050b04dc0485042e03d703800351032202f302c4026d021601c00169011200bc008d005e002f0000)) else (if page < 13 then (0xd402a004f3809c013cc026004f20090013c3009c3009e001000276c036009da00d00275c02e009d400a0027460138c02730018009c8004c021160139802fc41ba0c10388174083de0d106081bc0a2041f106483040e2049020f883141820710228107c41820b7038810406ffe0f105481fc0e2029fd07882a40fa071014fa83c415207503880a7c41ba0a90388174053ee0c105481dc082029f506082a40ea041014f8830415207102080a7bc1820a90378104053be0c1054817c082029dd06082a40ba041014e5830415204b02080a71c1820a90238104053e20b705481c406e029c905b82a4092037014e082dc15204101b80a7c416a0a903880d4053820b5054810406a029f1060829c0e2041013fa83241320750248067d418209903a8104033e20c104c81c4082019c9060826409204100cf882dc13207101b80670416e09902080dc033aa0b504c815406a019c905a826409203500ce082d413204101a8067d415209903a80a4033e20a904c81c4052019c9054826409202900ce282a413204501480670415209902080a40336e0a904c80dc052019c1053826408202700cf883041220710208047c415209103880a4023820a90488104052011c904c8244092019008e0826412204100c8046a41320910148064023008203fe0fe,0xef00ece0eac0e8a0e680e530e3f0e1d0dfb0dd90db70d950d800d6d0d4b0d290d140d020cb90c700c270bde0b950b4c0b030aba0a710a2809df0996094d090408bb0872082907e00797074e070506bc0673062a05e10598054f050604bd0474042b03e203990350030702be0275022c01e3019a0151010800bf0076002d00160000) else (0x1c40da06bf606b025ef03580af3811c04fdc0ce027de067013f7037819fcc0e7d606be5032fd01e80d7e810407b0407a035e2031008f102080c6080c4023c4062029c405201182031014f101880bf10178046080c405f880bc053da06dbd01ed880c768037680f7d006ed012ca00df404be80c71012ed015d600df405758096ac057ac05e02ba5012e501a8097280a404ba80a404b6c027d804fe013e804e9804f3009dc0275009c680366804401b260139801e6005e046effe03f004ff00f8013f803c004fc00e0013e0030004f580ac013,0x68d066c064b062a060905e805c705a60591057c056705460525050404e304c204a104800460043f041e03fe03dd03bd03a80393037e036a03560343032f031c030902f602e302cf02bc02a9029602810260024b022a020901e901d501c201b0019e018a017701650153013e011d010800f600e400cc00aa00880066004400220000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0xfd05e82d6f416a09dfd06082f70417a0b5bd05d82d7ec17e0bbbf05d82cfc41620a9b10548247041620a9b105782a7b01780b00550290119da08ded05ede8237b414b4a08dbd052f682c6c411b7a0b1b1052f682aeac11b7a0abab052d882afac15e0abbb05782af9416a0a5b50528216a414a085b505482977c17e09fdf04f823efc13e08fdf04f825efc13e097a104f823f7413a095da05d027813809204566827411b9a091046ce824411b2208d042e3825c10f4e097043e3823c10f4e08f043cb823c10f1e089043e2825410b2a08d042e2822410b4a089042ca822410b1a089042e1028812408a04302121c10bdc0ea073fa06d026f10368137e81c40dbc40da065,0x82007fe07dc07ba0798077607540732071006ee06cc06aa0661064c06370622060d05f805e305ce05b905a4058f057a05650550053b0526050404e204c0049e047c045a0438041603f403d203b0038e036c0323030102df02bd029b027902570235021301f101cf01ad018b016901470125010300ba00a500840063004200210000) else (if page < 16 then (0x61029c1440920478228109a00a00488238110010e606b033818e0c2043015c09f840b5053828813209704a8248115840b5051026412a092045021a000ff07d83d01e40e606f03681840be05c02d415e0a204f027012408a03f00d3d01700b50590250069840a204c824812208a044c001fe0eb06f02f815e09e04e024811407ec906102881320920450227601ae0c205c02d41440a004c824812208a00c6c02e016a0a004c822010a018d806b83081700b5051028013209204502200317004001c40dc06c034013c09a030bc03e0100079034015407003500ccd016807401c00d40640148003fc1f40de05f02bc0fc06fff07e83ec13c09c049022be817c0bc05d82c81550007f03ec1e20e106e03381920a004f01fc0c004f8003041780af05001fc07e037a403200d005802a814009a0490047e83841ba0ba04f02481154806401e40d0057028013c092008a003000fe07d02080f806002088024009e04d01780800230007883a01c20cd05801c33813c090047822810c04f008f7036817c0b0057829813c09c04900ba500a803400e00520260044001820be05a82a40817807c02000fe07903a01a006e035dc06803341940c402679834c167ee0f3059fd83dc1e7ea0f3059fa83cc1a7f60f5079fe83b419bda0e5066fe83b41cbe20ed066fe83c41dbe20ed072f683ac19be20ed075fd83ac197de0eb065f3831c14fde0e7063f4839c14fee0e9073f783a41cfd20e5062fa83a41cbda0e9072f903a81cc0e4061028bcc1d7ce0e5fb06f836f7c1b60cbfb06e836f7c1ba0db,0x11db1185113c10d9106910060f060ebd0e670ddc0d860cef0c8c0bf50b840b130abc0a580a0209b9091408b0083f07e90778071406bd066606030586052f04e50474042b040903e703c503a30381035f033d031b02f902d702b502930271024f022d020b01e901c701a501830161013f011d00fb00b2009d00880066004400220000) else (0x3a01700b0054829010e028fd07883a01a00c105801c3241840a90510248114089e806082c01520a404c82200510007e83e81c20cd05e01f3fc1f60f304f027012408ae806102e016e0b0054828812408a04400a3841820be05e02e0160040ec070836c1a00cf06682300990007e83e81e80dc03e4a015006801a80c00520190046c02d414009904b0220031fe0fd07d8384142092048822b081520a50510248114086b803c00f207103601400920410185e418009004001400820380100044011820b50548298110028d8068032418c0c40548122800c0040010407c0380107883841820be05e02e01600a0f807802000f207603a01c40d806802800e00610006082d41600a004c8103c41c20990488230110010f1070828012208c0440043c016808003c81c40d8055028010406a02900a4d41e008003881b00d00500187a03041700b50590290129d40b305702ac14408a0157c02a010007903a01a00b003501800a40112805401e40d003501800a40117807c02000f207402480e0052019ee06f033c194089043813a900c8034015c0a00490220023b81bc0d0067832815c09e048022809c02f008f083741aa0ba04f02481157004001fc0fa071028013c092029be03f010007d03d01d00b91004801b40a003001000440112103901a80cc064021008af80fc04001f40f406c02a80f3081520a204c8248114089cf064831c1840a20490228109e80d506102f81780b805a82c015e0a204b825012408a01a00bbec16c0b305102480659e0cd05802bc1400910460223d01b80d806a833419209402a76037019e0cd0620230099a807d030817407401e0030013de07f038fa03081780b805a82881320920450218069e80bc05c02d413208501a5801c008003e81840aa0500248083d01aa0bc05c02d410a034c9061028812409104502274019e0c205802881400920488228110010e806c035c1a00cf06482200910007883b81d00d00386102a414409204882281137c07e02000fe07d036017c0b803f01e5301920c504281b00b805502801340190007f83ac1bc0cf05f027813809204501fbc81e20ef072030815e0a2ee07582f81600af05300bba416c0a8053828810c026,0x190a18b4185e180817a5174e16f8166e161815b5156b150714b1144e13f81387130912c0126a121311b0111910c2106c10160f7f0f1b0ec50e6f0de50d810d100cba0c560bbf0b690af80aa10a3d09e60982092c08c907fe07b5075206ef0699063606130589053304c2046c0416038c032902df0289020b018d010200ac00560000))) else (if page < 19 then (if page < 18 then (0x2000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807303901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c4600260100058024810407803800c805002380098040016008203c01c00640280110047c03a01800b405802a414809804400e0051b00b705482801320880438062a80d403e81d00b00550268124029f00f004001e40e807103601a00b005001c00c3381900c7061029c10c04f024df01f807d03c81b00aa04d020dc01e007d03c81c40a004902080c2f00f804001f40f206802a81240714c06601b00b80550268124023aa0c90628308144092045021a000ff07883b01a00cf05801c2f00f804001f40f206802c00d40335507002000c205c02c0140041d00d806803241880870244001fe0c105e02bc140040ee07682bc14c08e01749816e0af03300d805c027011001bb81c20d7068033c19208e0277402bc1520a4044021c051ae0c906383081440920450213fc1e20e106e035c1400990305c01e008003881b00d00490180046800c0040010407803800c8047f41e20e106e03601a00a00305e01f008003c81d80d005701c0066820d403a01700aa0520220053fc1c20dc06c03401400608003c41d00d005e81c2800c0040010407c03c0180067a01700b705782a4148028f806a02000f207403401600aa05202200e00294d06a01700b005502901100297c07c83d41aa08003e81b00b803cfd070828013a0940460073fc1e20ec07403841600af0387883b01c20dc066831011804c9481b007803001500900197007802000e20680280134061fa0f407403941920a40428193a183c80e5f00c004001e40ec07402c010407c03c01c00c3fc1fa0fa077038419e0b703f7e83cc1780b705a82a4069e80f305e02e016e0b505200d3f41f40f4076038417807ce805c02a414c0880146c035c1aa0c205c028814009904902281100188003fc1c20dc06b8280132060a403200f206802b813c092019008ea83241560990440216000ff07d03a41ce0be03f5f01f807d03c81b00b8055020c001fa0e106c03341920a00307f83841be0ba04e0248115e00c004802000e206802481040700290100044011840af05482941440a004c824812208a0087f83f41e20e805802bc0e10007883b81d80e80708334161fe0cf05f02bc14c02e007dc02900c803c81c40d8050027812408203000c803c011d00c205c02bc1520a20490228110028,0x1b9e19b31929189f181517b2174116aa164715e315721501149d143a13d61365130112ab1254120b119a113710e1107e101b0faa0f460ee30e720e0e0db80d6e0d0a0cb40c1d0bb90b480af20a8f0a2c09d50971090e08e9085207ef0799073606e006970600059c052b04e2048b042703c3036d02c9023f01e90185012f007d0000) else (0x10007883b01d00c904881c2000f107403401600a004882200e0010f807a83a41cc0c805401e4053c80d4066032018a0c202a813710148094046022010bfe0f207883bc1c80c20515f81fc08003f81d80bc04f02080be800c0040010407803801b80c005f7e07f03041780b8058028010007f03b017809e02fc105e02e01600a003f80fc05ffc0b604001fc0ec05e02780e006e02f014805b601820b7050026411008700c7a839412808c0440216dc1600af05482901320880147f82c015e0aa053023805dae0c905002641280880438063b41a00a00488220021fa0fb07883a41920c205102781380920457903c41d40e90648308145b00b7050026412808800c7e83ec1cc0e406102cc14409e04e0248115fc0ae04001fc0f206e02f00dc06002f014803ba01ae0d006783241320880246b834019e0c90620264110048d806b834019e0c906202200917e07f02000fe0790370178082037a0030010006d02080f8070030bc03e010007f03c81a00b005701c4001fa0ef07603981c80dc06102f014407ca6830015c080037010407c038017803a5c0ae03700f807a030017803bfc1fa0f106a82f013c09c04902280f9fe0fd07a03c417809e04e024811407cf405e02dc16a09404680d3041780b705a82bc140040f806a01640920198003e01820bc05a02c01500a004c0100071820b903c80e64e0aa03500e805c02b011002af20f203d01d80e807302900ca320ea03d01b80d806b02500aae20ea03d01b80d806b02500aa820e403a01b00d006502200926a06c01e00c00540240065c40d803c01800a804800ce060ea07303900d40660326f03681b00d706a031818409604901580a58009004001b40a004101c0080022008e106e035c19e0cd05002640c1a00c2054828814009d0488043841b80d706a833c19a0a0030780300120080038812408202901000640230e06782bc0de04e00f003c014006bf03f810007f03d01b80bc037a004001820bc05c02c014008001e00d40320119702b80dc03701800bc05400eff070835c1aa0c105002740c1c20dc06c035c19e0cd0500182500a803401240700350148047e01e00eb07483200d14008003041780b8058028010003c01c0064023c20d505e02d414009d0465e02e016a0a404a01f40f20758003fc1c20dc0678334140060,0x1a4919f21974191118ae1865180f179e172d16881625158e152b14e2147f142913c6137d12f3129d124711bd112610c310600ffd0f8c0f280eb70e2c0dae0d4a0ccd0c500bfa0ba40b680add0aae0a4a09e60982091e08ba0863080c07b3072906ac064905e6058304f904880424038c032802c5026201fe01b5011d00c700640000)) else (if page < 20 then (0x5e01f00f704001fc0f207403400e3c41d00d806783241100870246c03541820b50500264110018e806082a414c09904400a3a01700b505802a414c088bc83f00fa07903601700aa0418003fc1820b705a82c0140099ee05f02c015e0a60470236680b403e81e40700350148052f20fc04001f40e806c02e00f2000ff07d03d81c20be05d027012408a03f6c03541a00c906302200900458003fc1820bc058028007e021d505202641180880428117601aa0b5054826412c08800c6c035416e0b504c822010e0188003841bc0d806a834017409e04902280c17807c02000f2074034015c071ae0c905b829811c088043df01ea0d505a82000fa0790360170079aa0c905a8244110085ff07883b01c20d005802bc0e1aa0bc05c02d41640a401a6a830814409904a8248114086b805a82c812807d03c81d6980cc036017009e04d0220032f00f804001f40f206802b8154071fe0ee05802bc1540a602080fc06fb40c105f82bc13809204566832416a0990440217f41d80b505802a8118085d806802d4140099048822010e0180087403541a00cd0648264110048d506803341920c604c8220091a00bd0500244110010d806082d41400990440214031880b504c8244110085d706a82e016e09904a0220031fe0b0057829811c08d0177e83cc1700b705a82900694107c02000f20740340160071aa0c90520264118088042ff83f41ea0f1077830816a0a203e7503381980cb061022809e04db805a82c812807903a8154069fc0c004001fc0ec05e027810407002f0107f83c41d80e806802c00e1fe0fd07883bc1cc0e406102d414407cf606f035c192099043815bc419e0b005782a814c0910176b83501a00cc0648308132088043815409a048bc03e01ea08003c81a00b005501c4001fa0fa07983b016a07cc405a8250122088042e8033c15e09104402140217807c02000fe07903a01bc0d003f01c6302dc15e096048822010f9e0c906102c01440a004902441140880087702f415e0a603f810407f0007f83a81cc0e406f035c1840be057828813c09c04902280fda80cc05a01d00b805802a814009a04401e00e006a014ff07e83ec1cc0e4061028ba01b00d506803241840a2050024812208a0440120021d00d80680324140091044021c090010,0x19ef197e191b18b81862180c17a8174416ee168a1626159b153814d4147e141b13b8132d12c9127311f511ac114910f31090103a0fd60f650ef50e9f0e560e000d830d200cbd0c740c110bc80b650b0f0ab90a5509ff098f092c08c9083f07e9076c071606b3061c05ab0554050b04b5043703e10357030102350184012e007d0000) else (0xbe05301f80cc03f01d00d805c027011007800de00c004802000e206802801040700300100044011fe0f6078838419e0be03f7003001420980480082000fd07a03b01c20d505e01f2000ff07d03d81c20d705f01fa000fd07083601aa0d00500182000ff077037817c07903b80def20c804801a00be058028013c09203000880300114806401a00ae055028013c09a049a0030014208002080f006e03000cd002500c005402000d004101c00c005202000470835419a0c90630264110048ec070834019e0cd05d02781380920460228099c20cd05802801220880084001e20ec070833c15e070f807802000f207403881b80d806802c00e00617907802000e206e03601a0061c0c0e4071037819009f900a804c0240112008d806102e014e0a2050026412c0920450062000e106f03541a00a00305c02c01520a4047821c05140040010407803701a80c005e0208003c41d80e706802c00e1e40f107503a41840a905168827811e0860278047fc1fa0f6077037817c07ebc03e010007903b01a00b0035ee06f033c19a0c6047013ae00f003e81c40d006102800c36018a0b8050026410a018dc06783341880ab0265c01e008003881b80d0050bb05b82c015e0a604700bb8181c80d406603274238181a80cc0648003f41e80ec06d82f00f91004801400400110070022500a803c812406a0300148023a01840b805802a414c0a4051026412408aef05f82ac14408ab604001d808203e01e00e006e032018009804137040010407c03c01c00c00410007083781b00d00108064023a00c2053828814009204882341140880087403601a00c9061028812e0920450220108048fc05a02000fa074036017007803801a8090029f20d806a830816e0a2050026412408a0440063601aa0c205b8288140099049022811008600c7903c41da0e6061028a5c0ae03f819c07c03001780a401db00d006102d41440a004c824812208a0440210030010d806803081700b005102801320920488228030010f107781fc0dfe20ef06701fc0df2805401a007a0380148023841be0d705b82d416609e04e0248115e20e1061028813209204882301140108003fc1e20e806802bc0e1dc0e605f02d81600af05502a014403701700a7fc1e20e8070834019e070e106f833c17409e04e0248115da0d50648264110085,0x1a7419dd193918e3189a183617d2176e170a166515f4158314eb148813f1139b134412ad124911fd11b4112a10d3107d100c0fb50f5f0f160ec00e5c0e060da20d4c0d030cac0c560c170bd80b810b2a0ac60a3c0a000969090508a10817078006e9065205bb05720501045003ac037d034102ea026d01f00199010200ac00490000)))) else (if page < 25 then (if page < 23 then (if page < 22 then (0x5e01f008003e81e40ec05702a80e2980f006601f40c204d0220047a01b00d0064829c1100870244001fa0fa07c83981b80c205e02880f9b00c205e02e016e0b5054829c1440990490228068018a0030010004101a80c0052020ee07682f815e08e0176b02d812e092047815c06fec0de06b83541920c50610288132092045015ba01840b8054828814009204882281100280086a83241820b50500264110018e806c035419a0c904882200916e0b505782a4110028f607083781ae0d506302580add00c205482981480a2049024411402888024009a0490180080022008fc06601f40f206c02a814009a0490208033e01e00e907082e016e0b5053828013209404401a0068018f406e03601aa0cd05a82140a9e80dc06c03541920b50428152800c0040018408203e01e00475c1a00cf06483101840a204c8248114048cd064830816a0a204c82481140880437a83a81cc0d506102d4145ec0de06b83541a409f04c815bb817c0b705802bc1220870177883241840b8054829014409204500a2000e106e036019e0a00307c03c010007903b01c40d806802c0140070030e106e02f013a099042f403601ae0d506803241840a204c8248114048e0617007802000fe07903901c40a00308003c41dc0ec06482c00e1ae0d505c02dc14009904a0063fc1e20c105b8280132040e0607d03901b40cdae0d505c02d414009904b0063d01b80d806a83081700a205002641280920450150031fe0c105a82c014009902070303c81c80e206a034e082f016e0b00578280132040e806b834019a0c9061028813209204501235419a0a404c8230110085e1068030412208c0440042000fd07603841aa0b503e7f83f41dc0e106782dc13c09c04902280fdc0c0fa07903a81a80cdfe0e106082f016e0a004c8247401840af05102801240910450220021ae0c906102e016e0a2050026412408a00c5c02000f107703b01a00b004001b80d80500187b03781b00d706102e01440a004c825812408a02b0062000c105f02e0140040f807802e410007903a01c40d806802c01400830007e83d01b80a0048823811007c0086082f816a0b005002640817c07e02000fa079036017006bc20cf057828012208c0086b83241840b805a828814009904902280312e05701c409e03e01800bc054011d0057828012208c044021f541840b8053828814009904b024811408800c7403841920c404c82441100488003fc1fa0f1074034019e0b0,0x1be71b761b121aaf1a311980191c18d3187d17e6174f16ec1689164015dd156014fc147213b4135112ee128a12001183112d10ca10670fea0f930efc0eb30e1c0d9c0d450ce20c8c0c4d0bea0b390ae30a970a3409aa095408fe08a7081d07d1076e06f1066705cf051e04d4043d03bf0369030502af022501b4015e00c700640000) else (0x8802400e204d0100044011c20c906082441180880084401a00b0050022010a0500128080022008e106682c01400910438043601700a004c825010e018fb07a02f016c0b5052028812809201a00cbf81e00e606f034019e0cd06302b811c07102700be000f1070833c17c0af04701c005d800a803e81c409204101c00a40480200047903c41de0e4067821f3012006c02e014009a044018008002200c0046c033c19a0c9062022010e048b803c0100071036014009e02fa003000f207102080d40600208003f41e80d506682f00f9d00e106a83401920c2051028012409104501200217807c02000f206802b8124070037b803c0100079038814009a030014dc01e007903881340920410186002a0120080034014008203801800a40400110047a03841b00d50668310128054e806b8354192088043812008bd00e106c03541920c205102801240910450220090010d505e02ec1700b705a8290069e80bc05b82d414809401a6c035419a0c90630244110048e805782a4140091044021c0500109402a00d003701800a4048008ff07e83e41d80e6072030816a0a203e6a834019e0cd064830814409904a8248114048fd07503981920c205b82d41600a905102200680278803841820a1028004401c008f406082d415209401a4001fe0c105b82d41600a0b604c025c12408f043005ba01c20d706803241100870244001c20d806782800fa05d02afe83e41d80e106e02f016a07ce805c02bc1520a4044021f341920c205a82881320920450216000fd07c83d81aa0b804c81e2000ff07e83e41cc0dc06102f014407cc406102a414409904a024811808a042c4012004f02680c00400110045000fe07d02080e006e03001050018007d03c810406002000cdc02bc1520a4044021c051e80e1068033c19a0bd05c02d413c09c04a024811404c01a50018004101b80d406002f0107f83ec1ea0e6072030814409e04e0248115aa0cd0548250110085fd07903b41cc0c20517e83e81ca0e105e02d40f90007f83e81ec0de05781fa800c003e81e40820380180082000e106f03601a00cd05d027813809204501833c1920c205b82981440990490238114087ff07c83a01c20d805c02dc0f17807c02000f206802b80e006e019ff07702ec1600af04700bba01840b805b82c015e0a905202881320920457f83f41c20de06c034019a060d805a82a413209604402140317807c02000fe07903a01a00ae055,0x1bb01b591b031a781a2219cc1942189e182d17a3175a16c3166015fc15981541149d142c13bb135712b3125011ed113c10d9108310200fb00f4c0ecf0e380d940d300ce70c900c3a0bd70b730b100aba0a4a09e6096808eb0887082307bf076906ab064705bd0574052b04d5047e041a038202f80295022401ce013700d400710000)) else (if page < 24 then (0x10007603700f207502a804fa01600a60520220050013f806002000f206802c01540820350180082000ec0740340160070009fe035010007403601700b003c009fc030010007f03c81a00b004101b8083b01b80d0066832410a04c0034001f20ec06e02f00f8075009c6013005802080a40400139a03e41720a903a004e300e105082440f2058010004e900e106402840f20580280124088029009d501b80d406802c40e806102c004e000ec06e02f00f207502a804e3009803c8160082020009db82d416008804380a002740040010407c0380180094041ec0be05b82d414c09601b6002b810006e02080f007003701780a401dfe0da05f82dc1380138c02dc14209704381e407002000c804f841820bc05c02c014004101f80bc0270107083040fc0139a02e01680b0054829811004101c004e6c0e805b02901220880438104070028009cd816c04101c00bc052013c905b82d41320880438150030013ab03580fe07602b814809e04600b5001a00c004402000fe04101e00e00600130085c01fe0f0070832412208704001c40d8068018004efc16e04101fff02fc16e04101ffc83a81cc0e405e02e016e0a401a004fc016c08003881b00a004f02080e005e029009c641a805c02c01540a404400a4d81fe0c105f82d815c038014804f341920b00500244110010e406a033018a084009c641ac05e02c015c0a404600b40016c0b4048823c11a087037010007003001480900276c0b405701b807c0380180098048013bc03e01700a004a022010007f0340124070018009cd81dc08e04681fc08203801700a40271a085026001b8185c01e007f0268124082029fd070834019a0c40460132500a803401240820350148047e016807d03c81c40d005801c00d40480148c02600f205701c00dc0320140044401a00b00500230110050018008002200c0047603841aa0cd0620244099800a804001a008203801a80c005202000478030015008003881a00a004101c00c00520200045c41800a804001a008203801800a4040008f907b03a01b00b804081c40837c07e01f40e206102a80d7541920b705a826411008700c7083241840c105b8288132092045021c0317007802000e206802780bc023c20d706102e016a0a2050026412408a0440062e00e906482a41000710268046e00e906482a41000710360140061d00e106c03341920880428123a01820b70548298110085,0x1b611b0a1ab41a2a19d3196318e61883181f17c8177e171a168f161e15ba1563150d14a9145313c9138013021285124811ca113f10e8107810070f6f0eca0e9b0e5f0de20d4b0ce70c760c200bd70b730ac10a44099f092108f2088c083607d2074806d7063f05e9055f04bb043003cd0376031302890225018e012a00b900560000) else (0xe106482e01600a004c8060026010a804801a00b005001c00c005202000c804f8419a0b005002200260108003e01700b005002641000790340160080019009fc03601820bf050026411008003f81f40d00580140064027e20e104c8214026010f107603a41c20d506482f013c09c03e004f0015009004001a00a00410100064027100708344192090040013408202f0100064027e009004001c40a004f02680bc040011e8070835c1aa0d004401200274008003041700b5058028010003c01c0064023ee0d703c81dc0270007883a01c20b005002441100700085c01f20e905481b00c204902080c0027fe0fd07d83a01c80e106a82fc1780b0052028013c028009fc02d010007903a01a00b0038009fc02d010007d03c81a00b0019009f082f01700a905002000fe079034016008003801a80bc027f00bf05b02000fe0790340160032013bc82d80ec03e01c00dc064016e805f82f01700b705800d0050013b804401e009004001c40d805001f80c005e0200088033a01c20d506483081440a00490244114088024004298140066030010005c0280110082038010004f841920b005002301100130084d016807902a80e0027c20dd06681f00273605b02b807c038014804e000f4070833416a07c009de41a807402e01600aa05200a40014007903480a4026010b404c01f40520200098023c00f2069014804f8414207901c80a4027d2069009ca015006801a80c0032013008cd01680380098036e00f003c8134092041009c001fe0e607203781840be057828813c09c04902280fc07903b80de680b401c00c40270007883b81d00d006682c2500a803c812406a0300148066000f406a833417807c009f403601aa0d006682a40900138c01600920380100064026011e806a834019a099024004e000dc06a834013c09c03c81d4098035009cd816c07f03c80f8070037019005a800c004001e40820350180082000fd07883a01a00b0038004ee00f907482a40c204d02481040260119a02d00e804101b804ee00f003c8134092041018004f601ae0c205b82d41600a9051026412408a04400a0030013b803a41920a904001340260118c82d00e803801a80c80295009804801a00b005002080800270006e033416a07c03a804eac0d602f01600ae052027812402df00c004802000f207403401600a004101c0080022008b405401a00920410098046000f406e033416a07c009c001d00e106682c00e0013,0x1bc81b581ace1a7819d3191518cc184217c5172d16b0164d15b5157914fb147d13bf134f12df122111a4114010d0101e0f7a0ee20e7f0e350df90da20d4b0ce70c900c3a0bfe0bb50b930b2f0af20a9b09c20985092e08ca0873081007ac075606cb065a05f60592051404ca046603a8034402ed027d022601b5010400ae00570000))) else (if page < 27 then (if page < 26 then (0xf4804f4015e091046022009c0130087e83d81e20ee05f027813807e009e002800c204100c804f2416a07f02080fc050013fd06e81840bb9c08f009804401f6a0a904c81f00a8034009cd81520a704380f8070013ff05f810407e013d505a82a413207c01a004f0016c08002080f8070026010004ea414e037013804ff01700b505902500f2075009fc02d81520a704001d80d005801c004f840c2013f107082d41520a004c8100027fa0f4076037017807e03e004ee01520a604401a4050013e106682a41400880098043f41aa0b505482640695406a018409a049009fe83841700b00500100027f80d404001d00d806102c00f0027c20d505c02d41400990440063f41c20b80548280080013f107082801180880098042000fd07883841aa0bc03c81d406a013bc03e01b00d505c028013208804001e40d004901c0060027c20dd06a81f00270006082e01600a505001025009904481a009203801a80a4027b00d505f82f01700b705a829014009901a0062ac0d603f81e40bc05802b814802d4906a01700b00550290110029f00f005402000f207403881a00b005001c00c0052008f205f82cc12e0138c0160092038014808003201600a4001e20b50500264080013f9070833416a07c009cd816c0ae02080e0052013b803c01980790248104060013d403c81d40b20138c016008202901000640260118003fc1820bc05c02c015e0a0a004001fa0e1060026410007902a00e0068030010004f841b00d406482c0140088024004c021b00b805b82d414009904400600270005a82c0140099020004f841ae0c904c821c0f207702b00dc027d00d805c02c014009904400a0030013e1064828011002e0098043c41da0e805802a413208803c81d40500139b02d81520a703b00e00277007801e40d80500248104060013e106a83341920b504c825c0900138003b01c20d505e01e40ea035009ea02d00f205c02c00e00270007a038416a07c026004f841920a00470220026010e106482bc140088009804384140041018804ff80e206f017804fa01700b004b8220050013,0x17c417ae174b16db1692163c160d15d1157b152414e81492142213e61383130612e41281121e11c81172112910df108910190fb60f600f0a0e8c0dcd0d910d3a0cc90c320bc10b5d0aac0a7009ff09a8095f090808a40868080407a006ee0671060105aa052d04b0045a03d0037903080298022701d1017a012400ce009200560000) else (0x1920b704c821c0fe071037804fe016808003401600aa038009fa03b01d00e50668324148064c005b02a010006802080e005e013c004001c40dc068026810407c0380180064023800a804802000d005002080640274009404401b00d7064830016e0b505782a013209004001a00a004101c00c00520130064d816c07f03c8104070013e0607903a81a80cc0358c02600b004901c00a4027c0c0e4071036819b77004fe01ac0c004001fc0de06802c015c082038010004fe01ac08003b01a00bc05802b80e0027fc0f807803601ae0cd06002a00e204101800a4042013008dc41f00d806b828010007f034010407e02900c004ff81f00f007083701b00a004001fc0f207103701a00c005802b80f8070011f807803841b209904001fc0e206e03400e0026011b803c016a08003c81c40a004d02080c0042013008ff83f41c20cf06682800c10007f82801320710300144026011bc03e01a00b705a828010007d03401540700130085e01f00d604001e40e806801c004ec407203701a804ee20c0040010407c03c01c00c26e0a803400e006e02f0148022680b403680e00276e0b50578220050013f605f02e016e0af04c821c06d6a08803f810407e028009d5822010006c03581aa0d004c81fc0ec04902080c0052013ab03580ec05e024804f8181fc0e407103781980c93403e8154082035014804f3c1920b70578264110087a083900e806c03401940880299b830010004101f00f0070030a004a01800a804001a008203e01c00c0052008f006002b8100071037014008203e0178098041e00ae04001c40dc05001f00f405e026fd07a81e40eb4209902080840275406a01700b00550290134092014b803c017009904001c40d80500278124060013b803c017008804001c40d805002780c0050013f006402000e206c02c01400920460148047c0120071034014009e04d0178080023c20b805802800f8040009f402d4160099014004e000ff06082f0170040017004fa016e0b004c80a0027a00b00500244110071037804c0213605a826412208702080e0050013f105b82d4110087014004e500c605b829c13208804381a0070030012004ef00ff076037016a09e04e02000f807903401600700139b02e01600a9052022010e04101c00a00273607402d41600a904c822010e04101c004ed416009904401e40d2049009d501fa0f506282d40b0049009cd016e0b4058026411008702080e0027fe0f407883a41cc0bc05481f0027f00d404001e40e806802e01600aa05201c0053c2013,0x1cc51c621bff1b9c1b2c1a951a25190b18b41868181117d217ba1716169915db1536144413a012fb12a51234118f111e10e2107e101a0fdd0f940f310edb0e1c0dd20d790d220ccc0c680c040b6c0ad50a580a2909ed097c08e4084c07c2074506ef06a6064205f90589051804c2042a037802ed026201ff019b011d00ad00160000)) else (if page < 28 then (0xda06082fc16e09c049022bfc1c20c105b8264081e00b605402000f205001800bc0520130045501ba0d403e81e40b0013ff07083601920b704381580270007a03c01c20dd05a82000f80710340160092030009ff83e01e00c805002000f206803001600ae055028012408203801800bc0260110047403841ae0d006482dc16a09902400600277807883841920c604402000f207603401640aa038d603c81640aa013f106a03401920c004c824010007d03c81a00b004f02401040700300178080027fe0e106482dc16a09902b0060027fe0f10778138027b00b705a828013208800c004fa01c20d004401e40b204800c804fa01c20d004401580a8048009ec02e016e0b5050026411005602a004f8181fc0fa07b03c81d40cdfe0f1060028013208003c81a00c00510248104070030010004c023fe0fd05001800a2049009804720120079034015c0a004f02480c005e0110060023fc1c20b805b828013205600c004ea80fd07083741a80cc02c01540a404900a004e9014007f83c41900c005c02dc13208003c81dc0d004101c00c005e02100980440114806703200f206802b81240260110045001fe0f6078833c1800b705002000fc06002080e006002f009ea01f40f2075009ca41f008003c81d80d005801c5b82d414009903c8164092018009ff83c41c20d806782800c1ec0d705f02dc16a0a604c80dae20c00540240100068028010407003001780a404a0110047e035010007d03c81c40b805802a8104027e00a805002400f204902080c005e029010004fc012008003881240520250100046e00f005001e40d0060024810406002f0098046680c906102dc14409904902280fe07103781b4070013f0060024010007103401240820380148080023b00b705a8264110041010804c0237007f83c0140079034018009204101800bc026011b883fc1f00c805002000f206803001600ae05502800e0026008a4032017c0b705a828013207e03c81a00a003f017009c0300130078022e016e0b505002640ac05400c004f0016c08003f81e408203801b80a4040013c906102d4144099049022810c04c009f8030016c0a805002640f20600248104060029012004c0237807f83f41f00e1066828013208003c81a00c004901c00dc0270007f83841b80a004c81800ac013d805c02641280880208084023fe0e106482bc10e04e009f141aa0c9fa07a038416207c009fe03e01e00e1064830016a09904b82000f206c03401980a004802080e006e030013809002600ce106e835416807902080e0048013f806f03341920c004c82000fa07903a01a00820300148080027800b40400104060029010004e000ff070836019e0c90500182680b402080a40277106002a012008003c81c40a004101800bc052020008d001f80c003c8104070030010004f8181fc0fa07b0330193241620990388184082013ff07e83e41b00c905a82a40f1800b6040010407003001780a4040013,0x2170211a20d120471ff01f8d1edb1dcf1d451ca01c641b651af51ab91a5619e61983190618ad17d5177216ce165e15c614b9143b136f133312cf125f120911a610e7105d0fc60f560ebe0e0c0d750d050c600b940aae0a3e09b40937087907ad073c06d906830660061704e4047403a9034602e202a501f30182013600e0007d0000) else (0x2e210007f83e41c20d806002d01620a904c82000f006002080f006a013a002c410003701a804ffc16209904001e40c0013b505882640277107f82c413207d030804ee00b104c82000d8068009fc02c4132013b805041e00b403c814009204101c00c002700076038417807903a815006a013b883841680b103c804ea80fd06a033c1620740308160098049009d002020e105a82c411007901c00800270107e83840fc013f805b02000fe079034016008203801b804ec4052013b803c01000710370134060011e106f837419a0ba04f02481152907802d010007103401240700300098047841ba07c026004e500a803881240700300148090033fe0f9074038416e09903c7402dc13208103c01c4082013cc03881b4027fe0ee05f029805c013008803e000fd07c83841aa0b103e60026010003c014804c023f20e804c81c40a20480098046d813004101780a4026011a003000fa07102080f8070030fd07c83a01c20d805c02d40f11804c0104052013008cd816c0760148098027920c205c02d41440a004c824811405600c004ea80d403a01700920139b02d808202f014804f5819006802f01600a0049023004c0117105702400dc05001f00c005e0110070022320c005402400d004101c00c005e0290100044011300900388134082029009e002a013008003400a40260118c8300150080034010407002900c8044011800b605402000d002f014804ee20c005402000d004101c00dc05e029c905b82d415e0990388144026011f907082d40e206d009dc01e007f03c81c40d806801800bf841aa0c90588130027c20c105a826411007902c80600276c0a803400f807003701780a4026008,0x1332124c120211ac117d112610cf10a010150fa40f5a0ecf0e510e140d8a0d680d040ca10c160bda0b690b130ab00a810a1e09c70971090e08b8085407f107a7075d06c6067c063205b5052a0485042f03cc034102de026001f001a7013600ed007d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1841 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<13082 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x200000000000000000000000000018200000201000001001202000200000101000001000000021020000000080000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<13083 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<13083 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<13083 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<13083 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<13083 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<13083 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<13083 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<13083 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<13083 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<13083 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<13083 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<13083 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<13083 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<13083 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<13083 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<13083 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<13083 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<13083 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<13083 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<13083 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<13083 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<13083 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<13083 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<13083 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<13083 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<13083 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<13083 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<13083 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 49, refAt (1792+i.val)<13083 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1841) : refAt i<13083 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<13083, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1841) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<13083, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1841
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69b0020800fc019e00b9025982c340ce101238722819ac0eda067303b78198c00a20665002581dc40d0a076b033681b34019a012303458079c01b6085b007b8059c17c60c3900cd8067c1aee067f0702819e2024701230722819ac0eda067303b78198c00a20665002581dc40d0a018d011e803dc17c6019b00cf819fc0cf20b870702408f61c8a066b03b5819b40ee2068503b78198c0246018d061c82e2c0cfa076d0339801440cca00cd002581b340cee06690075803b4164a06c9006a8036c0d12023d0100819c40cf201ef028e814540473098504534063602460e45033581db40ce600510332803340ede0663002581dc40d0a076b033681d540eb2075b0366819dc0d32069b033081a4c0cd2018d00b382d9401d600ed0592819bc0d9206c7006a81a240ce205af0553819fc0336003d0024808e406e203550386808f40cf20c5300b48057c0cf6025d820382e92047b0e45033581dc40d0a076f033181db40ce606cd00b08324a04730e45033581db40ce6076f0331801440cca004b03b881a140d9a0677033081a4c0cd2087b0002819e402c2002e80b3c39140cd6076d0339801440cca00cd03b78198c00960699034d803dc02ce00050020406361c8a066b03b6819cc00a20665006681dbc0cc6004b03b881a140ed6066d036680d9c02ce0b650076819bc01aa017b81d3819c202cf0e45033581db40ce6076f0331801440cca004b03b5819b401ee00f505f18066c033e0193033f819e40d020c6b06378381202470e45033581db40ce600510332803340ede0663002581d6c0d9a0699034d8082404260e4f05f180104164a019b000281a240cfe0e4b0553401461c8a066b03b881a140ede066303b5819b40eda067303aa819dc0cc206930334820bc1caa03c1072d819bc0dce012300b380b3400a2017b03458079c01b60ad706998084c19b6057701ac80dc202f70e45033581dc40d0a076d03398048c1b0a0679016681dbc0cc60167072a81dac0cda074b03ad81b341ad2068d033b819a402f6018d061c8146c0a260c190631815dc17160a43033d81bfc0e0201ef00f1819f40d120925021f80656130a052c80c6c05ec031a0e550722819ac0eda067303b881a14024602cd066d815e41b0a067903b78198c00a2016706708396c0cde03c10349819a40cc20677041781d540eae037101ab80654096e04a9033f808e40b5a059102b58071c165a0cf504708387a038f067f067081a3c0d460691035282084103201c7070f408e619c20689010fc2e4403530299040c406560cc20677033481a4c1c8a066b03b6819cc0ee20685009180b3402f60cdb072a80f040eaa082f01b880d540e1a018d02bc836140cf20e5b033781b9c0b1a058f02d681a240e06023b00d4819fc032a0cd080d4c39140cd60771034281c0c0eda0673009180b341cb6066f0373839540d2606690330819dc105e076f033181d540eb20aab04f2819ec03520afd00e2c0a4c1171018d8722819ac0ee2068503b6819cc02460d85033c81dbc0cc6005101668059c1cb6066f03668030c1ca60c1c80bdc39140cd60771034281db40ce6012306c2819e40ede0663002880b3402ce0ce1072d819bc1caa03c103ab81d6c0d9a0213010d8087c1cb20b65072f81a240ce205ad02bc82cbc0cfe0cd500ca819ec038a04d305f882f9c1c9a04728091c396c0cde0e550722819ac0ee2068503b78198c0eda067303ab819dc0cd20683009180b3c059202c70344838c40d16067f00c6814840a360513033c82614165a0d99043b81344047a067b070f81c1402f608e880c6c39140cd60771034281db40ce60123016381a2c05960e550341812c41cb6066f01e081dac0cda069b034e838dc1726018d0338815ec016a00d506a8802a2031b0e550341839140cd60771034281db40ce60123016481a24059e0e31033f80b2c09620e5b033780f041c6e058b0338808f4182d0123872a81a0c09620e45033580f040d2606690330819dc105e0771034281dbc0cc6076b033681db40ce607550366838e40d1601e7006d8063419b6023902bb80dc404ba0359050f803ec011a06bb00914287e1c8a066b03b6819cc1cb6066f0373839540782076f033181b340cee06610349819a401de08c100298295a0aef0e45033581dc40d0a076f0331830e40a420a3d00b0819e204bb0cdb0722819ac1caa03c10349819a40cc20677041781dc40d0a076f033181d540d9a037101cf8163c0b1a0577034481c0c02470e5700ff8048c1c5902398722819ac0eda0673072d819bc0dce0e55036681a640d3a00c30078803f41a9607e1012e8395a031b0e45033581db40ce6076b0336838e40d1600db072a81a0c09620e5b033781b9c078206930334819840cee082f03b881a140ede066303ab81b34041a020f01098085c0436029b07278397c01de08c103388014c064608f7050f80c54061a070d033f81a0414820e5d02908144c0cf2018d0732816dc04720af90265838d411d10af98341816dc0d02068b033b819a415920509057c806e409db07870276423a609a204cb0474819ea0473067f0722819ac0eda0673033781b9c0ee2068503b78198c0ed6066d036681a640d3a0239004a8387c166f06b5059b839821ccb067f0722819ac0eda0673033781b9c0ee2068503b78198c0ed6066d03ac81d6c0d9a0699034e81a240e06023901438025411ea01af035a8208e0cf608230730c2a240cf90e5d8722819ac0eda067303b5819b401b6077103428079c1cb6066f037383954078206930334819840cee082f03aa81b340d32069d01b880d64073e008d02c781ad4047a0094871cc39540d0604b10722819ac0ee2068503b78198c0ed6066d072e8398419b60e39061c82e2c1cae067d038281c0c09ca067b03448398e08ae0b04866dc396c0cde0e45033583954078206930334819840cee082f03b5819b40eda0673034d81a740ce200d506a88397c01fe00fd00558352c19ce0cdb072b439861cba0683072a816c409620e45033581db40ce60e5b033781b9c1cc1) (ReplayFast.packedGroup 2 0x2f051981b2c0d8e01ff0043c021c01dd018d8343816c400a206650722819ac0ede066303b5819b40eda0673034d81a740412021100678000c0cf204ab0586816340ce2057b006a802e4015101678722819ac0eda067303b78198c00a20665002581b34078603b9007581b9c0cdd00cf8343839140cd6076d033981dbc0cc6005103328012c0d32))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xef0586812ac0cf1023d806a806360172085a8077c048c0d0e016700c6839140cd6076d033981dbc0cc6005103328012c0ee2068503b5819b40d9a016100018033c0092) (ReplayFast.packedGroup 0 0x77c1a1c02ce))))
def a0 : List (Nat × Nat) := [(40,0x2c4132013), (67,0x2800c004001bc08203c01800bc04000f), (103,0x8c03fc1d00e105881e0026008), (119,0x14007f83a01c20b705882000f0013), (145,0xe105882000f2013), (179,0x2800f905c82c4100013), (189,0xb905a82a406c013), (198,0xa0030010004101f00dc040019), (202,0x7f83f41dc0ec07583981c80ca06102a814406a), (212,0x17d07002000fa06102a8140092020), (226,0x14d07c83d41aa08003e81b00b803c), (227,0xd404001f40e80610280124040013), (271,0x3f01c008003e81c40c2055028012406a020), (284,0x3fc1fa0ee07303901c20cf06102dc14407e), (286,0xa0030010004101b80bc040019), (302,0x7e83841a00cd064823010a04c), (630,0x3f81f60df06b033813c05e), (1041,0x25c0ec06e031015c08c038813007c03001780a8026011), (1140,0x14c07e83841ba06c02a8124026011), (1435,0x9704001c20d805702800fa07102e815407c0300178094026011), (1841,0x7f83f41c20de06c033c19a060)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12906dc83874015a065501d483742022701610343819ac03ae0c0500658012c0cca0053033b81a7c0d3606610349819a40cda011303f6812b410d20db303388033c05920a8b06cf81a0405f6019105af8093c0e1a027b00bf8042c1b3902c98338812b402c2066b00eb83014019606e10670801440d36069301da80b2410c6053902d98119c0a0a05650274813840ea607a9018c81a240e46013984e4838a2019f066d0343819ac03ae0c0500038032c0cca06e100288081c0416027d006782114141e07c5003780ee401e206c301d84044e0cda01610343819ac03ae0c0500038032c00960665002981b8419c2005101b880ee405ce04b502518129c0d02067f0226836bc10c60205029c816cc022603c30078838a40d9e0a0f0344804e404d607a9047482f9413b903c38336819c407c205b3029c801440cee0669015780f0c0cfa045b053d810fe0aca058302be8286a078706710336819ac03ae0667035181a440d4a043e8089c16cc0d0206870670801440d3e069b008940b9e00a200530343819ac03ae0c05033680ee402c2000700658012c0cca06e1067080f0c05ce067106ea8113410c6044506e2803c40cfa0a0f022ac04a40fa1044d83358075c19c206c5038281c0c00de067b0344804a41ab207d1033e411160cda067101f0819ac03ae00cb06708199c0d46069103528218c040a0dc50157819f4087f01e103e8804a40f8a035d053f40b9e0cd6000703438075c0196004b03328014c0dc20ce1017381b140e0a07030037819ec0d12026b06d140f0e00a200530343819ac03ae0c05033680ee4000e00cb0025819940dc20677033081a4c0cd2020701058085404fa0845050781f1400de06c3007880f940762067106d9837541b8e07f10130800cc048a0dac81d8c001c0d0e01d70332819dc0cc20693033482d7c00c2068101d881fac006503b983bc816d4194d03b1834382d7c0d02066d0332801440cee06610349819a407ca00a304428098404c6067d00cb800640cfe0383017f82adc0ae6074f041540dc60cda01610343819ac03ae0c0500038032c00960665002981b8419c20051034f81a6c075203b503388033c05920863029c816cc05ce04b502518129c0d02067f0089c2d7c049e0199013a809ec1a82017f033e8047c09d60113022d8040408aa050702b2811140cf502e780b081b840d0e086302d9819ac03ae0c0500038032c009606650029833841b8a067d00cc81a0409c208d102828155c059600f107148283c0d120139055380b3e11d2067e8165c012c0cca005301f2803a4024502c983358075c180a03b501d481b8419c20051036881b140e0a0da5033d814e40b6608868091c0584000e068700eb8032c0dc20ce10431808140a7205b306e2819f403b601e100cc81a0409c208d10091829c40a0a067f02318065c0cf60261034a80404035a02c7813b8273203330b5f00b3c09d40fa1012382d981a1c19c20d6903468138411a20a710262813240d120aa304f68098a019f068703358075c180a03a9033880ed40cda0007006581b8419c20051033b819840d26066901038082c042e027d042282d24141e07c505af81b140d5e06c30078801840146068101f28098404c604a302708065c0cfe057300608272407060543033e80064006602d503f880b9c05d6070d046282aac13ca04c904e6819ea0183067f03408128c061203a9033081a4c0d3a066903a781d1c071a038903dd81ef4159e00b9841d8123200a30e45033581db40ede06730331801440cca004b005c81a0c14f20cf8805cc39140cd6076d033981dbc0cc6005103328012c0ee2068503ad819dc0d32069b034e819a4017202cb016780b24058e06870344838c40d16067f0067814840a360513033c82614168e000300cc836640cde003f02b580304181d00cf8722819ac0ee2068503b6819cc017202c7034580b240d1202cb034380b3c0ede06630028819940096076b033681d540d9a0677034d819840d26069d03348033c0cf204ab043d8360c0cde00c10077819c401aa0b1f007f803f401560167067380dc201df03b105864033e1c8a066b03b881a140eda0673005c80b2c0d0e02c9034480b3c1c62067f016381a2c0ede06630028819940096075703ad81b340d32069d00b08000c019e0049004f804dc005e0b7f036581b0c0d8e067b0474832c4012b0bf1004a819ba01730e45033581db40ce6076f0331801440cca004b03b881a140d9a01230343803bc042600f5005c830e40a42067900b08000c106a08ce805cc03bc01fa00f5007d803dc042601230343839140cd6076d033981dbc0cc6005103328012c0ee2068503b5819b40eaa06cd033b819840d260669005c81a2c03ce02cd033c812ac10f603b901b88390c0cf60b83023080f0615f6070c81dcc39140cd6076d033981dac0cda00db03b881a1403ce076f0331801440cca004b036681a640d36069d01e180ee40082066f06a581b9c03fe0097001080d9e0d6a008a8166c05840006023b841a807fa017300ef007e803fc01ee01230343801440cca0e45033581dbc0cc6076b033681db40ce60755034d81a740b6200cf0001800140cf204ab00b382c3406e20671006a8018c017200aa80b3c1a1c1c8a066b03b5819b40eda0673034d81a74078603b101dc82fb40ce2066f006a802a40af6059302b5808ec0d1100ef809181a1c1c8a066b03b6819cc0ede066300288199400960771034281dac0cda075503ac81d5c0eb606cd034c81a6c02ce023d0338803bc18720521028d8144c0cf201610001829f40182066f05df83824119e02070104828cc16fe003f000a819ec0332067d022b819fc087e029982618113201df012303438059c1c8a066b03b6819cc0ede066300288199400960771034281dac0cda075703ad81b3401de068b006d81f3c10b608c10344803040d9206c702db819bc1c620e27065882cd40cfe04ab033d813440cf2015f00808000c16d500ef8722819ac0eda067303b5819b400a2066503b78198c0096023d03388048c01dd) (ReplayFast.packedGroup 2 0xdb90102816cc03ee01eb00f382cf40cfa0dcd022d810fa06e30a1b02b240b9e0cca068703358075c180a03a906ea8371c000e00cb0370833840cee06610349819a40416027d06d78211400de09dd033f81abc094e02ff0663815cc0fe20b4f03bc837020593066b00eb83014000e00cb00258199400a606e1034d81a7400b600d503e28082c0166))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x161008980b240fda04ad06d9837ec0cb20e0e8164c044c02c2068703358075c180a000700658012c0cca005303708338400a20677033480b240ce203a906ea8113405ce) (ReplayFast.packedGroup 0 0x113833081a4c0cd2))))
def a1 : List (Nat × Nat) := [(40,0x162013), (74,0x13408003e41d80dc05e02d00f803c0190090028013), (92,0x3d01c20d806a834817409e04a0248114054), (96,0xf407083781720b505782ac14809902b0150068013), (103,0x1710a003fc1f00e106c02a014008002801240820370170060026011), (119,0x7f83e41d00e106c02dc152078), (137,0x14007f83e01d00e106102d415009904001e40e20680248104060029010804c022008), (145,0xb803fc1f00e106c032017c0af0500264100071036012408203c01b80a4026011), (156,0x2800ff07703001600af05502980fa07102080e006e030), (179,0x17906401e40d0057028013c092008), (204,0x7c0320100079034015c0a004f02480e006e008), (285,0xb804401e009004001c40dc0500180080022008), (332,0x7603841aa0d0066832811804c), (355,0xbc83300d805c027813408800c), (357,0x2e00ff07c03841b00c805782000e206c024810407e0370148084026011), (358,0xb804401e009004001c40dc0490180080032011), (359,0x14c07e83841ba0d40360124026011), (371,0xb883fc1f00e106402dc1500a004001400920410178060026011), (435,0x9702b80dc03e01800bc04a00e), (440,0x2000f207883b81d00e606803081600a2), (476,0x7f83841820b805a82c015e0a0), (480,0x7403601a00c9061029c1440920450220108048), (550,0x3fc1c20c805402800f2071036815c0a004901c00c0026008), (554,0x12906401e40d0057028013c092008)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77f02d7822dc113607dd026282c5c12f2067e808dc1c1403ae00cb0714804ec0236024101268028c00e606c3035580d5e026a03538096828e20237026101318046c044e022100f7c296c028d013b83e2801bc00be00a303618098c024701350089c04b4154500538343801440cee06610349819a40dc2004b03328044c105e01230336804ec0d0a05b300298075c1a160d1b0337819c40dce00c3006a8018c01e203bd01b78227c0ec206af06738158c0a760bae8029c048c0cda069303348012c0cca0661033b8044c105e0053037081a1c00a201ef068f8346c0cde067103738030c01aa0063007880ef41902089f05428295c0cfe04b506be4018e0ce2066f002881a640d36069d007f803f401560097003181abc17f901ef8028804ec0d0a05b303e5819ec0246066d00898012c0cca0053037081a1c0cee06610349819a40196000700f7819bc1b1a06a90050802d404de0077070e8019c075e0dd505178064413ba076103ae835f41ca101ef800381a1c0196015d0349819a4009606650330819dc105e0053037080144076e09f7066782e2400ce067f03408065c020200ad0338836cc06aa04ad03868047c05f60129013a80cac00ee09dd01cd81aa4134d00ad834381a6c0d3a00d505af8093c04e200ac809dc048c0cda069303348012c0cca0661033b8044c105e0053037081a1c00a2069b034e8074c02c2013b068f8346c0cde067103738030c01aa04b10259816cc03de00b5007e802ac01e2006304fc407be00a20d1f03378030c1a96051300f7808120277068700e98048c0cda069303348012c0cca0661033b8044c105e00530065804ec0ce203af06ea8064406a60d8d06be809bc0cfe04a7066340d4e0d0e005300258044c0cca01230336804ec0ce203af06ea80644000e00cb00b08074c0d2606690330819dc105e06e10670801440e7e09f706d98333c06ae03550256819fc0e1a0daf017d836e4065605b30329818d4061a039f01cd80e74072207f303b181df40eee096700e7c2c7413d5013b800381a1c019601d303708016c0276066f06c681aa4039300a1003b404ee000e068700658058403a606930334819940cc20677041781b8419c203b701658371c199e0639031d837541be6067e8091c1a4c0cd2004b0332819840cee011304178014c0d0e005106b481a340d32069d009181a14116a088902d9814e40da2076103b381e9c0f5607a303448203c0cf60467022d811bc0d2a067d056f819fc06a601d7068580724039e0881064b8235417fa066f006881f840e1a0351009d82794124a04b78096804d206a70761029c816cc0d2606690332819840cee082f0343801440d32069b034e8146c1a3e0d1b04408325c17fa066f0338803440fc20353005a809bc01560ced025b4146e0cca04a70349819a40cc20677041781a1c0196000701f281a04033207d10338809d4075e0cc681f2c032c0cca04a70349819a40cc20677041783384113a089b01db836540d52066e8091c1a4c0cd2004b0332819840cee011304178014c0dc2068700288074c02c20123068f8346c1102066f033880344077a06e70258812cc0b6605390289809bc01fa04b701f2803c20a270051068f819bc0dce0d1b033881a4c0cd20661033b820bc1ad2068d034c81a741a960097060b808140d5a0225064b8296c0aca04d3822d819f2096f0687067082d7c0d0204e1044d829c4148e026300cb808ac198a067e8259c19bc02c2068700e981b8419c20d69034682d6c119e0a3d0476819ec1a96068906ac809bc0cfa01e10254412c60cde068706708083c04fa0c17062582d7c0456067f034081a24098a04ab82d78226a0247068700e981a4c0cd2004b0332819840cee011304178014c00a200cb0091819c4075e034d01f0828bc1baa09f705e881d040322026f03868098402eb058706a34048e0d0e00cb00e981a4c0cd2004b0332819840cee011304178014c00a2012301db827dc069a02ca8091c001c0d0e00cb00b08074c00960665002981b8419c20d690346819bc1b1a06a903738083c014200b50137805d400ee0b5f002f81a040952086300918234404620d9503268387a095306ff06b5835bc06ff0241013140b2e0d2606690332819840cee082f034380144076e09f7066782e240cfe068100cb8093c19c5011380258199400a606e103438338400a20d690346819dc0cc206930334819ac019601d700038301402260213007c803fc04e607c5003781b140d5602cb06dc8387400ba05b306e38098404be0709051c80bac0f9604a9033d40bae02c201dd010240b2e0d0e066b006581b8403ae00070089803e400de06c303e2803d400a2066d016581a14116a05b3029c81d4c101e046d022d811bc0066067d000c80f0c06fd02cb8336819ac0d0e00cb03708075c000e0113007c801bc0d5606c3036281f14141e00f50139803fc0426005100b08081410c601f702d98048c0ce2035d01f0838cc0702037d001981d4c05d605648091c05840dc206870431816cc03ae020500658012c0cca00530670835a40d1a069b034e82d7c0d0204a30270837140a0a067d02338296c05960123012080f84015101138343819ac03ae0c0500038032c009606650029801440cee06610349819a40226068502d981f2c0cf6015d021f811140ce204a9823981fb4095a0db28239c1a1c0096005303358075c180a06650003811140ce20dc700ae81a540b6600cb034f81a6408e604a7033f80404023e027500bc8097c11d6016f0344813440efe07a905f2411ce00a6004b0332819ac03ae0c0501d483754000e06e10670819dc0cc206930334837141b66067d03f88375a088b068703358075c01960665002d81f140166026b070e82d7c07520dd4821fc01440d0a05b303e5819ec0d2a066b0370819b4116a0539044481d4c101e068902368116c0dd2067d01d8803c407ca0af301c0800640066007903e280f0e00c2035d033840ec6076a03b88164c0f9401ae05a68089c1a1c0cd601d706028001c009606650370819dc0225) (ReplayFast.packedGroup 2 0xcb0006800dc141e07c505638028c1181005983438198c068a0c850349819a40cc2067703f882a7c08da068500288298c0cf60b5b013e819ac03ae00cb05af81a0409c204a3010c8085c0426020b022e819f408e203b10643833841ad2068d035181a9c0d42005903f5821a403860309018980c3c037e070d0393826dc05ea0103016d8046c0d12))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6930334819840cee07f1054f811b40d0a00510531819ec16b6027d01098084404160705023880ec40cd601d7006582d7c0d0204a3008181fac00b203a906b84040e03ae) (ReplayFast.packedGroup 0 0x8dc333c1baa01038536819fa00b30687033180d14190a))))
def a2 : List (Nat × Nat) := [(41,0x1fe0f807403841000490208084026011), (44,0x1fe0f807082d415e0a804c820009204101b8084026010), (49,0x5041d00b605a022007c03c01c00bc050013), (86,0x3e010006802b812408203801b80bc04c013), (129,0x2900d406401a00ae0500278134092013), (137,0x38181f40f2075033013c09a04b), (141,0x14807f83841900b805b82d414009904401a00a004f0268124030013), (145,0x7030a603300fa07903a81b00cc050027813408800c), (157,0xe061780a604a01f00cc05402000fa07903601a00a004f026811007e03801b80c0052008), (186,0xff05f02e016e0af04c821c0ee036), (228,0x9a81a00700300148098048008), (231,0x8003fc1ec0f507303901c20c205f02e814409e04e024811407e), (247,0x1c0c29c0ce03901c40c805e028013c08c00e), (356,0x10007f83d81dc0de057810407e037), (357,0x1f00e807082d816a0a905002000d004901c00dc030013), (373,0x2e008003881b00d606802480c005e011), (425,0x1c0c0e4066032013c09a04b), (427,0x381853019807203601980c8050027813408800c), (447,0x17807c02000f207403981a0070037), (472,0x7f83841820b505802bc140099), (481,0xaf05380a404e013), (498,0x8003fc1c20d706a82a414007902080a4030013), (543,0x2800ff074038416a0a805002641000700340140082038017004c022008), (546,0x1fe0f807082d41500a004001240820370178060026008), (569,0x1fe0f807883841900a804001340920410178084026011), (596,0x38185e01f008003c81c40da06803300e006e035), (597,0x7f83f41c20dc06b8280132060), (600,0x2e20ff07c03841680a004c82000d004902080e006e013), (601,0x5c01fe0f807803841680a004001c409204101c00dc026011), (603,0x14c06601b00d6050027813408800c), (617,0xf1070834409c013), (649,0x5c026810007883b81d00e1054826410007903881a00a004101c00c0050013)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d903364029e00a6068700658012c03aa01db033d81c140d2a06790332812b40d2606690330819dc0fda06db0670805f40416020f01088085c014e0d8d0015811a415060db3043481f14086a08c5070e81c9400c2070d01858275c0822067f00f0c06b4139901db833c81994095a06930334819840cee07ed034381184184603e30556819fc10d2068100c7835f202fb06790670801441ad2068d034f81a6c0e0a015f00fe808140b66046706e2807dc0a0604350282819f40aca04e102758076c03c207a9034081a24049e0115037482a8c0362017d014bc0a5c050d00a78029819e400960665025681a4c0cd20661033b81fb4041e0d8d043480f8c0cf6015f00298012c0cca06930334819e40cc2067703f6812b4041e0d8d043480f8c0cf60705034a836cc0432021701088082c0d0e01d5006581b6c1ad2068d034d81a74068a07c500398029c003e06ab01208093c049a0a39034080c4c0e1a016b033e8296c025a013500a48069e082201a5820f810da02d7045904a9404260cf606790347819d40266013500b581044034a01a7008440d1600a6004b033281a4c0cd206790330819dc0fda04ad01078363410d203e3033d81c1404220db3070e819b40d0e00cb06b8809f4042601d5003080c2c068a00e9013080e34049e03090710403a6041e0d8d0025819940cf20687033b819840d260669007480bfc0612067f0545837b207c70679025681a4c0cd20661033b81fb417060461051140e3600a2066501d881a1c03aa06930334819840cee07ed006581b6c0d3a0261012f8093c04a600a30340803c41c5204e104b081b3c0dce06890386816bc1a5e074305ba82c52068b066d033c8338400a2066102d9814e408ce0dc502b2810d40a0a08db0392813a40f91030b833681a4c0cd206790330819dc0fda0051034d819f41b3a045902a18254c0d020af1018c80f8c06f900e9834a801840422004b033281a4c0cd206790330819dc0fda04ad0107836341b660e1d0336821a404fa021301058081c0d0e00cb036d801440d4e069b034e802b40d020af100c282774031e09630054819fc0e9e0751035981d340e8e07490676803a40ae60905044b83244111e037d049381c340a8606a90185826a4071a083b0397820a4071207bd025d402b600be00610028819940cda03b10349819a40cf20661033b81fb4095a086903438032c0db60ce1027082584061e070d0056801ac1b2e05af044d814140fa60a4b0142c1d1c12c500ad8030819b40d2606690330819dc0fda0687006581b6c00a20a0f0019803c4003200a304b18098c112e0caa8029c1a1c00a20677033081a4c0cd20053033180d14050a080d00df80434041e00ad05768034409fe0bfd01af819c40d2606690330819dc0cc6080d0576801440d0e01bf00868083c01a204ff05fe80d7c04fa01d302bc81994033e0261010881a6c0d3a0b0b01238094c06f2057d8336803540af70ce70055413fe0d32069d035781cfc0cde06e7004b40de60d0204e103498198c0cd20661033b82034073e067d002881a6c190e0a9f05a581c340e82072705fe80bd4069a08f101bc80dec167605a7027f8125a0af30051068f8346c096206708056c1a1c00a6066301a281a4c0cd20661033b80a14101a01bf008680824019600ad0332807ae033e0d6c8086c198c00a20a63033d8056c0e0a01d3064280432015b068700658014c0cc603450349819a40cc20677014282034037e00510531819ec02b6039f033e81c1403a60c850056819c40ac6066d00f580814041e0211010a836341a1a011b038680034006e061904db8185c023d056381d78198c00a20677033081a4c0cd2088b0583402b60d0e00cb00298198c068a06930334819840cee02850406806fc00a20a63033d8056c073e067d03828074c190a05630336807ac00b6020500568084409620681070e80edc0c260b8882b1c1a1c01960053033180d140d2606690330819dc050a080d00df8014414c6067b00ad8074c190a0c87054f811b416b60211010a809f409620d0d05af80edc0e1a068104db82e240c2e000d0296c00dc023d028580298198c068a0c850343801441ad2068d03358032c03ae052d033280034033e0d6d0104801ec01ee0137013481f1400de0a0f0421809840d8a06b5036181aac0dee0709051c81bbc08ba068502d9811b40f9609a30407828140cf607a9029d819f4025a014f0344804cc050a092e822ec1a1c0196019f00eb809840dee0d6903468210c0e120a3906428198c00a205630338805540cfa045d02bc819b403ba020501008056c0b6605370616819ea0af303e101ae82a340a860577816c827c202ab015502b5c296c0409056383438032c033e01d701308016c16be00a3033681a04118204e102da80f5414e20557829c8151c0401052d8343819ac03ae0053033180d14190a0051033b819840d26066903f88298c0cf601bf03828056c00b20d8d01078043616b6020502368346200b3066301a281a4c0cd20661033b81fc4073e067d00288298c0cf6015b038281a1c0cd601d70065832141ad2068d002c804340ce201eb01028082c042a027d008d80034006e0c2b071d8210c0f8a06af035a81b0c0d56005d028d809840a430709051c4146e042e067b0377804b40266092d009a80a1402020689033f81dfc1a5e02ff05a74046e075206930331819a40cc2067703f880e7c0cfa00510531819ec18fe011a81cfc198c00a20677033081a4c0cd202ab822e8204a021b068703358075c0196005b005680432037f0663002881a140b660c648086c1a0409c204a303358075c01960c85008680ea41baa062503138383416b5010d83358075c190a0ce10707838740b6a02110282811b416b50059833180144068a06930334819840cee07f10531819ec0d0e066b00eb8032c190a0667035181a440d4a066d064382a7c0762046d022e811c40d0a0b5b033e81c1404160213010a801640ce203e1008d80034006e0a0f03e280484158e08c101ae8043405560a7e808dc0ea40235) (ReplayFast.packedGroup 2 0xdc503e581414101e0435033e819ec09c204eb029c814ec0a6601530340819b4022a07fb000a8051c0e4a014b04348363200fb0053033c8012c0cca04ad0349819a40cc2067703f681a1c019606db032f8199c0d2206a500ea8076c0cf6069503828057c014e067106d9819bc1b1a06a903738083c014200730494808140dea06b3037d801f41266))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x211013e812b4094a068106c68387413ba06650183819fc0fc600a7811a82d3a00fb0053033c8338400a20677033081a4c0cd2004b033281fb4095a007d0342816cc08ce) (ReplayFast.packedGroup 0 0x30b8382805440e1a020504c082ce4041e))))
def a3 : List (Nat × Nat) := [(41,0xff07c03a01c20800248104042013), (44,0xff07c038416a0a804c82000e20490208084026010), (62,0x7f83e01d00e105402801000410148084026011), (83,0xbc05b82d414809403c81d40aa034), (86,0x2f014009404401fe0f807803841ae0b5054028012809004001b00d0059028013c09004101b80b805202700c004c02200c), (116,0x5c41fe0f807803841500a004802000d806802c814009e04d024010406e0290138084026011), (132,0x5301b00cc04281b00c806002c81580a004a024006002600c), (134,0x5c01c20a004402000f20710248104026010), (141,0x14807f838416e0b505002640d00500248060026010), (170,0x1c0c2e008003901c40d8068032013c092030), (181,0x7403841ae0cf0648264110048), (190,0x2e00ff07403841b00a004402000f2071034013409004101b80c0026011), (210,0x7403601ae0c90620220090047), (211,0xe806c035c192088042812008e045), (223,0x7f83a01c20a004401c0026010), (237,0x3e01d00e1066828010006802400e0030013), (240,0x14c06e83300d8055027813408800c), (245,0x8c02600f204901c00a4032013), (322,0x3fc1760b0057829811c02e), (331,0xab83f010007d03a01b00b803c), (341,0x38419e0c205802881400920488228110010), (389,0x7c03a01c20d006483081780a40510280138092048822811008404001e40e206e034013c09a04802080e006002f0148050026010), (444,0x1fe0f6074038415e0a905002600fc05602480a0026010), (454,0x1780a003fc1f00e106482d816a0af050025010007e0388160082037014809c030013), (463,0x1c20cf0500220026010), (497,0x3a01c20cd04c825c090013), (558,0xbc05c02800ff07c03a01c20a004001c40d806402481040780290138064026010), (639,0x2680a90528104070013), (653,0x2e20cc05b82d414809903c81d40dc06c035814009e04901a00a802600c), (656,0xe0607703a81a80cc064), (662,0x2900c804c81a00a00490220084032008), (683,0x17007f83bc15e08003881b00d0030), (689,0x7402dc15e0a90500264026010), (693,0x1c0c2e008003901c40d8068032014009e030), (699,0x77033c17c0b0057829812208d), (700,0x2e20ff07c03a01c20a004c82000d004902080e0050013), (701,0x26c0b6054829c07c03801b80c802c013), (702,0x4d816c0ae054829c08203801b80c802c013)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb003e8012c009e0db30165819c2053b000703438075c0196007d002981a2c009e0c85002883014057204ad025a8128c094e0681033f809141aca0261013e809ac04e60275014e801bc141e02c50362819ec0b5a06550342416b6000e068700eb8032c00a6068b00278321400a20d690346805840c7205ad010240ae60096004f064281a1c1b66059302db80f4c1959007d802981a2c009e0c850343801440cee06610349819a4105e07ed0005819ac019601d7003e81a14057204b502518129c0d02067f01228359404c2026b0139809d4053a006f050781b14058a067b032ac30040b7a05b9007881a24054b02a5041840b1602ba07d4815cc01f40d0a06930334819840cee082f0343819ac03ae0c0500658002c0fda07f100258014c0d16004f0642801441ad2068d01e98371c07520613017b8098404d602c50139809d400de0a0f03e281aac028a06c3033d8300408c607ab02de816e40ac200f103448284c01b6066d029e819f402ae0a6f009080ae40ca706f906c34193604fe0a3880a2c1a1c0d2606690330819dc105e066b00658321403ae000b060281a2c07a60dc701d48184c05ee02610135801bc0d8a0a0f014e809ec04ea0273013381fb419c2069f034d80574028a067d022d8047c0202067f017f82af40d02018106a1806e40b7a05b90285803c40d1201b104054184e0d0e066b00658321400a200d701238098404d60273050781f1401e2005b03bc821640b6303cb03364051602ba06950349819a40cc20677041781a1c0cd601d7060280ea41b8e00cb000581fb40fe2068b06428051405ee0261013a809ec14de011f06a080404062a0ab7033f40bde07520677033081a4c0cd20245012481a04062a0a57019380e84153203a3017b81cf41419014580ae81a54048e026101628099c04ea0a6f001980484028a094c81e9c1a1c0cd601d700658321400a20677033081a4c0cd2067106b88035c048e00b3007f809c404c60a0f03e28098401e2005b00cb81de4076a08590336819fc079203d3017f815cc10760ab4803ec1a1c0d2606690330819dc105e066b00eb8032c001607ed00258014c0d16004f0642801441ad2068d00b0801f4096a04a3025381a040cfe024506b28098404fa026b0139809d40c72006f05078047c0d8a01010102819ec0b5b01f7015681eac0b5a0886803ec05840d2606690330819dc105e068703358075c180a00cb00058321419c20d690346801f40cf6059302db8371c0c4e067d022b818e40b6206130344416c60752068703358032c190a0ce106b481a340e06020500ec8077c0b620aa3018a8247c04be0ab7031dc09e41bf1063980b08075c119e0ac10362808fc0c6b0dc900374189e19c201e5041c828f40d12062582318184e099608ca82dbc1a1c0cd601d70065832140cee06610349819a40ce20d71006b8091c016600ff01388098404c60a0f00cb803c40cfe03b5017f815cc09860ab482c9c1a1c0cd601d70065832140cee06610349819a4041602110109809f4141e0d7106e380ea404c202470122809240d02031506b08295c064e03a1054c803c405ee044781e680f1c029b04d90397401f602c206930334819840cee082f0343819ac03ae0c0500658002c0fda07f10642833841ad2068d034a81c1400fa020505d3807dc03ca01e700ec8077c0cfa045b00a68371c075205b1018a8137c0b26032702858111c05f608410386416c608b6068703358032c190a0ce10340809141aca0261027380ab404d6027302828283c0b5b05bd00784164e0752045b067080c5409be0ab70282819fc0b720adf0344405360cda068703358075c180a00cb06b481a340ce20d71006b8091c016600af007f809c404c60261050781f1400660aa300cb803c400c202e30344819fc0b7a08db0553401f60d0e0211010a809f41ae20dc701d48047c04c201010122836aa00a7004f064281a1c00a20677033081a4c0cd20053033c805340cca004b00228198c102a046905db806fc073e0c4d06448321c1a32067b0382819f40ebe07270336805440e1a0981038f812bc094a0bfd033f801f403aa03750102835f4042203a705e64053600a606790027801440cee06610349819a40fda04ad00a68198c03ff0b5306514053600a60679025681a4c0cd20661033b81fb4009e0c850343801440096014d03358347c1a36066f006181634077a00630336810440cf601ff0342816460b6604670504410460cf204ad0349819a40cc2067703f6833840d320b8302308308c07c608c5019481334060901ff8349819a40cf20661033b81fb406160051068f819bc018606e7068d819c4095a0c85067081a640e0a015f00be8073403fe067d06ce8116409ca09530386810cc0a0a068105c18102c082205af033f81a24031e023302c7c06ac130d0063833781b9c0ce200d50031803c20b1b0051064d407fe0d260669033c819840cee07ed0185801441a360d1f0335812b4190a0ce102c5807fc0b66046706e2814e40a660565021a813840ec2068105fe8235406a207fa82c5c19bc018606710335801441ad2068d034c81a6c0d3a0547052d80894048207e1005a802a4192a0bfd02a1c1d341391053382d98119c0a09030b80288347c0cde00c3068d819c40cd60ce101078084409fe0c17062582ff40456067f064a81a24049e05af026283682029b004b0029819e4095a06930334819840cee07ed002781a1c19c200510065801f4061604370342816cc08ce0dc503e581414101e0435033e819ec09c204eb029c814ec0a6601530340819b4022a07fb000a8051c11ee014d070e410de0d0e00cb033c812b40d2606690330819dc0fda0c8500ea8076c0cf6070500af807f402fa04670338810cc075e08f701a2c29040e19030b8028819dc0cc2069303348083c04220d8d01db834340fee0d9e8027c34b4009e0664803ec1a1c019606db0029819e400a20677034c819840d260669003e8198c102a046905db806fc073e0c4d0643834641376067b00ea819f40ebe0727039480c2c0cd9) (ReplayFast.packedGroup 2 0x4a70340819fc048a0d7d013080edc04d602710136809d413ee0d0d06b880b1400ce070d01a6819ec00ee02fb05d4819b40d6a0b2b006d8023c082a0023041f416b6053a000703438075c0196007d00258014c0d16004f0642801440cee06610349819a40b5a066f06c681aa4014200b5003b835c400ce03af047b82194145d05ad814e81a1c03ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x66f033881b9c018600d706b8802d401fe04ff043c803c20047007d002981a2c009e0c850343801440cee0691033081a4c0cd200cb00eb8001c053a05ad0256812d40946) (ReplayFast.packedGroup 0 0x11c1a2c009e0c8503438014400fa002303358347c1a36))))
def a4 : List (Nat × Nat) := [(17,0x3f81f00e807082641000490208084026011), (39,0x508104042013), (41,0x7f83e01d00e10400104042013), (49,0x74030016c0b4044020008203801800bc050013), (162,0x3f81f00f10708360140099044820009a0490208060026011), (166,0x70837c1ae0ba04f027012408a), (255,0x3a01c20d806483081600a2050024812208a0440120026010), (338,0x2f80fc04001fc0fa06c02f815407e03c), (348,0x3e01c20d805a82a013208804001fc092041010804c022008), (354,0x14806401a00b00550268124022008), (379,0x70836016e0b505002640fe07903b80d8030013), (389,0x5c41fe0e8070828013208803c8104050013), (418,0x36018a0c205c0288140099049022810c018), (489,0x7c03c41c20d805b02d41500a004c82000fe0490208060026008), (520,0x1fe0e807083341680a004c8120030013), (539,0xb803fc1f00e807082a414009904001c40900410148060026011), (547,0xe106f835c1820bf05b827012408a), (665,0x7f83c41c20de06c0324140060), (673,0xff07702c015e0a6052810407e037), (709,0x1fe0e805b02d015e08803c81c40de0640278104050013), (710,0xe806c02e014009904400a0030013), (711,0x1a80cc05a01f40e805802a814009a04401e00e006a014), (712,0x3fc1e20e8070832415e070), (713,0x5c41f00e106c02d41500a004c82000fe0490208060026008), (728,0xc105f82dc05c013), (777,0x7c03c41c20b805b82d41500a004001fc0d005802080dc026008), (786,0x3f41e20e106c0334140060), (787,0x2e00e106c033414008003f81c40d00500278124052013), (794,0x7c02a010007903b01a00b003801800a4048008), (796,0x38185c01f00f005402000fe079038816009203801800a4022008), (797,0x5e41ba0d403e81e40b0013), (806,0x1c0c0fe07d03d81c80cc064), (809,0x1c0c0fe07d03d819008e027)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf505bd40ee6000e068700eb81b8400220685034180ea40d5a019f06548082400f608cf01dc81b140c0a0e3a8356c1a0c0752068500b08001c0d0e01d7000581b8419c2005106e3832841baa0ccf0256819fc1b5e0db10467819b4089a068f81a6827da0d07068500b08001c0d0e01d70370800440ce206590165818140c2a0918832cc1a1400a20b9706fd80ec40cd9005381d48001c03ae0dc706508333c095a02c5033f4002e0dc200110343801440cee0699034d819840d26066900058014c0cd6080d041781994019a019f0020808240092009f007b809a415c2067b032a8074c02c2064f0017819c40d9606c70467823340b660b3d061a4195600a2068502d9830020c9f06870028835a40d1a0261012f81c24049a03e302d98118c0f5607cb02b2805841ad6053b010240f8e1ad2068d0342805841ad601fc8029c002c0dc200110343801440cee06610349819a4019601d70029819941c4a019f01048027c01ee026901308097c1b1a03e3033d80b04101a036902db80ee40b6607cb059e8193c16260c4481dcc075c019606e10670801440d0a0db1044680ee40cd905b787128027c1b1a00f7003d819940dc20051034c819c41c56066d01dc823ec01da06c1020ac028c00ed02c187128027c1b1a00f7003d81b8400a20e13050781f140b6a02c081f1c3894013e0d8d007b801ec0092020900eb8032c001606e10028819dc0cc20693033482b841866080d02d98384c141e07c50160c2cf401e600a303384014e0d0e01d700658002c0dc200110670801440cee06610349819a40fe2082f06028014c0cf6007902da80ec41802066d06de818ac167a04450338401e603ae00cb037082d6402c20ddb03424014e0dc2015d057082d6400f200f503bc816d4076a040105078008e07b600f28008c1a1c00a20677034f81a6c0cc2069303348013c00a6068b0008819e400460663040a811a405de039f064381c9c0cfa066d038682604167204af034080914036e097300c0c0b0403010023833c8013c190a0051033b819840d2606690025819940fda04ad0011819ac1a3e0d1b020a81632031300d7069b835c200470679002581994095a06930334819840cee07ed002781a7c0d360023033d82e0c08c203e305568308c0e1a0435043481a040cfe042106c680914031e018900bf4008e01960679002581994095a06930334819840cee07ed0027832140d3e069b001183634041e00b500c4835c412b200910233810cc086a0719038682ce4084209fd0340819f4048a0bc88048c1a1402be0b5c8011c1a540cf2004b0332812b40d2606690330819dc0fda004f06428338400a20db30434819c41ae200d70108803fc027a00230233810cc086a07250386826e4081600f1033f81b240dd2068903d4816e417f2050300af8011609a208088011c1a1402be0d5a8008c014c0d16004f064281a1c00a20677033081a4c0cd2002303328012c008a066300088298c0cf60091033582bb40b6e065501d5823e40ebe04ff04288083c1829065583438013c00a6068b001181994009600450008802440b6e06930334819840cee066b033182bb400a20a63033d835c4078a021101fa8043418ca0c3282dbc1a4c0cd20661033b819ac0cc60aed00288298c0cf6073f01d382ff41ae2021106198332c08da0a248048c198c00a20a63033d81994033e0c8506b481a340cee06610349819a41ada02090048803dc021a0ba70665811b40ece0727054f81ff412fa05610386819b40b7a0a13016b80bc601b6094305e3400460046066500258198c0d0e019f00228014c0d16004f0642801441ad2068d033b81a640d3606610349819a4101a00110335800ec03ae0209003d8027c016202690615801bc1b1a0d710421809840d5e02450340816dc093e067f0475808d40d12077f05a781c440e1a0307038d82de40e52067b0178811b4174d05b783438014c0d160023033280114033e069300258198c0cd20661033b820340cd601d7034c81a6c0022003b01348098404860d6903468013c190a007b003781aac10860709051c81ad40d8a07c5050780a3400a205b7033d82de408ca072b038681c440e2a0ba50344823ac045a027f0144819fc099e048882dbc02c41ae2009f06c6805cc01ee020900eb8198c190a0ce10028835a40d1a0661034982e9c08da051b02b1803c40ef203a5042c816f4079a03c7043e8140c0b5b0689041d837e20ac706ef03318014401b602a10153819b4125e035d0096819f4151a075104ce4146e02b6008f80ec808120047005303458013c190a06870028819dc0cc2069303348008c0cc607f10047819ac15da0d1f068d8105601a203bd0337819c41ae206e7006b834da011f0023002781a4c0cd20661033b8198c0fe2039f033e8014414c6067b002981a2c0d0e0d6903468032c03ae026d0047810541b1a020f005a82e9c1ae20853063a811b4075e075f038681ff40e3e0a2e820ac014c0d160023002781a4c0cd20661033b8198c0fe2039f033e81a1c019601d701368023c00a20a63033d8053c190a03b7003e827dc19420563003380d540c2a066d03868036c03e20c75034282d6c053b0d3106a7409b60d0e04b5025181a04048a01b706b24023e0d0e00cb00118198c00a2004f0349819a40cc2067703f88298c0cf600530345832141ad2068d0047819bc1b1a06e7010780284016a00fd05d3830ac1ae20c75023681c3412d20bc68047c008c0cc60051002781a4c0cd20661033b81fc414c6067b01cf819f4029e0053034581a1c00fa03a90650800dc011e06850429831d408da06970386825f4062205b9019681a2405fe0707056f819fa011f068700eb8032c0cc600510349819a40cc2067703f88298c0cf6039f033e8053c190a0d690346804340e0a01e50105809f41c760c2b01308210c0d5e06b5036181aac0e120243028d828e200fb068700eb8032c0cc600510349819a40cc2067703f88298c0cf60d690346819c41ae202470108809c4174e0261063a811b4033e0a168011c014c0045) (ReplayFast.packedGroup 2 0x67b0356c1a5415bd044581dc816cc0d0e01d703708004400a2067102228067c195200b1007b809a4179a0b5f0130819b40d02025301d881a0e0a7204e10164803b2088b067101dc816cc000e068700eb8002c0dc200110670801440cee06610349819a405960445033680ec40a72007906ed811b40aba056503b381ea4150e0689038682c4c16de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd690346814ec13ee060d01a682484180e066d01028088c045e02eb00f1828e20a7706e100eb833841bb605b300038014400f2044d0236808140a76056503d481eac0d12) (ReplayFast.packedGroup 0 0x29dc1b840772001102d980144167a0ddb0667819fc1b5e))))
def a5 : List (Nat × Nat) := [(5,0x3fc1f00e807082801120800248104026011), (8,0x3e01d00e10400104042013), (17,0x2800ff06082fc10004101e00e0060020), (34,0xa603f41c20dd064831410a06c02a814009a00c), (41,0x2900e105b82d414009904401e409a0490148060026011), (60,0x7f83001500a004c82401000790300124082029010004c022008), (62,0x1f00e106c02d816a0a004c82000fe04902080a4026010), (71,0x17004001fc0e206c03581a00a0030), (72,0x17007802000f204d01800a4026011), (192,0xbf83580ec05e02c015c0a4016), (196,0x30016c08003f81e408203c01c00dc060013), (310,0x1f00e106c826410007f034013c070013), (334,0x2e20f006002b8100071037014008203e01c00c005e026), (352,0x3fc1c20a805002601000770340104070029010004c022008), (376,0xa004b81a00c0057022010007f0370104070030017804c02000e), (476,0x3fc1f00f0074038416a0a004c820009204101c00a4026011), (497,0x2e00f004001c80d006602480c0026011), (522,0x25007703400fc07003701800a4048008), (546,0x3fc1f00e807082d816a0a004c820009204101c00a4026011), (653,0x2e008003f81c40d806b0340134092030), (669,0x1fe0f807403841900b805b82d414009904402000f207103401800b0057024810407002900c004c022008), (689,0x8c83c41c20b705001fc0ee06c035813408203f015009c026010), (726,0x5501f80e106e82e813c09204501e40b0013), (731,0xff07082e016c0a004c02000ee06802c0104070029010004c022008), (807,0xbc05c01fe0f8074038419a080034016009203801b80c0026011), (810,0x1fe0e807083340e0013), (812,0x3fc1e00e105b02d41500a004c82000f206802801040700300148080026008), (833,0x5002000ff07b03c41c20d706002bc10004101c00dc060020), (839,0x7402e016e0b505802bc152088), (854,0x3f019807d03c81b00aa0500268124082011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1100058144c0cca0699034d8000c0082009f027f809a4024e004901048067c0dc20051033b819840d26066901308097c0e1205870222816cc0eaa034301f580fcc16820ae10017829ec1596067b0365819f4110607ca83aac19940d32069b00018010401ee004900cf81b840cc20693047e82c4c0d9e06c70344800bc1a5e07a90433822820c9f06870008802ac001605310289819940d32069b00018010401ee00b1002481b8400a20d7103458193c03a60685032a819ec15c20343023682c4c134607a903444193e0d0e00ab00088002c0a620513033281a640d3600030020802c41ae2068b0338809a401ee004901048067c0dc2066103498193c04be067b061982b84068603390199823f416260561836781d5c0d110513833581b8401560051033b81a640cc20693034e819a4067e0d1f068d81914105e066f003181a2c183a066d03a68084c01fe00fd027f8352c0fc20bfd064983254192e05b3029c809540a2608b48298c1a1c0156000b03708004400a201d70003814c40cca0e2500cf808240092026901308097c0e1204450160816f406860ae1033d81f2c02c20647063e414c6000e068700eb802ac001606e10008801440cee06610349819a4067a033f06c881d3c0eaa075901d4814c4105e09f7003380d340cda00db0076803e401f600f5003b82b840d6a067b00468118c0f5601f380f3807cc0ac10531800881b840d0e00ab000580cfc1b22075503ac80ea403ae033d03a780cdc066200070028819dc0cc20693033482e6416b2016100b28057402ae067b033e81eac1802056102dc814c40a6a06890589803e404e6006f047581abc0cfe02ff056882c84169d075986d4819c20eab00110343802ac03ae000b019e80cfc0e9e06e106c880cdc0662032f0003801440cee06610349819a40d16074d05ac82184105e03b704fb81d5406aa070d017d81d641606019f06548186c0092065503adc2b840cf507598343819840d26031501cd81a0413ba09cf034481dfc0eaf0d2f049f41d560d1605b30028800441b2203b70349819a40cc206770417827dc00ce073f03438075c0156069d03388360419d20b5f0336833b40d020b33029c813840e1a05a9053880bec105207dd06728098a0e9f0db5034241d3602c2015d032a819ea015700510065802ec019a0671068d819920017000b0370800440d0e0699034d802ac0cd6064503328000c033e003d00248027c016200f7027f835c40e1e03a701d581d2e183a066e8387c19ac0dc20051033b819840d26066901b7822fc10fe080d033681c3415c200db038781c540cf600f3036381ba4005e0689037dc05941749064580288347c1a36066f0338835c40dce0611806b828a20157000b0370800440d0e005100eb8001c0156066507128067c04120049003d8027c016200f701348098404be0d8d06b8808fc088a014101608182c0b7a0647057080b3e0f96067a8160c3894013e0d8d009b803dc0dc20e2f058981b3c0d92068902dc834bc0f520aa70167816720283066500288384c141e03a503bc816f4120d00ab81608001c0d0e01d7000581b8400220051033b819840d2606690055819bc1b1a0c0506c881aa40dce00a1005a803f4105e03bd030a801dc1ae200f300338036c17820a2f05c0819b40eba074d038682164070209690342819141ab900ab81608001c0d0e01d7000581b8400220051033b819840d260669005580ea401a2014102c9820bc13ee006701aa80d340e1a066d017d8036c0c220bad0654818540df300f7042d4184604d6027305ef801da0b2703a9037081a1c00a2061302c980984048a0249017b81a0419520315003d803dc141e07c50075803cc0c220bc105ee4164e04d602730507803ac01e6077905e08216205ef0245017b8128c0d010141834381b8400160007005580344075201d700088338400a20677033081a4c0cd2068500b080504105e09f7003380d340cda00db00f3836e408df0d3101dcc084c01e5014183428001c0d0e01d70370835a40d1a063901048082c0426027d06548283c04c20593007980a9c1ab900d180cf8371a0157068700eb800440ce20d71006b8091c016600ff0138803cc04c20a0f00cf80b2a001706870028819dc0cc20693033481a2c001600ab0065802ec01a2066b0439819c20157068b0005800440d0e0ce1002881a640d36069d00a0819940006004101048027c016202c10335813fc06de0bfd01af832540ce2025301278339c0d0200ab0270833b401aa066d0237816d4076605a7029c80ee208df0665034c81a6c00060041007b80824033e068b0370823f4162606c903448376414920539064940b0602820665034c81a6c002200030020809a4013e007b010481a1c033e000b03708014403ae0d8d0421809840e1202c10222816cc08de03a7059e827dc1c5e06838033816de0d8200768237c1b840cca0699034d8000c0082020903438075c04d2019f01308210c0e12044502d980b04013e0d8d007b819c41c5605b705af8094c0cda03b3034181a02088b068501f180584061706f3051e40506001606e1000881a1c00a20141033580c2c1a3e0d1b0337819c4077205b3036680ef400c60c1d0336803f40a720c17064b81594116a046f00e9811120d9b06e70335801440cee06610349819a406de0881027f819b40a7700fd0528411160b660051068f819bc1a36066b0031830740cda00fd029c8144a077304b30342405060dc200110343801440cee06610349819a403ae000700a0819bc1b1a0c0506c881aa40dce00a1007e816d4077a007700798019c01ce0a2f03ae810020283000703438075c0dc20011067080144077205b3022282cf41bb6014100cf832a40092007b007b803ac0d8e0a0f0302800ba028306e1034380ee403ae0ce10008816cc00a20445059e8376c0752000b034f81a641b8e0ccf033f814ec1802067b00298040404ea012b00bc80504189e016d0475806b40c1b068903d482ffa0a77068700eb8001c088a0dc7000580ea4194204ad0670814ec1ba9) (ReplayFast.packedGroup 3 0x387c1a140cb3015f053e414c60dc200ab06c0819b40ce20679025681a4c0cd20661033b81fb400a20b950298816cc08ce053904078159402fa064f83d5819ea0a6300ab037082e541b02066d06c8819e4095a06930334819840cee07ed0342802440cb2067b00ac82e0c0a270d9d03864002e0dc206870055800440d32069b0005814c40cd6051303328000c00820049004f803dc09fe064f03a681c3c07e603a703a541d360d0e001100558002c0a62051303328000c0dc20699034d801040092066b004f813fc0c9e076b0570819ec0d16074d00e9819520ed7066b0028819dc0cc20693033480bb40eaf0ae303aac0d7c06dd074d834581d340c9e0531033581a1c0156))
def a6 : List (Nat × Nat) := [(5,0x7c03a01c20800248104026011), (85,0xe803c8104072013), (104,0x5b82d414009903c8164092013), (160,0xa004a01e20e105b82d41500a004c02000d0038014804c022008), (249,0x7883b01d00d005801fc0de02f), (352,0x1e20e1060026010007903a81240820380148080026011), (359,0x8003c41d00e105801c0098013), (379,0x38416e0b505002640fe07903b80d8030013), (389,0xb803c010007703881a00ce050), (476,0xb8820008203e01e00e0060020), (546,0x2e00f004001dc0e406802480c0026011), (567,0x2e20f005702000e206e028010407c03801800bc04c020), (649,0x3fc1c20c906102bc144092045021009c013), (664,0x1fe0e8070830016c0a805002641000790340120082029010004c022008), (669,0x135040010407803701a80c005e020), (688,0x3fc1e209e04e024811407c03c81d407a013), (713,0x7f03e01e20e105b82d41500a004c82000fe06802c0104070029010004c022008), (731,0x9401a007a03801800a404c008), (774,0x8003c41b807c03c81d40aa013), (776,0x13704001fc08203c01c00dc060020), (802,0x3a013208003f81e408203801800a0040013), (807,0x7883b4098013), (812,0xf0060024010007103401340820380180080022008), (833,0x128054829c0d003d01c00c0052008), (870,0x7402e011008002080e006e03501800a0040013), (892,0x46418008002080f8070020), (893,0xfd070833418808c0288130092011), (903,0xf006002401000680268104070030010004c022008), (935,0x78030012008003401240820380148080026011), (938,0x7402dc1600a90538290110028), (939,0x74030816e0b005482901440920488228110028), (940,0x1800b604001fc0f204101c00a4040013), (941,0x1100660240092030010004c022008)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45907218296c0cf9083f8344819c40cca0677033481bc404820b19064a82a9c0162067f00cd82f8a07d30209010880fa2101700f7007f80fa617c60259064a405f60d0a06710343800440dc2000b033c801b40f7606930334819840cee066b043d802ac00a2080b02da8208407d206890415805f4106304af0252820b61afa067e80bec19e40dc20ce10448805f40cf5082b8338819ac0156005101048083c04220be3027f8305c0cb70bfd012b8325207d30011037081a1c0156069303348002c0cf20661033b819ac10f600510410819bc0d9a03e902da81a140f7606650381831740456019300cd8305c0d02067f0107809bc09c20c6b0100807f404c6065b0538420860e7e03b301b74202e0ce20687000881b8400160679003681eec0d2606690330819dc0cd6087b00558202c0e7e0819833780f140d99080b833881a1c002206e10005819e400da07bb033281a4c0cd20661033b819ac10f600ab06708014417fa0ce70674803540cda08d5038681fac1706067b00be8082404fa0be305858066c0d02067f02708202404260d888404c16bc0ff704c5028441fae0ce2068702578128419c607e9812781a020fab06790670819dc086a05050272813840cfa07fb034041eee0d2606690330819dc0cd6087b0055801441a3e0d1b0256819bc0ce206cd01de8307400c600fd0336813fc18960c17046a819fc04560237038681a24091302fd0205802be098a04888036c002c0cf2068700558004400a2006d0332838940002007b004f803dc1b1a00af03dd8119c0f9203a503bc816f4120e06e90344821f403aa064700a041f2608ce0e25004f8363401ee007b0370802ac1626060f0344807540f9507bb8057801b41c4a009f06c6809a401ee007b0104819940002000b033c81b840d0e00ab0008801440cee06610349819a40d0a01d5030780e940ef20437034581eec10f609f7003380d3400ee066d03628381a0f770687034280754000206e10028835a40d1a0a0f0037803cc120e06c502dd808040d12065d80ec8077c054e0aa301314183e0cca00010028819dc0cc2069303348384c1c5e087b01d381a0c13ed043782da82cf2015f006d0712809a401ee00b10024808240cca00010005819e40dc2068700558004400a206710715835c40cda068b0057816cc08ce05390407815940f5207ab0344819ec1626060f05bf402be0dc20687067081a14012201d5033d82c2c08c206810270812840a0a0b0502da8362200db000b033c81b840d0e00ab0008801440cee06610349819a40fda04ad003681a2c086e00af0233810cc086a07bb000081f240cba01d5032b832a4013e00f703e581a240dd20b1302de836340f9f03a9063441f2e00a205b9060d4195e0cf20677033081a4c0cd2065683e4c1a4c0cd20661033b81fb40dc200ab002880ebc0c2a0d9104fb80d3406aa066d03868036c081600ed033f803dc03360ca883ddc19dc0cc206930334825640e32070d0392825a410d20d90832ec002c0cf200af023381a1c002206930334819840cee07ed0256801b40d1604370370802ac0e9a03a902c9832840caf019300cd81a041586067e8057c1a1c0022000b0349819a40cf20661033b81fb4095a006d0345810dc0dc206570000802bc0c2a07c906c84195e0d0e068500ea80044001606930334819e40cc2067703f6812b400da068b021b81b84015607ba8057c1a1403aa06930334819e40cc2067703f6812b4086e06e103a6802bc07520ca1030381dc40cf60b83023082ab40e1a0435034081084083607bd0298c06dc0cf90437833c81b8401560ce10028819c41ae20759006b8084401fe013d007982c9c0d9206c70344816ec1122067b00488119c0a060433043e819740cae011580af804c200db000b000881a1c00da01150342810dc03aa0530821bc1a1c0022000b0036804540cf204ad0349819a40cc2067703f681b84075e04370650800040f9104378343800440016006d008a81a140dc20d8d06c88083c0c2a043683e4c0ebc0cf204ad0349819a40cc2067703f680144194209f7030280d540ee2070d05c1819ea022b0679025681a4c0cd20661033b81fb419c206990233814cc1b8a08c50219810d409c204eb033e81a04022a07bd04ac81cc40e32048706f280c120f7b0681034f81a6c03260bb30654414c600da000b033c812b40d2606690330819dc0fda06e10343802ac00220531000081eee03b6067b00488083c1bca0d8c8298c1b8400a2074d0057816d413e500af8342819e4095a06930334819840cee07ed0370802ac172a0b970048805a402b2067b021a819f41706082c8036c002c0cf204ad037081a1c015600110670801440d3a06710057814c403aa006d0342816cc08ce053304d18157409c207a9029c81a040d12066d012781ba40c8300d50515414c6015e00010005819e4095a06930334819840cee07ed037081a1c0156001100288076c0cf6053101078084409aa0d8d068680edc0fd2070c8298c19c40cf204ad0349819a40cc2067703f681b8401560ce1002881a740122017d02d98119c0a6609a302ae813840f520539034081a240cda024f03748035400b60a2a826ac19c40d0e005101058083c04220213013e83634179a066d01d882c4c15ea085b007581a240d8205af00398028c04c2026300b883292015f000b033c812b40d2606690330819dc0fda06e1000881a1c19c20051026a807540d0a065502d98119c1b8a067b04d1815740cfa069503b3814e402a60b9d0336802bc1c3904d58005819e4095a06930334819840cee07ed037081a1c015600110670801440a62076d01de818540c16032100ed819ec0ee2046702998191c118a0433043e813740c8207310243813520ee30685004881dbe040e0b7e83b6c19c400a2074d01d8819b40ed70d4d070e41d360cde0d8d03a5c028410890531833c812b40d2606690330819dc0fda06e10055836441b02066d029881cfc076e0b33038680bec17060321033d818140e1e05b30233814e40c36080e8387c1b840e1d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6650349819a40cc206770335821ec00a2017d040c816d410420865044682f8c034608888446c19c40cd600ab00288027c016204ff060b8222e17fa0255064a4222619c2019300cd8220e0d02067f043cc13841011086583378199419c206890381808ac182e009f014782f8c151e01a300c98066c0d02067f02708218e09920508840cc05f40ce20687000881b8400160679003681eec0d2606690330819dc0cd6087b0055820640d0a01cd033881b840cf207bb0349819a40cc206770335821ec01560051039f82ff419ce0ce9006a819b411aa0351040582c4c0d1205af01f4820fc108204af025082f8c0d0200b101278325210830661033b819a40d26070d0342819e41ad2068d05c181f540cf6) (ReplayFast.packedGroup 0 0x103308210337405f60d0a06710343800440dc2000b033c801b40f76))))
def a7 : List (Nat × Nat) := [(54,0xf8074038414008002080a4026011), (87,0x7e83d01c20d806a8310128054), (138,0x14c06601c40d805c026811002200c), (190,0x3fc1f00f0074038416c0a00400104026011), (500,0x5c416c0a905382600f206902080e0040013), (539,0x3fc1c20c105b82d41600a0), (580,0xfd07a03841b00d5064826410a054), (618,0xb883fc1f00e105b02a014009904001a008203801800a4040013), (664,0xce03f817c0ae013), (775,0x2500e8064830016e0b504c02000d003801800a4026011), (800,0x5b02000ec04101e00e006e03201800bc04c020), (811,0xe806c034013207902c8120032013), (813,0x13607402d81600a905202200f207502c80e0050013), (814,0x38185e01f008003f81f40f207103781a007e038), (903,0x7803001200800340134082038010004c022008), (933,0x9a82a00f206801a80c0052008), (934,0xb405401e40d004101800a4026008), (949,0x16c0a8034010407003701780a4026008), (950,0x3fc1c20c105b02a014009903c81a008203801800a4026008), (951,0x5c41200710268080022008), (952,0x3c012008003c8134060029010004c022008), (989,0x3a01c20c904c82000f204101800a0040013), (990,0x1ac07902f01180820290100064026011), (996,0x1e20e807083241800b704c02000f20410148080026011), (997,0x3f41e20e807083400e0013), (999,0x140080030416e0b5058028013208001e00e0032011), (1002,0x8003fc1d00e607083601a00a00440218090013), (1012,0xd603c81dc06e013), (1013,0x3e01c20d906482d81520a704001a0070013), (1021,0x8003f41c20de06c0354140060), (1028,0x7f83f41c20de06c0354140060), (1029,0x50416c0a905382600f206902080e0040013), (1036,0x7403041600a904400d0050013), (1040,0x3a01820b505802a4110028), (1045,0x5c41d00b605a026011007902080a0040013), (1046,0x7c03501680800340160070013), (1048,0xf807083641920b404001a0070013), (1055,0x4001cc0e105b02d41520a704c01f00f207302080e0040013), (1056,0x2e010007f83c01d00e6070836014008804302000e406402400c0026011), (1073,0x8003841bc0d806a82800c005d), (1084,0x7f83f41c20d806b8354140060), (1089,0xff07e83841b00a003001580a8013), (1092,0xff07e83841b00a003c8164032013), (1093,0x13607402d81600a905202200f207503480e0050013), (1094,0x2320e805b02d01100790348104050013)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18b0148810140cfe0421033d82ab40d0204fb812282bfa084307070477410160cf206930334819840cee07ed021a810cc0d3e069b06358102c0d02070d01228108413c2065700bf40fbe0016006d0197819e40dda04670349819a40cc2067703f6810cc067e01e303458050c0022031b037081a1c015603ef03e581a24162602730148813ec0cf607070477819fc18d6040b034081c34048a09e1032b8098207df000b033c81bb408ce006d019781a4c0cd20661033b81fb4086a0433000880c6c0dc2005104038084c07de068903bf816e40f52056500fb81e6c101e067b02028215e099609468407c1c1402be020481f7c201c05220273007f8084c0016006d0197819e40dda04670349819a40cc2067703f6810cc067e033d00f181a2c02860011018d81b840d0e00ab002881c0c09f6067b00af80fbc040a05b903d4807a40ac908078349819a4001606790330819dc0fda006d019780cfc067a06ed02338078c0d160143000880c6c0dc2068700558014415ea085b007582c4c01b606c9036381a240cda05b903d48382c0aca01f701028081c04fa002f0000819541be206808376c078c0d1601430008801b40636000b033c81b840d0e00ab06b481a340d0a01d50376819941c4a0513000080824009200f7013480d0c07ee0b7f033d819740d120c4502b7834bc0cfe07cd80cd8097a0cbb06e90381803cc0cba02008376c1a1c0d0a01d500f181a2c02860011003680c6c001606790370802ac0cee06610349819a4067a033f019781bb4042602730048819ec08c20aad061181a040cfe07c9812281ebe031e02608376c1a1c0156068500ea80abc0d12077f01d481a4c0cd20661033b81fb40dc20051057a8216c01d600db036481b1c0cda0e0b00fe829f4040e020b013e800040caa068106b981cfc15ee0374832ac1dfc07520687033b819840d26066901228277404c20d2f00b88206c0cfe03f184f081c32055f0685037082c4c0e06021300fe8381c1c16066c80f1c050c0022006d018d8002c0cf206e10343802ac03c606650712800040092007b007b8144c068603f701578119c0b0601d5032380fc40ca30a0f00794160e0caa0a05033d82ca40cf903f183708014416fe0647033d81f1400de07ab036181594006a0539003f819b2055f006d03438004400160679018d8050c03c6051301fb80cec066a03f10712808240dc206610349802440cf602af0344815c60fba08768157c1a1c0dc201e30712808240122067b03428075400da00110005819e406360143028980fdc07d6033b019a809a401ee00ab033b819840d260669037481c0c01e6020100fe80abc02b2067d027281514100e05a902d3821d40b06058703c68098c0dda07af02b88183e0e8a0d7a8289c389400f606e1005581f24187a060e80f1c004400da031b0005819e40d0e0051033b819840d260669019e80cfc0662033700f18119c0b66051303bf81ea40f960a8102b2819f403ee053900ac819b40ca2075384d5824fa0ca301d50370819440e060d8b01024144e03c605b30005819e408ce006d019f80cf40dc2068700558004400a206890589803d40ea601d5032a828140aba0513033d41d4e0d0e00ab03708004400da033f034482c4c052200f50139803fc0016032f0349819a40cf20661033b81fb403c604670219816cc067a0143018d8014409f6067b01f7828140aba0513833e814e40f9a066c81f7c1a240d2606690330819dc0fda00ab002881c0c11de03ef033f8343411cd04fb833c81a1c0cee06610349819a4155a0c2303408272c0cfd03ef834481c0c0d2606690330819dc0fda015f0477835d40cfe09e104734078e02860011003680c6c0752069303348002c0cf20661033b81fb4066e0331019780cfc067a06e10343802ac0d0a01d500be81a240efe05af03ee82c5c10ee067b004881dc40426027d000082bd41bd209dd0697821b4103604fb026282ed40865017d834381a1403aa06e106b481a340e060b1300be8084c0cda0091010082e2c03ba067b00f1819f4154604e506c94050e0022006d018d81a1c015603c500a181a2a063706e106c683644013e031a81e2c35c40eb200b1018dc0cfc1c49014380368002c0cf206e10343802ac0022005100a1838941c5600f7033680c6c08ce05b3029c8203c0aca07a903d581a240cf60b1301a18385206370e2b03368389404d200f70104819940ce206e10343833840cee069f034d81a4c0d0a009100ea819ec1616046103408138409420b05034481c0c162601fd019a80fdc02b2050d033e83674097e04c3020c80c6c1245014380368002c0cf206e10343802ac00220051033b819840d260669019e80cfc065e0331019b81fb41b02066d000c8119c0b66053902198203c0aca01d5036881d840ece07a903d581a240cf60b13034a8057c042600f5009f80a44040a00310477819fc135a040d0386804d402860d9c800cc1b841b02066d034381d640ce20661034981a1402fa068903bf816bc0fba0877033d81a540122015f01038084404260031042d833b400320e2301298093c0faa0b14800cc1a140d1205af043b819ec02be07050343807540cda005100308028c110a0857033e834bc003208a103a98258a02fb068500ea81b840cee06610349819a40e060b1301098024403fa067b00ac82cc40a25006d8005819e40dc2068700558004400a20677033081a4c0cd2006d0335821ec0f76017d043980e9c0756066f01a7c23e4183a00fd027f405f60d0e001103708002c0cf2006d03dd819940d2606690330819dc0cd6087b0055819c41032068b00be816cc069e066f036680f1407de086505f182234114f066f0343835f418be0c5d033f833240d11086586708068c0326053303eac13840d01034f82d9819e408ce06710349819a40cc206770335821ec01560051039f8208417fa0ce70674803540cda034f01a8814e40faa05650257812940da207a903d582f8c0cfe0689033d80a3411dd08198338819ac0156005106b88035c01fe00f3042d81b9c1031) (ReplayFast.packedGroup 2 0x3f703cd8075407dd079b8370801440f960c0102ae81a240cf606e90594803cc0cfa00db0202c14f40cd903ef8370801440c8e0b7f0507801bc0cf600f3036181eac01b6002f02b2819b402b2053d033e4062e0016067903768119c03c6068b00a18004400da031b037081a1c01560677033081a4c0cd2033f019780fbc03aa07cb034482c4c04e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x21305f182c4c03360689033f8062e0ade04c5056c4050e00da000b033c81a1c01560011018d8050c03c6068b03768119c0316066507128144c00020049003d803dc0686) (ReplayFast.packedGroup 0 0xf1c19b411aa070d034281b840f76066503f582e0c0cf6070500af807f40412))))
def a8 : List (Nat × Nat) := [(12,0x3fc1f00f007083241800b605a827813809904802000820380148080026011), (54,0x7c03a01c20a00400104026011), (161,0x7c03a01c208002080a4026011), (190,0x7f83e01e00e1064830016a09904001f40820380148080026011), (197,0x7e83841b00d506482d410a054), (241,0x3e01e00e807083241840c005b02d41520a7052028812408a04402000f2068024010407002e0140080026011), (343,0x7803241800b705a826410007f03e81e40d004101c0080026011), (423,0xf807403001680b0054826011008003c810407003501800a0040013), (482,0x7082d814208003f81e40820380148080026011), (504,0x6c03541840b705a82881320920450220108018), (514,0xf1077833c05c013), (528,0x5f01f807d03c815409a041), (637,0x17807c02000fe07d03c815c0aa038), (649,0x1d00e1064830016e0b504c02000f20410148080026011), (696,0x4001fe0fd070833417809e04e024811407c), (705,0x11007f83c41d00e106802400e0030010004c022008), (775,0x7a03b01d00e5066832416a064), (808,0xa004a0150080034010407c03801800a4040008), (810,0xbc03f41f00d805b82d413208804001fc0d005701c00d0030013), (814,0x38185e02e014007c03c010007f03e81e40e206802080e0060020), (937,0xff07e83c41de0c205e02d414409e04e024811407c), (973,0x14008804001e20e8070834012008003f81c0082038010004c022008), (983,0x17807c02000f2076034015c0aa038), (996,0x17807c02000fe079034015c0aa038), (998,0x17807c02000f20740340154070019), (1002,0xff070837c0ac013), (1031,0xb802000e206e0340134060011), (1036,0x3a016c08804001fc0f204101800a0040013), (1067,0x8003f41de0ec07303901c20cd06102f014407c), (1074,0xff07883841920a003c8164032013), (1107,0x8003e01e20e105e02d010006802c00e0032013)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34302de82084190a0c7b01cf82bb412fa067b033e80ef407560d19038280544105602048207c002c0cc6017b023681a4c0cd20661033b8046c0cd6080d000881a1c00a201e3037181b54190a07cb033680cf40d12066501a881a2c081e043380cf8378a081f0687062e82fd406f70d49033840d460b66053902ae4078e0016066300bd811b40d2606690330819dc0236066b040681a1c01560011002880dec03c6073f01b782ff4074e0671040c8339c0d160ce902d9833b401aa066d054f814e406a203390199815940f520a1b0344821d4162605ab007f815fc1929037b83498198c0cd20661033b819ac101a0051019e8347c1a360a9f01afc018c0cd9017b83498002c0cc606690330819dc0236066b040681a1c01560011002881a140dc6017b00e9819e405d2046903328378c17c6009f0058803dc09fe036f05fe80d7c192a0671040c82234179e025301278339c0d160821038681a0419d20ced0589808f40e4e04e10344819b405e6037b0524405ee0d0a06e303498002c0cc606690330819dc0236066b0406800440d0e005100bd80d0c10420c7b01cf82bb40cf6067d01de80eac0e0a01510415807f202f70685037181a4c001606630334819840cee011b0335820340d0e00ab00088014402f606790174811a40cca01e306f181cfc17c6036f05fe80824016200f7013480e9c0fd60bcf007582c4c10b60671040c810cc086a070d036481a24047a0b0b006c81a2c0f3a040f0100819b40d0205af04c28151c0acf04e102d4405ee0d0a06e303498002c0cc606690330819dc0236066b040681a1c015600110028805ec0cca01e300cf81cfc17c6036f05fe80824016200f7013480e9c192a0b5b012f80d2607d2067a80bdc1b8c0d26000b0331819a40cc20677008d819ac101a0687005580044067a06450086815e40d15011b80058198c0d0e00ab0008819dc0cc20693033481b6c0692046d008d8075403ae07cb033c80ba40d120815033281ba41bc60bef007b803ac068605bd06204046e0016066301a4811b40db6068700558004400a20677033081a4c0cd2011b0332805ec068605bd01fb811740cf2081505db8378c1026097d068c819ec17de067d0382808240fc9045d836d81a1c0286019f0006801ec01ee026903a6806fc04c103f78331801440cee06610349819a4101a064704be406fe0ef206db00288283c0f8a00f300518039c0ce203a5042c405ee0236066500058198c0692046d036d81a1c015600110028819dc0d3e0699033081a4c0cd20d9100bd819e4102a0de305f78082401ee01730134803ac1626025f036781b240d1205b903d4834bc0aca0aa70622816740cfe067b0268805bc020e0433027b825fc03ee08130102805440cf9017b836d836440d0e00ab0028819dc0cc2069303348050c033e000d003d8027c01ee026901308216c01d606c10507801dc101a04ff00338028c02f60374808dc002c0cc60349023681a1c01560051033b819840d260669019e81fc405d20c75040982a7c1376070d033e819b4023605bd04be804340c56020f0108836341c3a09c10550809b40d15011b800580ba400a206930331819a40cc2067703f880cf418f6067b01a4811b41026067d00a782a7c0cda06db0343802ac00220d91008d83604021a03a900df81f2c0d160689013682c4c142a03ef807b8050a0693000b0331800440d0e068500ea80d2407de03f701a181a1c0156068500ea80d240cca03ef03498002c0cc606690330819dc0cf2081502348378c00220bef01348097c04c200f7010480fdc06660339036d8216c01d60b13036481a2407d2020100fe819ec054e0151022e811960d16067d02a282a9208bb068503828002c0cc603ef033c811a40d2606690330819dc102a068700ea81b6c015600110338836040eb2066d03458117403fa0bc500a881c341326067c822ec002c0cc603ef033c811a40d2606690330819dc102a0349033281a1c0d0a01d50055800440412027d05f782c2c03360de081fbc198c0cf204690349819a40cc20677040a81a140db60051063d80bbc1a32067b039381c140e1a020104c080824095e0bee81f7c0d240cca06870342807540db6000b0331802ac00220677033081a4c0cd2014300cf800340412007b007b809a404c2025f05ad819ec08ca072b01f480d0c1552080d0507801bc0f8a00f3036281aac0402045d015381a2a07d30685042d803ac162606cf036481a2404020d2f03d88132c054e0cdc81a4c1a1c0d0a01d5036d8002c0cc600ab0008801440cee06610349819a4067a07f1053180e7c0cf6067d03828054403fa02090107808541b1a02e900a18046c076a0c7f05c48333c02070103034040ba60d2606630334819840cee07f1019e801440cf2046902568073613060ca2808dc083c1b1a021501048002c0cc6033d0349819a40cc2067703f880e7c0cfa0687005580044028601cd008d80ea40d1602cb813683282039b06870008802ac0412014301078363400160663019e81b6c0ce207590165813540d150143834c81a6c00db019f065a4002e0d0e00ab0008801440cee06610349819a40dc2000b033c801b40286066b03dd821ec07d2073f04108073406de0bfd023380e9c0ce20819067381a2c19d205b30676803540cda0539046a8159415e6070d03b381ea40f5602e9039981a240cf60349058980c040522097702108102c0cfd03e9833581a1c01560051033b819840d26066903378078c07e6034f843981b340ce101e38337819ac0d0e00ab002880d3a039b06850349819a4001606790330819dc0286066b043d81a1c002206e103dd801b40156005106b481a340e7e082101b782ff4074e0671040c8339c0d160ce90676803540cda08d501a881c3403c601cd040580fa401d60b13036781a240b5e083f055881bbc0636098503c6821dc0ace067b04368390c09e207de818dc15b4115901e38330819dc0cd206930005819e40286066b043d81cfc00a2036f01d3819c40d0e00ab00088208417fa0ce706748035403c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6690008802ac00160663008d819ac101a017b02368103c086a01e300fd81b54190a066d019e80d440cca068b02b6810cc17c5056d836a819b4013e00b10617835241ae1043583498198c0cd20661033b819ac101a005101a182aa40ffa075f039381ffc17f9040f80058198c02f6046d0349819a40cc20677008d819ac101a0011034380144081e) (ReplayFast.packedGroup 1 0x460ef20a9102dd81a240e0608cf0105809f41982006f047581abc0cfe04a7017f8274c0716090303b9815a410860cbf01c44002e0d0e0051033b819840d26))))
def a9 : List (Nat × Nat) := [(5,0x1f00e80708200082013), (8,0x4041f00f007083041700b505802a01440a004c824811208003c81c40d004902000e0064030014804c022008), (54,0x11803c8124070029010006402c014), (129,0x2900d606a03200d00500278134092013), (161,0x8c01e40920380148080032013), (223,0x14009403c41c20c105a82a014008003b81a00820380148080026008), (230,0x7403841b00d006483081600a2050024812208a0440120026010), (357,0x3e01c20b805b82d414009904402000fe06802780e0030013), (372,0x1d00e104c8120026010), (397,0x7e83a01ca0c905a829010a064), (420,0xb805001e00e106002000f207703a81a009804101c00c0040013), (423,0xe806102e01600a90510248114088040010407003501800a0040013), (424,0x7f83c41d00e106802c015e070), (431,0x74030016c0b4057022010004101c00c0050013), (445,0x16a0af04400d8050013), (500,0xb805001e00e1066830010007903b81d40d004101c00c0040013), (503,0xa081e40920380148080032013), (507,0x4001e20e806803041520a002080a4026010), (538,0x3a01c20d006080a0026010), (558,0x3e01e20e106082a014008003401240820380148080032013), (562,0x3f41c20b704f027012408a03f01bc09c013), (691,0x8003fc1f40ee070835c17c07e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab3034582a440ef203b50008800ac0d0a068700ea81b7c0d32069b0104808440382093b03368079c1aba0ca100008050c0ee20043033c8195c08c2067a8015c1a140d0e01d5036f8002c0ce6005101a3800ac0cc605d3002a819bc0d5205c900f5831ec073e067b033e817560e0a015100fe407ae0cca00d3033b819840d260669040682054001e006f033c801ec03d505c983328034c0cc60677033081a4c0cd2020901078173c0bae0c4b0007819e418a2067e802ac1a1c0ba6066500698002c0ce60347035181a8419c2002b002a8198c0d0a01d5036f801440cee06610349819a40baa0c7b01cf819ec0cfa070500a8807f40412021102e481a2c0bae0679023482df41bc60727056381c34048a0b3903404175e0cca00d300f5417560d0e0665006981a1403aa06df033b8199c0cea0699034d819840d260669040682054001e067900cf800ec0412007b0058809a400de07c502e48210c04c206c5035581a2c0e1206f7010080764106505d380158198c0016067301a381a140d0e01d5036f801440cee069f034d819840d26066903f880ba418f6039f033d819f40e0a015100fe80874005a00d30062802f4077e066f033882acc1c060b89034581a0405ee010b00bf400b6041e067301a381a1c005a013b862580e2c00af04a7033f400b60ce6034700288327c076a0ab30548816ec0d16068901368078a005706850343807540dbe0d690346819dc0d32069b033081a4c0cd200570016800ac0276066502bc8034c0cf2081502348378c007602090134807f4147a0261012f807ee0dfe0701037981482027700570005819cc068e06850343807540dbe0051033b819840d26066903f8807ea00af000b033980d1c0d0a068700ea81b7c19c205c5002b81994002600d302bc819e40876013b02e7802440cf6046106f1835f418ba067f0344812940ba305bb04484173e0cde06a903328034c0ce60051034c81a6c0d3a020901058083c0422003b0435827bc012e01a3034481b3c0b760cd3044480fec075605cd80e081a2a0277000b033980d1c0b8a005703328004c08760579033c81a1c01a6068500ea81b7c1ad2068d034c81a6c0ef2013b0048819ec08c20de3001d802c404d20261012f81c240b9205cb83458091c0486067106b5824ec1c0e066c82e4c19cc0ef203470028810dc0b6a09e702bf8311a0277000b033981de40cf2068703328034c03aa06df0028835a40d1a0677034c81a6c0cc20693034e819a4040e0209010580844042e027d001d8068c0326019b06f181a040cfe0461022c811ac0cf6067d034a81c14006600150336824ec0afe067103458091c038200a9013180fec10e2057302dd813e407660ad9034481c3416aa013a821dc15e40cf2068703328034c0d0a01d5036f819dc0d32069b033081a4c0cd2087b02e4819bc10d6020b003d802440076043b033d417260d2606690330819dc0af20679043d81a1c0cca00d30342807540dbe000b0339835a40d1a0699034d81de4084e0091033d810ec0076007b0134801bc0f8a0261012f81b140d560709037b80804147201d900ee81a2c0afe066c821dc19e408c20ce1033b819840d26066900d18064c03360681033f8100c0986043b046f8142c0e1a049103888123a0b8f0671033980d1c00a205b504f3815fc0b830e0103364109e0ce607790349819a40cc2067702bc819e410f605e302e081a1c0cca00d302e581a1403aa06df0670801440d32069b01048082c041a0211013e80a6c0586003b04228283c00de07c500d18064c033605d7036281ad40bda0681033f8109c127603a5021b819b407fe068b04b680f34078e0a89041d819f408b205c3826f8142a084f067f06cd817ac0bde067303bc81a4c0cd20661033b821ec0ba205db02e681a140d0e01d502fa8177c0bf606030670801441ad2068d034f817a40d3205c7034d817240d3a05d50680833fc0bb20671002d8018400be05d303368173c0afe060103458207c0382024702ee80fec0bf2026302dd815cc0bfe068902fb82a8c03b2027f02fe80a24122a04c90271817c415b205f3028581c3408c2046b021381c6c0bca05e702d5c17840b4b05c3047f415fe0b6a08dc82bcc1a1c0cca00d30342807540dbe019f06b6815b60412026901308097c0e120444802bc002c0ce60347034281a1c03aa06df0028819dc0cc2069303348015c03f701fb006980314017a03bf0337819c419a60779055982e24199e093b034481a2c0d02067f0336810ce0e06022907038103e04fa0b0080fdc002c0ce60347034281a1c03aa06df008d819e4095a01fb01c5802440cf601db0230800dc137e082c81c5c19bc0d5206730670801440d32069d01078084413de0c4b004b81f840d12067f0367808dc0b760cd3026280fec075a05090436807040b4a068a80fdc002c023606790256819cc068e06850343807540dbe0051064f80ed40ef20ab30548816ec0d16068903818078c01220e07033d819b403b60aaf001b8316203c706870108809f403820ca1001b8098404be024501148377a038702ff0196407060d36069d03388038c183d011b833980d1c0d0a068700ea81b7c0d320007008d819bc02f608cf01058083c146209ef01de833340d11017b833781b7c0ce6005103818352c0d1200a1066980ef41461011b833980d1c0d0a068700ea81b7c00a20c9f01da82acc152205bb034581a240e0608cf013e823ac0cfe04a7066780bfc006e0c59042180cb4072e09ce802bc19cc068e06850343807540dbe0ce10028835a40d1a0677035181a9c0d4206610349819a40fda0009033c80584002200d30062802f4077e00570337819c419a601c303bc82acc1522093b006880f440d12068b033681c0c05ee0e0700f38349404fa02c3070c80994056e02b3000a809fc0cfa0aa3027380444038100118349819a40cc2067703f6819e40012082f034281a1c03aa06df0008819bc1c7e0a308008c1a4c0cd20661033b81fb40cf20009041781a140d0e01d5036f819cc00a2069d064f80ed40021) (ReplayFast.packedGroup 2 0x6850343807540dbe013b0048819ec02f6067900ed81184137e0de30416405ee02760673019f81a1403aa06df0003805ec119d013b833980cfc041e013a802ac002c0ce6033f000881a140d0e01d5036f80144193e0779055982a440b76068b034481c0c00aa009104678381c03fa067b0336805a403b60aaf06f18316200ab000b033980cfc00a2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x68b002a82a440ef203b50008800ac0d0a068700ea81a640d3602090108807041276066d00f3835741942000100a18010c0cf205d382348378a0b93000b033980cfc0022) (ReplayFast.packedGroup 0 0x17660ce6033f0028817241566))))
def a10 : List (Nat × Nat) := [(8,0x7c03c01c20a004c822410004001c00a4026011), (21,0x7c03c01d00e104000a4042013), (22,0x17107c038413208804001a009e04001c00a4042013), (42,0x7c03c01d00e105a826412008001c00a4026011), (43,0xe106c82640a8013), (141,0xf8078038413208804001240800380148084026011), (157,0x17107082d013207902000e0052013), (189,0x78038416809904001e409204001c00a4026011), (224,0x4d817e0b603f81e4070013), (225,0x6c03541700b5050026412c088), (241,0xb883e01b00bf05c02d414009904402000fe07d03400e0042013), (245,0x9804882240f206801800a4048013), (253,0xe0607703a81c40de06d), (453,0x5c41c20d805a028013207902000e0052013), (519,0x17107c02000fe07903a01a00ae055), (531,0x6402e20f8078038416a0a004c0224100040014804c022008), (537,0x7c03c010007f03e81e40e206802b815406002f), (541,0x19007c03c01d00e10500260112080014804c022008), (694,0x8c83e01e008003c81a00b004901c00c0026011), (700,0x7c03c013008002480a4026011), (703,0x3fc1c20c105e02bc140040), (722,0x4001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e6072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031008e), (725,0x4001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e607203881c00df06e036c1b40d906b83501a60d0066032c1940c8062018c08e), (736,0x16c0ae05401a007c03801b80a4026008), (737,0x7083701b00d7068033c140060), (739,0x7f83841780b605401a00800380148084026008), (740,0x3e01e00e807082d013208001c00a4026011), (741,0x38185c01fc0f006082f016a0a003c81dc0e40710340100060013), (742,0x4d81fc0bf05b01e4070013), (743,0xb883841680a004c01e40d004001800a4026008), (744,0x7e83841b00cd0648304140060), (745,0x1d00e1064824411007902c8120032013), (746,0xb803c0100071034013c09a030), (747,0x23009803c8124052013), (748,0xb883e01e00e8070826410004001c00a4026011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb1062c80b2c0d1501db8005819cc002205bd0343801440cee06610349819a4067e0855033781aa4018a01db03318282c18ea046d03f881d8c0e1a07fd04be80fe40dbe0d1901d682ec203b7068700088002c0ce605bd019f8014410aa00130147802840cde00c500048076c03da067900eb8019a03db005102de830040cf6033f0670812b408ce0503043e82fe40d1206d100f64076e0d0e000b033980cfc00a2001102de821540cde00130050800240dba028f0062804ec19c201d50033819e4095a046702818096c0cf601db030d830da04b7005103828203c03ee056503d481a2403db01b105474019e0dba06a900038242c00ee03bd003380fe40057075d01ba400260dba0677033081a4c0cd207ed041780024146206788009c19bc018a06a9034c81a74189609ef03f08025c0cfe06890367833220023000b033981a1c00a20d690346819dc0cc20693033481a140022066b000980d0c101a08210337800ac0cca00c700f6810d415da039f0234811c40756067d033c8074c033e0d7d062f831740cfe02310112808dc0d120a5b03bd816ec098a0a3d064780fec1526086d010881d840f5a01c1039c831840d1501ed8343801440022000b0339819ac0d2606690330819dc0026080d0410819bc0d0a002b03328031c06860699034d8177403a605df033c811a4013b0de301ff400ae0d26066b0334819840cee080d033980d0c077a002b037282bb20027001103428002c0ce6068700288198c0dca002b03328004c017e09350063819c40cde0779062a821c200270687000581a14002206630372800ac0cd606730028835a40d1a0699033081a4c0d3a00830410819bc0ada05dd00098027c0bbe0c4b03f080cd40676034b033f808ac044a0237034481dec098a0b630436819ec0fba015f056081a2a0027068500e9819e40cc6056d0028819ac1042066f033281b940d32069b034e80f5c0026003d012c8096c1bc607e102308116408d600b5004e819ec0cfa069503828390c18da0d2700f2807b40062066d01d581a2c192a03d5071940f5e0cc6056d033281a640d3603d7001d4177e00a206730335820840cde0699034e8027c01620c4b03f0819fc04560255034481dec0b760cd3064780eac0ec20c9505fe40f5e0d0a01d3033c801440cd6082103378198c0dca0699034d81a7404b2025b06f181f8408c204590235802d4013a067b033e81a540e0a0e43069382d9c03ca01ed001980eac0cda068b033883254015203d70719417760d0e000b0339800440d0a06e50015819ac0106056d0028820840cde0665034c81a6c0b96067902ee8174c068e0335019d80d2c1bc6003d06be8317c18ba009f033f81a241a9604c500fe8057c184105cb83328000c0b9505dd802880044001606730335820840d0e068500158199419c2067902e98378c1afa0c5d033f81a240bb704a502ecc16ec14e505d383428118408d608af033d4172e0cca0685037281a640d36019f0467800ec013e0d4a82b6c01440cd608210337819940d32069b034e80824041e0211062581f840cfe022b034481dec0b760c8f03b080dbc17fa03ab064a8095c07ff003b00b1c004c00790083833281a140dca0687033b81a640d3606610349819a4000a087b033c8074c033e056d001d400ae0cd606730028819dc0cc20693033480cfc1a3e0d1b041780ef40cde067101b782204113e00b703ae81abc0cda0ce701ff80fe401c205b5064182eba002306850005819cc0d0e0051036f807540056001103328034c0106066301a180efc0412009f0058809a40b920679021d819bc1a9606a900fe8080403d60163068c417260cc606850028819dc0cc2069303348205408d20c7b068c819ec0a9307050100410ee0d0e00d3034280754033e0843013081c2403b903bf83328034c0d32069b001e8175c0082067900078174a0107068700088199401a6002b0342807540dbe000b0339819dc0d32069b033081a4c0cd205790000819e400820209004f802c404d20091033d8118401060343040a8378c04be02610384807741896067f025282ba203bb068500ea81b7c0ce60d69034681de4077d00838008815e40cf20687034281b7c0cca00d3034c81a6c005600010020808240122067b0230809a400f6004900ea819dc0cc206930334801a410f60de30041835f40cfe04a506134020e0d0e001103328034c0d0a01d5034c81a6c005600010020809a40af20679036f808240122067b023081a4c0cd20661033b8012400f60069043d8378c04be0261038481714001606730028835a40d1a0779021d80d2c076609f70033801dc0d8a06ab010081bcc147201d900ee834740d150069834381a140dbe0091033d81184000200d300ea8197c0cce06a30348801bc0f8a06c50361807f40402003500ac81bd40106067d03368152405c60917046b801a40d020b0b046c819c20877000b033981de400220579033c81a1c0d0a06df03328034c0d32069b001580004008202090048819ec08c202690058807541ad2068d021d8378c04be0261038480efe0b9602cb833981de400a2043702da815fc177203fa8008c00ac0d0a068700ea81b7c001606730028819dc0cc20693033480cfc00220663017481fc418f6039f033d819f40e0a015100fe809f400aa00d30062802f4077e066f03388334c15660689034580bdc00e100558108808240ce6033f0343801440276014301da82acc1522068b0165807020023000b033980cfc005606850343807540dbe0051033b819840d26066900088034c018a00bd01df819bc0ce20cd303bc82acc1522093b01e881a240d16066d038180bdc1c0e01e70105809f4058602b7013f801c40fe200548038c0cfc0d0e0e0306678372c04c90055834281a1c03aa06df06b481a340cee06610349819a40fda082f0004819e41b7600d100388099400ba0aa28008c002c0ce6033f034281a1c03aa06df0028800440b920c9f0559801540b76068b034481c0c0bb200910703807f40cf6066d00ac81cac104e067c82ecc002c0bb1) (ReplayFast.packedGroup 2 0x6930334819bc0026009f00508175c10d603d5843d819e206d301db0332800040d0e00d30005819cc002205bd0670801440d32069b033081a4c0ef203f901fd80da4074a067100f6819e408ce025b0058802cc0076004105cf81f140346019b051381a0400b60503033f813640cda037582638271a04b702cb02e6407b60d0e066500698175c033e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x679033e821ec0a7a006f03e2819b40d86005b001a819c4002e03a501fe80f1c0e5e04bf021e8136c08a6044f021281432040b0835010240f5e0cca0001036e819dc0cc2) (ReplayFast.packedGroup 0 0x3fd8024801ec16fe067b023181eac110e01f701028058402b2))))
def a11 : List (Nat × Nat) := [(4,0x94026411207901a80a4026011), (8,0x1f00f00740384100013), (9,0x9a04001e20e105a01e4052013), (21,0x3a017a0b805802a414c088), (42,0x2e20f80708264110080034013c09204001c00a4040013), (51,0x4a02000e806082c014009904401a009204001c00d4052011), (52,0xbc05c025011007c03c01c20c905402401000290100064026011), (56,0x2f00f807083041700b504c822010007d03b01a0030013), (65,0xf807802a413008904000e0026011), (78,0x2300e8070834013008803c812007001900b0050026011), (177,0x11804c016007001900b0050022009), (237,0x3e01d00e104c8200052013), (238,0x17009b03c01c20b505001e40ee07202000e0052013), (246,0xf807082fc16c0b505002601000680248100052013), (258,0xb8044012008003881b80d00500180080022008), (301,0x4d81c20bf05b02d414007902000e0052013), (357,0x13607f838416a0a002000e0052013), (436,0x3e01d00e105a828011208003400a4026011), (442,0xe106e83681aa0c105f82bc12408a), (479,0x118074038413009103c80a4040013), (490,0x6102a41440920450224090013), (491,0x4001e20e105a026011207903400a4026011), (510,0x2e011908003c41d00e106103041780b5058028813c09c049024011408904001c40d006002000e0060029010004c022008), (541,0x2f017009b03e01e00e105a828010004902000a4032013), (676,0xb803c010007103701a009a030), (740,0x2e00f0070832414008003400c0026010), (741,0x5c01e00b404c02000f206802480e0026011), (745,0x17007803841a20c904001a0060013), (748,0x7e83841b00d50680304140060), (749,0x7e83841aa0d00648304140060)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x679025681a4c0cd20661033b81fb40d0a068703398032c0db6000b061c821a41bca067106bc819b4004e006100128035c1c8e068a806bc19e4095a06930334819840cee07ed03428002c1872068702d7813bc0d1207030563823cc04a6024f0114808b40d02099f033f81c3405fe0aef056c8122c09f2006b8249810e200c306730065800a4056607590345400960d2606690330819dc055a067903f6812b41bca0671034281a1c0ce600cb036d8002c187200250345835c401ae0211007f8252c03f90025801381a4c0cd20661033b80ab40cf207ed0256837940ce20869034281a1c0ce600cb036d8002c18720ce106b481a340b5e04ef034481ba402fa07030012807f404160211010b80a6c00c20073071181aac04ae025301268093c0482028b051c81a04133e06fd038682cc402110061834281a240e0606790343819cc019606db0005830e400d6005f06cb4009e0ce6068700658002c187206930334819840cee02ad033c81fb4095a0de506bc819b40ce20869034281b6c016600270345816bc05660689065c81c0c045201fd033f8082c0426027d017f80e340f890027833c812b40d2606690330819dc0fda06850343819cc019606db0005830e419c20d690346819c41af2066d005981a2c0b5e04ef0344805f40e0602b300fe8018404160213010b809f4004e046903e2838a40a1600a3002f8098c04520aa3033f8275c192204c90386819ec0266012d06ce40ace0d2606690330819dc0fda015f00ac819ec1b3a0ad28059c19c40ce600cb036d835c401ae00b3007f834d200c3000b061c819cc0db60687006581a14172e0d790336819c40cf205af034481c0c03fa020701058084c04fa006f03e2838a40d8600610051833b4006602630442808a40cfa067f0074832440cf502ad834281a1c0ce600cb036d8002c18720161001f801d406d60259002780cf40e9d025983428002c18720687033b819840d26066905c48333c0d02067f00c8807dc0d1605af0344809560e0602290479407de0d020685033981a1c048a026105638359404fa02730364828f4055a00f08067c1a1c0322068500b081a6c0d3a067105af80664049e027d01388099c0cfa0ac70054836e41ae206cb006c819b40d1608850019401d600160c39001f81a1402c200070343819cc019606db067082e5c0022004f0217836cc0572067106bc836940d1606c504678084c019d003f81b6810c40023052503c48148a001706870005819cc002205bd003a819ac025e0665001f819bc018e01d3004f802740cc6046d021a402760cca0699034d807dc03b6067902338027203b70665034c81a6c000601da80fbc19940cee0699034d819840d260669043d800140cf201db80cf800ea03a7066f02de81a640d3a0c4b03f0819fc04560237034481dec0f520a76801fc002c0ce6001102de801d4025e0665033581a1c00a2077901d981f0c007e00bf0063831540ce1003f8343800440016067302de81de400ea066b039f80ecc0f86005101fc80cd410420661033b819a40d26087f038681c4403a2012f033280d1c101a0663000281a640d36087b033c8067c007e0269004f801240d3a025f00e9830040cf60ae1035e81afc0dae0099033683154167e039101e4807560f6e038880e8c19840d260903034481ea41a5e01cb82d1816740eea07d28097c19ac0ce60051033b819840d260669019f820bc077a00e5866180dba00eb000b0339800440b7a0687033b819840d26066900ed8199401a60075033180d0c08da0c410072819bc0026009f01378175c0fc6067905b0819fa01cb000b0339800440b7a007503438198c06860c4102368076c0cca00d30028819dc0cc20693033481de403da03f90058809c4074a05d70338819e41616081505be81a040e4e00e3859c81c3200eb068700ed8199401a6000b0339800440b7a005106b481a340dba0001007180acc0092007b004f802c404d2028d015d8004c03aa0c01033d81a5403da034701a1800d416520ae10017819f408be0a05043e82fe40aba0de3034581a240da2076103d381e8c0a7e0535029e819b403ee01cb00e8824940d62027f0497804bc05120837036080954056e00e5003f81f0c00e901f7833b819a40f1a068903bc81a1c01a60261012f8238c04b20247011680ecc1146067080f6c19cc0ef2005101fc80fec074a025a80eac1a1c0022000b0339816f403b6066500008038c0566009f00098075403ee01ec8159c199401a60699034d8175c0076067902338378a03ef068700ea8038c03b60665000081b7401a6000b0339800440b7a0051034c81a6c068e03430020808240092026905bf819ec08c607ab0443807dc040a016100ac819e41bc6067d0130814dc0d160245034081284102101ed8005819cc0ef200e300ed81994000206870069800440b7a0051034c81a6c07f203fb01d2807b404b6067900588119c1bc6003a8071c076c0cca0001036e81a1c01a6000b0339800440b7a005106b481a340cee0699034d819840d26066901fe830040cf60695007180d1c05da00410024801ec013e028d015d82ca415c2002f001a8004c0cfa0679022f8281410f6087d05fc815740d160689036881d840f4e07a3029f814d40a7a0a1b033681bc404b201cb00e8828e40d62027f0497804bc0512083703608095400ea007f015b409660d120779000081b7401a60d690346821ac00de07c5050781aac00b6005d0492819c404fe03a501c380a2c03af022d01c74038e07fa068700ed8199401a6000b0339800440b7a0051033b819840d260669007180f5c03ae06790233821ec118609368071c0ff403b60665000081a1c01a6000b0339800440b7a0051034c81a6c0ef2036901fc80fec03ae03a5033c819c404b60467005880af40aba003b002082e7c0346025904328289c0d02068b026f8138c01c60a11015940ff603b60665000081b740d0e00d30005819cc002205bd0670801440cee0699034d819840d26066900ea80f5c0ef2036901a380bb4066a033b00208082407f9) (ReplayFast.packedGroup 2 0xfb070381b140d76006f00108022a01af06930334819840cee07ed034281a1c0ce600cb036d8018415ea00eb042d81b240d8e00db00fe819b4040e020b013e835cc0caa06808030c1a140cee06610349819a4042600fd00fe836dc147900278343819cc019605af00be81a2200330337019880cf40ce6004f03438032c078a0019034540096055a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbcd00bf81a2c0cda011706ce40086055a0679025681a140d0e0673006581b6c00160c3900128013c067a0019001381a2c0b7e00d70705819b401b601e700768084c01f2) (ReplayFast.packedGroup 0 0x4b02610138809ec1ae2))))
def a12 : List (Nat × Nat) := [(5,0xf80740384100013), (8,0x1f00f00748320150068), (12,0xf807803841920c005b02d414209904000a4026011), (16,0x10107c03c01c20c005a82a01320800148060026011), (18,0x3e01c20d606482d810e08003c81d80d005f02c015c0a404101c00a402c013), (19,0x2020ff07c03c01c20c906002d41320800148080026011), (31,0x3e01e00e904481a0092029), (48,0xa083c01920b704c82000fe06802800e0060013), (53,0xd806b834c1a00c9062025c110048), (58,0xf807803841800b505402641000490148060026011), (78,0x2300f1074038415209803c80e0026011), (89,0x1800b605402000fe07903400a4026008), (103,0x1f00f006402d814c0a004802000d006002b8124082038018004c022008), (107,0x3f41f00f006c03241800b705a82a013209004001fc0d00500148080030013), (113,0x7403841ae0d006483081440920450220108048), (114,0x2000e806082e01600a90500220080028), (151,0x4001d00e104c8100050013), (229,0x4001fa0f4076038417e0bc04f024811407c), (232,0x100078838417e0bc05c02d414809e04a01e40ea013), (233,0x9a03c41c20c105a01e4070013), (234,0x3d41740b60598288124032), (235,0xbc05c02d41640a403e81e40ea034), (237,0x46013007902480e0026011), (246,0x26c10007082d414007902000e0052013), (251,0x7c03c01ac0c004001fc0d005802800e0060013), (298,0x7c03c010007d03c81c40d005802a8140070030), (300,0x10107c03c01c20c005c02d414009904402000a004901c00c0030013), (342,0x10107c03c01c20c005a82641000490148060026011), (345,0x1fe0e106482d415e0990388144026011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36d00078205403d60679036281ad40d5605d700cf801ec01ee026901468097c0f8a00f1047580984044200db0052819fc05420243051c819b40512056301ae81324036601b50032407a6010a06630010819940d0e0673006581b6c00160c39033b819840d260669034280d240cf2081501788013c0a02036f034581d6403d20213007b82fac0326019b0340819fc13ae070d05eb81074169a098f033d819b40e0a0e0680f4c19cc0db606870065800840cca0085033180d240cf202f101b7816fc0efe004f034581d6406660339023481a4c0cd20661033b820540d0a000b061c82c4c15ea00eb042d81b240d8200db05e0819b403d20201010480e2417d6036b01b2814740a2a08a500cd82c640cfe056f04e98255c114101e983368198c00a20677033081a4c0cd201e9056681c340e4e01e5067e40e26009e06930334819840cee0815006581b6c0412020b05f5801cc0326019b01ae81a040cfe09d7038680b5413b5036f83398013c0d2606690330819dc102a06850005830e40d0e05af034481c0c16260213007b82f1417d6070d00cd8275c0cfd02f180428198c00420349033c811a40d2606690330819dc102a06850343819cc019606db0005830e400a20813054f817241a3207fd033e819b4041a0213000d80dbc05e2068a81b7c02140cc6002101a4819e408d206930334819840cee081503fe80144189a0727038681c740e3e0813033e82a7c0cda001b033981b6c00160c3902e4808441c3a0c7b033d80a6c04fa02130342834640cca06870065816bc0d1204210374838a40cfe0bdb06768129417ba0df702c38232206930685033281a1c0ce600cb036d8002c187205d7001f8067c041200f701348097c04c2010d05ad8013c069100858010819940d0e0673006581b6c00160c390028819dc0cd20e2f07098389400960001036481b040dd206e701b180db40412007b007b801dc0d12085b02dc816bc0d0a05790345808040cf20759006e8036c03d2051505a18200c0cd900218343819cc019606db0005830e400a20677033081a4c0cd2002102dc816cc08ea0689034581ba4031203a900428198c14160c75019e81fc40e56070d040982f1c0cf60311033e80a440842026d00e1819fa010b0687033981b6c0196002102d981a2c0b7206890374806240752047500058153c18720677034c81a6c0cc206930334802140cf207ed02568147c1b660b13007b803e401ea036f00008010c00de019300cd81b0c0d02067f018a80bfc065a033d0638800d4003a067d046b80e0e002e0027033640dbe0d0e0673006581b6c004205b90344816cc0d1606e900c4802140cf204ad0349819a40cc2067703f6836cc16260291013980ea400160c390012813cc09fa0267033d810840cfe02ff04f0826d40e1a0681056c80b8e045a09dc8133c1a4c0cd20661033b81fb40ce606db034382cc41b26070d011482f2a010b06730010816e40d1206e903438032c010a004b01f7823320313067300c4819c2010b002102d981a2c0b720689023a8002c0aa2054f0343819cc019606db061c819dc0cc2069303348001c04ce004f019e8140409e60331019b80f14162603a9007c803fc04e600f5047582b840cfe067b017f8021406da02e1858d80fc2010b0007033981b6c15c2067b033081a4c17320b59003781f1402ae06af0361819f4006a00850336820f4087a02dd839780b660eee0b508042c19ec00a2066103498021406ba02e3051d82eac14c90267833981ba40d160687006581b6c00160c390028819dc0d3e0699033081a4c0cd2003301b580d8c06da0b89066781a040cfe019101228359411d6022900db809c404f208a900b6823d40cfa0d7106fc82f0401b60105033d819b4147e03808019c001c0d16068703398032c0db6000b061c801440cee06610349819a4016603a900688164c0c2602f70130809ac04ce0273003781f1401e206c305e08036c0cda035d04c580df40702075103a38009c05b2003300ae8055c0cf6067d016e80b8410de070d039781334158902d98005830e40cee06610349819a40fe202d906d9809b40cf900278171833ca0043068703398032c00a20677033081a4c0cd2068500108009c0cc60117019e81fc418f6039f033d819f40e0a0151002c819e4095a0c8706268328c0cda0727017f82ef406d3070d0176c0c44065900598342819cc0db6000b061c8198c067a06930334819840cee07f101cf819f400a20c7b033d805440e0a01fd010a8084c04160209008b81a1c0196000d00a180bb4085a0619050780164178e068a8176c00340d0e019f0342805440d2606690330819dc0fe2033d061c800440fa2011f03408185c020204a3016fc26dc0cfe070d015ec0bfc0626032c8013c00840d0a068703398032c0db6000b061c819dc0cc2069303348012c0572067903f6812b4004e068b03ac80ab402be01590705819ec0cfa066d04e28036c0e1a00ed05b4803dc08060ca900cd819fa055b0001002581b6c055a0a7c815dc1a2c095a06850005830e40d0e0ce100af805641c16067b033e819b4123e00db00f381a0403260d5e815cc0004009606db048c80584055b060505cb400860d0a068703398032c0db60051033b819840d26066900108198c067a07f1063d80e7c0cf6067d00a88045c18fe0259033c4045e0d2606690330819dc0cc607f1019e81a1c0ce600cb0005830e406d603a90008835e419310021834281a1c0ce600cb036d8002c18720677033081a4c0cd202ad033c81fb40042036b01b180094009e033d000c8009c0d1605bf00188057c02b20e0b033d819f40cda09c5006d8079c0e1a00ed058780b7c042600fb0045804260d760e068018c1a2c0a2a051d01b180d9406d60685033981b6c18720051033b819a400c2085b057a803ac178200db04d881b240d8e066d03c682e140e92020701c080e0c00620541067940096095a06930334819840cee07ed03438032c00160c39034f81a6c1bca0a8b01908333c0ce20681017d819fc031e024f0386800941ac9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6610349819a400ca085105e38204c153e0c7b03fe81c9c01ee0273007d819f40cda067b03868175c1aaa001b00f88036c0e0e0721033c819fc01160a19028b812940d6a06b1021c82a8c081a0263049580296047e0a388032c1a1c0ce606db006581a240dd2018903318199400160c390670835a40d1a0677033381a440d4e06a1033081a4c0cd2) (ReplayFast.packedGroup 1 0x1b3836d8032c03d205b30345816e40d1206e900c4811d4010a066300108002c1872005106b481a340cee))))
def a13 : List (Nat × Nat) := [(16,0x10107c03841800b504c8200052013), (18,0x7c03841920b805a828013208002080a4030013), (19,0xaf047804c02200f), (24,0x1fc0fd07803a41920c005b82d415209904802000a00380148080026011), (25,0x3f81f00f107703b01c20d006002d41500a004c820009203c0148060026011), (44,0x7c03c01c20c005a82641000490148064026010), (50,0xfc07c03c41c20c0050026011208003f80a4026010), (66,0x10107c03841800b504000a4026011), (82,0x1c0c0fe07903b81a80cc064), (132,0x17007801fc0f207103400c005e02b), (139,0x3e01e00e106002e416a09904000a4026010), (196,0xc005b02000fe07901e00e0060013), (217,0x4041f00e106002d414008003c8104052013), (244,0x10107c03c01c20c005a8200052013), (307,0x3e01bc0cd064830016e0b504c82000fa0680148080030013), (342,0x78030013208003881a00a004101c00a4032011), (348,0x78030013208003881a009204101c00a4032011), (349,0xfe07c03c01c20dc06482dc16a0a004c82000a204101c0064026011), (350,0xd806b83541700b50500264110087), (364,0x3541760b805b82d4148034), (366,0x3681aa0b805b82d414809e04e0248114034), (367,0x3601ae0c406102e016a0a2050026412409104502200a8013), (368,0x1b00d5066830816e0b505482881320940490228110018), (369,0x17807c03d410007d03c81a00ae038), (374,0x6c02e016e0a004c8250110087), (420,0x1f00f0070830013008002480a4026010), (436,0x6c03081700b705102801320940490228110084), (449,0x47804c02200f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67900ae81a2c000e068703398032c00160c390670819b407c201bd033e8116c14f604e5052a8161c0cfe026100f4c09d4058901bd8345819b407c206790343819cc019606db033381a8c0d2206a503e88066402520275009581f14141e0261007880d740dee0a7e803ac19e4000e0019000781a1c0ce600cb036d8002c18720ce1033081a4c0ce20075002780cf4065e0331019b81d641b02068b0336814e402fa0b59043080d8c16be06810270806d401ea0a330570838cc0cf603df023182c42036b068b0339819840d260b13042d81a2401b201b383ee816a202fb005100b08059402ba064f04ea401d60ce20679000381a1c0ce600cb0005830e40cee06610349819a400ea0d710059809c406d6036d05af82e240d0100758338819e40032000f0343819cc0196000b061c819dc0d360661034981a740cd2068b003a80dac06da051105c481a0403220b5f0127809c41aca0bcd0054813ac0cda00d9029c804fe0b4e00d702d4401d60d160671033c80064001e068703398032c00160c39034d81a741af2066d029c801d4096a04a3034082d7c049e027106b2802a409d600d90164816a40f2e00d783dc8162200eb068b0338819e4000e0019000781a1c0ce600cb0005830e419c2069f034c837140cfa015700cc81a04113604e102828118c0aa6067b003a81a24154e04d1033f8065c0202016f0060c05e405890075800c83384001e068b0343819e40ce600cb00038002c18720dc5033e819c402ae01990340813840a0a0463033d81a5411360d790336814e40db60d69034681a6c0d3a06e90383806c400ea00f1007c803fc027e07c50037802a40266005f03558090406a50075833d81c1c0dd20695034581a0409c20ce1044d819b40ce20679036d830e40d0e00d90164816a40f2e059b04bd8149c15be079303a2819fc05fe048b024a82adc006206b3006081aa411620ba28018c19b40ce2005103348281a0033000f0343819cc019606db0005830e40cee06690342801d4009e001907178384c1c4a0579036781b240dd20209007b809a40cf2020103448024410b6051d028a819ec10ee0c4504c2834bc1322068a800cc19cc00ea004f03428003c0d0e00cb036d8002c18720677034f81a640cc20693033480084067a032f06da819e400320031000080ab40e1e01590705819ec0cfa066d059881c3416d204030204819fc03360ca9007b805cc1c2e0b1300b68187418890031803a8002c187206850343819cc0196004f019e836d40cf2001901978003c0db6017d015781a24036601b500188035a036b068903398002c187206870670805a402be01590705819ec0cfa066d06228132c01b60d2f0286803b409be027306a9406ce0d0e06730065801d400160c3903428013c067a0db5033c8006402fa02af034481dfc066e0331019780084001e06db033081a4c1bd207dd043b819ec01220213013e82bd40ca9017d803a8002c187206850343819cc0196004f019e836d40cf20019019b80cc4001e06db033b819840d2606690345837a402fa068903bf81f74162e0877033d802440426027d057a8216c13ba0bc30697822541142052900c2c229416310075800781a1c0ce600cb036d8002c18720ce1003a838bc1c4a057903748082404d206790344802440cf608910622812bc015b0d2f012f401d60d0a000f0343819cc0196000b061c83384015a0075002580ae4055a067900b48057c1aae0503033d81a2c09960759015781a2200eb00ad0005800841bca00748056c1a14001e068703398032c0db6000b061c83384095a04b502518129c0cf20681033f8001c02c201f70345836bc012208ed033d81a24188a0d590697819f4010b0167012f401d60d0a000f0343819cc019606db0005830e4010a002501b5801d41af200ad03ac806241ae200b3001481b2401d3021100fe402b60cda000b0010812b410d206710670801440d3606930345802b408d205050270813a40d020319057882a1c0e4609b28056c1a2c0cda000b001280dac004204ad043481a1c019606db061c802b4192200e9033d81354012100ad8012812b40ce206db0005830e40d0e0ce1033f80614031e00ad03408084c09c205d30282406160cfe0ce102568363c0cfa06850343806140cf6046104488140c0d1204cf06df406160d0a0ce106ab81a1c019606db0005830e41ad2068d034a802440e0a0217054a82b1c046a022901178088c049a024f0622828e40d02012d044d806b4026500ad8670812b41b1e067d03428355c0cda002501848002c06d600210434819c40db60c390343801440cee06610349819a4031e068104b080c3c09c2070d028281d0c1662042902e98292c0cf6097701038082c04fa0695038281d44015a080104b1403a619c204ad03458363c0cfa068506ab800940612000b01b58008410d2067103438032c0db60c3906b481a341922067b0074802440e0a0a9505638082c0426027d014d81c2404a6024d012780e340d020073044d813840d8206ab026281324162a0a39034480a04051100e9834381b6c0cf60091010b8084404160685038281a5419c20d5703388032c00160c3906b481a3401d20073071181aac030a024d012081a041472089b0096803ee099201328042c19c400160021034281a1c0ce600cb036d830e419c20677035181a9c0cc206930334819e40022000700b080dac1712068100c882d7c0332024f00fb809f404e2027b033e82b1c1c460d410345836e4147a06ff002f8139c037a066d02a3807e403e90021861c819dc0cc20693033480db40fda00108007c1a1c0ce600cb036d8002c1872005106b481a340cee0699034d819840d260669001081994010a066300f4816e40b660475034481a2c0dd2018900d98013c067203330280813cc162600f70139803ec0bae0beb0020819e40326019b000781a040cfe09d7038682f5c083a0497024d8263c0872024902c08120c0902047703368098c12b6072f006d8088404560227037781ddc127a0a39017980b5c143101b38343806cc0ce5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe1a80bec1eac08c6068b033c8001c0d0e0673006581b6c00160c390670801440cda017d01f082754037a044d033e829ec1b8a0d5904808161c094e068902678098413ea067e8095c01d40752068b06ea81a1c0cf200d1000380064001e0673006581b6c00160c390670819dc0cc206930334807d408e6007903f88014c025301290095829a203eb) (ReplayFast.packedGroup 1 0x206141e006f03e8803c40d8a067d0040814dc153502818005830e40d0e09dd0110c23ac03f302350622407d60cf20ce106e2814140cfa04e10275806f60216))))
def a14 : List (Nat × Nat) := [(7,0x8083e01c20c005a8200052013), (12,0xf807803841800b504000a4026011), (16,0x3e01e00e904c8224052013), (24,0xee07302f816c0aa05400b8052013), (58,0x7c03841900c005b02d41320800148060026011), (64,0x5c029014009404001fe0f107603401900c005802a0100079034015c0a004902080e006002f014809c026008), (66,0xf806402000f207403401600ae0500278124070008), (86,0x17807e83e01ea08003c81a00b0038), (96,0x15506401a00b00550268124022008), (107,0x3ec1f00f7073035816c076), (116,0x9b83c010007103601a00a0030), (125,0x2980e106e835419806c028013409400c), (148,0x5241800a804001a008203801800a4040008), (149,0x3e01c20c806002d41500a004c82000fc04d0148060026011), (159,0x4001fe0f807703981bc0d605f02d80fc076), (190,0x4001f00f107083341900c005b82a014009904001f80b005701700a4026011), (194,0x1fa0ed07303081780b705a82a4144034), (217,0x4001fe0fd077037817c09e04e024811407e), (218,0x5002000ee06f030013c09c04001f80f203801b80c0040013), (222,0x35819006802f01600ae0500278124026008), (244,0x17906401a00b00550268124022008), (250,0x2000ff07883841b00d006402800d005802b8140026008), (252,0x100070833416a07c03c81d40aa013), (272,0x2f010007c038419a0b504001e40ea06802a8124070013), (320,0xbc04001f00e106682d410005702a8124070013)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6930334819840cee07ed000781a1c0ce600cb036d830e4023a0107033d82cc40e1a032501d4836cc194201b505c780cc4066e067f012482c4c045200f904d7409260cee06610349819a40d12077f04ae821da01f30661033b819a40d260b31038681a1c0fda04ad02338002c0a3e050f019282e3c0cfe018f03408107407520ca1019b80cc406220673006581b6c1872069f013382c4c09b200f90139803f40e5e0def069e81ddc070a0249064e812640746047d03da8344c071306af01c740c96001e068703398032c0db6000b061c833840cc2069306bc80abc0cda068b029c80d7402ba0331019b806de111e0b1080aec33840cc20693028181414099a088e8083c0474003200330233812b40d2606690330819dc0fda000f0343819cc019606db0005830e402ba0db300da80e2407ae010703408359c048a026106b2809f404e601b7040782c4c10b6067d03448036c0f520a6103364041e0cfe03a90349819a40cc2067703f681a1c0d3e0699018a80c9405f6070d04cd810740f56043900838112407bb0bff045e40f5e0cfe03a9025681a4c0cd20661033b81fb41942033701988119c19c2018f00b881a04062a0325017d81c341336041d03d5810e4020e04490286813640e5e077701eb81a2412ba059e81ebc19fc0ce6069f034c82c4c035608c681c4c0ea4095a06930334819840cee07ed065080cdc066206730005830e40d0e02ff04f0826d40e1a068103a1826b414020763063982c4c120602e5813982772036b03a9025681a4c0cd20661033b81fb419420337019880cf40ce60db300058143c0a2e0467061c81a1c0d160de900da819fc031e0bfb017280e2407ae04dd02708139409d60bd9033e835941bd60251067d81a2207af068b0670819840d26050d01c681a240fba07d301ee816a2071b06730589805dc1bf10389828b819cc18720677033081a4c0cd2054d029b825d40cfa087506f58265c0d1102e58345801440cc20693033680f840a720389026e81394111e07c7058480d6c004e02e481c4c1a2c19c20677033081a4c0cd2050d02d481e0c163a087503fa406d6075204ad0349819a40cc2067703f683284066e0331017f827840632070d03bb80e1407ba0743044b80e4c163a07da80aec002c0a1e0517028f8119c095a000f0343819cc019606db061c833840cc206930338835e40cda02af0345814e402ba004f019880cdc06ba088f039780c640a1a01b50260819fc0522036f821081a2206bb066d01ef81d1c006103198670819840d26030984478277a02bb0467025681a4c0cd20661033b81fb419c208690281805740a0902af8338819cc00160c390343806241ae202470374809c40d120261013181ea4154e0caa80aec1cdc0cda06710233801440d3606610349813840a720681018c82bc40e1607250584810e41076044905da404760032000b00198147c08ce04ad0349819a40cc2067703f68003c0d0e0673006581b6c1872000701578013c01ea016100ae8055c023a0057033d819f40d1607ab059882984078a070d033682e3c01b6067f0076809cc044102af8670837940a0a03d303388059600ea068a807ac19cc0db6004f019e82d6200eb000b061c81a1c09c204eb034080644049e0d648019c003c0d0e0673006581b6c00160c39033c8001c0066004b00a18067c00f600f7013482334162608430507818740c0a00f50645400ce0cf20007000c8003c0d0e0673006581b6c00160c390028819dc0cd2007500198013c067a032f00b280db40a3205110179803d40cf6046303d580abc0cfe0221013982184162600eb00b081a240d9e02e1842b8157a0443000b061c81a1c0442025e8157c19dc0cc20693033480bfc05c10125858d81c3201eb06790003819cc019606db0570803d4024a0b13057a80b1419e10165815781a2c0066032f019e819cc009e0679000380064001e0687006581b6c00160c39002882d6402c2016500ae8055c0cf6067d03d582984149e066d04bd8149c01b60c4503c9803b404e608eb033f80bfc16ad02af801980cdc0662032f019e819cc009e0075033c8001c0032000f03438032c0db6000b061c819dc0cc2069303348015c10c20b5901b680abc0cf6046301798301c061206810140819fc13c204c302b980c3e15b6070c8184c002c18720687067080c5409c209e30582819fc11d606888179c0ea4032201970178c1a0405cf067f0158c0bfc136902af833c819cc0cc206930570803d4024a0b13007581a240d9e09410095c19fc0103019701624015e00a2016100b28057402ae067b033e8014e0f5608e48019c01d407520679000c8003c0d0e067300658002c18720ce1033b819840d2606690068802040256003301b682e24199e0de50340809b4048a067d01308359408b604e7013a809e40a0e005306fc838f200670679003a8020402560687006880ea4000e00190007819cc019606db0005830e419c20613017b8098404d60273013a809e4141e00f1006d819b400a6067b023181eac00660795029e825ec0cfa0c4501368140c09860df88029c1a1c0cf200d100038002c1872005301628015c0289012b83438034407520007000c8003c0ce600cb0005830e41baa02450130809e40562036d00958333c1bca067b013680abc0cf902b18005830e40d0e067300658091404c20273013580ea40db6061303e28283c01e200db0158833b40cda0d6501ae80ae60b0a0dc28040c1a1c0cf20075006880ea4000e00190007819cc0196000b061c81a2c1baa008101b68333c0cfe012b033d80a0404ea027906e780abe19c20d590480805f61bf206888095c0ea40016036d0667819fc0a2206870068830e40d3e069900298040404ea017900b6823ac046a068903bf834120103007501d481a2c1baa0687033c803440032000f0028804ac0cf6046303d5805f40102016100ab8379c0abd0081800c81eac08c6007501d4837540d0e067900688001c001e0673006581b6c00160c39002880b9c03ea04a7033f80a0404d60273013a802040f89) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7f101cf819f40cf20051063d819ec029e06730005830e40d0e0059008b830cc199e0b89010a8040a00670a6d0340400660d0e067300658002c187200190019819941c260e2500258147c04d2067901608210a00670019000781a1c0ce600cb0005830e419c20677033081a4c0cd2003303f6812b408ce051f007c8012c0002011d00a1832a40326019b0340819fc05fe010701d480c54065a00f50192819f402a6067b01d1c2cc411a609bc8192c12b409be0951020c8099e0a1a01b5823f8126a020f000b02878147c001e068703398032c0db60c3906bc80abc0cda068b029c80d74020d011d800083842020f046702568066c10ca067f019880cdc063100f9800c8002c0066050f028f8119c095a) (ReplayFast.packedGroup 0 0x1f306930334819840cee))))
def a15 : List (Nat × Nat) := [(12,0x7c03841800b504000a4026011), (25,0x2900d606401a00aa0500278134092013), (41,0x8003fc1e20d00678334160070), (43,0x4001fe0f10288124026011), (58,0xff07c03841be08002480e006e013), (64,0x14806401e40d00550268124022008), (122,0xe106002a014209904001a00a0038014804c022008), (124,0xf807803841900c005a828013209104000a4026010), (142,0x2320c005402000d004101c00a4032011), (146,0x1aa0cd06102a41440940490228110086), (149,0x2900d406401e40d004d024804c022008), (174,0x10007f83841b00d006682e8140013), (178,0xf8070837c10007e02480e006e013), (190,0x5501f80dd06a01e40b0013), (218,0xde06e83601ae0d5063031412c056), (219,0x8003fc1c20d8068033417409e04e0248114060), (272,0xbc04001f00e106682d410005802a8124070013), (292,0x4001e20e907083341920b504f02700f8013), (307,0x8003841bc0d806b83541a00c606282580c0056), (343,0x8003e01e20e106002d816a08003f80e0060013), (344,0x6b83541700b705a8264110018), (348,0x7f835c17c0b705a8298132036), (368,0x4001fa0f107603981c80e106803341840bc05802880f8070), (370,0xa083e010007903a01a00ae038), (371,0xd705c02dc16a0990440150030013), (376,0xb805b82d413208802b0150030013), (377,0xb705a826411007902c8124030013), (388,0x8003fc1c20d806a834017409e04e0248114060), (391,0x7a03701b00d5066830816a0a2049022810c054), (396,0x2000ff07083601aa0d005d0278138013), (402,0x100070835c1aa0d0067832413209604401800ac048), (430,0xff07703981760b605400b8052013), (439,0x5f01f807902a8134082013), (452,0x3d01780b805a82c8068025), (454,0x1ba0d406001f40f205801c00c0040013), (465,0xd706a834019a0c906102d41440990490228110048), (494,0x4001f00ec06e035010007903401600aa05202200e0028013)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1310075819ec176e07ab002780ce4066602490589803dc17d6019b01f8819fa01d700590032800640cc6000f0343819cc019606db0005830e40cee06610349819a401da0137002780ce406660beb007b809a4162600eb012f81a240d9e0d2f03d4807c612ba05a2809bc03b4003206930331819a40cc2067700328205408d2005900988002c0a3e000f0343819cc01960c390670801440d3e069902828140c190e0c8905db83134131a095f04dd81e040e76066d039381ca40cfa072f06bc81c34070a072100f8804dc0cfe0ca300a7c0404035a0bbb02eb404de0d2e000b028f830e40d0e04c9063981c1c02660439020681214090e09cd049e809dc11c50133838381a1c1ad2068d02eb8053c001a007b009b809a40f8a01330421809840dee011280f8c1a4c0cc606690330819dc102a0c890028831340e4e070d038e81d7c08d209bb034381a7c0d3203a9019680bfc0cfe0ca30080806b40c42016f01c7809e40c5e08428098c198c0cee06610349819a40cca033d063a8285a01db00650005801640a1e0517028f800640cc604690349819a40cc20677040a8003c0d0e0673006581b6c18720ce106b481a340262066500cf8064c03360681033f8275c0e1a041d021c8103405ae004f019c80ccc07de068b03ac80c5c131e066d006d803b4057e0267026c8137c09c6072f033e826940eee01f1011f8095c18ce0243015a8126408f20a1b063981c1c04fe0d39051c40fbe0ce606db018c837dc1b02066d029c80d7205af068700cd819fc033e06930331819a40cc20677040a811a403260681020e810e4081a0b4d03398002c19c2005102828140c190e0c8906268263412be09bb043281cec098e04c9033680b5c0d2e067d063981a2c0e0e00db00f8825141399013180328002c00b2051f000c8198c08d206930334819840cee0815000781a1c0ce600cb036d830e419c20051019e8214c18ea050502818321c191209bb03af81ca40e1a0781039d819b41382072f06bc8067c006e003901c280ea419460b9904e940166003206630032811a40d2606690330819dc102a068703398032c0db6000b0028804c4095e042b002c819ec176e072b002782fac174a00f706c44016600ca0131025081a04094a04af002c819940d0a0019033181a1c0ce600cb036d8002c18720661034981c140692004f019c80ccc17d60209007b809a403fa020105898216c04c20b0b00a880a9c0d120465033840d260cfe066503428198c08d206930334819840cee081503438032c0db6000b061c801440d3205c906438313413760d190108809f40cda075f039381ca414be07e3070e80c1c014d0131800c801640692066500328003c0d0e0673006581b6c00160c39034c81a6c022e004f01f7819ec0262003d0104803dc04d2025f01f480982026303ef033d801640cca0065000c8198c0d0e019b0098819fc07fb06d101f8c100c173503ef83398002c187206db00078006400ca005901a48045c009e066503428198c0d0e00cb034c81a6c0cc206930382804c4007a0209007b809a403fa020105898216c04c20151034480a9c0cfa068b02728151419da03118433816a2026306730005830e40db6000f000c8019400b20349008b8013c0cca068503498198c0cd20661033b820540d0e00cb00c98066c0d02067f04eb81c34083a0131034581d64062e098f03368381c01b602130076404c60d0a046903398002c18720687067082f1409c20213028682c4c1989011783428198c08d206930334819840cee08150670801440b920503064482edc189a098d06518085c0cf606970393819f409920705038680544026200f98390827a200b30693000c8198c0cd20661033b80194102a0673036d8002c18720051019e812b4022e05c9064383134004a0211033681c9c00b20e1d03868328c062201c28032c00640cc6000f0343819cc019606db0005830e400a20677033081a4c0cd20679007c819940bae034900cf803dc02e601870134811b410860261003280f84058302c1033d81eac04420a6305bc819fc0e1a071505cd40f860ce6004f027b82c4c01d60689036781ea407bf0d2f02ce40b060d0e067903328067c19c2069f034c8054c0d160245034081274093e0507033f806b41a5501538343819e40cca019f067081a7c0d320153033f812e4020204e100b7806b40a0d0153867081a7c0d36049f052a81a0409ca04eb008fc30240cf90065833c81a1c0ce600cb007c819940bae02690421800640cc603490236803dc033e000f036d8338400ca067b0110819fc0ae604c306228140c009e0b128032c054c0cf2068703398032c01f2066502eb809a4108600f7003d8067c001a001901a48198c001e06db0005830e400a206770349819a40582068b00328013c067203330589803ac10b60af5034481b3c141e0bc3006d81ea4114a0d2f01b1814640cda0805051a81f1a00cb0687033c803e40cca019f0005830e40ce600cb02eb809a404c206db0007800640cc603490006803dc108602c10345809140d02046d0093833840a0a0503026f819f4029e011f0080819fc098a0689003280f5e0dd20bc68160c11b40ce6000b061c81a1c0cc2069300bc8013c0672033305898158401d50179833c833840a0a0dc50270819f40d02014f00fa4054e0d0e0679007c81994033e000b061c819cc019605d70134809840032066301a4811b401ee00b1000781b6c0cee06610349819a40ce202af05e68094c0d16066d003a814e4059200ed04608013c0d8201eb054f403e60cf2001903318003c0d0e067300658002c18720ce10028819dc0d3e0699033081a4c0cd2033d03f8831ec073e067b033e8053c01f2046d0505831d412be07fd039481c340e3a02d30083827040a06050500068067c00fa03a9019680bfc0cfe010100d6832ec023d007d833180cf40d0e00cb0338801f402c90107833c8053c00160c39034381a7c0d3204b502518129c04da0681033f81a2c02020a6d013a805e411d60d1100d6805ba01f30019033180cf401f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x25e8098c19fc0016051f0331811a40d2606690330819dc102a0673061c81a1c00a2069f034c8321c19120c4d04af826ec0cda07270394835e40e1a02d3007681a2412ba059f02d1806b41a5e0d028076c19fc0d0e069f034c806ac04520c4306aa403ae00b2001903318019408d206930334819840cee0815000781a1c0ce600cb036d8002c00a2) (ReplayFast.packedGroup 1 0x3e0d2606690007800640cc60065040a8016401d604af0252804dc176e0131033d404de0ce6000b061c81a1c009e0beb007b809a407c2))))
def a16 : List (Nat × Nat) := [(7,0x7c03841840c005a82c011408001c00c0052013), (62,0xf8070837c1b00b605a826410004902080a4026010), (118,0x1f00d406802dc16a0a004001f40d005802680e0026010), (124,0xd806a834019208f044021c090045), (131,0x1f00ec07083641900b504f02701320800278134070013), (139,0x8003c01c20d8064828010006802400c0026010), (143,0x2ac0d606701780b0057029012402c013), (153,0xf806602a013008003e81a00b80580278134092038014806402600c), (167,0x6e835013007902c01540a404d02480a4028013), (169,0x1560aa04001fe0f807083641a00c8050026009a013), (188,0x10007f83c41c20d8068032014006802c0134026008), (248,0x4001fa0f407883b01d20c906102f014409e04e024811407c), (352,0x2f01560aa04001f00f107083641a00c806102d41600a2050026012409104502000ee05802480e0026010), (392,0x8003fc1fa0ee070837817c0a1049024411407e), (420,0x3e01e00e106a032416a0a004c02000d805802080a4026010), (491,0xa0034018008804001fc0fa04101c00c0026010), (495,0x8003f41d80dc05e01f00f2075), (504,0x3b01c20d5066832412204c), (510,0x3841aa0cd06482440da04c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x245033e809841aca045b0135809dc04f201b90283801bc1bf206c5047481a22019f067903438033c0cca05d700148082401620269021d4033e00160c39000880dac0d0a06df0343819e4003e01a10007801440d3e0699034d8128c094e0681033f8033c199a0ab3034481a2c11d6022903818091404f2027b00b6823cc0232017e8067c007c094e067f025181a0400160c39033c800fc0022068503438033c021a0cd901cf808540cf6067d00ad829b2019f001f0253819fc094606810005830e400220363034281b7c0d0e067900d08003c19c2005106b481a340d3e069d00038182c02c200cf021b81a2c1aba024500ef809841aca0ac70151835ac0de2022304984007e0cf2000f0005830e40d0e0ce1000f80d1c0686033f01a58198c0cca05d7036e815e4000e019f00248049c04d20ae10130819ec08c607ab0110819fc0986050d002a82fa4005e00e782098028e0d2e044a802ac055c00ae067d03458137c005b024503404007e003e0679000781a1c005a05bd0659807b4016205d68016c007c0cf2000f03bc8002c18720687002881a140022003f01b58333407f208710344816d40e06068b002c83364073e067b033e8056c1072020902eb800b400a90059834281b7c00160c39001f81a1c0af208cf008d808240422014306f28096a003f0679000781de400160c3903438338400a20677033081a4c0cd206db002c816f4003e034701a180cfc07e60335019d80fac0cc6066502eb8001c033e0049003d803dc024e026905708210c04c2067b023181eac0442067f0261815cc18420adb02868302c0e1a06e900798028c06ca03630323814640c96038f02af8039c0c6e03a101c380c5c16da068100b2c22640cf900e7800780d0c0cc603470343819c4078a01648051c198c000e06db033081a4c00de07c5060681abc0146015701c7819c40cfa03850501401f606da0a58800fc003c00b205bd033c8002c187206870670835a40d1a001f0331811b40a06007d03328175c033e000d00b9809a4051a0843013081c24028a04c30262819ec0d120179037481c1c044e068b00738052e04860a3880a2c1a1c0d3e0699033f837e404420dd303444039e19c205030261813140992067b034480a2402f2027f0345401f619c2000f02de8198c08da0503028281e040ef20051033b819840d26066901da8282c00fa04010394837fa003f000f002c816f40cf2000b061c81a1c000e001f033f8065c01ce05d70093809a4058a0221033d4039e001e05bd03bc8002c1872005101da8100401ce014500b881854029501718343819dc0d360661034981a740cd20de503f3819c40d020b5f01278315a028b000700078002c1872068701b6801cc0296068b0028816f40ef203b50200833840cc2069300a280f4c0cf603cd01e38118c00ef050507208140a00e706db0028810dc0ed9001f80038003c0b7a06db03bc8002c1872068700288007c0cca05d700258012401ee0269022e8210c06d6060b02b98241c15c206e90614819ea003f000f0005830e4076a02ff00398007c1b3e0615022e401ce000e02ff003981b6c001e000b061c80db400ee014b80258117200ef000b01b680144001e05bd03bc80ed4080202ff061c81a1c0cee06610349819a4064e0b77039a81c340e2601d104238274c10360569065b401ce001e03b5036d8002c1872068700cf803440642036d03b680f4c0d150059833c8003c00b20343019f815e40cc500598005830e40022036301b5819e4007e0685036d8003c0d0e0ce1033b819840d2606690014818540fce0ca10340819c416be027d00868001c0c1600ce8014c002c1872003f034281a1c0af205d7010480432003f09fb03324003e00160c390343819cc0196000f002c820c400b206730007819bc0dce06db03438032c1b1a00fd007883644009e028f00a5809bc014206a90005830e400a20677033081a4c0cd2007702338147c0e9a0073011f836540cfe0d7d00cb81f8c0cca07ed06518007c0052067f02338002c187206870670819dc0d3206610349819a4031e017103408098c0146067104ac81cc4060a0719021c82b54083e067d0124814cc0d16025781538051e055201468124c19f409c204e3034580906054e0146811fc002c187206870670835a40d1a05030462816e40d16068901158098c0dee023f009bc0a8401bb0ab90145401de00b206730007819bc0dce06db03438032c1b1a00fd007883644009e00a1010781aa400160c3902e48174c1c5e00910004803740cfe0d7d033981b6c0d0e00cb0007819bc0d520d91002781b9c1b1a00fd007880164041e000b061c8174c0b920e2f004880284001200dd033f819ec009606850137833840cee06610349819a4031e017103408098c00ee0671054e80dac0e9a0d6300148231403fa07030624401de0d0a0d8d0050819bc0d5200cb036d835a40d1a069901268028c04820d6b003b800a4109d00dd833d81a140ce6066f03738002c0d0e0ce10028819dc0d2206610349819a41b2a04030281823140f7e05bf034581ec4174a0189006d8037417e60751033681c3406b60d3b06bf80e04026307950075c1e7c0a95005983398003c1b1a009f03438032c00160c39033c8175c00ca067f02538002c1872068703398032c001e06790032819fc00b2066f06c680284013e05d7066081b6c1b22004f0137803ac18be022b0344816e40f520c8f03b18332c180a004b01b58331a01d7068703398032c001e066f03548002c187206790032819fc1b2a005906c680284013e05d7066081b6c1b22004f007e809bc0dce0ce100cf80644198e068101b582344180a068b0331811b4178d006583438065c1af900598007819bc00160c390343819cc01960d8d0050819e4013e05d7066081b9c0db600fd007883644009e026f010781aa419c20d6903468199c0d460691035281a140022010d01b18233c1b72000700b081bfc00ee0a3d037a80f8c09520d6f03388098c17860019811f829fa001f068703398032c0db60051033b81984001d) (ReplayFast.packedGroup 3 0x2330ae103748322a020f00cf000f801440cee06610349819a402320663063a811b4141607f1038681ff40ece072b03948204c05a6067b0083819f20233001f0253819fc0946068100288003c0ef200cf01da821640b7a0cb30343819e40342000b061c833840cc2069303348001c0232036503238055c04e202750162819ec08c607ab02af828b40ed2072d00b881a2c048a01c106b280f34078e06430397806e6097e050680b8c0144086e03b106574055e0a220c3903438097c04c208eb03248091402370d05034540466000e04a7033f8128c0d02000f02de832cc0db6068700d08002c18720ce1003981a2c04da))
def a17 : List (Nat × Nat) := [(7,0x1f00e10600200052013), (12,0x17c0a603c81dc0e606601f80e806c02e013808803c006), (15,0xf807083601900b504000e0052013), (20,0x1f00f007082801300800248104052013), (22,0xd603f81e40ee013), (42,0x2000f1070837c0f20770288124026011), (44,0x3e01e00e106c02fc16a0a004001b009204001c00a4026011), (50,0x7c02d010006802a8124070013), (57,0x1fe0e106082d41500a004c81e40d004101c00a4026008), (59,0x4001c20d806803341740a004f0248114060), (62,0x3a41900980480224052008), (81,0x3b01b80d0066831009800d), (103,0x1f00f0070832016a0a004000e0052013), (110,0xe0617c07e02000fa07a03a01c80cc03c), (115,0x7603701aa0d0066813008a00d), (117,0x3f81e00ef073033819606e), (131,0x1f00e106402d414009904000e0052013), (140,0x22010007a038416a090024810407a030010004c022008), (141,0xf407883a41cc0bc05481f80f8013), (152,0x3f81e00ef074833819606e), (155,0x38185f01f808003f81f40ee074039019807e03c), (162,0x1780aa04001f00e106e835016a08002c0124070013), (163,0x29c0ce03f81dc0dc050027811807e00e), (165,0x1c0c0fe07903b81c80d4064), (178,0x2900ce06401e40d00570248064026011), (184,0x4d81fe0e106082d414009902080e0052013), (220,0x8003841bc0db0680334140060), (288,0x29c0ce03f81dc0bc050027811807e00e), (299,0x14e06701fc0ee050027811807e00e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41d03d2800ee17e6070c800fc0034001e07790005830e40d0e0ce1002881a6c0cc20693001d816f408ce001f064f80fe403da03fb033280e9404e20671058581a0409420505028181cf409c604df0270819f40d160c5901238066c12d6067f0336800960792083a800fc0034007604670007816f40ef2000b061c8338400a20677033081a4c0cd200250331820541026095f017781ff4153e0c7b033e81c9c0cda067b038680b4c003e06650045812bc094204a50340804f4086e00ed009981a2c0d1207d902cf404f60d0e067105e6809c41615013383bc8002c18720051033081a4c074a00ed042c81a24078e07d28045c0094003e0665033181a4c001a06690330819dc102a003b023381ff400a202ef039381c3405a60721063d819ec153e066d039481d7c0d2e0813033e8257c001e05bd0343833840d3e069902818022c0cfe0ca3049c8053a0117067b00068002c0a3e0467000781de41872068702628132418e607070045810e4081a0485024382734027a0293070e82a3c169d008b8332819ec0d0e019f00994007e001a000f01da8007c0231002580068022c095a00248045c00340016003b028f8003c187206870332838940002004b003d802c401ee026900a0806fc1ae20261043281a2a004b0ce10006800ec08ce000f02de8140c0a0a06db00058147c0ef20c39034380144076a0859001281cf40002004b003981a2c0116067f00cd8164c18b1008b833081a4c107604c501e381a240ce20d71002fc03fc164d004380008082c04260a0f0483400ee001a000f0005830e40d0e0051033b819840d260669034281b7c008600590045800ec0cc605c9040a811a4102602ef03fe82a7c1a320211010b809f405860c7b033e81c9c0e52066d00f680b2c0cf6070d000d816ec0e0a02d303448017c036204af02528372c04bd01b18349819a40cc2067703318205408d207fd002880bbc0e4e070d0390831ec0cf606970409819f419c20ca3021c8142c081a01b104e64017e0d16066d03bc801440cc2069300dd825540ce203a50438825bc078e02450397813640d01003b80458010c0cca000d0005830e40d0e0699034d8000400be04af02508129400760681033f808240162026904ee8088c03ba0260802fc010c0cca0001004581a140dbe000f0005830e40d0e0ce1034c81a6c00be027d0134809c40122003b00f6819ec0326019b02dd81a040cfe0689026181c0c121a01fd00ac819f200bf00430332800040116000b061c81a1c0d32069b002f8097c04c2003b038480824016201dc802fc022c001a0043002c819940d0a000f0005830e40d0e0ce1033b819840d26066900c98066c0d02067f002f819ec08c204c302018142c0a0608c50486816ec0d16067d03448056403ca070301018078c0872041d024881c340606048e802fc1a1c0086066500cd819fc0326068100008022c0d0a06df00068003c0ef20ce10028819840d26015f00488084403da02cb02dd81a2c00be0871012d80f34127603c701e8819b4107601e7011f8142c08b20469033e800541c31023f8336819840d2604df026c819f40e5e0015048281ca41c31005f834481a2c0586029b010581c140dbe000d00078002c187206870670835a40d1a036b01d28283c00de07c5033881ad400be0247013182a8c0dde027f00ec824b4122a028900968138c0992067d0110c11640a1501e3833280004001a0677033081a4c0cd2081502e28109a0117000d0021801640d0a06df000781de400160c390028819dc0cc2069303348078c0cc605c9040a811a4102602ef03fe82a7c1a32020d0108809f418f6067d0393819b40cf6001b0386838740e0a071d038f80e94086e0bd503458022c01120a1903588016c04420117025781294069102218005830e40d0e0d690346816ec07da068901d082a8c13fd01e38021819940d0a06df00068003c00160c390343801441c4a004b0104803dc04d2028d00488174c0cf601570065812bc0942026103408093c048a0671021b81a2a02af04c302658133c0cfe06890093c1c0c112500cb83428002c187206870670835a40d1a05030462816ec0d16065d0344401660d0a06df0005830e40d0e05d702bc808240b910043834281b7c001a000f03bc8002c187206870028819dc0d32069b033081a4c0cd203b503f6812b400b201190065821c419a60ab3034481a2c0e06012700008055c18b20aaf03368381c041201e300214055e02320001025681a4c0cd20661033b81fb40d0a06df00c98066c006e0681033f80bfc065a0c910189819ec0e1a09d703b84049e001e03b500288334c0d120779043880034095a06930334819840cee07ed0005830e40d0e0aeb0701837940cfe025b0114809c404bd00cb80068003c076a0119006580092023304ad0349819a40cc2067703f6801440cc60ca306448275c05fe070d0083c1c74065900cb8007818540d0a06df000681a1c0cee06610349819a40002004b030381dc40cf60461059881c3401960ca901048012400f6026900344032e0d2606690330819dc0fda019300cd81a040cfe006d820e826f200b3000d025681a4c0cd20661033b81fb4001e03b5034281b7c0ef2000b061c81a1c00a20699034d8007c10e20cd3055981a240d160703002c8172418fe020900f1801b2003f000f01da800340c5200248006c003c0ef2000b061c81a1c00a2067900068032c01a600bd061d824d410e20cd30332819c407f203e701e581a240b7a068b033681a14007e02f703698079c0e060a5d0038400360cf2000f0005830e40d0e001f00d080034068e0343019f80d2c0cc6066502eb81b740af2000700248049c04d20ae10130819ec0442067f024f81a0411320b0b0128809140cfa067103458033e079e0a7a8006c1a1c0cf2001f00d08003c00160c390028819dc0cc2069303348033c0b7a010703328175c009200b1007b805cc030e026900f68210c04c2000d0331811b40581000d836d80034001e05bd03bc8002c1872005100258117406d6060b032480464120d) (ReplayFast.packedGroup 2 0x49010481b740696033b00068002c18720687034281dc40af205d30034819ec06da063300ab803b4011604af02528097c0cfe022906054022e067e066501a18198c0696034706708022c0a1900ed833281a1c0d32069302018101c0cfe030700cd82664167d008b8321819ec0cee0691033081a4c0cd2043903df818f408a2063f03c281ef40882))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7c500378283c0d8600f3001a800bc00fe001d0336819f4004e053d057980df40c620abe8045c003c003e033f033281a640d36034701a18198c000200410146809a400f6) (ReplayFast.packedGroup 0 0x7f80068002c1872005101f58022c0a3e))))
def a18 : List (Nat × Nat) := [(6,0x3e01c20c805a8200052013), (15,0x7c038416a0a004000e0052013), (18,0xe106e83541820bf057827812408a), (29,0x7603701a00cd06483081440920450218098006), (33,0x2e210006082f01700b0054028010006801c00a4032011), (44,0x1f00f007083241400980400124052013), (47,0x9b81fc0fa04101c00dc060020), (54,0xd706a834019a0c904c822010e048), (63,0x50025011008003e01c20c105a828412008002080e0060029010004c022008), (101,0x1780b805001f00f007083701b00d0060828010004101c00c0040013), (103,0x7f83d81e20e1067830416e07e), (131,0x6c02e014009904a023c110087), (140,0xe106482e016a0a004c8120026010), (147,0xbe03f00fa07903881700aa041), (171,0xbe03841ba0cd03c81c4082013), (272,0x7083781b80d80678324140060)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66b0330819dc105e02ff002881cfc076e0373039181c341636067b038281de400160799061c81a1c0d3a06790484814ac033e0ad104798212c1206039b041482c5c0d11009f802081a140dca00010005830e40d0e0ce103398012c013e067f00cd82fec018a017b034481dfc027a01870256822440cf50187834281b940cd603b70349819a40cc20677041781cfc1872068700288057c0e0a0c11047980844046a0d0f040e404f60d0e000b061c81a140dca004103398012c013e067f00bd81a240002019b006281a4c0cd2066b0330819dc105e013d02d781a2c17ea0d4503388216c0576006080bdc066c164a022904d74053e009606e500b08000c0c120a7c809ec135c071a06888062c19cc009606850372819ac00a206930334819840cee082f039f80edc06e60799061c819e40a5601610001830940f260a7d00588345c014309b703864027e00820673002581a140dca00010335801440d2606690330819dc105e073f01db80dcc00160c3903438129c05fe032d039181c341636067b00af81c1403fa021305898307419d50041834281b94001600010335801440d2606690330819dc105e073f01db80dcc0f320c39034382e24199e0681033f8063c000e04ad033c814ac02c2078f03c88003c04b205b502dd81a2c0d120245000ec1c0c158d000f833f81a1400160c3903438003417fe08f3038281c0c1915000d833f81a1400160c390343837d40c7608ea8003c19dc0cc206930334821a40ff203208000c1a1c0d32069b034e8003c001a066f00628001c068e0343019f80d2c0cc60665036e8000400820c3f004f81a2400260c4b03f081dec1a5e0771033f82d8c0cf500078343800340cde00c503548003c00160c390670800740b7a01d3004f809bc000e066502eb81f8c0cf2067f00a78119c0141000783438003c001a066f00628007403a6026f02de81aa400160c390028819dc0d3206610349819a4000e0663063a811b40fe202ef03fe81c340e52071d009e819fc060a0d7d00ce81f8c0651013d86708129c0143007f02814001e0d0e000f0006819bc018a001d00e9809bc014205bd03548002c18720ce1036e8001c0cf2014f02338147c0a0a0503061b801fc0cfe0d7d01198063c04c60681003d813840ce202470345401fe0cde06990261813140992067b034481c1c00b3022b000fc1bac1441000783438003c001a066f00628007403a600a1000481b7404de05bd0005830e400a2006500038242c0cfe036b02538331c033e007f063c400760d0e000d033780314001e000b061c81a640d0a06df000e8007c00b2014f009e81724022e020f02dd827bc0d11013d800e8053c003e0665034281b7c0d0e000d03378031400160c390000800a40b9e0091009e8056e0282067a80a7c1a1c001a066f00628002c1872083080a0c130c099e067f00cd83232027b001d034281b7c00160c3902e981a1c001a066f00628003c19c2069904628140c0d1605bb0344827bc045607030375804ee04de028f0069c098c0402006f814f80a2a00530e25004f83632003f001d034281b7c0d0e000d03378031400160c39001481724041e001e8014c0074095a0685036f81a1c001a066f00628003c00160c3900148000400fe038b00bd8024400de067f005ec066c1af9006f833d8174c095a06930334819840cee07ed03428338400dd007f830a81d320053001d034281b7c0d0e000d033780314001e000b061c833841ad2068d0014819fc1afa0c4b01198063c041e026f013181a0400f606710123809340d1604a902da8355c03f9007b833b819840d26066901d682a720053001d025681a4c0cd20661033b81fb40d0a06df0343800340cde00c500078002c18720ce1001480e2c02f605d30048819ec00df04c302018299c0a06050b03df816ec08a20689033e801a60e06005b80ac807f20053001d025681a4c0cd20661033b81fb40d0a06df0343800340cde00c503548003c00160c390670836341b2a020f005a8174c118a0503034580fd41ae2032105c682742003b06850343800340cde00c503548002c18720699033c8004406d6001d0332800a4033e0ccd05d081a22003b06870006819e4006a000b061c819bc018a0065033f8004406d6003f034281b7c094e001d066c80e7c0cf6067d00ad81c141a5100358337803140412020f02eb8007e1b1a013a800ec002c187206870006819bc018a06790032819fc0022036b001f8003c0af2017b030a8363404de0cc68006c003c0d0e0677033081a4c0cd2000d000e8034c017a0c3b049a819940ce207ed025683282003b000d00078002c18720687067081a640d36001f01a380d0c067e034b0331819940dba000100208012400f601870134801a408ce051f003781b0c006a002f000e819f40266005b0286812bc094a025f033f808a40c19005b80078007c06860663036e80d1c067e0665000081a640d3600410024801ec00160c390006801a40a3e006f0361800d4005e001d03628283c0f8a0c370146809a402e6033b019a81de40d0e0677033081a4c0cd2005b033f8066c04be0df9011a81a240f52005d84ae8228200b7067d023380cfc0cca03430331800040696033501a381de40cee06610349819a40986083b0262813240cf6068905bf8276400ba007f020d8016c0e1a067101d28205a0267069f034d8139409be04e7034581a0403260cbc802ec19f40686066301a580cd41ad2068d033b819840d2604f1025e820ec098a04c9034480a24050e007f002e8005c15460453037781bf40885007f833680f24004e0b708034c01fc001e001f019f819940d32069b01a380d0c0cc600010020809a400f60049010481b740696033b00068002c1872068703b8815e40ba60069033d80db40f8600ed0045c19fc094a008a8076c002c1872068700cd8097c045201f88045c19ec0d0a0ce1033081a4c09860403028681efc0872078502288271c0cfa0b8b0336401fe001e001f019f819940d32069b01a380d0c0cc600010020803dc00f60049036e80d2c00fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3b701b981e640d0e0ce1037280104013e0779001c819fc0336000f0256806ec193e061f00c3819ec08c200ed04488140c04f2017c80ddc1a1c033606930334800040cd60661033b820bc00160c390028816d40b76068b0344831dc04520a91012f8012c1a8a01b183748067604e600f28007c19fc0d0a06e50005830e40d0e06790295805840f1e07910007816ec0d12013d847581c0c0127027d0467400e6013e0779002081a140dca00010335801440d2606690330819dc105e073f01db80dcc00160c3903438129c05fe032d039181c341636067b034a8057c0e0a01fd01038084c027a09d70017823cc0ae60903059f81a240126003782dd8244a005f0037001c800ba027b06850349819a40002) (ReplayFast.packedGroup 0 0x1f))))
def a19 : List (Nat × Nat) := [(0,0xf80708200052013), (3,0xd805c02d414e0a004c8220030013), (6,0x2000f807a03c01c20dd06a02d410005802480e0060013), (7,0xf807803a41c20b505802a41480a004c822010007101c00a0026011), (14,0x7c03c010007d03c81d80e206802c0140070030), (15,0x3f016808003e81d00d805c01c00d4048014), (20,0x16809802080a4026011), (23,0x11004c82400b2050018006402200c), (26,0x5c41c20b403c8124052013), (27,0x14007e83841820bc05c02c014008001e00d4032011), (44,0x3f016808003e81e40d805c01c00d4048014), (45,0x17007802000e206c034013c060011), (46,0x3f41e80f107603a41c20c906102f014409e04e024811407c), (52,0x17007802000fa071034013c060011), (55,0x2f80fc04001fc0fa07703a01bc0d803c), (61,0x6b83241820b70500264030013), (63,0xe106e835416808003c80e0048013), (69,0x17008003c01c20d0064830417e09c04402000d00540260120026011), (73,0x17907802000e206c0340124060011), (80,0x1880c205a82881320920488228110086), (94,0xf805a02000f206802a80e0032013), (98,0x1f00f007483201800b504c82000b00380140064026011), (105,0x17c0bc05c01f80f807802000fe07d03c81d00e206c03400f0070030), (118,0x5e02000f8070833416a08002a80e0032013), (153,0x5581c20df06781e4032013), (157,0xb804d41f80f807802000fe07d03c81d00e206c03400f0070030), (158,0x7c03c010007d03c81c40d005502480e0060011), (160,0x70837419a0b403c80e0032013), (167,0x78032418009904001c40d004902080e0032011), (173,0x70837416807902600e0032013), (189,0x7c030010007d03c81a00aa04101c00c0040019), (195,0xf807803a41920bc05a826410005802a813408203801a00a0026011), (206,0xbc820008203e01e00e0060020), (216,0xbc82000fa04101f00e0060020)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe10169819c402ee068b02d9801d402e60507033f806b40202016f013c80a5404be08eb01b78085e046a093e80bbc19c41c8e068680b9c00040cd6000b028f819e419c205b3003a82952029300510339805160ef203b3009ac16f407f1001b8005830e40d0e00030332800040cd6000d028f819e4033e01db01348097c02e600f7002883214021e077901d9816f4120e06e9000d81a22021f066500258002c187206870000819ac0a3e067900cf8076c04d2025f00b9803dc0d3208fd058981b3c0d1205b9000dc1ea41a5e0aa700a281672001b00030332800040cd6073f0005830e40d0e0051033b819840d2606690342805dc0cc6080d066c80e7c0cf6067d0382805440036000d033981de40766085f043880fe419a603e7034481a2c18b201e5057380e540406066d013e8316c03ae025e8006c00040cd6010f01d980032021f068500bb800040cd606930334819840cee06630406833640cf6039f033e8054400160c3903828321403fa029b013e8084400060665039f81a1c00a20373068781e640e1a0727062680bd41212052b03c781e4c0f2209950181819fc0fc6036f03bf8270c071e06b301bb82122001b06870005830e40d0a01770000819ac0d2606690330819dc0cc6080d066c819ec0e0a001b01cf819f402a20c85047982b1c0e1201fd014d809f4043202170109808440006066506b481a3406c203a70338835c41616024d012981a2c0d0204e10087819fc045e036f0114808d414b60a3902d781bbc025a01490250819e40202000d009a821b40d7205990496405260d0e000b061c81a1402ee0001033581a4c0cd20661033b8198c101a0cd9033d81c140036039f033e8054411e6067f011a833840a1205050006811a40cf1010f8340813840ce20c8501cf819f402a206630670801441ad2068d034d81a4c093e08090344838a4044e0aa3006a8296c025a066d0643819e4041602d5016d82cec0292010f024b4082e136602f4800dc1a1402ee0001033581a4c0cd20661033b8198c101a0cd9033d80e7c0cfa015103828000c0cca073f034380144033e019b033c819fc190e0c8902348275c0cda001b068c81c340db20b6705f08294c041a0213033880ecc12220673035b825c202ef06850001819940002066b0005830e40d0e005103728020c02ee020b033981de40766087101fc8334c0b6a0689034581c0c18b20ae703368381c03ce009906e58297a041701770000819ac00060083034281b940cca000b061c81a1c00a2004b05f18082401ee026901468097c04c207090222819e4170e05d3033d80fa402ae085f0065812840fd60681021b809140d1501778000819ac00060083034281b940cca000b061c81a1c19c2005100d18067c0326019b033c81a040cfe0177033981de40766087101fc8334c0b6a0689034581c0c0466009983358217c07660779039f81a640d3a020d01078084403820ae701ac80f44072a066d04e98079c045606eb004681ad40131017783438000c0cca019b033f8068c0002066b00418338400a2066103498081c02ee077901d98082c0d1205bb0262815bc08020aa70284821b40ece0787039e81dd4120a072e8105c1a1c0336067f00c981a04033e067900d181a140dca000103358002c18720ce1038181ba40416023380fe82e1c02b2067b033e8088e0986090c8105c01440422021306b882f4c120d0207802581a1c0336067f00c981a04033e067900d181a140002066b0005830e400a20677033081a4c0cd20ae705f0819b40e1a030304eb8102c1636067b00af830441a460207033e831bc03f30419042e405de00060665002581a1c0346000103358020c02ee068904448078e0d160d4506b8805f601fe085a80bbc012c0d0e019f033c8068c0d0a06e50000819ac00160c39067082c940dd20213014880624170e05d303458003e0cf6015704624000e0002066b039f801440cee06610349819a4105e03b700078000c0cc60c75023681ff400930a5303864000e0002066b00078337c190a000b028f819e4076e0c3903438014402ee077902de805f40096019f00018181c184a0049007b809a415c20907012f819ec0dd2062d0622405f6001e017702de81de40002066b00058147c0cf20cdf028c801440d2606690330819dc105e073f01db80dcc0f320c39034382e24199e0007070181a040cfe009f00be81a240f5201e3034481ea40cfe000b061c81a1c0d3e069901ee81a240f52067f0005800040cd60519061c81a1c00a20677034f81a640cd204f502688157c02de09a1013c825240d1501778000819ac001e0cdf06428002c0a3e067901db81a4c0cd20661033b820bc0e7e0c3903438014402ee004b00cf83094016200f701348343c119a0b13060e8097c0e1a06cf0344806861a5e081a80bbc00040cd6000f066f832140016051f033c8146400a206930334819840cee082f039f80edc06e60799061c81a1c17120ccf000381a040cfe01a1004f81a240efe017d02dc81ea402ee01e38080819ec08c602e080eec251c0abd0177834481ea40b7206870000819ac0016051f033c806840cfe0519061c81a7c0d3203dd034481ea40b72067f0028819dc0d3e06990334813d409a200e102af805bc0d9209a100bb803c41a8a068a80bec1a240efe067f0000819ac0016051f033c819dc0cd2055902ad8155402fa067b026580a0418060877013c81ecc1a1201bf8526806ee0f4207be80bec19fc00160c39034381a7c0d320705008080f7401c3067f034f81a6411d204d1045d4027e0cfe066b01db81a4c0cd20661033b820bc0e7e0687002881a7c0d2206990114823ac04e202790687823d402da070d00828010605f60ba905954003e001600010335801440d2606690330819dc105e073f01db80dcc0f320685000783364073e067b033e81c1402a20041038682f8416460671033682d9c04220d0f0677819cc01c20a908020c198c1872005104db81c9c0f2600398626814aa001f06850005800040cd600510349819a40cc20677041781cfc001d) (ReplayFast.packedGroup 2 0x82f01b982e24000e06810256809140cf200930038400360cd603bb039f830e40d0e0051033b819840d260669005d8030c019a06710332820bc06e60be103fb82b720007000103358002c187206870670801440cee069f034c819840d260669000181994001a051f033c8067c0292001b0331811b4101a091d04dd80bbc0ffa0cd90393819ec0e1a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2450088809941bba02b6800dc1a140dca00510005800040006000d0339819ac0776077901fc821c407ce068b066981a240e06073f061c81a1c0cee06610349819a40cca) (ReplayFast.packedGroup 0 0x127))))
def a20 : List (Nat × Nat) := [(1,0x3e01c20b50500200070013), (6,0x1f00f0074838416a0a002080e4050013), (7,0xbe03fc1c20d806802800f20710300130082013), (13,0xf8078038416a0a00400060026011), (28,0xf807803a41cc0e407082c014008c04401a0026010), (32,0x3101840b505482881320920450214098006), (36,0x3081700b005482901440920478228108028), (73,0x38185f82f00fe07c02000fe07d03c81b80d005802b812408e03e), (76,0x2e20d506082fc16a08803f81f40f207101c00c0050013), (79,0xf806a02d413208003e81a00b004902080e0050013), (112,0x1fa0e106e83500d80580248110026011), (135,0x7c03c41c20c005a826010004101c00c0026011), (154,0x7883841820bc05c02c0140040), (162,0x7883841820b505802a4140040), (164,0x3c41c20b50548280080013), (187,0xf805b02000fe06802c0104070013), (190,0x4dc18008002080f8070020), (208,0xfd05e02e016a09904281e40ea034), (221,0x3ec1d60dc068033418804c), (223,0x7d83c81e20e906e034019a0c406102a414404c), (238,0x2000fd07883b01cc0e406e03401840bc05802880f8070), (241,0x7f030016c0b504402000f204101c00a0040013), (252,0x6c035c1a00cf0648310152048), (259,0x7c03c01c20b705a82201000590208064026011), (261,0x1fe0b00578298140091047022005c010), (267,0x7f83f41e20bc04f027012408a03e01e40ea055), (273,0x7083601ae0d50678334140060)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6850001819bc0002066b0005830e40d0e0ce10028835a40d1a0677033081a4c0cd2008d005d819fc001e067300028198c101a0cd901cf819ec0cfa015100548317c18ba02310112808dc0d120a5b0669813140ef605bb051e80eac10da03fb0549809f40ce20037039c82c2c012e068a8054c1a14000a0001033581a4c0cd20661033b8198c101a0cd9033d80e7c0cfa01510007819cc011a00030005830e40d0e01a300cf819e4190e066d036c80054022e05bb034440016001e06730005830e40006008d005d819fc0d0a066f0000819ac0d0e0ce10028819840d2606e500028317c18ba023703448334c098a077b02dd80eac191e086d05b180fec0ce206d1033d8316402be068b056380f64049e009783ee8243c0d010005834281b94001e06730001819bc0002066b0343801440d32069d000281a2c012e020f001b81f840756022b06904025e011a068700c981a04033e067900d181a140dca000f03398002c18720003005d819fc0002066b0670830440ba6067b00a08246c0a06067d02dd805640179003783388091c0cde0699034d81a74041e021103f0802a4045600df0344819b40ef605bb03eb4003e00160c390001802340176067f0342819bc0002066b0343835a40d1a0677034c819840d26069d0334832140dce000f03318203419b2039f033d819f40e0a0151000a807f40d12020f010e813140fc20097011880894046e06b5052d800dc158e00cb0345816bc016a086d024f8165c0b3205950340822ac04960a370066c04b4125900cb811b8084c0dce024306b781bbc025a092d015080a0c01e205bb0436402d6098a0ce1034f81a6c101208c50270813ac08d2068100c18042c0cf1003783428003c0002066b0349819a40cc2067703318203419b2067b03828002c18720c8501cf819f402a201fd010981a1c000600150344819bc0dce008d00d18067c1112067903458045c08d205bb05e34003e0006066f03738002c1872008d005d819fc0002066b0343801440d32069b00258003c016a00cb062e800f40d1200f7046680eac006d00cb8000819ac00160c390001802340176067f005a8020c001e004b033781b9c190a068700288068c033e0679000281a2c019a08cd007980eac01b6066d01a680dcc17a206af0107809bc00fe05d3006540336011a068700c981a04033e06790005830e4000600bb033f81a140002066b06708084c01fa0b8706a5819ec03fa014100ac8246c0cf900058343802340346000b061c8000c0176067f034280014111200bd800a81a22017700bd0343402d6001e0001033580ebc000600170349819a40cc206770417819bc0dce0c8500468002c187206870028802d40d1600bb062e81a24019a08cd001bc1dec006d00cd83438317c0d0a066f06b481a3404260273007e802fe04c20d4b01218080403b20d6e805dc32140d0a0051033b819840d26066900cf8064c0cf20681018a80cb405fa070d0683835fc083a020f05338390c0cf500b580018005c011a068503378002c187206870670819dc0d3e0661034980014002a06890444813140b5e080906be8317c113604dd0274808dc10da059503ee811ec05f2048c8007c02340096068500018002c18720687034c81a6c0ce2000f00d18005c1afa0177001e819fc0d1602090252812cc0cf1008d83428000c0cde000103358002c187206870670801440cee0699033081a4c0d3a06690332820bc002e00890338802340ce603bd066981a240456070303f0809bc051e07c104ee82a3c0d16068102da8227409c2050900d7819fa011b000b061c800040cd6000303328005c011206710349819a40cc20677041781a140d0e0c85000783364073e067b033e81c1402a2001500fe81a2404220d710345812c40b5e0117033c402260d0e001b001c820b2001f0c8503428000c0cde000b061c81a1c1ad2068d03388003c0d160d710108802d41a960c170100801c6046202250023c077c1a7d00398349819a40cc206770332820bc075e001b0191819fc062a0dec800dc1a4c0cd20661033b81994105e08f7050e4005e00160c39025a8129c1059000f864281a140006000103358002c1872068706708005c0cfe0c4b00328083c051e067905c38174c001d0017864281a140006000103358002c187206870670819dc0cd20005000a81a240b5e08090262801d40a060679028e814540ba609850107821b41a5e0c16800ac1a140cde0699034e808ac0e06084d03f04001619c2016900af823140986067a8001c00040cd6000b061c81a1c19c20051033b81a7c0d3206610349819a40e7e000301dd800140a3e051900a4819e4017600c30066819c40cca00d1041780dcc17120ccf068a81a040cfe070d017d80cac0736030d01c881fcc0ec6077d03bb808d41656072f00828105c02da0463025f809e41602068b02d980036111e05068002c00040cd6000301dd81cfc00160c390343801440cee06610349819a4001a067303bc821c4000a0663040680dcc0f320015005f8031c0ce20be101ca81c34071e072703c8800e2002b000b061c81a14000a0001033581a4c0cd20661033b8198c101a0cd9033d80e7c0cfa0151000180eec00a2000d066981a240e06067303bc80fe410e203e70345807940406027d0343819941712002d00384001600a2000b00008000c001a0673033580eec0ef203f9043880f9c0d160685066981a240e06073f061c81a1c0cee06a7033081a4c0cd206e5000d802fc018e00470338824ec07a203c701e6819b41c0e01e701068086c04fa000501b982f84072a0359038680e3c13a60391004480234045a079102ba819fc1bf207170180800540d660b0103c581ecc0f6a07690397819f40d02052f021e8136409750005834281b940d0e070303458002c1872066d070380b0c04fa021d010a8079c0002066b039f835a40d1a0677033081a4c0cd202d10406800140cf20161009083864002a0017033e804cc012606810211804040cfe02c5033d8115c02230b7303ca82912020309d301cb80e6415c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1033581a1c0006066f00028031c016e0671001b819fc0d0a00c300288032419a606890381819cc0cca0dfd03458026c00160c39037280234095a04a3033c81a04081e08ce8046c1a4c0cd2066b0330819dc0cca082f034281a1c00a208f7019181c34062a07410340825941602066d013e8381a006f066502538006a001f0665025a800e2000b) (ReplayFast.packedGroup 1 0x2c01440cee06610349819a40d0a000500618031c016e009b0064819940ce20cd3041781a240dd607030007800dc0cfe0bf700d5819ec18f6))))
def a21 : List (Nat × Nat) := [(1,0x1f00e105a8280100013), (2,0xf807803841520a004001e406a013), (6,0x4001fe0e106e03401740a004e0248114060), (7,0x7082dc1520a003c8164030013), (10,0x1e00b404001f40f206802800e0060013), (11,0x7c03841b20b404c8200070013), (13,0x3601aa0b70548280030013), (27,0x3841aa0b70548280030013), (28,0x6c02dc1520a003c8164030013), (35,0xe0607f03901c40de064), (56,0x1c0c0fe07903a81c40de035), (68,0x3e01b00b705a02a414008003400e0030013), (90,0x5581fe0fd07083601aa0a0048816009e013), (93,0x7c02d010006802a80e0032013), (95,0xe061780b804d01f00f005a02000fe07903a81c40d005801c00d4060013), (102,0x17107501e80dc06c035813c09a02a), (136,0xfe07803a41bc0d0067833418c0ae04701c409c02f)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x67f0262815bc018e068b002880b440cc20677033481a4c03460ad9038682f84032606810001801340d0a06e506a2835c4042200ff0061803260d9200f28063c1a240cee066902d7826140b4100998005800040cd60687005b8067c0cf202d100cd819fc0326068100d181a140dca0051034d81a740e0600c301088031c0ce6077901d98217c10e20099034580f3c07b6057b03384031e0d0e00b700d18067c0326068100cd819fc0d0a070300618084c0422000b0000819ac0cf202d1028a814740006004d0372819dc0cc2069303348081c0dd2067106b8829ac01e6068b042f80cd40676034b01f58035409c20c950618819b20187000b0000819ac0cf202d1034281b9418720b8702e9807f40cf6015902018253c0cf900b783428000c0002066b0005830e40d0e0051033b819840d260669033280cfc067a032f041780d040662033703398198c0dc600bd039f80edc000a00b701b981a24001e077f033f82fec15ee067100bb8338c19ce068b01278094c19d205af03ee81a0401b20a74805ec1a140006033f033981b8c067a066301a080cbc00160c390343819dc0d320661034981a740cd2066f05b28084c01fa0c4b06a581f840cfe08cf00fe808ac046e067900b48056402be0689033e819ec098a0b450412402de0d0a0003033280cfc0ce606e3019e8198c066e033101a081a4c0cd200010335819840cee082f01978002c18720687002881cfc076e037303cc800140d12000f033f8065c031e0679034081474182606730335819dc0cc206930334819c419ce0ce9067b8036401aa068b0336816bc013704e1000bc1fbc1311000f834481dfc0002066b002881a4c0cd20661033b81994105e03b7039f80dcc0006033f033980cbc0d0e069d017f8335c13c6056f026280e4c0dce039b0414806241c92086c8002c19ac076e073f0342819cc0dc606930334819840cee082f002881c0c16260213007f8233c03fa0d0f033c8057c1b4d00038000819ac00160c390343801440cee0699033081a4c0cd200030337800140a3e0679000b8030c018e00b7004d803240ce6066503388334c0b7a0abb04178003c006e068901fc82a5c0d16067f03b281d740ec6037301aa80e740e1a032b052b81c64094606810580809e41bf208f50054c22cc0cf500178000819ac00160005028f819e400060c390343819dc0cc2069303348005c033e0c5d0344816e4114e06cf03b181dec00960663003fc203410a1004b833982334009600f706124005e00160c390000819ac000a051f033c8000c00ca067f033781a1c19c2069f034d81994006e00170338801fc0d020191012782d7c18be027b0115805fc0d12010b02dc813141592067c803fc000c0cca00170349819a40002066b0330819dc105e000b061c800140a3e06790032819fc006e066f0343833840d32069d044e80ef40ce60c850373806240d1604e104688202400fe04c9034481b14151e0097811580236051e07e08002c000c0cde00010335800140d0d) (ReplayFast.packedGroup 3 0xc390343801440d32069b0381802c40ce6077901d980cfc0676034b04388020c007a020901348233c03fa025f033c805a402be02290045402c601320003005b801340002066b039f8002c187206870028819dc0cc2069303348032c0ef203b3019f8020c17c600b101348343c04be08e30386808a40cfe00d582b98205a01970685037280014164a00f705f1402660d0a06e50000819ac0e7e00b700018002c187206870028819dc0cc2069303348068c033e019b033c819fc0a3a05150168802640d12077f0262815bc15b2070d05f0819c4018e068b01238032c0ce603b3042f80d2c16460c950553819b4042206d107034032e0002066b000581a1c016e019f033c814740a2a0099034481dfc0336))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6e5039f8002c0d0e0051033b819840d260669019780c7c19ae00c5031182b6416ca070d007f8343a0117031d0041400f601320003005b801340d0a06e50000819ac0016) (ReplayFast.packedGroup 0 0x136098a000103358000c016e008b004c801340d0a))))
def a22 : List (Nat × Nat) := [(1,0xf80708280100013), (2,0xf006002d413208003e81e40d00380140080026011), (7,0x1f00e106a82d410007c01c00c0030013), (11,0x4001fe0e607203781ae0c205f02bc14409e04e024811407e), (30,0xf8078038416a08003e80e0026011), (37,0xc0040016009203c01c0064026011), (38,0x1fa0f807a03c01c20d506002d413208002080e0026011), (63,0x3c41c20c205482881400920488230114010), (69,0x1f00f0054828411208001c0064026011), (70,0x5f416807401c00d4064014), (75,0xbe82d00fa07901c00d4064014), (76,0xf8078038416a08002c80e0026011), (77,0x4001fe0e607203841ae0c205f02bc14409e04e024811407e), (84,0x7883b01c20dc0620230098013), (91,0x3e01e00e104000e0030013), (94,0x7c03c01c20b404c8200070013), (97,0xb803e01e00e106c035c1aa0800360120026011), (99,0xff07a03981c80e106e02f00f8013), (100,0xa002000da04101f00e0060020), (106,0x3541780b805a82140ea034)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s23 := by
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
  exact h23

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1843 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1843 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1843 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1843 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1843 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1843 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1843 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1843 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1843 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1843 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1843 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1843 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1843 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1843 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1843 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1843 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1843 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1843 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1843 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1843 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1843 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1843 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1843 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1843 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1843 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1843 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1843 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1843 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1843 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1843 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1843 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1843 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1843 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1843 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1843 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1843 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1843 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1843 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1843 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1843 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1843 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1843 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1843 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1843 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1843 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1843 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1843 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1843 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1843 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1843 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1843 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1843 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1843 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1843 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1843 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1843 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1843 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1843 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1843 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1843 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1843 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1843 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1843 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1843 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1843 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1843 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1843 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1843 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1843 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1843 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1843 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1843 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1843 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1843 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1843 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1843 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1843 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1843 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1843 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1843 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1843 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1843 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1843 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1843 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1843 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1843 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1843 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1843 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1843 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1843 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1843 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1843 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1843 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1843 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1843 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1843 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1843 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1843 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1843 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1843 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1843 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1843 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1843 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1843 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1843 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1843 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1843 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1843 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1843 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1843 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1843 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1843 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1843 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1843 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1843 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1843 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1843 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1843 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1843 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1843 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1843 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1843 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1843 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1843 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1843 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1843 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1843 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1843 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1843 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1843 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1843 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1843 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1843 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1843 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1843 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1843 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1843 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1843 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1843 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1843 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1843 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1843 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1843 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1843 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1843 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1843 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1843 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1843 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1843 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1843 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1843 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1843 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1843 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1843 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1843 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1843 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1843 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1843 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1843 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1843 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1843 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1843 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1843 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1843 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1843 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1843 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1843 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1843 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1843 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1843 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1843 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1843 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1843 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1843 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 64, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<1843 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg175 : ∀ i : Fin 64, outRef (11200+i.val)%2≠0 → outRef (11200+i.val)/2<1843 ∧ newAt (outRef (11200+i.val)/2)=(11200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg176 : ∀ i : Fin 64, outRef (11264+i.val)%2≠0 → outRef (11264+i.val)/2<1843 ∧ newAt (outRef (11264+i.val)/2)=(11264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg177 : ∀ i : Fin 64, outRef (11328+i.val)%2≠0 → outRef (11328+i.val)/2<1843 ∧ newAt (outRef (11328+i.val)/2)=(11328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg178 : ∀ i : Fin 64, outRef (11392+i.val)%2≠0 → outRef (11392+i.val)/2<1843 ∧ newAt (outRef (11392+i.val)/2)=(11392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg179 : ∀ i : Fin 64, outRef (11456+i.val)%2≠0 → outRef (11456+i.val)/2<1843 ∧ newAt (outRef (11456+i.val)/2)=(11456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg180 : ∀ i : Fin 64, outRef (11520+i.val)%2≠0 → outRef (11520+i.val)/2<1843 ∧ newAt (outRef (11520+i.val)/2)=(11520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg181 : ∀ i : Fin 64, outRef (11584+i.val)%2≠0 → outRef (11584+i.val)/2<1843 ∧ newAt (outRef (11584+i.val)/2)=(11584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg182 : ∀ i : Fin 64, outRef (11648+i.val)%2≠0 → outRef (11648+i.val)/2<1843 ∧ newAt (outRef (11648+i.val)/2)=(11648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg183 : ∀ i : Fin 64, outRef (11712+i.val)%2≠0 → outRef (11712+i.val)/2<1843 ∧ newAt (outRef (11712+i.val)/2)=(11712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg184 : ∀ i : Fin 64, outRef (11776+i.val)%2≠0 → outRef (11776+i.val)/2<1843 ∧ newAt (outRef (11776+i.val)/2)=(11776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg185 : ∀ i : Fin 64, outRef (11840+i.val)%2≠0 → outRef (11840+i.val)/2<1843 ∧ newAt (outRef (11840+i.val)/2)=(11840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg186 : ∀ i : Fin 64, outRef (11904+i.val)%2≠0 → outRef (11904+i.val)/2<1843 ∧ newAt (outRef (11904+i.val)/2)=(11904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg187 : ∀ i : Fin 64, outRef (11968+i.val)%2≠0 → outRef (11968+i.val)/2<1843 ∧ newAt (outRef (11968+i.val)/2)=(11968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg188 : ∀ i : Fin 64, outRef (12032+i.val)%2≠0 → outRef (12032+i.val)/2<1843 ∧ newAt (outRef (12032+i.val)/2)=(12032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg189 : ∀ i : Fin 64, outRef (12096+i.val)%2≠0 → outRef (12096+i.val)/2<1843 ∧ newAt (outRef (12096+i.val)/2)=(12096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg190 : ∀ i : Fin 64, outRef (12160+i.val)%2≠0 → outRef (12160+i.val)/2<1843 ∧ newAt (outRef (12160+i.val)/2)=(12160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg191 : ∀ i : Fin 64, outRef (12224+i.val)%2≠0 → outRef (12224+i.val)/2<1843 ∧ newAt (outRef (12224+i.val)/2)=(12224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg192 : ∀ i : Fin 64, outRef (12288+i.val)%2≠0 → outRef (12288+i.val)/2<1843 ∧ newAt (outRef (12288+i.val)/2)=(12288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg193 : ∀ i : Fin 64, outRef (12352+i.val)%2≠0 → outRef (12352+i.val)/2<1843 ∧ newAt (outRef (12352+i.val)/2)=(12352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg194 : ∀ i : Fin 64, outRef (12416+i.val)%2≠0 → outRef (12416+i.val)/2<1843 ∧ newAt (outRef (12416+i.val)/2)=(12416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg195 : ∀ i : Fin 64, outRef (12480+i.val)%2≠0 → outRef (12480+i.val)/2<1843 ∧ newAt (outRef (12480+i.val)/2)=(12480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg196 : ∀ i : Fin 64, outRef (12544+i.val)%2≠0 → outRef (12544+i.val)/2<1843 ∧ newAt (outRef (12544+i.val)/2)=(12544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg197 : ∀ i : Fin 64, outRef (12608+i.val)%2≠0 → outRef (12608+i.val)/2<1843 ∧ newAt (outRef (12608+i.val)/2)=(12608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg198 : ∀ i : Fin 64, outRef (12672+i.val)%2≠0 → outRef (12672+i.val)/2<1843 ∧ newAt (outRef (12672+i.val)/2)=(12672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg199 : ∀ i : Fin 64, outRef (12736+i.val)%2≠0 → outRef (12736+i.val)/2<1843 ∧ newAt (outRef (12736+i.val)/2)=(12736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg200 : ∀ i : Fin 64, outRef (12800+i.val)%2≠0 → outRef (12800+i.val)/2<1843 ∧ newAt (outRef (12800+i.val)/2)=(12800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg201 : ∀ i : Fin 64, outRef (12864+i.val)%2≠0 → outRef (12864+i.val)/2<1843 ∧ newAt (outRef (12864+i.val)/2)=(12864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg202 : ∀ i : Fin 64, outRef (12928+i.val)%2≠0 → outRef (12928+i.val)/2<1843 ∧ newAt (outRef (12928+i.val)/2)=(12928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg203 : ∀ i : Fin 64, outRef (12992+i.val)%2≠0 → outRef (12992+i.val)/2<1843 ∧ newAt (outRef (12992+i.val)/2)=(12992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg204 : ∀ i : Fin 64, outRef (13056+i.val)%2≠0 → outRef (13056+i.val)/2<1843 ∧ newAt (outRef (13056+i.val)/2)=(13056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg205 : ∀ i : Fin 64, outRef (13120+i.val)%2≠0 → outRef (13120+i.val)/2<1843 ∧ newAt (outRef (13120+i.val)/2)=(13120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg206 : ∀ i : Fin 64, outRef (13184+i.val)%2≠0 → outRef (13184+i.val)/2<1843 ∧ newAt (outRef (13184+i.val)/2)=(13184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg207 : ∀ i : Fin 64, outRef (13248+i.val)%2≠0 → outRef (13248+i.val)/2<1843 ∧ newAt (outRef (13248+i.val)/2)=(13248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg208 : ∀ i : Fin 14, outRef (13312+i.val)%2≠0 → outRef (13312+i.val)/2<1843 ∧ newAt (outRef (13312+i.val)/2)=(13312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<13326) : outRef i%2≠0 → outRef i/2<1843 ∧ newAt (outRef i/2)=i := by
  by_cases he0_104 : i<6656
  · by_cases he0_52 : i<3328
    · by_cases he0_26 : i<1664
      · by_cases he0_13 : i<832
        · by_cases he0_6 : i<384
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
            · by_cases he3_4 : i<256
              · have h := routePg3 ⟨i-192,by omega⟩
                rw [show 192+(i-192)=i by omega] at h
                exact h
              · by_cases he4_5 : i<320
                · have h := routePg4 ⟨i-256,by omega⟩
                  rw [show 256+(i-256)=i by omega] at h
                  exact h
                · have h := routePg5 ⟨i-320,by omega⟩
                  rw [show 320+(i-320)=i by omega] at h
                  exact h
          · by_cases he6_9 : i<576
            · by_cases he6_7 : i<448
              · have h := routePg6 ⟨i-384,by omega⟩
                rw [show 384+(i-384)=i by omega] at h
                exact h
              · by_cases he7_8 : i<512
                · have h := routePg7 ⟨i-448,by omega⟩
                  rw [show 448+(i-448)=i by omega] at h
                  exact h
                · have h := routePg8 ⟨i-512,by omega⟩
                  rw [show 512+(i-512)=i by omega] at h
                  exact h
            · by_cases he9_11 : i<704
              · by_cases he9_10 : i<640
                · have h := routePg9 ⟨i-576,by omega⟩
                  rw [show 576+(i-576)=i by omega] at h
                  exact h
                · have h := routePg10 ⟨i-640,by omega⟩
                  rw [show 640+(i-640)=i by omega] at h
                  exact h
              · by_cases he11_12 : i<768
                · have h := routePg11 ⟨i-704,by omega⟩
                  rw [show 704+(i-704)=i by omega] at h
                  exact h
                · have h := routePg12 ⟨i-768,by omega⟩
                  rw [show 768+(i-768)=i by omega] at h
                  exact h
        · by_cases he13_19 : i<1216
          · by_cases he13_16 : i<1024
            · by_cases he13_14 : i<896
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
            · by_cases he16_17 : i<1088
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
          · by_cases he19_22 : i<1408
            · by_cases he19_20 : i<1280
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
      · by_cases he26_39 : i<2496
        · by_cases he26_32 : i<2048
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
          · by_cases he32_35 : i<2240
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
                · have h := routePg38 ⟨i-2432,by omega⟩
                  rw [show 2432+(i-2432)=i by omega] at h
                  exact h
        · by_cases he39_45 : i<2880
          · by_cases he39_42 : i<2688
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
    · by_cases he52_78 : i<4992
      · by_cases he52_65 : i<4160
        · by_cases he52_58 : i<3712
          · by_cases he52_55 : i<3520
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
            · by_cases he61_63 : i<4032
              · by_cases he61_62 : i<3968
                · have h := routePg61 ⟨i-3904,by omega⟩
                  rw [show 3904+(i-3904)=i by omega] at h
                  exact h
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
        · by_cases he65_71 : i<4544
          · by_cases he65_68 : i<4352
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
            · by_cases he68_69 : i<4416
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · by_cases he69_70 : i<4480
                · have h := routePg69 ⟨i-4416,by omega⟩
                  rw [show 4416+(i-4416)=i by omega] at h
                  exact h
                · have h := routePg70 ⟨i-4480,by omega⟩
                  rw [show 4480+(i-4480)=i by omega] at h
                  exact h
          · by_cases he71_74 : i<4736
            · by_cases he71_72 : i<4608
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
              · by_cases he72_73 : i<4672
                · have h := routePg72 ⟨i-4608,by omega⟩
                  rw [show 4608+(i-4608)=i by omega] at h
                  exact h
                · have h := routePg73 ⟨i-4672,by omega⟩
                  rw [show 4672+(i-4672)=i by omega] at h
                  exact h
            · by_cases he74_76 : i<4864
              · by_cases he74_75 : i<4800
                · have h := routePg74 ⟨i-4736,by omega⟩
                  rw [show 4736+(i-4736)=i by omega] at h
                  exact h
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
      · by_cases he78_91 : i<5824
        · by_cases he78_84 : i<5376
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
          · by_cases he84_87 : i<5568
            · by_cases he84_85 : i<5440
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · by_cases he85_86 : i<5504
                · have h := routePg85 ⟨i-5440,by omega⟩
                  rw [show 5440+(i-5440)=i by omega] at h
                  exact h
                · have h := routePg86 ⟨i-5504,by omega⟩
                  rw [show 5504+(i-5504)=i by omega] at h
                  exact h
            · by_cases he87_89 : i<5696
              · by_cases he87_88 : i<5632
                · have h := routePg87 ⟨i-5568,by omega⟩
                  rw [show 5568+(i-5568)=i by omega] at h
                  exact h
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
        · by_cases he91_97 : i<6208
          · by_cases he91_94 : i<6016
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
            · by_cases he94_95 : i<6080
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · by_cases he95_96 : i<6144
                · have h := routePg95 ⟨i-6080,by omega⟩
                  rw [show 6080+(i-6080)=i by omega] at h
                  exact h
                · have h := routePg96 ⟨i-6144,by omega⟩
                  rw [show 6144+(i-6144)=i by omega] at h
                  exact h
          · by_cases he97_100 : i<6400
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
                · have h := routePg103 ⟨i-6592,by omega⟩
                  rw [show 6592+(i-6592)=i by omega] at h
                  exact h
  · by_cases he104_156 : i<9984
    · by_cases he104_130 : i<8320
      · by_cases he104_117 : i<7488
        · by_cases he104_110 : i<7040
          · by_cases he104_107 : i<6848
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
          · by_cases he110_113 : i<7232
            · by_cases he110_111 : i<7104
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · by_cases he111_112 : i<7168
                · have h := routePg111 ⟨i-7104,by omega⟩
                  rw [show 7104+(i-7104)=i by omega] at h
                  exact h
                · have h := routePg112 ⟨i-7168,by omega⟩
                  rw [show 7168+(i-7168)=i by omega] at h
                  exact h
            · by_cases he113_115 : i<7360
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
                · have h := routePg116 ⟨i-7424,by omega⟩
                  rw [show 7424+(i-7424)=i by omega] at h
                  exact h
        · by_cases he117_123 : i<7872
          · by_cases he117_120 : i<7680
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
                · have h := routePg129 ⟨i-8256,by omega⟩
                  rw [show 8256+(i-8256)=i by omega] at h
                  exact h
      · by_cases he130_143 : i<9152
        · by_cases he130_136 : i<8704
          · by_cases he130_133 : i<8512
            · by_cases he130_131 : i<8384
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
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
          · by_cases he136_139 : i<8896
            · by_cases he136_137 : i<8768
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
              · by_cases he137_138 : i<8832
                · have h := routePg137 ⟨i-8768,by omega⟩
                  rw [show 8768+(i-8768)=i by omega] at h
                  exact h
                · have h := routePg138 ⟨i-8832,by omega⟩
                  rw [show 8832+(i-8832)=i by omega] at h
                  exact h
            · by_cases he139_141 : i<9024
              · by_cases he139_140 : i<8960
                · have h := routePg139 ⟨i-8896,by omega⟩
                  rw [show 8896+(i-8896)=i by omega] at h
                  exact h
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
              · by_cases he141_142 : i<9088
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h
        · by_cases he143_149 : i<9536
          · by_cases he143_146 : i<9344
            · by_cases he143_144 : i<9216
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
              · by_cases he144_145 : i<9280
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h
            · by_cases he146_147 : i<9408
              · have h := routePg146 ⟨i-9344,by omega⟩
                rw [show 9344+(i-9344)=i by omega] at h
                exact h
              · by_cases he147_148 : i<9472
                · have h := routePg147 ⟨i-9408,by omega⟩
                  rw [show 9408+(i-9408)=i by omega] at h
                  exact h
                · have h := routePg148 ⟨i-9472,by omega⟩
                  rw [show 9472+(i-9472)=i by omega] at h
                  exact h
          · by_cases he149_152 : i<9728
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
            · by_cases he152_154 : i<9856
              · by_cases he152_153 : i<9792
                · have h := routePg152 ⟨i-9728,by omega⟩
                  rw [show 9728+(i-9728)=i by omega] at h
                  exact h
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
    · by_cases he156_182 : i<11648
      · by_cases he156_169 : i<10816
        · by_cases he156_162 : i<10368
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
          · by_cases he162_165 : i<10560
            · by_cases he162_163 : i<10432
              · have h := routePg162 ⟨i-10368,by omega⟩
                rw [show 10368+(i-10368)=i by omega] at h
                exact h
              · by_cases he163_164 : i<10496
                · have h := routePg163 ⟨i-10432,by omega⟩
                  rw [show 10432+(i-10432)=i by omega] at h
                  exact h
                · have h := routePg164 ⟨i-10496,by omega⟩
                  rw [show 10496+(i-10496)=i by omega] at h
                  exact h
            · by_cases he165_167 : i<10688
              · by_cases he165_166 : i<10624
                · have h := routePg165 ⟨i-10560,by omega⟩
                  rw [show 10560+(i-10560)=i by omega] at h
                  exact h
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
        · by_cases he169_175 : i<11200
          · by_cases he169_172 : i<11008
            · by_cases he169_170 : i<10880
              · have h := routePg169 ⟨i-10816,by omega⟩
                rw [show 10816+(i-10816)=i by omega] at h
                exact h
              · by_cases he170_171 : i<10944
                · have h := routePg170 ⟨i-10880,by omega⟩
                  rw [show 10880+(i-10880)=i by omega] at h
                  exact h
                · have h := routePg171 ⟨i-10944,by omega⟩
                  rw [show 10944+(i-10944)=i by omega] at h
                  exact h
            · by_cases he172_173 : i<11072
              · have h := routePg172 ⟨i-11008,by omega⟩
                rw [show 11008+(i-11008)=i by omega] at h
                exact h
              · by_cases he173_174 : i<11136
                · have h := routePg173 ⟨i-11072,by omega⟩
                  rw [show 11072+(i-11072)=i by omega] at h
                  exact h
                · have h := routePg174 ⟨i-11136,by omega⟩
                  rw [show 11136+(i-11136)=i by omega] at h
                  exact h
          · by_cases he175_178 : i<11392
            · by_cases he175_176 : i<11264
              · have h := routePg175 ⟨i-11200,by omega⟩
                rw [show 11200+(i-11200)=i by omega] at h
                exact h
              · by_cases he176_177 : i<11328
                · have h := routePg176 ⟨i-11264,by omega⟩
                  rw [show 11264+(i-11264)=i by omega] at h
                  exact h
                · have h := routePg177 ⟨i-11328,by omega⟩
                  rw [show 11328+(i-11328)=i by omega] at h
                  exact h
            · by_cases he178_180 : i<11520
              · by_cases he178_179 : i<11456
                · have h := routePg178 ⟨i-11392,by omega⟩
                  rw [show 11392+(i-11392)=i by omega] at h
                  exact h
                · have h := routePg179 ⟨i-11456,by omega⟩
                  rw [show 11456+(i-11456)=i by omega] at h
                  exact h
              · by_cases he180_181 : i<11584
                · have h := routePg180 ⟨i-11520,by omega⟩
                  rw [show 11520+(i-11520)=i by omega] at h
                  exact h
                · have h := routePg181 ⟨i-11584,by omega⟩
                  rw [show 11584+(i-11584)=i by omega] at h
                  exact h
      · by_cases he182_195 : i<12480
        · by_cases he182_188 : i<12032
          · by_cases he182_185 : i<11840
            · by_cases he182_183 : i<11712
              · have h := routePg182 ⟨i-11648,by omega⟩
                rw [show 11648+(i-11648)=i by omega] at h
                exact h
              · by_cases he183_184 : i<11776
                · have h := routePg183 ⟨i-11712,by omega⟩
                  rw [show 11712+(i-11712)=i by omega] at h
                  exact h
                · have h := routePg184 ⟨i-11776,by omega⟩
                  rw [show 11776+(i-11776)=i by omega] at h
                  exact h
            · by_cases he185_186 : i<11904
              · have h := routePg185 ⟨i-11840,by omega⟩
                rw [show 11840+(i-11840)=i by omega] at h
                exact h
              · by_cases he186_187 : i<11968
                · have h := routePg186 ⟨i-11904,by omega⟩
                  rw [show 11904+(i-11904)=i by omega] at h
                  exact h
                · have h := routePg187 ⟨i-11968,by omega⟩
                  rw [show 11968+(i-11968)=i by omega] at h
                  exact h
          · by_cases he188_191 : i<12224
            · by_cases he188_189 : i<12096
              · have h := routePg188 ⟨i-12032,by omega⟩
                rw [show 12032+(i-12032)=i by omega] at h
                exact h
              · by_cases he189_190 : i<12160
                · have h := routePg189 ⟨i-12096,by omega⟩
                  rw [show 12096+(i-12096)=i by omega] at h
                  exact h
                · have h := routePg190 ⟨i-12160,by omega⟩
                  rw [show 12160+(i-12160)=i by omega] at h
                  exact h
            · by_cases he191_193 : i<12352
              · by_cases he191_192 : i<12288
                · have h := routePg191 ⟨i-12224,by omega⟩
                  rw [show 12224+(i-12224)=i by omega] at h
                  exact h
                · have h := routePg192 ⟨i-12288,by omega⟩
                  rw [show 12288+(i-12288)=i by omega] at h
                  exact h
              · by_cases he193_194 : i<12416
                · have h := routePg193 ⟨i-12352,by omega⟩
                  rw [show 12352+(i-12352)=i by omega] at h
                  exact h
                · have h := routePg194 ⟨i-12416,by omega⟩
                  rw [show 12416+(i-12416)=i by omega] at h
                  exact h
        · by_cases he195_202 : i<12928
          · by_cases he195_198 : i<12672
            · by_cases he195_196 : i<12544
              · have h := routePg195 ⟨i-12480,by omega⟩
                rw [show 12480+(i-12480)=i by omega] at h
                exact h
              · by_cases he196_197 : i<12608
                · have h := routePg196 ⟨i-12544,by omega⟩
                  rw [show 12544+(i-12544)=i by omega] at h
                  exact h
                · have h := routePg197 ⟨i-12608,by omega⟩
                  rw [show 12608+(i-12608)=i by omega] at h
                  exact h
            · by_cases he198_200 : i<12800
              · by_cases he198_199 : i<12736
                · have h := routePg198 ⟨i-12672,by omega⟩
                  rw [show 12672+(i-12672)=i by omega] at h
                  exact h
                · have h := routePg199 ⟨i-12736,by omega⟩
                  rw [show 12736+(i-12736)=i by omega] at h
                  exact h
              · by_cases he200_201 : i<12864
                · have h := routePg200 ⟨i-12800,by omega⟩
                  rw [show 12800+(i-12800)=i by omega] at h
                  exact h
                · have h := routePg201 ⟨i-12864,by omega⟩
                  rw [show 12864+(i-12864)=i by omega] at h
                  exact h
          · by_cases he202_205 : i<13120
            · by_cases he202_203 : i<12992
              · have h := routePg202 ⟨i-12928,by omega⟩
                rw [show 12928+(i-12928)=i by omega] at h
                exact h
              · by_cases he203_204 : i<13056
                · have h := routePg203 ⟨i-12992,by omega⟩
                  rw [show 12992+(i-12992)=i by omega] at h
                  exact h
                · have h := routePg204 ⟨i-13056,by omega⟩
                  rw [show 13056+(i-13056)=i by omega] at h
                  exact h
            · by_cases he205_207 : i<13248
              · by_cases he205_206 : i<13184
                · have h := routePg205 ⟨i-13120,by omega⟩
                  rw [show 13120+(i-13120)=i by omega] at h
                  exact h
                · have h := routePg206 ⟨i-13184,by omega⟩
                  rw [show 13184+(i-13184)=i by omega] at h
                  exact h
              · by_cases he207_208 : i<13312
                · have h := routePg207 ⟨i-13248,by omega⟩
                  rw [show 13248+(i-13248)=i by omega] at h
                  exact h
                · have h := routePg208 ⟨i-13312,by omega⟩
                  rw [show 13312+(i-13312)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<13326 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<13326 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<13326 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<13326 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<13326 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<13326 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<13326 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<13326 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<13326 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<13326 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<13326 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<13326 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<13326 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<13326 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<13326 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<13326 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<13326 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<13326 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<13326 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<13326 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<13326 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<13326 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<13326 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<13326 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<13326 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<13326 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<13326 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<13326 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 51, newAt (1792+i.val)<13326 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1843) : newAt i<13326 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
