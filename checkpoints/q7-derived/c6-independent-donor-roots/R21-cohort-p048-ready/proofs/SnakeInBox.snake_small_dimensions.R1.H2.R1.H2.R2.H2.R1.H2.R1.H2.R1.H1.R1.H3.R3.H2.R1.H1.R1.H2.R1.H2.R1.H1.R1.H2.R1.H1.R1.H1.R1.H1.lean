import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
namespace C6SharedPacket
open Replay ReplayFast
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x46c2370a427483a3939c9cc7ce2849420e667e8286142ce6b79a3a1892449424b12d093ce886463209900d2e635354054029e69634a852c2941493238244c8a08904418f810a5ed29706cc3701be0e8149c6ec3741fe8fd86e23fe20984c82603f91fc04ac254128 else 0x3f82b35598c97560b44d58ec8c6789e313d675f3c41d78efc9da4ec9d70efa9d8be15ecccd06693359a80d4cb57be05e7159c3a01d0a4d07483c41d92b3c8224102052594818961bd8de6d3d89e813889cd22427613f27a52be1630af85742b895a0ad055d2a68df) else (if page < 3 then 0x1af5eade92f437a15f8ef897b5bd03c51e042a11510a9454e2b1156bc0ddfae7173638caf5e1760ba05cc2e417073585bdccee3a71a82ec16ce4971e82cdc76e3805938dafbb7cebe1ded2f3e82a416ac090708dd67823391a0d6646933bdad2ad264e2b15584d65 else (if page < 4 then 0x3139974cace4f7273934cab0562f617aa0725e62e2bc10b865c277f1758baa5d47d796e1ddaeec2ef9778bbaff82dfbbd9deafaa2e93ea5f50eeabfcdfc6fcb7c6bd13fe9cc03d01e88f907b642273cb9e1e9041973ab9d1e8d7f0bf25f7afa17c5bd0beb86a6367 else 0x47644c20150d18011fca002fff3fc40240007f586740021fd0048659f29f7c7d784a3ecdf7508c7d93ee0f3ef163cf43a0f56f133cebc40f4a79b7839e92108f063d41e71e1d0c97869e8e0faf0583e5feef8f7a486819d8cee67d3569ac9cfe6b1355de8cc48625))) else (if page < 7 then (if page < 6 then 0xc015ff6feb7e8bf05f4ef937bbbd32cb9682b3059e2cd568eb4a81f47623a30428e9c7495bcaf080aab76404aef80a470a0231da505bc99414f23504c75d44af22510a88e383809c02e006ff97f4bf3df4af917babd2a2b60488ae45e22dd1628ed47123991d28e3 else 0xbf5df32f52d566a9c4d1ad6d7989c35ca2652066ba44ce26d204c0ce05f0297ffbf55f2ef7b7a869db4d9a68d0c68dc40a3d7816c09dfdafd37cabde5e9d9af0dd672b3819b8cf58edc2999770d965532cd950cb665d32a6538cb786bc9fa12d1bd84c49f302580a) else (if page < 8 then 0x35d5504d6b448a239ae6a7d53da234feccca6619fccfe2a21463250928c9924a430a1828c1c607308983cc1148930610aa9ed442a1f90a48514f2a77d3b884d43da1e50edc1b19e6fb37e5c0b1956fe3822330e0e8d037f9c1519a707c6864bee118d2cbaf031815 else (if page < 9 then 0xaafd8058e2c7c63ab1cd97acbe545aa95518a97a7ed3eebe34fca7cd8128ee99f4daa681344a43a46a8fd4835ec51f57c2bd49764ba57ae8a6973a2957a2b4750f4795562a13508ab7d42ea1554ea835602a1b50caa8d41e8dc71338f9c66a5952835c1ade8966bb else 0xb5f517dd1345e7425175d1145cb5fba1e8b76ba72fd03ed66e5972ed036d5ce5ca065aaed555936eab719b84e1970a567dc2f59d70db862b3cd5d6bfd612b0d62dac435fac62d80b325616c58d82b3133a99d2d02aaeb421a03561682580eab9560681d56da0d660)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0xa9341ae0d907085054d2a73533a995ad2a6b02aa904132a3504ba8cdb52a3b51cb7a545ed9f6cea8fd47ada36d0a8ddbcede56cdb81bfb1fb9503a805b1aa036e9a7f3dfdf18f817c2bf2ed656e77ac3d5adcb6e4b6e51f1d92eca765bb51d9cf3a79cdabed5b6bd else 0xac844fab177098a05636e75705ba6dce222310c887c48adf1124abdd5dadf7121abc5cb6def72c891dd2edf372b870c37e1e1566877c3daad90f1ab2db6e1dd569ab1c3d2ad1729b6bd592db556ab9b5b661e7567b6b5c9ae7773585a42d617754aaa4d52e1b9728) else (if page < 13 then 0x926c9d24e327793cc9d64ed774905483e42163db1c58fae1f63ab85ddbec7970dbbec7363911e28f258263c7608b07db86c0d60cb05db76ec7607b075b82c1b6dfbb656663231898c2460e3031a98d8c6aa3695a48d5c6da35f1b28d846d628313cb835c22e73143 else (if page < 14 then 0x9d8dd5ed2f758bacda2a6c93619b04dc66e7754baacc1ad0f309bc05e3a5cf2e2970cb6e5bf2dd97a59d6e8d67db3bdd1e5f3748b32d9a2ccd66cb9fca86547667b34dcf255166dba05dca54f66bbc64a1a52b73094a5cbe531733bb55ccae6378ab22c94e497250 else 0x8185c02de2fa6b663b9ad72e65b545a71abf670675d97acacc4ab262d4ec4b5fc4dc579929f59a4655534e6468fa93d4109a63f0a3f8b030413b9b4ecef2d3d6a1badcef6d3f6a2bae5a92ebd786b505a8ed4b75fbc3da9aec1788bca4e927453a19d04ec2d253ae))) else (if page < 18 then (if page < 16 then 0x2d39698b4a5a42d19688b425a02cf9678b3a59c2cd9658b2a5922ae9538a9654a2a4950ca7c53c29a14cca64506282140ca044fd27c93cc9de4ee26f93749b84d926b105c8037989dbceae6dd7959804ba2f2528dbc2c7f2ee775abab444ae850e4b9a431ee4b718 else (if page < 17 then 0x6b828cd464a3150fa871426a0d501a7f53f69f94fba7d93ea9f44f9a7c93e29f04f6a7852d48e14659ec8f447a13d01e64f2e7953ca1e48f227813c01dcced87673b11944bf85fa2fc17d8be85ee2f09780bb85d92e89740b965c92da96d0b665ac2d596a8b525a8 else 0x96847823611a05282381160680bd830402f83ac1ce0dd856c2560bb0317f8bec5f0af45788bb0622ae6d71eb68530a60988290e36c30dd86c3258cb4651f7ef5078cb949c24e0b704b81dc0ce0470137e9beedf56fa37cdbdadec6f4b799bc8de36f13785bb6d76)) else (if page < 19 then 0x8ddc79d4a6a5652abd463d496b4b7470e38af4b3e9b4f4fa4d11688294549e57c5a295e93925354e3aad8ab4ab54dcc7d1a88b4d1c1b50870292c1bda4a9696a571bf294924aa58526292925c9220519014d387e7325c40da3e3840350dd40ce1640a8853426612f else (if page < 20 then 0xaf2538abc164aa72d922c494e3b105776c3340aaee501e9f14f7aa253d2b0357fa7ad5ce9c3531a9855c2953685ac7d61eaf5571ab753827ed4dda6dcfca8b144ca25510e88343ea1b50d28674099ff4ff27dd3ed9f64fa67873d05b0ad824ff27d93dbf15f891f0 else 0x39f52b914f1569003525936c886aaacca2fc2bb1c619ed0a92455508a11f45652b29de2ef136ffb7f5e0aecd6fdbbddbc2ddf77eafc5b26bc76b8bb25d8ab8d76eb76dd3add9720b75d5d2d17572b40d9fea2d649a8ad7fea255feb145452c4f5fda68d3a6d1d4e6))))) else (if page < 31 then (if page < 26 then (if page < 23 then (if page < 22 then 0x76b9c8656f55626716be2cd4bc92cd06532e4a8a42ba6e6b2dd49b6d268f5c8310ea21e04bc6aaa0b929a5932d5155530d3af2e0883cc11a56feba41c5ce2dced57f7be0df0e208513a22e90404992d8aba9035cd155d6d952267f257d2006c8e90a421c1e23a2ac else 0xc19e0bb05ab23114455c9a21377c92e3a83ecb01e113d94b316fc0fa611616fada67c7cc27099c66596e9b64ee4752a649dbb161549463e46499059c3df4f204a52b893d706b18038149523111553baa6da2c849439bb4e2b8a7417c4d00c680343714372a3ac9a6) else (if page < 24 then 0x261d27ab7c71666ad28077aec375e328a99b0089a04d7217f1097698f2e6531f75e433f920a90348023f91f88fa188bcf467e3451c58cc81d60e407603a81d20e707403981ca0ee01500a404402701180acfbe90a0060321a1ac48623b895c490f987d60e306d834 else (if page < 25 then 0x1c7228c982e8c803d748e37422994493a7acea95711bf47a687b417a259100acb856429d0eacd141bc91e47142153eb21dd4089d447b71093b5d6392d72e034ca3ae4119644b2b0580572558d10ba221c92bcb3d1ae548b0e447007db420551b0b69af9bf2e823ad else 0x81446de5b535d29487b516a3be63a13a4866f626e8a68573a42e261400c8df4133863ad88fd5ce1dfc8f5940eaf49490d85214a6263445e4932579f33aa0d0042f37fc90695035766b507a46c0a65c22ae947a35664c0d7694ae99a5fd2dd8f2ec175091b1066415))) else (if page < 28 then (if page < 27 then 0x2664b9822e5524f2d058e028a4388075988c1af6963acdd7c2c60398da2c876463ab033442d3999a4ce6c44219644822458633df12f930035123c6dd36dca5b00f91334b62f6190a30a64c4ef24a1410b12b66314ad904c52906607f84e7d1aafde595373cdf4f9f else 0x849a2b28d271e9a9cdac29c09804958ca8633ef1112090e782599850abd2a09acae8032462680c69f573e72884ea3a820953227854d4634b6480854e0d84b789ad7ba50e20f50b9911403135f1787703731b60dae6d63b7db5b3d7255d4909384863889c9d67adcb) else (if page < 29 then 0x169be544ce26917bc59ce0ab3f74e4fc03553e711692a840c336a26925c12e05196cd18110caad1271d0007724876b48826d0adb768cdb0e381c6040cd51ebaea79674b3d8fe0317d0ac5297284a7c745f2b2849213e31ddda12e3414bdbca3e07e4031d54d10eaa else (if page < 30 then 0x95f95da56534b962ac20406ab3498b6da2f250d2bacdfddf31688dc974e2e0ef3637d0bd282942412a57a47f5c0960a15a5b87c848312f150e9c46e1a53442f3d828991f10a447a15cbdc962d5c12243e9c918b216b392fd64c71d542ac0e9d0f8601e06f039623c else 0x18031b960c066ad7d48461e30717f8bec19800e31b3db430a34d17633201503163e7cd5a8567237592115e24dbb95abb79b6b24037f20f91073901068fc5b82dd243f9118b7a91c10d9d50adcf982762c254111cb111c58e46a5733c2461630c28112345d093cafd)))) else (if page < 36 then (if page < 33 then (if page < 32 then 0x71724ec44e93a03f99b90e0846830ce3590733d914890eb6b21d44dc5328d09a94462048b760cf038a044cf02e08e34860a1e1dd0e509141ec0e27b2a4d62bf30d94e81c871e5d759b3521eb909015b2c4226222439d87ac27e1c90e9d1bc45855c311a616976048 else 0x8ac48e6468db3557d1b10e714923c34f16564ae09e47645c82e87534c9446207d0e408bc3054b011d53529ab2d00e734fdf782dd44f02c06363957bc028893e4b025b214594262125aaaf497b17734288786cce267b60bf8af0cad19e3d528360021d10bf5d84523) else (if page < 34 then 0x4c7086102100ba95d6b9d9a7e99ecc1912107cc3f14538bca66c27204d409ef9ba82aee253755042acd165fe120a57bd9a7c66d25e1011278cbd684fb00418010a256d5f0e0719c229cc56b2331d1ee8f7ab2a43e9be01e5860c2c576407d8e04878ac884027651a else (if page < 35 then 0x242c9697792315d52f01d300f899684a4dcc011a2d149463a7633ad068dd9eb2559b919ac82a5d60988952af2d84f32e654bca1e215a7340a4b1b4920905e4a45411f841cc5c1de0a2946c2282386cfc85a506bd088b1f1261c18d9884c704df462728ca45f9347e else 0x690048196e1c8ae53424ad4397a03cfdcc494b1f69a30d143eaafdd005b4445151ba844958a01318c588d0ef6e4fd500138664d18c0c6a48d09a7da0a4e2a602f9754ce038aec838d55f986422629c8caa42f10a15bd1e01ac9bba3697cc5f416c7e41621726c89))) else (if page < 39 then (if page < 37 then 0x96f042c2743e796528615f4ba82260558b621b237c131665842da698c6547764d5a7c7791dd1d446f2620002cfd6b433ca3bf29364ec84899ecbc489aab8e1ab274cc12e5ed64d26ef9dd86d2fab6ef1d991108978b53bc8e15221a321a36b2cf757db81dc994e1d else (if page < 38 then 0x669b218f1643b66492249fcfac75c87e1332e299ee3e91f3322e003868930c6f1913d0c1dc4294a13519a66af8444f8158ce424dad8c85401a18e31c0bac34c4f830926c062ef210879d30bf226130140d643203a01828b42043b630f987970c2055ca8f7c1f261d else 0x3e321b5774a5c5e9945d53e569054b0380084900308c716081ef0b4c84c694fc728c2f6185058346da5f4da2bbf36fbb6d75e8745cf4ce55f1342a1612e17e0b6d1cc29b62b4b805ce0a76b30c0f5ca2bf1840b9888a2fd81b69a39ee844c46629b0b54e2cad0202)) else (if page < 40 then 0x4bfabdd0c444f0cea18512697e614b08c59221427180183140030ce065c08e2835d69449710b8963dbad176eb7f573368d57043f5ba825446a26a13622253962d289680e17344917c7b0d57945915d3b499880b6756f960871a184a6416b4b1617d5bb11553023ce else (if page < 41 then 0x5389b664292b83879b6900ec0a1329b284c845040297d49003bc233adecc726d552da76d39cb913649b2d6debc660daa9d7822308c53decb187c70432e8ca2c85e60d30898305daa4a0154ab63ee12d83848927395ff80f430c585288831426cbf35ea865041c581 else 0x183b35f9b0539e81f4111b016e0be3400ade4db6865236af71f146c836a22857e32af))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 4 then (if page < 2 then (if page < 1 then 0x25629cb69f83068bc8d9072bc4050b1a35d0dd4891e43b40607188909a4f0bf9c2444c05953151625709c98509605cbe0a51a26909211c24c594168360ce3c40a8a1214494818282a82689505e43871da21d64c2d90a705b else 0x42e20cb5a093ca580798e02be6c14505625828114a4d0262507ba4a220adc2e1ce5166106c9ac2662f49f9151488b8bc0ce15243c0690c5e85bc0d1f11be220b136c6ca7a94d0ae4a01a8e206536a635201fa3728b0f490e) else (if page < 3 then 0x4f6684c08cd3444b438123166174b41110046447c01966c1edad06d13a33c159900e89786f34b3aa5b87d03402813c341bc086398691891b65b0d98ab3041502d0ca1965749f01b35c8c89930012e358ff2f531434c271b8 else 0x625407eac250678594320044c140883c2f62b046116210500c781600c3f8ad0f94b42f08011d048124020010241041d0523e823d5180e016030250320e62282804c0103745c8612a62107706330e5602c0570068108b952)) else (if page < 6 then (if page < 5 then 0x10c308fe89f0001d9011fc3740807790414c1981800f40a584428e43de0ccfb1c53987b0cc8531ae55ca413408c9e4981472340a8491373ba59cab07a25cc31138fb2f26005a825564d3c6409643c47c4387f4b042c1314c else 0x1f80fc212fe18e3fc1f2c41981b80e86958c639b9b6015a024408640383c87410d570409a71a632e7507124c34e238b983b12a180f00995e61457fa3a17c8ec580a35dcb440f8e72d43d8222763ee1e4c31f93241e12d98c) else (if page < 7 then 0x5201d5ba1270de1f8d51ab1a8aa8ba8402aa0f4510d01da0e06c2983ea8644d89048c2d8f693820c2d00509c56084c1704820a660ba0da08a01c0290905e1dc1cb553d08e46202126c08cdf2cd5ac904da09e020964910c9 else (if page < 8 then 0x4005c0ff92f18224c758351501647508d6f611d9a055c20200d4ac54023154e1fb4406c49d8ba3cc2c83e97d1b83d0148c63927c898a38550355790e5130544e08e14b8508b499458609cc5a8141c1adb81e227a4e947114 else 0x20b1e00dd1e31a1d2a005523003c1c45d82c53217cbd188542aedabb5315ed8c5c23dc56affaf171))))
  (v >>> (11*(i%64))) &&& 2047
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x5f9796c8f4570dd645ae868147e0a04a8d43fd3164d9d056102a51a7740c72901430e3628f763136536135d56b230552c02e078ec0449f1bcdf3d5834c0d8164d635da15b8cf658eb654e130cb33813b else 0x411ba7861d2b914519426493a6f8a734e1d848b96ed762b21d7184a5d09d04d321216c3221d3315a838082d869000917d8c5310747c092490dc558d1278810acd007cd53899c7c91f65d4926d7d379b4) else (if page < 3 then 0x87553188e6845e433605875a6435a22dde208d5181c4c5bcf22521516df70f9330705f541b1040724f1842ada06a40a561d321d0856c6e7e919875a83695e7d0f1874d20b0524153f4b4ca1fa1d5b5ee else (if page < 4 then 0x5e8ea3f57f440a13a0b11b54a875de1e56a04a1b4d4c96be1d7e5f585d695309a7512c0b5617407814ca5339df25d98195ad48c86759b72089906db02a85c2f17723c90601095eddc7a98d8753e7ee1d else 0x1848d70c2a795c2085a44618b8752018c897651d7f1132e8730fc098761d6f017038192e1818761d41a1d390180e51b8761d304f0181c0874312d06b168405a0584080f650ef0e1a366d34035660d8e5))) else (if page < 7 then (if page < 6 then 0xa61d7801d3ce0d43c5d8761d6d5995761d801fe158a20f4961f54b734b545a1d05a1d874514b87a1dc3723822874e9874c6489156cc0b32cc0748fe87401875008761d875214721d8761d875ce874ee else 0x875898749c8753710c808761d11d852561d798768748b874646e1b97b61d57d648741a0d0bb2fa1d8761d8761d8761d4959a58e1d875cc875432c8a83b57211940724832620c31d45080660ec932f50e) else (if page < 8 then 0x7f4854f5387a0445103c51d296acdb875da1521d4ae1d695268744e1058f875e31ec30875c43e9598761d45e1d8742f8761d8740428d628761d8761d87468875278761d76e1d01a1d4a049874287461d else (if page < 9 then 0x8761d8121954954639d88761d8761d8748a876140e85e874428761d1c61d4461d8761d87427875e787507874078761d6aa1d1fc358761d67a1d8761d875c78761d8721d1f21d8761d4bcc2875397adff else 0x8761d8761d2fe1d47a1d875488761d8761d8761d8761d8761d8761d8761d8761d8761d8761d00e1d874a6875cf504e7609038761d8761d8761d8744b8761d1c1608746c8761d875a78761d8761d61845)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x80a1d8761d82a1d875671aa1d8761d8750b8759f8761d8761d875b6875d78761d8761d3661d82e1d8761d875e98744d83dac8761d8761d8761d875bf875c18761d19c758761d8761d8761d3ee1d72216 else 0x5557c8761d8761d8761d8761d2105755dd58761d8754f8761d8761d874338761d8761d8761d8761d8761d8761d8761d8761d875878761d8761d53a1d8761d6221d8761d8761d875737b17872cfc8761d) else (if page < 13 then 0x8761d8761d8761d8761d874af875f18761d8761d8761d8761d87425874f98761d8761d8761d874f88761d8761d876188761d8761d0921d8761d8761d8761d875128761d8761d8761d3da1d8761d09888 else (if page < 14 then 0x8761d8761d7ce1d8761d8761d0c9bd5c61d875c58761d874508761d8761d8761d13c0281a1d875708761d8761d874ad8761d8261d6421d8221d8761d429658761d2921d8761d8761d874058761d8761d else 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d))) else (if page < 18 then (if page < 16 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else (if page < 17 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d)) else (if page < 19 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else (if page < 20 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d))))) else (if page < 31 then (if page < 26 then (if page < 23 then (if page < 22 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d) else (if page < 24 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else (if page < 25 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d80e1d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d875ef8761d8761d8761d8761d8761d8761d8761d8761d else 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d))) else (if page < 28 then (if page < 27 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d) else (if page < 29 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else (if page < 30 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d876018761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d)))) else (if page < 36 then (if page < 33 then (if page < 32 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d) else (if page < 34 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else (if page < 35 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d))) else (if page < 39 then (if page < 37 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else (if page < 38 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d)) else (if page < 40 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else (if page < 41 then 0x8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d else 0x21d8761d8761d8761d8761d8761d8761d8761d8761d8761d8761d))))))
  (v >>> (10*(i%64))) &&& 1023
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x408184082021a1030810404384082021008d08104042019c20410108067080840320118202100c80470810404201dc202100e80460808403a0118202100e80670810404201fc202100f80460808403e0118202100f8066321118203901080663009801c008003201600a00223009802c008003201600a00223009802c00e003201600a00223009802c00e004001900b00223009802c00e004001900a0022c80e40420199902c806402b3202100c8056c8084032015b203900c805e6403201700acb815c06e0179701b805c00f5c06e017003cb80dc032017ae03700c805e5c032017003d700c805c00fb806402e0079904a806402b2a05500a8016540aa01900aca806402a005aa01900a8016a8074032015e806402a005d1048814402342091010804620050018008002200e006002220090018008002200e00600222009002800c002200e00600222009002800c00400110060022440a2021008c8814402200d91010804401b22051008803e44042011007c201100780364411e011007c7813c05e00f8f017803c00f3c05e00f003c780bc02200f9e02f008803e3c02200f003cf008803c00f7804401e007,0xd630d340d050cd70ca80c7a0c4c0c1e0bf00bc20b940b660b380b0a0adc0aae0a980a6a0a0609a2093e08da08760848081907ea07bc078e075f0730070106d306a406760647061905ec05bd058e055f0530050204d404a80479044a03e60382031e02ba028b025c022d01fe01cf01a201730144011500e700b8008a005b002d0000) else (0x3f810407e01fbf02080fc05ffc08203f017ff02080fc06f0407e037017ff02080fc0770407e03b017c101f80ec06f820b902080e6e40f203900cdc81e4072029f20390148066e408203900cc101c80a4033e407203700cdc80e406e029f203901b80a7901b80a40330407203700cc101c80dc05337094cdc2333605b00f8070037019009802d3605b01d8070037019009802d3605b01d807c03801b809802ddc06e02700bf701f80dc02fcc076037019cbc2532f088ff03780fc05f2e03700f806002f015009801d2e05700f806002f015009801d2e05701b807c03001780a804d2e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801d5e06f01f80bebc07e02f007ef01f80bc01fbc05e027007ef01f80bc04ff80bc05600fde02f015809e52119948446e4152039014f903480e40532803400e006002901300900112805400e006002901300900112805401a007003001480980492805401a006002901300900112805401a007003001480900115206901c80a6a414e029013d380dc04e007ce02f013801e9c052027003e7014809c00f4e037014809f7014809c00f780a404e007dc05e029013e08284082021,0xdee0dc00d910d630d350d070cd90cab0c7d0c4e0c1f0bf00bc20b930b650b370b080ada0aad0a7f0a510a3b0a2509c1095d08f908cb089d086f08590843081507b1074d06e90685062105bd058e055f0531050304d504a8047a0464044e041f03f1038d032902c5026101fd01ce019f01700142011300e500b60089005c002f0000)) else (if page < 3 then (0xa603300d805c028013408800ca584572c0d604f025eb02781340976c09e04d025d2428349094d2423349088f90348164093c40d2051024d200d0058028012408c044004520190058028012408c044004520190068028012408c04400452019006802c012408c04400452019006802c014009204600452019006802c01400920440046481a40a2049c902c814409392059024811f48144092047d204902381168e117c7027811c00f9c09e047003d7027811c00f8e049023801eb812408e007c7027812408f3c092047003d7027812408f640aa049022d1026812408b8a0550228016a813408a005ca0550268117140aa049022d5024811400b940aa049022e281340920459a0490228016a8134092045a084de8212fa084a682119a084468008002080f80780380180082800c002080f80780380180082800c0040010407c03c01c00c2800c00400104078038018008304102041010e08204082039c102080e40438204101e80870410204101fe0810407e021c102080fc073820bf02080fefc0fe03f017df81fc07e037bf01f80dc05ffc07e037017df81fc08203f,0xce00c7c0c660c370c090bdb0bc50baf0b990b830b550b270ac30a5f09fb0997093308cf08a008710842081407e607d007a107730745071606e806b9068b065d062f060105d205a405760547051904eb04bc048e0460044a0434041e040803f2038e032a02c602620233020401d501a601770148011900ea00bb008c005d002f0000) else (if page < 4 then (0x2a80d403a01700b00550220053a81740aa015ba0550228057a81740aa045d502c815408bd40b2055022d5029811402bcc0b6055029e881c40a2011d10308144023a20710308147881840a2011d10288124023a2071028812788144092011c20510248047881840a2049d10288134023c40a204d008e10288134023c40c2051026d10268124023c40a204d024e10288134093a205102780478814409e011c20510278047881840a204fa204f02480478814409e049c20510278127440a204f026d10278134023c40a204f026e1028813c09b4409e04d024d3c29b4f0a4d3c2834f094d3c223c40de051027d3819c06e02f014009e04a02353819c05e028013c09404600753819c06e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e0460076f02f813c01f9e06f027811f7817c09e047de05f027812e7812c08e00fde04f025811ef813c096047be051027812e9a149a685069a137a684be9a129a68447081740a204da603300d8050026812808800ca603300d805c028013409400c,0xc320bce0ba00b720b440b150ae70ab90a8b0a5c0a2d09fe09d009a109720944091608e808b9088b085d082f080107d307a507760748071a06ec06be069006620633060505d705a9057b0565054f05390523050d04df047b041703b3034f02eb02bd028e02600232020401d601a8017a0164014e01380122010c00f600c800640000) else (0x1c206102f8087841be06102fef81fc0be04fdf03f817c0afbe05f02b813ef815c09e01ffe05f02b813ef816c0ae04ffe06102f807f7c0c205f027ff030817c09f840be05700fff030817c0af840be057027ff030817c0b7840be05b027e102f816c0af5c06e01f00ba05a02a0130039ba07d02e8137e817409a01ddd03e81740abf40ba055026fd030817409bf40c205d02ae102e815409b840ba05b026ec8164092019d903c8164093e40b204900cec81e40c2059f206102c8067640c2059024e102c8124033e40c2059024f902c8154033640aa04900cf902c8154093840b205500cf903081640ab840b2055024f902c815c033640ae04900cf902c815c093e40c205902be102c815c093640ae05500cf902c815c0ab640ae055024e102c815c0ab570a6d5c25357088ff03b817c0af5606b01780b0057029011802d5606b01d80b0057029011802d5606b01d80bc05802b811802ddc0ae04700bf702f815c02fdc0be057023eb815c0a6017ae053023805eaa111aa03500b805802a8148088014aa03500e805802a8148088014,0xc710c420c130be40bb50b860b580b2a0afc0ace0a9f0a710a430a1509e709b9098b095d08f908ca089c086d083f081107e307b507870758072906fb06cc069e066f0641061305e505b70589055b052d04ff04d104a304750447041903eb03bd038f0361034b0335031f02f1028d022901c501970169013b010c00de00c800640000)))) else (if page < 7 then (if page < 6 then (0x2e214fb88536e2149b88506e2137b884bee2129b88466e2111b802000e206e03601a00a0030b803c010007103701b00d0030b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103601a00a0030f10388144063e207103480c7c40e2069028f882040e2069f103881b40d3e20710378147c40e206f034c081c40de069fe06f02780bfbc0e206f017f781c40de04fe206f02780bfbc0fe071037ff03881bc05ffc0e206f027ff03881bc0cfc40de06b027f883a40e2069e90348124053d20790348127c81a4092029e903881a4093c40d2049014f481e40e2069f207103480a7c81c40d2049e206903280a7881a40ce029f2071034819ec2157b08556c214fb08536c2149b08506c212fb084a6c2119b08446c008003081780b80580280082c00e004001840bc05c02c0142c00e003081780b80580280082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b8058028008384102061010f081840a2021e10308164043c206102e8087081740b2021,0xc1e0c080bf20bdc0bc60bb00b9a0b840b6e0b580af40a900a2c09c809640935090608d708a80879084a081b07ec07be078f07600732070306d506a70679064b061c05ed05be059005610533050404d604a8047a044c041e040803f203dc03c603b0039a0384036e0358034202de027a021601b2014e00ea00bb008c005d002e0000) else (0xbf8506fe129bf8446fc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fbfc0fe06f02fff037817c07ffe07f03b80fffc0fe07702fff03b81bc07ffc0ee06f02fff81fc0f606ffe07b03780fff81ec0de05ffe07b03b817ff81ec0ee06fbe85e6fa171be8586fa14dbe8506fa129be8466fa111be03f010007d03d01d00d803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cbd03e80fc07b03901a80b403afe07d03d80eff81f40f605bfe07d03d81aef2171bc8586f2149bc8506f2129bc8466f2111bc02000f207603a01a00b0038bc03e010007903b01d00d0058bc03e010007903b01d00d0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f207502c80e7c81dc0ea069bb03d80fc07803b81c80cc056f703f81dc06fee07f03b815ff81dc0ae037fe07703380dfb81cc0ae037fe07703980dfdc0f207701bf903b815c06fee07f03c81dff81e40ee037fe07903b815ff81e40ee073fa0750328157e81e40ea065fa0750398157e81e40ea073b88586e2157,0xc300c1a0c040bee0b8a0b260af70ac90a9a0a6b0a3d0a0f09e009b2098409560928091208fc08e608d008ba08a4088e0878081407b0074c06e806ba068c065e06480632061c060605f005da05c4056004fc0498043403d003a20374031002e102b202840256022801fa01cb019d016e0140011200e400b60088005a002c00160000)) else (if page < 8 then (0x5b826412e017d705b826412f32097043805f5c132097043db826412e0879f04c825c02fae09f04c825edc13e09904bcf826412e087d504e825410baa09904a80566412a08500aea826412a0859d04c825410bc20d10508247401600a00488238118088b0050024411c08c0440043401600910470230110010d0058028012208e0460043401600a00488230110010d10508244023a209104480474412208d008c88234112011d1048823c0234209104780464411e089008e8824411e0899104782340239e0af047803f3c15e09f047e782bc11e087af04f823c10f9e091047803ebc12208f007e782bc12208fcf04f824411f5e09f048823e4411e087007e7824411e087af048823c10f3e091047821e020810388106020810388186040e2061020c081e40c20418103c81c4083020790388186040fa061020c081f40e20418103e81c40c30207d03c8106040fa079030c081fc0c20418103f81c40830207f0388186040fe079020c081fc0f20618103f81e40e30207f03e8106040fe07d030c081fc0fa079bf85c6fe161,0xc530c240bf50bc60b970b680b390b0a0adb0aac0a7d0a4e0a1f09f009c10992093c08e60890083a07e407b507860757072806f906ca069b066c063d060e05df05b005810552052304f404c5049604670438040903da03aa037a034b031c02ed02be028f02600231020201d301a401750146011700e800b9008a005b002c00160000) else (if page < 9 then (0xc105c82dc133820b905b82a6f81700b7059029812c036f605f02e016e0b205300dbd817c0b805b829812c036f605f02dc1640a604b00dadc14e09701bdf82dc12e037be05802bc1540a604700bbb817c0b005782a814c02eee05802bc1540a604700bbb817c0b005782a811c02eef05f82bc11fde0af053823fbc17e0af053f782bc15608faf055829c11ff20e905c82a7a01700b00548298148088b805802a414c0a404400a3a01700b00548298148028e805802a414c0a404400a3a01700b00548290110028e905c82a4053d20b90548227a41520a5014f482a414e029e905c82a414f520a705280a6fc16e0af053dc82dc1520a7b7057829c04f6e0a9053809f9c16e0a9053db82a414e087af054829c04f5e0a9053821edc15e0a9053c041c20c1050f08304142091c10508264043c20c1050826784142099048e08284132091e1060828413bc20a104e82470414209d048e0828413a099a104e8264123c20c1050827f8414209f048e0828413e091c1050827c1334209f04c8247601700a004c8258128088d8050026412c0940440063601700a004c8258110018d805c028013209404400636414209904ad0826412e095d704b821c02f6e097043805f5c16e097043eb826412e017,0xe580e290dfa0da40d4e0cf80ca20c730c440bee0b980b420aec0abd0a8e0a5f0a300a0109d2097c092608d0087a082407f507c6079707680739070a06db06ac067d064e061f05f005c1059205630533050404d504a604770448041903ea03bb038c035d032e02ff02d002a10272021c01c60170011a00eb00bc008d005e002f0000) else (0xd906b832418fce0cf063821f5c19e0c7023eb833c18e087c9063821c08fce0c9063821f5c1920c7023eb832418e087e706b832418f9e0c9063811f3c1920c7043eb833c1920c7d5066831408baa0cd0628217941aa0cd062e4831410a045d5064831408baa0c90628217941aa0c9062e6832418a045cd064831410bca0cd06483175419a0c9062c001820be05e02e01600a080030417c0bc05c02c00810006082f81780b00500102000c105e02e01600a00204041820b9020e082e41420418083041720a1c105e82e4083820bd05c8286020c105f81070417e0b9020e082fc1720a1c005f82e816c0ae04f00fbfc17e0af01fff82fc15e09fff05f82dc13ffe0bf05b82bffc1820bf04fe082fc15e03fff06082fc15f820bf05b80fffc1820bf05be082fc16e09fc105f82dc15f820bf05d80ff0417e0bb05bfc03001720b605a0260071f00b905b02d015009801c7c82e4132039f905c82a4133f20c105c80e70417209901cfc8304172099c105c82a4073f20c105c82a7041720a904cfc82e416e099b905b82a4073720b70548267041720b701cfc83041720b7,0xcd80ca90c7a0c4b0c1c0bed0bbe0b8f0b600b310b020ad30aa40a750a460a1709e809b9098a095b092c08fd08ce089f084807f1079a0743071306e406b406850656062605f705c805720543051404e504b604870458042903fa03cb039c036d033e030f02b902630234020501d601a701780149011a00eb00bc008d005e002f0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x7a03701b00d50690310129e80d806a834818809402a7a03701aa0d206202500a9e80dc06c035418809402a6a831412a055f506a831412bea0dd06a8257741aa0c504aea834c18a095f506a834c18bba0d50698257801a20ce0660320120050f10708344123e20d10648147c41a20c9048f08344192051e10688324123e20e10688327c41a20cd048f0834419a091f1070834419ba20cd0648247c41a20cd064f0834419a0c9f1068833c123c20d10678247c41a20cf064f0834419e0c9d10678334123e20d10678337841a20cf066e8833c19a0c9f1077834419fdc0de068033c1940c602777037819e0ca063023809dde0df067823fbc19e0c7047f7837c19e0c7df067832c11fde0df067832f3c1960c7047f6034019a0ca0620230099d80dc068033419408c02676037019a0ca0620230099d80dc068033418808c0266e833418a04ddd068833418bda0dd066832f6c19e0cb025ed833419604beb0678334197b60cf066832fe41d20d9064f403601a00c90630310111b00d006483181880880247403401920c60620220091d00d806483181880880247403601a00c90630220091d00d80680324188088024748364192049e90688324093d20d90648317a41a20c9062f483441920c7,0xe570e010dab0d550cff0cd00ca10c720c430c140be50bb60b600b310b020ad30aa40a750a460a1709e809b9098a095b092c08fd08ce089f08700841081207e307b40785072f06d906aa067b064c061d05ee05bf0569051304bd04670438040903da03ab037c034d031e02ef0299024301ed0197014100eb00bc008d005e002f0000) else (0xff070837c13fc20df067817f841be0cf04fff83841be0cfe106f835c0bfc20df06b827ffc1c20df06bf0837c1ae0cfff070837c1b7c20df06d835ff01c00dd06d035019805ce006e83681a80cc04e0173f01c00dd06a033013805cfd06e83540bbfa0dd06a8337f41c20dd02efe83841ba09de106e833413bfa0e106e8337841ba0d502ef083741aa09dfd07083741abc20dd06a8337f41ba0db06af083741b605dfd07083741b7c20dd06d8337841ba0db06afc03801b20d606a02600b1f00d906b035019009802c7c8364132059f906c8324133c20d904c8167e41c20d902cfc83841b2099e106c83240b3c20d90648267e41c20d9064ec8354132059f906c8354133b20d50648267841b20d502cf083641aa099f907083641abc20d906a8327641ae0c904cfc83641ae0c9e106c835c133f20e106c835f841b20d7064ec835c1aa059d906b8354133b20d706a8327841b20d706aff83dc1be0d7e106f83641afbc0d806b834818c09602b7b03601ae0d206302580adec0de06c035c18c09602b6f835c18e097d7069831c12fbe0d7069825f7c1b20d702bf083741b20d5,0xcf80cc90c9a0c6b0c3c0c0d0bde0baf0b800b510b220acc0a760a2009f109c2099309640935090608d708a80879084a081b07ec07bd078e075f070906b306840655062605f705c80599056a053b050c04dd04ae047f0450042103f203c3039403650336030702d802a9027a024b021c01ed0197014100eb00bc008d005e002f0000)) else (if page < 13 then (0x8003c41d80e806802c00e10107883440e3e20e906881c6020f107481c6020f107681c7c41da0e9038f883bc1d2071f107783b41d3de0cf05781bffc1de0cf037ff83bc1ce06fff07783ac15fe20ef06782bffc1e20ef057ff83c41de0cff1077839c15fe20ef073833ffc1e20ef073f883bc1d60aff107783ac19ffe0f107783afe01e00e90730390190068f807483981c80c805401a3e41d20a9034fc83a4192069f90748324153e20e906481a7c41d20c9054fc83c41d20a9f907883a4193d20e506482a7e41d20e5054f883a41ca0a9f10748394193f20f10748397a41ce0c9054fc83a41ce0a9f9074839c193e20e907382a7c41d20e7064fc83c41d20e78003841bc0dc06c03401410007083781b80d80680182000e106f03701b00a00304001c20de06e03401400608003841bc0d806802800c10007083701b00d00500183841a20a1030c041c20d1030f083641420618083841b2061e106c8344143c20dd0508186020e106e8187841ba0d1030f083741b2061e106f83440c3c20df06e8187fc1be0d702fef835c19e05fff06f835c19ffe0df06d833ffc1be0db06bff83841be05f,0xd2c0cd50ca50c760c460c160be70bb80b890b5a0b2b0afc0acd0a9e0a6f0a400a1109e209b309840955092608d0087a084b081c07ed07be078f07600731070206d306a406750646061705e805b9058a055b052c04d5047e042703d00379032202f302c3029402640235020601d601a701780149011a00eb00bc008d005e002f0000) else (if page < 14 then (0x3fc1ee0df03fff83dc1de0dfff07d83bc17ffe0fb077837ffc1f60f706fc001fa0fa07a03b01b80bc8003f41f40f407602f00f90007e83e81d80dc05e01f2000fd07a03b01b80bc03e7e83d417a07dfd07a83740fbfa0f50768377f41f60f506eff83ec1b607bfd07d83cc177fe0fd07d81effc1fa0fb075ff83f41f60f38003e41ec0f407403600f10007c83d81e80e805c01e2000f907b03d01b00b803c7c83d81e80e806c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c7c83a41b2079f90748364173f20f50748366020f907a82e7e41ee0d905cfc83dc1d20d9f907b83d40f3f20f707a8367dc1ce0d705bff83dc1ae0b7f7079835c16ffe0f707982dffc1ee0f306bfc83dc16e077f907b835c0eff20f706b82dfe41ee0e705bfc83dc1ce0d7ff07c83dc0effe0f907b82dffc1f20f706bff83e41ee0e7f907b83cc0eff20f707982dffc1f20f7079fc03d41e40e406a02d00e9fa0f506a81d7f41ea0e506afc83d41aa075f907a83941abfa0f907a81d7f41f20f506afe83e41ea0e5fd07a83cc1abf20f50798357f41f20f5079c001e20ee07603a01a00b08003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee0760340160070,0xe160de70db80d890d5a0d2b0cd40c7d0c260bcf0ba00b710b420b130ae40ab50a860a570a2809d1097a092308cd0876081f07f007c1079207620733070406d506a606770648061905ea05bb058c055d052e04ff04d004a104720443041403e503b603870331030202d302a402750246021701e801b9018a015b010400ad00570000) else (0x1d102873c19dcd066734099c9064724091c706371c08dc5062704181bf01f6e4171b901c6dc16db505a6d4069b30596cc065af0576a4151a901469c14da7013684141a10106641319900c65c02d9504a6441219100863c01d890446240110007f83f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006e036c1b40d906b83501a60d0066032c1940c806383110107083041030107883841830107c83841030107c83841830107c83c41830107c83c41c30107e83841030107e83841830107e83c41830107e83c41c30107e83e41830107e83e41c30107e83e41e30107f83841830107f83c41830107f83e41830107f83e41c30107f83e41e30107f83f41830107f83f41c30107f83f41e30107f83f41f30007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0ef06f81fffc1de0df05fff83dc17e07f,0xaed0ad70ac10aab0a950a7f0a690a530a3d0a270a1109fb09e509cf09b909a3098d09770961094b0935091f090908f308dd08c708b1089b0885086f08590843082d08170801060905d905a905790549051904e904b904890459042903f903c9039903690339030902d902a902790249021901e90192013b00e4008d005e002f0000)))) else (if page < 18 then (if page < 16 then (0x77830412206f0208047a41820910348104023c20c10488184082011df06082440be041008ee830412205d02080476418209102c81040239e0c1048813c082011cd060824409a041008e5830412204b02080472418209102481040238e0c1048811c082011c5060824408a041008f882fc12207101f8047c417209103880e4023c20b90488184072011c105b8244082037008e082bc1220410178047e415209103c80a4023e20a904881c4052011ef05482440de029008f082a412206101480472415209102480a4023820a90488104052011bf054824407e029008d782a412202f0148047c414e091038809c023820a7048810404e011ff04c82440fe019008f8826412207100c8047bc1320910378064023c20990488184032011c904c8244092019008e0826412204100c8046dc13209101b80640235e09904880bc032011a904c8244052019008f0825c12206100b80470412e091020805c0235209704880a402e011e104a82440c2015008e0825412204100a8047c418208f038810401f92099047812403200f804201008203fe07efe81f3f60fafd81ebf2078fb83dbea074f883c3de06ef483a3c20e0ef837bba05cec8363b2058eb835bae056ea8353a60d2,0xe130dca0d810d380cef0ca60c5d0c140bcb0b820b390af00aa70a5e0a1509cc0983093a08f108a8085f081607cd0784073b06f206a90660061705ce0585053c04f304aa0461041803cf0386033d02f402ab0262021901d001b901a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (if page < 17 then (0xf107082fc0e206101ffe83c415207d03880a7e41e20a903c81c4053ee0f105481dc0e2029f107082a40e2061014f8837c15207102f80a7c41960a9038812c053e20c905481c4092029d706482a40ae049014f8831c15207102380a7c418a0a90388114053fa0c105481f4082029f706082a40ee041014fa830415207502080a7c41820a90388104053de0c105481bc082029e106082a40c2041014ef830415205f02080a7341820a90268104053920c10548124082029f105f82a40e203f014f882dc15207101b80a7c41820a7038810404fe20cd05081c409a021f105482840e2029010f8838413207103080678419a0990308134033e20c904c81c4092019e106482640c204900cf0831c13206102380678418a0990308114033e20c104c81c4082019e106082640c204100ce883041320510208067241820990248104033920b704c812406e019c105b826408203700cdb82bc1320370178067c415209903880a4033920a904c8124052019c1054826408202900cf882a412a0710148057dc1e209103b81c4023fa0e104881f40c2011f907082440f2061008f883841220710308047a41c20910348184023e20d504881c40aa011f106782440e204f008f0833c1220610278047c419a0910388134023c20cd048818409a011f106582440e204b008f0832c1220610258047c41920910388124023c20c90488184092011e106382440c2047008f8831412207102280478418a0910308114023fa0c104881f4082011fb06082440f6041008fc83041220790208047dc18209103b8104023e20c104881c4082011,0x124011f711ae1165111c10d3108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x17007801e3802400f3802400f7004801e2809400b1402a0059402a005a803400b0e00785002f002f02377eee36dec4358ff02d00fc034fc05a01f0069f00b403c00d3c016807001a7002d00c0034d605a0158069a80b402a00d33816804e01a6602d0098034c805a0120069860b401a5a010c069800b402000d2d816803601a5a02b806802eb405400d0051680a301a5a00d00476809801a0062d0126034b404580d2d006800bf907883840f2071030fb83c41c20770388187c41c20cd038818409bf60e106581ec0c204bf107083240e2061024f8838418a0710308117fc1fa0c103f81f4083fe0f106081fc0e2041fd07883040fa071020fd83c418207b0388107e41e20c103c81c4083ee0f106081dc0e2041fd07483040fa069020fc83841820790308107c41c20c10388184083d20e106081a40c2041f106f83040e205f020f8837418207102e8107841aa0c10308154083be0d5060817c0aa041f106783040e204f020f883341820710268107c41960c1038812c083c20cb0608184096041f106483040e2049020f083241820610248107c418a0c10388114083f20f105f81e40e203f,0xd2d0d0e0ced0ccd0cae0c8d0c6c0c4c0c2d0c180c030bf30bdb0bc30bab0b7c0b4d0b1e0aef0ac00a910a620a330a0409d509b3099109620933090408d508b3089108620840081e07fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000))) else (if page < 19 then (0x3881b40cbc40da06bd604b015fb03580af781ac057bc0d604bf606f035e7023809fb819c04fdc0de067e7033db029812fe80f403bf408203d8203d00efd01e80ee080f4077ec07602bfc07602be2031008f102080c6080c4023c4062029c405201182031014f101880bf10178046080c405f880bc053da06dbd01ed880c768037680f7d006ed012ca00df404bb4063b405758037d015d6025ab015eb01780afb01780ae9404b94052025a404a005fc03e00ffc03e017fc04201fba01d00aed816eec0771a00d9a00d002cd0088036200d002c7013801e3805c00f3805c00f1c01e0079c01e007,0x732071106f006cf06ae068d066c064b062a060905e805d305b205910570054f052e050d04ec04cc04ab048a046904480428040703e603c603a503850370035b03460332031e030b02f702e402d102bd02a9029602830270025b023a021a020501e401c401a4018401640143012e0119010400e300c200a300820061004100200000) else (if page < 20 then (0x1da0a5a5046de8297b41636208dbd058f682aeac11b7a0abab052dd82bc157ca0a5042f282a414b520a5042ef827c11f7e09f047df827c12f3e097047ef828413f7e0a104fd0827c11fba0bd04eee827411bba09d04ade827412bba0a104eed02e813c09c049022b6c177b609fbb04fed8276ec13b3e09dcd04e82373411a085cd04882367412208d9104682171c14e087c704b821e9c12e087c7047821e9c11e08797047821f1c112087a7044821e5c112087c505282171412a085a504a821714112085a50448216541120858d04482170814409204502181090e085f6073019f703980cfd81dc0e7ec0ea073ee075039fd0368137881b409bf40e206d,0x7e907d407bf07aa07950780076b07560741072c071706f506d306b1068f066d064b0629060705e505c305a1057f055d053b051904f704ae04990484046f045a04450430040e03ec03ca03a8038603640342032002fe02dc02ba0298027602540232021001ee01cc01aa01880166011d010800e700c600a500840063004200210000) else (0x5801c008003081540a004d0100067fc1fa0fb04f027012408ab0038010006102f01540a00208003841b80d00648280132060be05802bc1540a603f81c40df7e07f037c10007f03b01b809e03e8003041780af05001fc07e037bc03e010007f03c81a00b003801bdc41fc08003f81e80dc05e01f4a41e008003881b00d00500184001c20db06c0340140060a403200f206802b814009e0490046b03380ec06e02f01600ae050027811802c00e8883580ec05e02c015c08c016a003000fe07d02080f80600208003c41d00e106682c00e1dc0da05f02c015e0a604f027012402e9402a00d00380148098011b80d0066832818804cf306982cfd41e60b3fb07a83cfdc1ea0f3fd0768337c41da0cdfd07883b7c41da0e5ed0758337c41da0ebfb075832fbc1d60cbfb07783afa41ce0a7e9073831fd41ca0a5f50728317d41d20e5ed0748397c81d40e60720308145d60e7fb06d832fec1be0dbdf06d832f7c1b60d3dd06d832ff417a09dfd06082f70417a09dfd05e82ef0417a0bbf10588247c41820b1c10588247c41620a9b10548247041620a9f105882bec415e091c105882bec415e0a9ec05e02c01540a4046768237b417b7a08d,0xdaf0d3e0ce80c840c200bbd0b4c0ae80a770a1309af095808e7085007ec0788073106b4065d061405f205d005ae058c056a05480526050404e204c0049e047c045a0438041603f403d203b0038e03450330030e02ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa0088003f002a00150000)))))) else (if page < 31 then (if page < 26 then (if page < 23 then (if page < 22 then (0x3c41d00d806a83341920880246c035c1820b804f82641100188003e41ec0e80648304132078ff07c830417c0bc0580280133920ab050024411c010a603300d805c02681240880118003f41c20d80668324140060ff070837c17409c049022be41e20ee074038419e070c605b829813208e044021fa01840b805782a41440920450220051a00cf05782441180880086483081520a20490228113d00d806783341920880428122000fd07d038419a0bc03e70830417c0bc05c02c00810007e83e81e80dc03e7f83f41f60e1050824812208ad606401e40b2019e006002000c205c02c014008203c01c00c00411007083441920300100044018008a0030010004101f00e00411804c018409204101c006402c00897045021006e017c6053025811c088043f883841400910460220021fe0f907a03c41d00b805b81e2000ff07c839c1b00c905c01e2900c8034015c0a00490220023841ba0d505d027812408afc072037014fc83d81e80f106c02e00f17c07e02000fa07a03a0173f41f609e04e024811407bbe03f010007d03d01b00aa03cee06f03741a00cf066831818a04ec205482881320920450226000e106f036019a0a00304001fe0e106c033c19a0a00307a83941a00c906302200916007002000c205c02b81540a004fec06e033c19a0c40460133b01b80cd065032411804cb882a012006802800a404c0200088023601a00c906302200e2069014d801c008003e81840aa0500248083241840a204902441140898802400a003001000440100058003c41dc0e806801c29a0c803401600a00490220023081520a20490244114089fd07c83d41d40e6061028a220c803401600a00490220023c81e20ef072030815e0a2ee05f02bc14c08e0175c41ac07602f01600ae04600b68028012208e0440043081440990490244114089a603a01b00c906302200d805c02a814009a0480067803a01c00d8067032418c0900440140091920c2051026412408a044ec035c1700a004c824410e0188003f41f40ec07082f00f805d9483200d00580280124088008,0x1792172f16cc1668160515bc155814f4149e144813f21375131f12c91266120f11b9116f110c10d010390fc80f710f000ec40e7b0e250dc20d5e0cfa0ca40c770c210bca0b740b100aa00a4a09f3098f093908c80872081c079e073b06ca0674061005c60562050c04b6045203fc03b3034f030602b0020b0181012b00c800640000) else (0x32f18df07174f061747c01c007f03881b00c205c02c014009e030c004802000da05002080e00400110047083701ae0cf0668280132060d006102a41440a004e82440211804c01600700370100064022007e506e03541a00cd0460132f413a04001a6b833c16e0a6047022010f7e07f02000fe07a037017806f2e05701b806e03001780a801d4008003041780b8058028010003c01c0064023820bf05a00d806802e8003fc1c20dc06783341400608003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01cc0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c80638311f00e806002d01600a905202601100380147c03c010007903a01c40d806802c0140070030e5813c09bfa0d5050027412808cf006601f40db1804c01600ae0380100064022007e805c02a411a0880145e01f008003e81e40d005502480e2980cc03601700aa04d0248047e41e20c105e0280132040e806c035c19e0cd0648310091d00d706a83241880880438123a018e0b005482901100870147c83a019e0cd06483081440990490228091f20e106e03401920c10500183b81da0af053023805dfe0f907083701b00d00678183e41e20e106682a40e1d00af05482901100870145c01e008003e81c40d00500187783b01a00cf066831011e08c0265801c008003081700a00490208067c41920a00488230110010b803c010007103601a0092030008d0018008002080f0070019008eb0344ff83841b80d806802800c1f20d805b82801320880438062000f1074034017a070ff07c83841b80d70500183e41e20e106e036014009103050018008002080f807803000cf402e016e0af05482900510007783841b00d0067831c140060d0058028012208c04380428008002080f807803001480800337c07c83d41aa08003e81b00b803cff07b83a81c80d7061028ac00e004001f40c20550280080033e20dc06a833419208c0267083541780a004e82165206c01e00c00540240065340d803c01800a804800ca603300b80500268128089f20f106082f01700a00205c02a414c08803c81c40d3d00b80548298110028,0x1862184a1832181a1790171316b0164d15dc158615571501149d143913a1135812f41109107f0fe80fc50f7c0f4d0edc0e930e220dbe0d680d050ca20c3f0bb50b520b090aa60a5d0a0709a3093308c2086c07fb0797077f072906c6067c062605c3055f05090498044203d10360030a0299024301fa01a3014c00f5009f00490000)) else (if page < 24 then (0x7683401400910440043f41f60f107483241840a204f027012408af207883a81d20c9061028b6016e0a004c8250110018bc03e010007f03c81a00c205701c7e83ec1cc0e4061028813c09c049022bf815c08003f81e40dc05e01b80c005e02900774035c1a00cf0648264110048d7068033c1920c404c82200917e07f02000fe0790370178082037ef07602f01600af052023c119fc0d6030817c09f0007e83bc1d80e607203701840bc05101f2000fd07d03b01aa0bc03e7b03d41e60de06b831812c0568003f41e80ec07003501980bc04e01f00b9d00d5068032418c0880244b815c06e01f00f406002f0077f83f41e80f105e027813809204501f3f81de0e506702b80ddc20df05a015809c034c105c81e40737703901a80cc064021008aba07203501980c804201152c0e406a0330190084022a281c80d406603201080452703901a80cc064021008a2a07203501980c80420115d415406a01d00b80560220055341b407a02f01700b60520254440d803c01800a804800cb881b007803001500900197104f017807c02000f805801d2904e017007802000e80500194d043011804c016007002000f11043011804c016007002000f4f043011804c016007002000f49043011804c016007002000f41043011804c016007002000f2f043011804c016007002000f37043011804c016007002000f29043011804c016007002000f19043011804c016007002000f71043011804c016007002000f570420110048014006002000b4d0420110048014006002000b110420110048014006002000b410420110048014006002000b190420110048014006002000b610420110048014006002000b748b4e0a204f008803d740b4e0a20115540450210014004aa808a043002800d980c6e0ba01d63830782d00698d8c1a0b401a68a3308308085a20cbe0c20216ee36283680b5b6c1b405adb46b3d6468bcc0639,0x15bf157614ec1496144013cf135212bb125811f51184112110e5105a10030fa00f150ebf0e5b0dde0d950d4c0d1d0cc60c6f0c180bc10b6a0b130aaf0a4b09f4099d093908d50871080d07a9074506e1067d061905b5055104ed0489042503c1035d02f902950249021701d8019901670135010300d1009f006d0048003000180000) else (if page < 25 then (0x6002b810006e02080f8070030017809804000eb0038010006102e016009e020d005e82801220880086c03501a00cc064830811e088043815409a0488003841b00d005001fc0c005f027fc83c81e20ea0748308145ae0d505c02dc13209404400635c19e0a604b0244110087ff07e83e41e80ec05e027813809204501f3f41f20f10740340160070d5064829013208c0440217a01ae0d5068032411008702463c09e02fd706482e0132094044021c0314e06701b80bc04f026811801d4c0a0033018008002e014009a04402080e0041c00c004001e40c2057028013c08203c01c00c00416007002000c205e02c0134041f00e004001e40e806803081540a004d01c0082000ff07d03d81bc07e02080fc05fec0de06b832413208702b7f03e01cc0de06c035c18c0b604b01d80adc00c004001840bc05c02c010407c0380105e01f008003c81d00d006102a80e2520c004001040780380180083fc1fa0f1068033c160070ff07e83c41a00b005781c33c1920a604b0244110087ee05f02dc15e09104380baf00f804001e40d006102b80e006fd00d806783241220880438122c00e004001e40c2057028013c0416007002000f206102a814009a020fd07883041700b005001033c1920c205802881400920488228110010fd07a03a01ca0c40526c03541840a2050027c132092048823c114018ff07e83ec1e20ef0720308145ef07802b809f7e08003f81f20f4074036010007f0370178082037ff07e83ec1cc0e4061028ba01b00d0064828012208804381200210007883b01d00c904881c2000ff07c83a01b00b704c81e2800c0030810407c03c01c00c3fc1f20f707503901840a2bf03f810007f03b017809e037017f003741a80cc04f82700b9bc0be050027c132091043eb83241820b70500264110018f607703a01ce0c605362029012808c0440217fc1e40f107783901840a28003fc1e20ec07382c0152070d706482e016e0a004c8220031b00c105b82801320880438063d41a80cc0628308108055026f4c0ae055ff05802bc1540a604700bbfc1b00d7069031812c056ff07e83d01d80dc05e01f35c1920a004c825011008700c77c1fe0d79702b807c03d01800bc04c00e,0x19171880181c17d3173c16cb1675161215bc153214dc148614231400139d133912a111fd119911021091103b0fb10f270eb60e520dfc0da60d500cfa0c890c260bb50b440aee0a640a1b0984092108f1084c07f60779072206be065a06040593053d04e70484043b03f2039c033802d50272020f01ec0196014000ea008700640000) else (0xb803c010007103701a00a1c0c0e406a0330193fc1f20f107403601ae0b803c4001fa0f4076036c17807c8003041780b805802640c2021008c40120050010004401c008b003800fa06102f01600a00209702fc15c06e01b80c005e0290077982f81700b7053025806d0007083781b00d00108064023380700240060021f80ec07003501a00cd062027011805c0267f83c41820bc05c02dc160040b805b82c015e0a90520220051920c505a013408a0349c04881c009003800c0043c419a0a00488220021de0d6067031c18408602b813fa01b00cd06483081440a00490244114048008714192085f906c03541840b705102801320920450220031d00d506683241320910440123e41e20e807082801220880380043c81e20ed07303081452e05701fc0ce03e01800bc05200eff07c83c41d00d005781c2fc0fe04001fc0dc05e02b810406faa0d006683241840a4051026412408f0460228110048be03f010007d03a0170078025d806803081700b0051028013209204882280300109402a00d003d01c00a4011fe0da05f82dc13c09c049022bc41c20c205102641240910460228021e20d5066832411807d0308177f41e20e80708340160070ff07883a01c20d006781c3b41aa0c904c822010be20e806c033c1920880438122f20d603b01780b0057023005be01e20cc04e02440e004801c0060021aa0c105b82801320880438063fc1e20ec068033c1820b00387f837c1ae0ba04f027012408aa603300fa061027813408800cbc03e010007903a01a00ae038d706482dc14c08e044021ffc1e20ec07083401600af0384a015006802280e0060029002ff02d015c04101f80d3f816804101f80d005fcc0b605702a014e0a2014d3019806c02e013c09a0440067f83b81600af055029808203f01bd0419806c02e014009a0440066d030417e0b704f027012408ae806803341920c60440214091fe0da06082fc1380920456d030417e0af04e0248115ec0d705f02e016e0a604c80dba01aa0d0066832413208802474035c1a00c904c822010e048e806c03341920c205802881240910450220090010f806002000f2074034016008203c01c00c00419c0b4057023c06800f,0x18fc18a51866180317ac173b16e41680160f15b915551519148f142c13c91380132a12e1127e11e711c4112d10ca105a10110fa00f4a0ed90e280dc40d200cc90c660be90b860b300ada0a910a2e09ca094d08ea0887082407c0075c070606a3063f05f605ad055704f30483041f03bc0359030302ad024a01e7018400e000490000)))) else (if page < 28 then (if page < 27 then (0xe106782bc1400910460043fc1fa0f907b03a01b00d503c520190068030815c0a0049004001e5c0ae038813c07c03001780a8023b00a004c825811004101c80a74015e0a00488230110087f906482dc140099044021c0316004001fc0c205c02b81540a0020f906c0304132096048822003110030814009e04101800bc02200c00457f05a00d2aa052019008a03401600a004f0268124014008fc07c02000fa07903b01d00d806802e0160079d00e106483101320910440123e41e20d00648310132088024554045012405200a004c4012005002480c0040011002d3019807d036016c0a004f0268032000ff07e83c41d00d006782c2000fd07883b81d00d00584d816c07f02b80f80700370130066f814c07e03300fc074036017009c04401e00378030012008003881a00a004101c00c00400110047f83d81e20e106782f80fd0007e83e41c20d505581f2000ff07d03e41c20d705f01fb8012007d03c81840b005002680c00400110045540a4032011406802c014009e04d0248044014008b003800fa07903081600a004d0105801c008003e81840b005002680839816c0b4057029c10c034c40588250110085b605401d807c03801b80c00520260120058011c20cd058028012208800855409402a011406801c00bc05200a0044001e20ec070833c15e0708003e41820b705802bc140040ff07c83041700b0050027c0810006082f81700b00308084023c0c0e4071037819009f0007c83c41d80c904881c2f80fc04001f40e806c02d80f2000e106f03541a00a0030554088024011405002780c00400110050023841920b0050024411c08c0445c02c01520a4047821c0515c0a803f81b807003701800bc0540290120022000f1076039c1a00b00384bc1800a8040010407c03801800a404c008aa808a0148064014009f907903a81d20c2054828aaa02a414e08a017809c015e40f107503a41840a90516802c012208c04400bc01e007ef05b029c14408f043009b541920a4046022010a015b0038010007d030815c0aa050027ff83f41ec0ee06f02f80fd820be05b82ac132040010f7037819e0cd063023809d7007801f40e20680308140061fe0fd06082f01700af0206c03141700a004c8214031b80cf066831015604c,0x19a8195218ef187e180d17aa175416f11680161d159f157a14e0144913e61383133712d3126211fe11a71136109f0ffb0fa50f4e0eea0e530dac0d3b0cca0c740c380ba10b4b0acb0a740a1009ad094908fd08a6084207eb075e06fb06a5060e05b7052c04e0048a043103db0378032202cc025b020501af015900f5009f00490000) else (0x4001c20d806782800fa05d02ad801c0080030816c0b00500107083341600a00488238111aa0b8050026412c08800c7e83e81e80d506682f00f9fe0fd07d03d01d80c103e4b815c06e01f00c005e017003c6013005502480e0040019002c6013005801c0080032016002ff83e81d80eb06502bfa01700af0548290110087c406102a414409904a024811808a042c4012006102680c00400110045000fe07d02080e006e03001050018007d03c810406002000cc6013005501c00800320160044001fe0fd07d03cc19e0be05e02ec0fc07ca403200d0055028012408c008b805b82c01520a404400a004fde0ed07382a4110028fd07903b41cc0c205155405b826412e08a005001aaa022810c02f014809c01540060010407c03801800ac0410007e83e81d80dc02080f7f41ea0f207683981840a28003fc1f40f606f02bc0fd4006001f40f204101c00c0041d00b805782a414c0a404452019007903401540a00490088017fc1dc0bb05802bc11c02e9401a007003701800bc0520240047702f817a0af04700ba000fd07083781b00d00668182980f006601f40c204d0220046800c004001fc0820370148083b81da0be057823805d4c07803300fa061028013408800ca603300d806102a8134092011e806102a414c0a4051024812208a0147603701a00cd06202140999e0cd06102a41440a00490244114087f907983701ae0d50620153d81bc0d706a831812c056ff07883b01c20af04881c2e00f004001fc0e2068030813fc41920c205c02a41480a204902280510007083701b00cf0500183a01b00d706a83401920c2051026412408a0247e83c41820be0500103fc1fa0c105b8280132040ff078830416e0a004c8103041780b705802bc14009902074035c1a00cd06483081440990490228091fa0f906082c01400990206a8334148099046022010bc20d006082441180880087083341820a004e8253401840af05102801240910450220021a00b005002441100850087c838418209904b0244110018d706483081700b705102801320920450062e010007883b81d80d005802000dc06c02800c2000c105f02e0140040,0x186b180717a3174d16f716a1164b15e71583151f14d614801403139f133b12d7127311e81184112110d8108f10360fdd0f790f220ecc0e750e110dbb0d4a0cf40c830c3a0bd60b720b0e0ac50a5409f00973091d08a0084a07f4079e073a06bd066605cf0586053004da047703ed0397034102eb02a2022501cf016c00e2004a0000)) else (if page < 29 then (0x2aa050415008a0340140070029010004401800aec070835419a0c40488133c01800a804001c40d005002080e00600290100022e20c005402000d004101c00c005202000455409402a011406802080c005202400c802bf41f20e10668324140060e106483081820b7051026412408a0438062e00e906482a41000710360140061d00e106c03341920880428123341920c205482881280920450216aa04a015008a03400e006e0300148028011d00c105b82a414c088042c401200710268080022008e1064830412208c0440042200d0058028011008502800940400110046a03300fa07903881600aa050026811002800cda06082fc15e09c043f083341600a0048821c0211804c01840ae03801b808003200594821009a0490120050010005fd07c83c41d00d806a82e00f1e40f1077839019e087b003800fa06102a81400920410105c010007103601a00a004f01800be3009802b80e004001900a0022c00e003e81c40c205502800800331106282100aa02400c80300100058003c41d80e806782c00e1f20f1070832418c0880244001e20e80648294122070fd07c83b01b80d506081f2e00f004001c40d805002780bfa01b00cd06483181100488003f41f40f907083540f9f20d705b826412808800c5701c40a004f01f00c005e0260100044018008a403200d006102a8140092011002c001fa0f406a833417807cf007603801b80cd064031012008c0280133a01c20d806783241100870244001f20f4074036016e078fd07c83a01b00d506082e00f17807c02000f206802b8124070037a804201a008803801800a402800c0040017841aa0cd06482c40997007801e40e204d0248104061c20df06782e813809204550018007d03081040700300107783b01be0dc068033c19a08c0267e83e41c20d506802800c1fa0f906082f81700b0050578280132091046021c0212805401a006e0300148090011fe0f606082e016e0a604b00db601aa0cf066832418c0880247c83d81e80e806c03040f129040010407c03c01c00c0041d60cf06683241180850265801c008003c81840ae04f0100046900c8034016009a0490088016800c003f818408203701480826c0b603c815c07c03801b80980336c09804b824811e08600b7403841ae0d0064822010e048,0x1a0219681912186e17e3175617001676160515a2153214a5144f13f813a213171280123711e11170110c10a910600fef0f7e0f1a0ea90e380de10d8b0d340cde0c7a0c240bcd0b770ae00a6f0a18098e092b08d4087108000776072d06c90673060f059f054904f3049d043903d60373031d02b9026301f2018e012a00b900630000) else (if page < 30 then (0x3fc1f20e8070836016e0a903c5c01e008003881b809a030008ff83e41d00e105b82640f10007e83e41c20d505881f3fc1f20e806c03041700b703c50018007d038810407c0380185002500c005402000d004101c00a40320110045c01e007f03c81c40d806801800be500a803681a0070030014809bfc1c20c105b8264081fe0f1070836019e0a003078024010007102480a404a020008dc01e008003881a009a030008c001fe0fd07b037815e09e04e024811407ee6067032018e0c2044813c0930007f83841b00cf06482800c1c0c0fe07d03d81980c94c064831410a06c02e01540a004d008ff83f41c20cf06682800c1d20cc06403141840890268127d817c0b805b82bc13208701b67832416e0af04c822010f4105701b80da03e01800bc04de00ae04001c40dc05001f00f405e026a0030010004101e00dc060020a8053828810e029013ff83f41e20e805781c3fc1fa0fb07883a41920c20517e83e41ec0f407882e0152078f007002000e206803081600aa04d0180083fc1f20f40740360170078dc03e01dc0ea06f03501900ba05a02a013008402200e5740ee07203781a80c80420116683241520a0048822002100077030417c0b805802bc14008e0175c01e007903881b00c205001800a7f41c20c105c02c0140040c705b02b814e0a20136602400d805c02801340880300100044011aa0c90548264118088042f80240100071028013c09a02f0100046000f107403841600a004882200e0010a003000fa06102080f8060020f907883841520a004882200e0010a403200d006102a8134092008ec070835419a0910428132e00f003881a00c204d02080c3ec1e40e6072032c1840a2ee06482f815e0a0048823805c010b0038010006102b81540a004f026e802bc12208c044021c0217007802000e206803081340617e0b702080ff341920b00500244110010b803c00fe071036018409e030f907083041320940440063b816e0af047023405d4005f82dc15e08002080f0070030f907883b81d00e10678237f41c20d0066831011804ca804201a00aa04d01c00c0052019006002000b10030812408203000880380180088803401600a004602200a003001000440180088802400c204d02080c0022008,0x1986192318bf1869181217af174b16b3164215de1595153f14cf146b13e0137d131912cd124f11f91196113310dd10790ffc0f980f4f0f060ea30e400db60d600caf0c4b0bf50b770b060ab00a6709dd0987090a088c082807b8075406fe069a064405d40563050d04a9047a042403c0036a032102b0025a0204016d00fc00640000) else (0xbe03f010007f03e81b00cc06402a810807802200f00700150107f83bc1700b7054826410e036f006002000fa07103701b00d004101f00e00614c06601f40e20550280134018005f207503a41920c2054828abf15541257b02d00e803c01c00543c0b403a00f0070015c80d4066032016808403a011007803800aaa035016807402e015808803c01c00545812c05601b007802e0068a02500a803400e00540091404a015006801c00c0057b01b80d0066822410a04caa812904b822810c04601b809801c00a0045f02980fc06602000fa06c02d814009a03c00655409402a011406801c00dc060029008802bf01f00dd04001f40f206c034015409204101c4a015006802480e0060029002d5409402a011406802480e006e030014802a980cc036014009a0440108076000fd07c835419a0bc03e67832415e0a604b022010ff20d705c02dc1400990440063a01a00cf065832418808f0440122c20f006002000e206802801040700300104001f20f407402e013206102c8127fc1f20c105c02bc140040ff07c83a01ae0c906082640f1f20f106783341920c2051026412408a0247e83c41820be0580264081fe0f106783341820b00386b835417009904a022010e018e006002000fa06102c014009a04101c00c0041f00e004001fc0f206803081600ae05001c0082000ff07e83d81dc0e6072030817c0a203f5e4150090034014007002901000440119e0cd0580244118088008003ffc1820bc05c02c0140040ff07e83041780b805b82c0081780b003e01c008003c81a00c205802a814008a0380107f82c015e0a905002441100870170042980cc03e815409a049008cb815c06e01f00c005e026012e402400d005802a8134092030010004401140097030015c080037010407c0300178098033f00f004001f40f207103401540920380180047b01c20d5066832412204c8c8300150080034010407002900c8047e01e008003e81e40e206802c01540a00380187c03c01d20890340124053f00f00748320150068b8044012008003881b80d00500180080022008fd07083601aa0d006082800c1fe0f107403841a00b005781c2e008003881b80d004d0180046f00f804001e40e806802a80e0033fe0fd07083601ae0d50500183fc1fa0e106f03601aa0a00304a00d003d01c00c005202600452019006802c015409a0490088023f41e20e106c0334140060e106783081600a2050024812208a0440042800ff07703001600af05502980fa07102080e006e030,0x1c741bb51b441aad1a3c19e619c11977192d18a4182717d01779172216cc163f15a7151a1483141f1392132e12d71281121e11ae112310b2105c0ff90f6f0f190ec30e600dc90d320ca70c290bc60b700b0d0a5b09de0987092308990801076a0714069605ff05a9056004c804650402039e032d02ca026702030192013c00b20000))))) else (if page < 36 then (if page < 33 then (if page < 32 then (0x3901a80c80628210089e00c005702000fe071036014008203e01c00c005e026c0048020009a04902080f80700200088023c01800ae04001c40dc06c028010407c03801800bc04d4c06601b00b804d024804400b3605b01fc0f204101b809802df00c004001fc0f206802a810406e020f806002000fa07903401600aa04101c00c0041c20d904c81580a90007f83dc1e20ee07503a41bc0c205f02a414407ebc03e0100079034015c0aa03801bff83f41cc0e407083341840bc05101f2000f107703b01c20910386603200fa06802a81340920460088022000f207883b01d00e4068030815e0a2f907883841920990488238110070f007002000fe07103401840aa0500278082000f1070836019e0ba050027012408a0307083341520a00488238111f20e705c02dc1520880145801c007f03e81840ae05002480830010007f03e81c40d005002080c005e020a603300e205c02a813409201193029808e036014009c044006c804801a00b005502801240600200088017c018008003f81c40d805002080f006002f0105581ac05e02d81600ae055023005aaa032012008a02c014009204602200c005e020008802a000f807883b01a00c806282c01500700344001fa0f107203701a00c205e02c014407c03857024010007103601a009e030017809804001188038414209902800c002200c0044401e20e104c822010a050018008002200c0046603200fa06802c015409a04900880232010c06802c015c092044013006401c008003e402180d005802b812408802600b00380100078003b01c20db068033413208c03001325c0f107782b80fe04101800bc0540268003841bc0dc06802640c10007f83f41e40e6072037017808503e7b82dc0f2077c804801e40d0055028012406002000880170015c08003f81c408203801800bc04c0200075301920c504281c40b80550268046e00f003e81e40e206802800c2fc0fe07883b01d00d005802000fe076030813c07de00ec070037019a0c8048022410a0500267f83f41e80ec05e01840ba055a403b01b80d5068033419008c03401600a004c0248023f01e008003e81d00e206802e0140078030ff06f81840bf61078024010007103401400600200088023e018008003e81e40d005502080c0040019c803401600aa04d02480c004001100700225c0ae01f00c005e02a013004400f1006802c014009104402140a0030010004401800888033c11e087018008002200c0047083601700b704f8264128088f004802000e20680268080022008fe06702000fe07603701780a004f023010405e011fc06a01f40f205802a813408804100a6c03401920b8054824811408804201a4090028e106f835c17409c049022b2012006802c01340920300100044010005,0x1f5e1f151e641dda1d291cc51c611be41b4d1b111a6c19fb197e192718aa182c17bc173216a7165115fb158a1500149c143813ae131712a611f2116710cf10380fc70f2f0eb20e1b0d840d060c880c310bb30b840afa0a6309f2098e08e9085f07fc074a06c006910606057c04f2048103dc036b0308029801f4017700e0008a0000) else (0x4001c20d506803341400990307f83c41d80e806082bc0e1e20e806783341600af0387f83c41820bc05782640817004001fc0fa071034014006002ff106683041400910470223e01c008003e81e40d006102a814006e020ff070833c19a0c105e02e01600a004e0248114060e1050024411c0880288042f80e106e835410007d03a01b00797007e03c019808003881a00c20500186682c0140091047022002148088032012006802c0140092020008801fa4152071034d540880240114050024811c060020008802aaa038019809004502000d806102e01600a004d018008002200ae806c033c19a0c9044021c091fe0fd07603701820bc04f027012408a03e5241e009004001c40d00500100044011e00c804001c40d00580268124022005e004802000c205c02c01400600200088030011e00e004802000e206803081700b0050010004401155029a08a042011004801400600280110006d03041780b805782801380920455c415c090038814009e03e0178044011d60cd05e02c015e0a40467603ac1780b00578290119fe0f907403601ae0c105c01e2e20d0058028011808802800c00400110060022980cc02e013c09a04401ec001fa0f407602f00c205d026d54048823c11404f007802bc01c008003f81c40d006102c014009e020a603300d805c0280134088005aa80f9078036019e0cc064824411408804382000e206102e013409003000570030015c08003f81b80c2058028013c082030017808001dfa0ec068033c19a0ba04f027012408c04501338019808003c81b00c20550280134040005f106783081440a004902441140880087883841400910470220021e20cd058024411c08800870030010007d03081540a004902080f8060020bf03f810007f03701840ae04101bfc035010007903a01a00b805802a8110070014cd06482c012208e0440043c018008003e81c40a004f02080e006e02fe106682a41400910440042000f107083601ae0cf0500182000ff07083701b00b6050026412e092043018002d1007883841840a204c824811408502681240600200088022980cc03e81540a004d0248033811984184042f1076037019e0cd0448214099c80d4066032015c0aa05302100e804401e00e002ae00f004001f40e206803080c00237807c02000f2074034016006fc00cc04001b00c205c02c014009a0440100033c81cc0e4066832c1840a2025eb833c14c099047022010f1004801fc0fa07b03501980c805002100c0044020008802801000700250415c03e01800bc0540260077203301900b404f026812c08403a011007803800ae8070835419a0c904c82200910007083701b00d004c8104042011,0x1e6f1e0b1db51d5f1d091c981c421bb81b141abe1a4d19cf197918ee18bf183217641701167715f9157c14e5144113c1134312c5126f121911b6111e10c71063100a0f800f1c0e270d690cd20c480bcb0b750b1f0a880a170980092a08a0084a07e607410682061e05ec058904e604750411037a031702c101db017700d400710000)) else (if page < 34 then (0xd005c02bc1520a0048822010e028cc04801f40d806102801340880300100044011e00c105e02e01600a004001fc0e2068028010407803801800bc0411107802000fe071034018409f0107e83d41aa0c1050826412be40ef074832c1920c2054828ba01b00cf0648310110048bf03f810007f03b01b809e02100ff2835413208c0440216000f907a03841b80d806b83541880b805001e00c0054ba00a204f027004569813801cba00a204f008803d0007f83841b00d506082fc14009c04902280c17007e03c019808003881a00a00119b03f81f20f707302d807c03801b809802d550220090045014006002f010006402371043013c09202600b004400f9006802c014009a0490120050010005ec06e033c19a0c40528133f41aa0a004e8264123680b005002441100870270130069ac0b603f81e40efaa0cd06082741335f822009004381400920300107f83f41e80ec07303901840c105101f3f81f60f2075036817e07aa4044019006802c014009203001000440180078003681820bb05c02bc14009c049022b841b80d8068033c19a0c706202800c004cc40520274132088042e483081700b705a028814009904902280ac03400c7603701a00c405a0230098034b8821008802400a0044010005d806a02e01680a004e026412c0880425201ac0ce066032016806802a8140069a80b404e025412408a0420157e01900b403881a40694c06e83300d8055028013400b4806401a00b0050024805c010007b0050027412208e0440043f817e0ba05b02b813dae0c905c02801320880438063041780b80580280102071030e802d01600a00440214068010fd07a03b01820bf05b828413c09c04902280f9fe0fd06082e01600af0507e83e41d80e606e03081820a204f027012408a03e78033810007f03881a00c2050027811801d4e06701fc0e2061028013c08c00eff07e830417c0b80580283a01700b4054828814009204502200680280084001fe0f907303901bc0c205f02bc14409e04e024811407ea4032016806802c01540a00340088016d01520a504300d2d010c08401a5c01e007f03c81c40d8068017fc038010007f03e81e40d006102b81540a1d40e9064830817c0b805b82a414c0a204b00dbc41c20a0048822010a0108003c41c20d50668280132060e004802000fe06102c014009e02f0100044011c00c804802000d006102e01600a0049010004400fc00cc03e81840aa04d0248104040011,0x1bd41b641acd19f51991192d18ca1874180317ba170816c916a4166515cd155c14d1145113ed1370131a12d11261122511e91183110610b010180f9a0f100ec70e230dc00d5c0cdf0c610bfe0bb50b510ae00a8a0a4109de097b09180881082b078706fd068c0636059f04e00462042603f7039303090272021c01b80121007d0000) else (if page < 35 then (0x7883841320910440214021fe0f1074038419e070f107082d01520780380130069fa0f10708324152070f107083601aa0b4054822010c04801a6a82d01520990440218098034f107083601aa0c9054822010a04888821808c037014806401c008003c001fa0f407603981c80dc061028813c09204501f338168034008803c00fea0e806c03541920b805002641100870240062d010e0340024001fe0f907883bc1d00e406c0354170087a703bc18e09103701780ae0500278084023550114084026812408a00aa403200f2068028012408802900cf803381980c805a024811407903881400820340148066aa05c419008a03c81a00a004f026812403200a0047883a01c20d80648310110048b803c010007103601a00a204f0185c01f20e106682a410007d03881a00a0030e807083601aa0c905002441100870240042000f107703a01c20cd0585a02c01540a604701f806802e8003841aa0b404f027012408a03f01f00f003488033819809004381c40600200088022d816809204300d0052027fd07c83a01c20d806a82e00f16c0b402080e40537e07f035819c0b605a02000e204101a5f02d01600aa053023806802ee106a830415209903000a7841b00c205c02d01600a2050026412408a02400d0030010bc03e01ac0b605a02000d004901a00a6e208402681240480140040016e00f004001c40d004d02480c2d010e029012fe032010007d03a01a00b005502681240780110044001e20ee07603a01600790348127c41c20b4050022010c03400866032016807d03401600aa0340088022900c8034016009e049008802000fa80b404e02541080148802400c20490208044018008f806402000fe07903a01a00c2057024804400fc00cc04001f40c20580280134088020008f0032010007f03401840b8058028013c092008003d7024010007103601a00a004f01f00bc0220088003fc1b40c105802841320920450102000ff07e83e41e20e807203081780b005482880f80708003f41f00ec07203701a80bc05a01f00e9e20d105a024409c0348003f41f00d405a02a414a07c03c81840bb83814409e04e008803c01cfd07883701820bc05802b814808c04381f2aa044012008a02800bc0400110050023f41e20e6072035418209e04e021c0f9fa0f107303901aa0c2060828813c09c04902280f9c00c804001a00c205802b814009e0490100023c41920b0050024411c08c0447403601aa0c906302200b2045d405a01f40f2075e406a033018a0a204f027010e084026f883a01b00d5066832418c088,0x1d0b1cb51c6c1c091bc01b431ae01a7019ff195a1911187a184b17c0173516dc166b15ba151314b0143f13b4132a12d3127011d8115a110410a110650fe70f840f2e0e700df20d8e0d2a0cfb0c570be60b830b060a950a4c09e8095108c70823078c070e065c05d1058804fd04a4041a039a031d027901e2017f011c00e000630000) else (0xa303180cc056024011c00d4406201900a804802280121c08e02700b803c00f00352819406a02d0130096042f907083701a00c104c8183f41c20a004e8250119fa0f10740340182070d7064829813208e043f5036819c0cb061012ba81b40cc0658308095cc0ce064031c10c046e605b02a014e0860136702b813c08f043003b5816c09e04b821802dac09e04c025c10c016ce04f024011e0860077c03001720b605a02a3541920ab04c8217fc1c20d806803341820b8058028012408a0207083241820b4049022010a03400870830015209903c00a78415209904301240535f81c20c906082481180880085c00fe07d038814009e049014d581ac07602c015c0aa046022805802bfe0e106c035c19a0c10500183841be0cf06082fc138097042805b841be0cd062030417a09e04e023010a04ce106002a4132041014fe838413a099042f030a083f01e008003e81c40d805c02a8140078030014ec02e01400990440214042015a403381900b404281a00aa05002480d005200aaa814806402140d0055028013c0920290057f83c41d80e1068033c160070fc05a01e40ea0558003841b00d005001740aa04df006401e40e206802c013409204402080c0011fe0fd070836019e0a004881822208402a8134048014006002000b0007e83e01b80d405a02a414a07c03cff83f41e80f107303081520a505101f2b80e2050027810406e03001780980400110060023941b00d006683241520880246c035c16e0a904c8250110018fe06f83681ac0ce04f73035819c0c706102d010c034aa8110067033012008a03880c004001100444019c0cc05a02b812409002800d0052011a603300d8050027813408e0440078033f41e20e106683081780b005101f00e1f80dd06d035019809502e5200d005702a814009e04d0248023a01700b705782a4148088aa80c804802280d005502781240600200088028010007a0030010004101e00dc05e029cf06682bc1400910444001c20db06c028012208f0300046a80b404b01d00b805602200f0070015ac0b4024811c068007fc06e83681a80cc04e01f409be20e105a02a40f005102480d00237c07e02d00f205502681040697807c01fc0fa07903a01a0070037,0x194818f1189a184317ec1796174d170416bb1672162915e01597154e150514bc1473142a13ee135712e7129e125511ef118b110d10aa103a0fb00f670f2b0e770e140d7c0cef0c8c0c500bec0b550af20a810a03098608e2087f081c07d3077006e3065805da055d050704960440038c032802df026e01f101a8014500d500710000)))) else (if page < 39 then (if page < 37 then (0xfd07c83d81d00d805c01e2900f906402e016e0b40500264110068030814009203400c002000fe00ce06402d010a08003881a00aa05001a00a4040011003fe83b019c0b0053829013a08f046021801dfe0fd07c83d01d00b805b81e3e41d00d506483081520a2050026412408a04302140e2050014f8030417a0b404001e40e206803081540a003401864831016809904882200fe06102f8120069920b4058028011008502600d002128034011c070030014809000f4c06601f40d80610268124088011aa8148064022810c068030815c0a00490050023e41aa0b805482801320860428062bf033c19a0b005002200210007e83d01cc0e4066830814409e04902280f9b00d005c02d01600a004c82480680180087e83b01760b005782901195501e00c804282000fe07103401540a004f02480a4015c20b40548264053e40ba05b02d0167e40ba05a02cc065d20a903c81a684122061010fc83a40e0069a10488104043e20e903480a2aa002800c004b905401e40737e0bb02080ffe417204101cf803a40f2069f907a81f40ebfe0bf01f80dfc41de06fafc0900086b02d812e08f01bf802a010007f03881b00d003801b80bc052024f007002000e206c03081700b005702780c005fae0d506102e01440a004c824811408800c7803800fa07103701840bc05802a8140061d00c205c02dc1600a90490228110028d006783081600a205002481220880084001fe0f106d833c19a0be04601f8099b80d0061030414409d0488042e00f003e81e40e20500248106800c003c818408203e0180066980cc03601840b604f0268032c00e004001840b60580278136e00f003c81c40d80500248106f00f804001e40e80490148066c00e004001840aa04d0248082c00e003e81c40c205e0268083841ae0d50678334140060e9066032018a0840268127e41c20c104c825010e018f107603a019e0af04881c3c41c20a00488238118088ff07c83dc13c097043005bc41c20c105f02f01700a0ec06783341940c90428133901a80cc06282100aa04d9402a00d0029013004400bc20cf060824411c08c00852819406a02d0138096042,0x185c1806172d166f15e5158214b714131389131912b5124411aa113a10e110490fbf0f690eb50e790e3d0e010dd20da30d740d450d160ce40cb50c860c570c280bf90bca0ba80b830b470ab00a19098f09050888080b078d072a06c6066205fe059a053604d2046e040a03b4035e030802b2025c020601b0015a010400ad00570000) else (if page < 38 then (0xbc03e00fa07903401840aa038bc03e00fe07903881a00aa03801bf402c01520a404381e4072019afc0f107083081520a2049022810a0210085e01f007d03c81c40d005502480e2bf03c419e0af04402140216007002000c20550280134032011da06703301960c20278137e41d00e106483181220880247802b815007103701b00d005001800bc0520260070023e41d00c205b82c015209204502200514c06601840b60500278134089aa0c90548264122088042f0836c1a00cf0668310099e20e106a83341920910264001e20ec0678324152070aa802700780280095502500d5068032418c0a804502200f202f0148064014008ff07e83d01e20e806e03601aa0c9054822010e07c02400a3801ba0da06b83301840b8051028013209204502200b80188003c41d80e806682440e19e0c605b829813e088043f0835c19e0c906202a4091e00c803881b80d8068028012408c0440180023c419a0af0500244110087e106782bc1400910460223fc1fa0f4076028413a07cfd06a834019a0c40460132c00fe07003580fa06102c014009e0208c026012a05801c0080032008002d581ac07f02f01600ae04601b805a3009802c00dc04001900a0022000f207883b81d00e606803081520a28003e41e20e806c03401840b805802880f0070aa80cd064831411400a0025540a08240114050017808002200a0046c03501700a20500264110087042006002b5502500e104c82280d003801b80c00520110055540a404d81900b603f81a00ae050026812407c03801b8098014008a003000fa0790208064023d80e106f036c1b00d00678334140091008f883241840b805b82c01520a204902280515502500a804501c409203801b80c005200af807483441500710340126220c805401a00b005002480c0052024004001f4016009104602200c202100cfe83c41c20dc061030414409103e018402340094030413208003f810406e03001480980400190047e83c41820b805002440e2011b0050024411808803881840a30007e83c41d20dc06803081780b005101f00e129042015409a02400c80300100059482100aa04d0120050018008002f483240d2029a482400d005001c00c00520240100044010007b804b815c08003881b80d005001800bc04c00eb4054828013208603880a4029680a9050026410c07102800a4029f00f107003501820b805a02c014009904001b00d006102c015c0a004001a780240100071034014007002901300900400110045f01f80b403c81b00b805502080d3a01c00d806b83381980c9044021410006102e016c0b0050027813409000ee004302000c205c02b81540a004f01b809801c008003e002d01520a004c82180e20500248104052014,0x1efc1e981e271dc41d371cc61c6d1bfc1ba61b431a921a1519b1195b190518af185818191758169a15dc1585152f14d9144213ec1396134012ea126c11fb118a112610a810100fb70f370ead0e130d380ce10c570bcd0b400aea0a5209ef096508b3085007ed075506e40673064405ac051404b10441034f02ab023a014800970000) else (0x16809e02d00e806801e00e70030010007f03081600a004f02080e006e020b4054826411008602a0130069e20b405802a814c09104701840be0340177f02d00c205f02780d3801920c505a02141000790388134068020008f7036817c0b0057829813809704900ba200b4057823c10804901a00c0023e20ec070835416808c0248114068005fc06a02d00f207501a5540a403200d0058027812402200a0040012bf03c419e0cd058022010e010aa811004501840a004f024810405e0110050016bf155018009004502000c204d024810407c0380055841980c0030817009e04d022010407c0380186002000c2050026810407c038018004401c008afc0c004802000c204d02080f8070030003c001f20f107403841a00c205c02c014409903c01c2fc14c06c03541a00cc05a0280100079036018009e04402080dc06802f00678833416009104702200e204db0038019c0b404001e40c205701a0080023680b0048822010e0710308144069fa0f107703b01d00d005a02c00fc034fc07002d00f20710308154082034008f883341220880308104043f20b805b02d01600ae0440218068028c905c02dc1680a004c82200ac03400c7e83841920b40428130069fe0f907b83a41700b6050026411e08801b8063a01ae0cd06483081440990490244114048e106882d012204801a5e02c00ff07e83e01d80e005e02000f206803081540a00370106a02d00ea05d02280d3fc1fa0f907503a41840a905282880f9fc0f005a02000ec06c030813c07c0340187f83f41f20e606e03081780a203e67832415e0a904b022010f5f819e0cd0548238110010c705a021c0f206102c80d3c41680a9052810407e03701a50025c0c005a02b80dc04101c00dc068030010003a000fd07703b01cc0e406f83701840b0057829814409c049023811407c0177e83c41c20d50680280132060bf03f81de0e106f833c16808003c81b807c034b40520264118088042813409204501a7c0320100079034015c0a004902200e006e008ff07e83841b80d8068033c141ea0b403c81d4069fc0f006b033816c0b404001c40d005002080d2800c0040010407603801b80c3fc1c20dc05a029413c09c03e00d2fc0fe067032416c0b4053026411c08704001c40820348003841b00d506802800c005df107083601aa0d005a02800f806001a4401680ae02800d00600200088030010007f907882e01520a404400a38419e0af04c8244110085f006402000fe07103401540a004f024802000ffc0f005c02d015c08804302000e206802801040680280088022900c805a029013208c04402140d00500248118068008f6070836016e0b404c812408e034003c001fe0fa07c83901c20c2057828813e07eb803c01c20d806482d015208804282000e20610260120068030008c40152099030814009a0300148064022008,0x204d1ff71f601efd1e731e2a1d931d161ca51c281bdf1b521aec1a5219ab1913187c17ef174a165715f4156914f9147c13ff13a9132c12af125911c2113810ef10230fda0f5d0ed30e630e0d0db40d5e0cfb0c560b630b000a6809eb095408f108b5081e07ba074a0698063405b7052c04d6048003e9031e026c01ef0164008b0000))) else (if page < 40 then (0xf906483041680b0054823c1100340144a01aa0c905b02d015009904882180d003801a00c3241680b0054028012207103681a00c203801a0083241840b40580288140092048822811004e01a0042aa05c41500980340160070030014808003200a0044601aa0c905a02a413008c04402180b003801a0082c00e004001e40e206102a8134041f20b805b02d01600ae053823c1100340144001ec0ee06f02f816807e01a4001f20f107783981b80bc05a01f0069680340088026200e807083601920b404802200c205002400d00600200088022aa030012008a040014008203701800bc040019008d5400b803c014004aa812808802a00d005001c00c00520200088028011550220050018009c0400110060028010004aa811105402600d005801c00c005202000c80280115502500a803400e005202500b8028011c00c906382d012008003c81840a00340180080022008002ca00da06801c00c00520260047883a01b00d5067832416808802400d3c016809004001e409a0340148080023820b805b82d016008103c8184080034c105c02dc1680b003f01f0080034f906b82f81700b705782a4132036f907883241880990488220091f20c905a01e4092034bf03f81de0e106f833c16807f03c81b808203e01a5c01e007f03c81c40d0050017c001be0da06082e01600a004902280812805a02a00f204901c00d005ff20d006482d014009101a00a00216807902080e40694106a02d013004901c00d0040019002ca01820bf05a02a00d003801a00a4022008c005a02a012007903401840a00340148080011e00c005a024010006802800e00680200045801c007d03c818409a0490105a028412207901c80d00536804901a0027d81ae0d506302580fe06102fdc41900a804201a00a004902200c005202400c8030010005df06b82d010207102080d340152091047023010e010eb06e034019e0cd04601335016809c04a821c069bc0d0067831816808703f81c40de04e01a5c01e00d706782d013008404001fc0d0034008f8835c16809903e81840ba04801a5f01f808003e81e80c204d01e7f83c41c20c105a0264069820b905a026406c0348003c41d80e104881bc09e02fff07883841820b404c8244080034008ec035019c0b4057028814009e04e026411e08800c003aaa02b815008a03701a007c03801800bc0520260070028011fe0e106f830417a0920454001e20e106f03601820a004881040230007c83c41680b0028813c068011aa80a804501a00a004101480900320110070030014008ff07082d013207901c80d3c41c20b4050027c1100340084c80d00519c0cc030816c0a004f026811808800e,0x1e441dc71d221c7e1bda1b331a8e1a1d1993192f18b1188217b6170f16d01629159c14f5147513b7135312d6125911dc116c10fc109910500fab0f470ec90e650df50db90d3b0cb00c190b8f0b2b0ad50aa60a430984092e08d80882083907af071706a7064305ed05a4054004c30412035102fb027d020c01580102009f007d0000) else (if page < 41 then (0x1b40c205b82c015e0aa051027012408e045021005df20e8067832416803400c7c83c41d00d006483081820a204c81e00e1fa0f907403601aa0c104c81e3e41b00c104c825012208800c7c83a01c20c905a00d00314006001fc0e204101b80a4041fa0f907403401680af03800d2220c0054010407c03801800a404c0200044001f20e806483041680a00430120068018a004a01800b605a02a010004101a00c00520260100022bf03e41d00e105a028011007001a0042220c003f81840820370148083e41e20e80708324132091044021c0e0061008d7e07c83c41d00e105002200e00109482b80e204f02080dc06002f014803abf03a01c20c905002641100870240043fc1f20e606e02d008203d01a6c02e01440a004c822010e01800aec03581aa0b605a028013c08804300d0031c20b404c824411008502700d005d4006001fc0fa07102080dc053800b605a02a00fe07d0388124068029bf03f81d00e106c03401920b605a022010e08003881200820348003a01c20d8068032416c0b4050018009003400c74037c1b00d706803241680a002400d00317e08003841be0d806482d0140080037018009c04101b80d2000e106e83601a00b4050017409a034f906482d00f20348003c41dc0e806802f81600af05300bbb01b80d006682d011208602600d2e0110078024010007103401400400110044001c20db06c034019e0cd03070833c19a0c105e82781380920450132e00f006c03241820b404001f00e2068030013c068011b404f01fc0fa07b01d00d003c01cd405a00d0032015002f883a01b00c905a02200a804e02400d2820b405402400d003801a00800234007f03001680ae03c81040700340107c83a41920b403c80d2000f4073039019a0b404f01f0069f20c905a02440f2034b803c00f20710370134023fa0ec07083741600af052027812408c04546013005802a80e00400190040016e00f006702d010007103600d005e011df06382b811e0860074a413005801c00800320160044c02180b004601c009804001900b0038010007f107403841920b404c8120068010fc06002d00f205502680d006002000cfc832416807903080d2a0108079038815409a03801800a403200c0040016aa046013005802a80e006e02000c8044014008f907403241840b4051026412408a0308144090034008fc83c419a0c905a028013205002400d0052020008d5402280540140068c02d816809802c00e006802000c804400fba0b40308174069fc0b403881bc09e034aa817105402400d005001c00a402200a0047802a012007903881840700290100044011e00c005a02a010006803080e0068011,0x1e311d8d1d371cad1c4a1be71b911b2d1aca1a3f19b419021882181e178717141696161615b3154314b9144913e51368129c11f7116d10ae10300ff40f760f060e7b0e170d9a0ce80c780c2f0bb20b410ac30a7a0a0909c0096908df086e07f007a7074306ac063c05bf057604d20438038702e302a4021901dd01940107007d0000) else (0x7f03e41e00e807003601aa0cd06483101840b4051026412408a04402000fe078038818409e04c02400d0040018fe07c83c01d00e006c035416808804001e00e204f02680d0040018ff07c83a01920b404000d0040018ba03d00f607803a81c40d205401a00a6200b4048014009e03401800828010007e83e81d80d506002000c204101c00dc060020f907403501920b404000d0040018bf03f81fa0f907403601820b404c82000f0071030817809e03701a5f01fe0f9074036016e0b404c82000f007103081540694006002d816809e04001680680300148082f80fc07c83d41680800360170078034f907883a01920b401a0063f81d00e006c034019c0c906002d81680990388120068020afc0f107403601920c2051028012408a0440120021fa0f907883a01b00b805a01e00a8034fd078835419a0c90460132000f907403501980c906082d014004d02400d0031f20e806482d00e003400c5801c007f03e81840b80500278083c41920b404881f40c205d01a7f83e41e20e806c02dc132078,0xc070aa009c8095808da087607c40754067b05c9053e04c0046a03ac030502880232018d013700c600630000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2645 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (6204+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 6204 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 6204 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 6204 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 6204 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 6204 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 6204 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 6204 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 6204 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 6204 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 6204 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 6204 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 6204 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 6204 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 6204 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 6204 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 6204 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 6204 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 6204 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 6204 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 6204 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 6204 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 6204 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 6204 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 6204 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 6204 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 6204 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 6204 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 6204 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 6204 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 6204 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 6204 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 6204 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 6204 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 6204 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 6204 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 6204 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 6204 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 6204 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val) < 6204 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val) < 6204 ∧ rawSeed (2496+i.val) = rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 64, refAt (2560+i.val) < 6204 ∧ rawSeed (2560+i.val) = rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg41 : ∀ i : Fin 21, refAt (2624+i.val) < 6204 ∧ rawSeed (2624+i.val) = rootMask (refAt (2624+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2645) : refAt (i) < 6204 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_21 : i < 1344
  · by_cases hp0_10 : i < 640
    · by_cases hp0_5 : i < 320
      · by_cases hp0_2 : i < 128
        · by_cases hp0_1 : i < 64
          · have h := seedPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases hp2_3 : i < 192
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · by_cases hp3_4 : i < 256
            · have h := seedPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := seedPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases hp5_7 : i < 448
        · by_cases hp5_6 : i < 384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases hp7_8 : i < 512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases hp8_9 : i < 576
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := seedPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases hp10_15 : i < 960
      · by_cases hp10_12 : i < 768
        · by_cases hp10_11 : i < 704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases hp12_13 : i < 832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · by_cases hp13_14 : i < 896
            · have h := seedPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := seedPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
      · by_cases hp15_18 : i < 1152
        · by_cases hp15_16 : i < 1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases hp16_17 : i < 1088
            · have h := seedPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := seedPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
        · by_cases hp18_19 : i < 1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · by_cases hp19_20 : i < 1280
            · have h := seedPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · have h := seedPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
  · by_cases hp21_31 : i < 1984
    · by_cases hp21_26 : i < 1664
      · by_cases hp21_23 : i < 1472
        · by_cases hp21_22 : i < 1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases hp23_24 : i < 1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · by_cases hp24_25 : i < 1600
            · have h := seedPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := seedPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
      · by_cases hp26_28 : i < 1792
        · by_cases hp26_27 : i < 1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases hp28_29 : i < 1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · by_cases hp29_30 : i < 1920
            · have h := seedPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := seedPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
    · by_cases hp31_36 : i < 2304
      · by_cases hp31_33 : i < 2112
        · by_cases hp31_32 : i < 2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
        · by_cases hp33_34 : i < 2176
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases hp34_35 : i < 2240
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := seedPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
      · by_cases hp36_39 : i < 2496
        · by_cases hp36_37 : i < 2368
          · have h := seedPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases hp37_38 : i < 2432
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
        · by_cases hp39_40 : i < 2560
          · have h := seedPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases hp40_41 : i < 2624
            · have h := seedPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := seedPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<6204, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2645) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6204, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2645
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc904b680abc0586032585e980c9203e308d304c18232c228e08c900e48254c09e6050f067180344263a02f900c780b9c031b0197058340346118608c1087382dec171e08d304c1823240392095304668233c26fe0177013084ba405fa0e99017380abc01a20d3104748239c170a0b8305c682e0417260b9104e08445201a3018d048a807c4178a098b04c7803420bd308b9045d822f41ad60f7505ca8234c11960f6305d982eec013a131d049b8488c26fd05e7845c822ec117a0d6b07ba82e5412a613b1015b805141752113881f4c35ac28ea08db00ac8511c117e0f470465801ec24760a0d0461822ec117a08cf003e81614119206a7003f8235c2926147d046a8521c03920a8709c183dd4117205e7047682644136a03e909258452c07be13b10118841042506086e82f3c264c216e09b7070c40fa61ad61475046d80564288e08bf07a38232c00f6123b05068230c117608bd0467801f40b0a08c90353806ac28fa08d502e082a1c1eea08b90476826d4133a03e504cf8492c07be050f01da813bc02a2145d01f4823842672070f053e8287c195604b881f4c2334119e08c306b5851d411b601590a23822fc1e8e08cb003d848ec117608bd05438283400fa09b501ef80ed4118200690038843a417360b7d05c882e04171a0b8305c28239c11d202ad024b826440b0a138308a5847a41172147d046a83dd420821487074a8234c13061147046481a9c00fe08d70a498072412a605c102f38470c07d2131d09bf84a1403ea138082f3c1c3c0db6068903768373420960a9881f4c232c204a08cd04678230c118210e905cd82df417220b8105c682e0c170a08e704748254c117a11c301a584c741dea035d09bf812dc05ce091501678297a055b1447045f83d1c119613830461822ec117a08cf0a3a8236c02b2007d02c28451c11920d6b003d848ec00d200710353801fc11ae14930a3e82354290e01c904a981704150e0ec3085581034081e127f08488452c07d203e504cf80fcc11c2128f04c08094424820965081280d2c1f3a08c701ae80d5c056e0a0d017384c741dea050f016784dfc096e04ef048a847a426e501ab80ac851d411b608bf0a238233c117a08bb0461806ac1e8e08cb003e80ab411920585824483612055b02ad03c2851d411b601590a23822fc03560f470465801f40ea20d6b003d848ec0e8606a703cd81db41806140903c681e9400fe07a7046b81e0c2926147d046a8521c0392077f03be81e440b82078b0467822ec118608bd054381cfc2706074b03c981e741eea08b9006c81d9c13d2023103ba8336c0ef608d3061082d640bce09c304e08274c13a209d5097884b640bd60747071d8301408220497038781d9422961091020081d640db60753066c81d240dd60693037481b9c0d1207a303cc81e8424b2075f025c816240b0a0773028781e04134205e90506837b407be0a07054c8410424f2046182308306a0bd3079703b081d6c118e0c33063381cea0bcf0c2103538179c0bd2070f053e827240c060c29025cc1c2c1b96123f025c427a6117e13830a23806ac1e8e08cb006c80ab41ad61475046d8056400f6123b0034801c400fa06a70a04801fc11ae14930a3e82354290e01c904a981704119e08bb0461822f4150e0f75045c821bc19b608d304c1830840522131d017c80a7c031e02e7072080a4c2166019b0463809b4172e0b0702708143c09de09e902f383af60e1e0ee484f4c270c218605eb04f481c3c18af0c2f06e540a46117a08c3045d8233c1ad6123b066d8234c11aa08db09bf84884060602a3014843086138e09bf02f4421be270608cb006c8236c00fa007b00e48254c0b8208cf045d8230c117a0a8706b583dd4117202b7018d80a4c04da0c570848821bc05e60f59024b847042501086f86b5848ec22720cff093780b3407530a0d046340c6e056e0d6b091d8254c117a0f75045d822e40606029b089c83d641d7a08d28156c056428ea08db0a23822fc03560f470465801a400e2007d003d8502400fe08d70a49851f411aa148700e484e0c12a605c10467822ec118608bd0543835ac1eea08b9010f82abc0606029b014f80a8c06b6149904648451c263a0291015b821bc1eb1029186b5848ec11b61409046a80724117a0f750467822ec118608b9066d8234c130610b3072082e5c118e09b5050680f7c208203b5094284dfa03571475046d8502400fe08d700ac8524c28fa08d50a4380724117e138304a981704288e08bd06b583dd4119a08cf045d8230c118208b9046c80994043e0aaf018180a6c053e02a3015480d6c293208c900d58232c00f6007d0038801a4228e123b098e80a44092e12ab066d8234c130610b3074c80b9c249602ad015780b0c029a0043010880854063610148148c35ac247608c9046c8236c281208cf045d8230c117a08bf054381034081e09d1091c8011c274a0a8f08f281554184101ab8a23822fc0b821475046d8521c00fe08d70a3e82354281201c9046c82abc06b61499046480aa4043e026500ac8233c117608c3045e82a1c1ad60f75045c812440e360afb021781aac081a040f04e88011c274a021105ca8051428d9007f80ac8521c28ea08db045f81704119e08bb0461822f4150e144701d4801fc0722039b04658238c11c20491082483bdc14460afb021782b2411b208c902068103c1b02133904e88011c13be13a509064056628ea08db0a3e82354290e01c9045f84e0c12a605c10a238233c1186015901d480e9c0722039b04658238c11c2049108248288c28f20ac9046c8235c26720265010f85024052202970a50810a4142e10a880acc524c28ea08db0a3e82354290e01c9045f84e0c12a605c10467822ec118608bd05438511c293a14a5047180b1c04d614a704698134c295202b707ef833fc207e02ef017f80c0c044e01590a5080a3c11b201ab02aa826e428120dab028a8296c16de04ef0806452a6293a14470467822ec118608bd045f82a1c0b8214750a3e82354290e14930a528529c11a604d3046d852a411c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f046b8524c28fa08d50a438072412a605c1054383dd4119a08c1045c828341d2a08d304c180fa4180a041108488452c080203f304da80f7c208205e700f88032426fe00d100bb8098409c201a9060c8143c05fe01b304f6813bc05ce11e90a2e80b3c01a70c97008e40326130601c904a984c7401e202f9014f804ac01a600cf074c80b9c155e) (ReplayFast.packedGroup 0 0x1e30159003e81614228e08c906b5801ec24760069003881a9c0356))))
def a0 : List (Nat × Nat) := [(63,0x7c83a01a80c905a0204068018), (100,0x3d81e00e006002d810007e03c01c40c205c02a813c09a04202080ec0700370148098044016), (104,0x78033016c0b404f02000e206102e015409e04401d00e00680290130078038016), (105,0x2800ff07703001600af055029810004101e00e006e030), (120,0x7f83e41d00e006b83501920c206002d015e0a8051026412408a03f01e00c205c02080d0052018), (172,0x3e41d00c905a00d0040018), (198,0x14c06601bc0b8050027813408e044), (213,0x1fe0f907403741a80c905a01f8068018), (328,0x1e00e807003741b00d706703241680a004f022010007102c015409003a01a0078038010), (342,0x1fe0f9074035c1a80c905c02d0068018), (397,0x2c20f006482d014008804001c409203801b80d0052010), (402,0x3d80fc07803b81c80d40660320158084022), (468,0xb4058824406802e), (560,0x7b03a01ce0c605782ac14c08f), (604,0x4001fe0fa07b03781800ba05b02780fc037), (706,0x3e41ae0c906102dc1440a004c8248114018), (755,0xf005a02181000710278134092034014809802c00e), (756,0x3301800b4054027812e08604001b00c204f02300e006e03401800a404c01e00e005801c008), (1552,0x1c00dd06a033013e05c), (1579,0x4001fe0fd07b03981c80de06102bc14407e), (1886,0x3fc1fa0f907b037815e09e04e024811407e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d50a43851d411b601c90a498087c074e007f02e08056401e20cd70464801ec228e01b304698260c12a60045074980bf422d2090f091180be41ad6123b0034801c4288e01f70a3c835f4263a0701037f8307c26fd01f78a49851d411b608bf09c18521c12a6147d046a8233c117608c3045e82a1c0392021f01d3801fc0b82015900788335c1192007b08a3806cc11a60983002283a4c05f2144704708259404a61455024880a02008b08bf09c18233c117608c3045e82a1c28fa08d50a43851d411b601c90a498087c074e007f02e08056401e20cd70464801ec228e01b30469835ac2476144704718011428f20d7d034881c3c21ae012b035381a940d3e0a0d06eb80344075e0e19057b8280413fa01f7053e831bc0dea102502e88302c25e209af06f681044184a0571061c407de1c320a0101d7812d4183e06fd037b83a7c204a0be48068c35ac247608bf0467822f4117608c3084885164136a0c3701ef4011611c61487045f84e0c119e08bb0461822f4150e147d046a851d411b601c90a498087c074e007f02e08056401e20cd70464801ec228e01b304698260c1ad6123b0034801c412a6144707ba822e411c20965012980a0409220497009584094141a02af084882e54229604dd08ee80f9c136a041101ef843bc008a1041091c80ed4241a05e70287813bc0b12058708f4803440d92068b058a8372c14660357052083c0201a308d5046d80724074e08c908a3806cc11a608cd0460815fc0afa00c90148807dc01a102af86b5848ec141a08e104b28234c130608bf09c18254c119e08bb0461822f4150e08c1045c8264422d2113701d78243c15ee0c0b04d7826cc082203eb01548143c19c6057502bb805fc05fa018f01ac82c24166e02e7098e80d2c069a097705e38528a05530953045e835ac1eea08bb045c84ec41cb212aa8140c254c0b820a87020683b0c07ce069704c983e74056e116a810fc233c117608c3045e822fc150e007f02e0851d411b6015900788335c119214930a3e82354290e01c909c18254c288e0d6b07ba822e4119604910716848cc1bf2040d04708236407ce039b04c080994008e099305cb826c4043e08e3076183d240e36116b046382bec02860227072081aac1521021f84c08236411b601c9018f83a4c05fa021f01408089c220e0e3f081e8234a043f08db04c083a4c060208d901328072416f2021101298050c02730e3f0469403c6085e007d0465401fe02b214930a3a8236c28fa08d50a4380724117e138304a981704119e08bb0461822f4150e144706b583dd4117208d7003f803c411c602c70135804e4091202a9003e816141ae6040f046c84244172a03ff010f8340c029a12310470849fc0d5e06b508d1808440a1e0301015b83692055308bf009c8122428ea08db0a3e8235401e208e301358521c058e08d700ac8524c0392138304a981704119e08bb0461822f4150e144706b583dd4117208cb0154810bc0b0a0d73020782364172a03ff010f8000c029a12310533823840642127e809cc51f411aa148700788238c058e007f046b80564292608bf09c18254c28ea08db02e08233c117608c3045e82a1c288e08c9009c8232c0922042f020780aa400ce006f015783a4c1b4a0efd04c080adc11a608e1071f81c941362146c8157c22fc092208db0471809ac058e01c9018180e0c16d2149b04708343c068a0347046c80ab615fa137e8154c22fc02b208cb02178124428ea08db0a3e8235401e208e301358521c058e08d70a49807242706095302e08233c117608c3045e82a1c1ad60f75045c848ec142e0d9304708260424620e9301188087c05fe08d9085584244136a0d0301ef8143c208204f3084e404e611921475046d851f411aa00f10471809ac00fe08d700ac8524c290e01c9045f84e0c12a605c10467822ec118608bd05438511c119a08c1045c801ec00fa007100348451c01f201b304698260c049e0e93099d80be405fa035d01c180c8c0632031d009c8526c022614950708404e6049e011d098e824ec208a01810911804e4200900f1803f8235c02b214930a3a8236c28fa08d50a4380724117e138304a981704119e08bb0461822f4150e144706b5803c40552028101188087c11b20f4701568232c09320489003d801f400e200690464848ec19b600f904698260c1d2602f9017e80474263a093b091182a2c26fe04ef06108517205531475046d851f411aa00f101358521c058e007f046b80564292601c9045f84e0c12a605c10467822ec118608bd05438511c246208e10387830a4119202a9003d801f4228e01b304698260c049e0b788154c0564117e144704658124415f6042f00d5c1c041b0100f1803f8235c28ea08db0a3e82354290e01c9045f81704288e00f1046c806ac091206a90a4c849fc06b60d0f0470406ae11ae1475046d803c411b2021f0a3e8235404ca01ab00ac8524c290e01c9045f84e0c12a605c10467822ec118608bd05438511c119202a90465812440e36042f02068103c15920f4906c08011c118e04af016684794246213a504708273c267102a984648235c28ea08db046c8087c00fe01590a49851f411aa148700e4822fc270609530467822ec118608bd0543801ec00fa007100348451c036608d304c18093c246a0aaf018180c6c05ce02cf015481c6c291102a9815480a7c118e0d6b091d82364043e0265045e83dd4117608b9098e80abc096e0e9f01d780ed4172a137f00a68010c1f9502af86b5848ec141a02a3014f8234c049e08bd07ba822ec11721363008e804ec12760b970911826d426fe01f181da80f7a03670d6b091d8233c117a08bb0461815541d2a0d8b050b804aa01e3007f046b8056429261475046d851f411aa148700e48233c117608c3045e822fc150e13830a23835ac1e8e08cb003d801f42476058504648451c02560a0d007883a540353024f0469404ae11960953046380b34010600f7076883fe41da611908078c22fc055a04970a2383d1c119613830461822ec117a08cf0a3a803c411b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x104102798068a03ef14930a3a8236c117e13830a438254c28fa08d50467822ec118608bd054380724043e03a7003f8170402b200f1066b8232400f6114700d98234c13060045074980e0c05e600f90163835ac1eea08b900fb84cec228a102b0359842ac07f204f1060281634092e056f095582d1a03ef08bf09c18233c117608c3045e82a1c28fa) (ReplayFast.packedGroup 0 0x140c424409ba12e701f3826d41a8212ab006880f7c0a1e))))
def a1 : List (Nat × Nat) := [(34,0x3e41d00c905a01f8068018), (63,0x3e41d00d406482d0068018), (104,0x6c03581aa0b605a02c014008804300d0030010), (120,0x1680a104c8184068021), (149,0x7803001680ae04001c40a004f01c00dc068029), (156,0xe806c032418c0b40440130090034), (212,0x1980b403081740aa034), (213,0x8003fc1ee0c105c02800fe040), (217,0x3c019a0c905a0280110080038814009e03801b80d0052010), (248,0x5802bc14009f0488230110010), (251,0x3e41d00c905a021c068018), (271,0x3e41d00c905a0100068018), (320,0x5540a704a01d00d806a83381920b605a0280132091045022010c07103701780a004f01c00dc068030014806002000a), (340,0xb405402100e204d02480e006e0340148090028005), (342,0xd806b83041700b404c82200b403a01a0078038018)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c3054380574010e08d305a1838fc0aa20e6f046a8142c1b2a099305cb8136407d308d9089b8517c09ee002f048582e9c044a0301801f80a0604e612c28043c057400fe08db00278235c01f2138304a78011401ca08bb045e835ac1eea08b9068e81704010e0073048680a041b720121041b81efc126a001f005284a842296099108b480aa6005e11b08140c2434008a007309c18253c117608bd06b583dd411720d1d02e08233c11860a87017c80dfc02460ad700128007c002207bd03e480a040f8e0fe08140c4e0c129e08cf045d8230c117a0a87046e83bf428a202c901638515c21210087807c84e0c129e08cf045d8230c117a0a8706b583dd41172123b0a478517c0abe08dd084882e541b16098308ec8021c1ffa08c680aec4e0c00fe08db092d803e4129e00450072822ec117a0d6b07ba822e41a3a08cf046182a1c1076015d046980a042476055f06c582a3c118e07ab00418347c016e02c90a3440a061076007303e083fea02bb0045041c820ec2706007f046d8496c01f2094f0072822ec117a0d6b07ba822e41a3a05c104678230c150e0e7502a88238412ca1453008e8237428c6037f009181cbc00e607c1054f818941a52123d0a25401fe009e08d7007c84e0c129e00450072822f41ad60f75045d822e400ee007f046e80a0405520847041d820c424360e0704698049c0aa60f5900ae840b411c20c6d0a388286c118e13e7091d40aa600fe08dd02e08233c117608c3045e82a1c1ad6148f0a088230c117608bd0467835ac150e05c1003f82374291e0045003b80a04009e08d709c18253c1eea08b9068e8503c11a60a7f03e1820fc28ce13e88140c4e0c052e029f0161836e200ff0045003b8013c11ae138304a7822ec117a0d6b07ba822e41a3a05c104678230c00fe08d30154807a40502030101ac82d0c11aa026b018dc34a406330297053d40c060b8200450467822f4117608c302aa81ef40f8207bf03e482d0c2921007f803b84e0c129e08bb045e835ac1eea08b9068e8075c00fe0281097980a5c053e0de703df836e20503007709c18253c117608bd06b583dd411720d1d04678230c150e084703e1820fc27d202358091851ca00ff024f00eb8260c046a00770467822ec118608bd0543835ac2476007f053f835c4052a084702af8236404d60bf1046a401fe00ee138304a7822ec117a0d6b07ba822e41a3a08cf046182a1c0606029b014f836e410760837095080c842295004f89c18253c008a00e5045d822f41ad60f75045c834740b8208cf046182a1c288e007f08b480c04009e08db003b80a0405f2012701bf8048c063208d304c180c6c064203598424806ca06430d6b091d8233c117a08bb04618310c291e031d8749823520637116904878075c00ee1383089b8253c01ca08bb045e835ac1eea08b9068e8233c11860a8709808379c004a12ab004e81ef40f9203b306218022426310319803b8253c150e02a900f48242c003e07c1066a40aa6150e123b066f806cc19b5004f818084e0c00fe113708b482644008a00e502e08233c117608c3045e82a1c1ad6125b018c801cc009e123b08aa8157c05520bff07908234a06331383092d80c0400fe094f002280394117608bd06b583dd411720d1d02e08233c11860a870a2380a0405f20127009184aac28be0e31080182354229a08d3016381f1c1df90301802284e0c01ca05c10467822ec118608bd05438511c1ad608dd01808236c28c6055d0397801cc0c4a0623070e841fc153e028102ec8238411a6123d038280dfc06ae096504c28512c162a027b061840c0611ba1383003f844dc22d20991007c8253c008a00e5045d822f41ad60f75045c834740b821447003b80a04024e0123016180abc060204d3026f8234c121e0ba1002880c6c11aa01bb018c40c6e270600e50467822ec118608bd0543835ac1eea08b909eb84d940f821032818cc011400ee02c3046e84e0c129e00e50467822ec118608bd05438528426fa1465066940c06008a007709c18253c01ca05c10467822ec118608bd0543835ac1eea08b906b181454047e083107ac813ac02ba08d5042384df2055f0565015740b0e11ba138304a780114288e08cf0461851ec107a02af82a58158c052314a1046a40a062706094f06dc8379409220e2d0470401fe01f2138304a78011401ca08bb045e835ac1eea08b9068e8233c11860a87084882e5409ba03e7065b8021c1a82007f046e8054411b6007701408154c0ac608d3091d84d7c1d0200a5009184a8205030045003b823742706094f0072822ec117a0d6b07ba822e41a3a08cf046182a1c288e147b06b18429c1c0e083100f08049c0246021f87318027202a3055d0397819fa00ff1091026e84e0c129e0045007281704119e08bb0461822f4150e0d6b07ba822e400fe08db092d807dc02a202b7041d820e4255614530179823842272134880a8c22e4117608bd06b583dd4172a109109c18253c1a3a08cf046182a1c21e6050f07378359411aa0151091d801cc0006117108d0407de1092115a803fc4e0c117208bb045e835ac1eea0b9500438424409ba00f904a78011401ca0d1d02e08233c11860a87003b801fc108208490419851bc21e60aff0a4784f342341007f8022801dc212208cf045d8230c117a0a8701f3813741a821383045c835ac1eea0b950043800e423ba00f904a7803941a3a05c100d9843cc0a1e050b046a8054403d6007f093a820dc091214730095851bc08260bb3041a8528408e604710820811ba0367007704a780394056e01df041d820c41cf5007f8022801dc270608b9045d822f41ad60f7505ca8021c212200f904a7803941a3a08cf04618072424ea007f0749824e4127a0e0f004e401fe2706094f045d822f41ad60f75045c8347405e602f90950851aa008b08bd06b583dd4119e08bb0461822e4117e138305438170428ea08db0a3e82354290e095300e48524c02b2007f00788335c1192021f01d3801ec228e123b00d98234c130600450163809ac1d2602f3017f807dc0501) (ReplayFast.packedGroup 3 0x10ec4e0c12a20d6b07ba8011411720d1d071882fc409da109105ca8236409ba0039018f8235c044a021d003a81f0c04ce0a6506f34087611b20045026e8235c044a04ed01f48087411b90087839a81ccc010e08ca810ec1894236e05fd07d480846043a021081f4c13b40e5e062508db817f40a6a02110577808741f5101dd82e08233c117608c3045e82a1c03b201dd00ed806fc11b6050d046e823540e5e0b1b054f405760b8208cf045d8230c117a0a8702868142c1ad60f750022822e427060d1d05a1839bc1b2a04d9046a8264c07d20b968043c01fc11b6004f046b822ec117a0d6b07ba8011411721383068e81704119e))
def a2 : List (Nat × Nat) := [(34,0x1f20e806482d0068018), (39,0x7c83a01aa0c905a028013208003f810406e034), (63,0x7c83a01920b4050026410007f030810406e034), (67,0x8083e41d00e106482d014009903f814006e034), (168,0x7c83c41d80e80708324160070), (174,0x1f20e8070834019a0c905a028013207f02a812006e034), (217,0x3c019209904001c40c204902080a4032008), (238,0x3e41d00c905a02801320510268120068011), (251,0x1e20e807083601920c404c82200e2019), (264,0xa683580ec05e02c015c08c016), (270,0x2000f907403841b00d0067832418e0c505a028013209204502200fe04d02400dc068011), (271,0x9404401a00b0054028011008502800e00600290130080022008), (282,0x8883000fe07102080dc052020), (320,0x15606b01fc0b0057027811806e016), (328,0x88033816809002800d0060020), (340,0x111042015409a02400c8030010005), (343,0x8803c41a20c905a00d0060020), (353,0x4401f20e806483041680990380104068020), (384,0x15606b01fc0b0057027811806e019), (396,0x88838010006102f01540a0020), (397,0x15501c009004502000c205e02a814009e0300100044014008), (398,0x2e00f006702d00fe0710360184068030), (400,0xb803a01b00c905a028011008703f81c40d806102400d0060010), (428,0x19209904001c40c204902080a4032008)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d7011e85024180e0691046f413de03d214010279c0b94142e13fa81fac0bbc05e613e28034c2354039208bd0461822ec119e0aa301d383a5411a6098300348232403ea0e99018180fd4117e058502e08122411b20cd709308235c0abe0e9c81fac0d74060602fd01798232411a608bd06b583dd4119a08bb0460822e41a3a0077073b839e41a760a5d0661824dc123e0921024082d8c24960b97070d8022c23b208e109ce829fc04a60db505998060406960ce308fe805e407e7098905e6407d6117a08c3045d8233c15460d6b07ba822e40c8a056300228362c1a3a08c700aec34ec019302cd003ec0bcc05d90069846a822f4118608bb046782a8c1ad60f75045c801a40c8a056300228362c151e0d1d04638410428c20e6a8034c22f4118608bb046782a8c1d2a08d3046a80724074e0d6b07ba822e41d3202f3018184aac1cd60d1d045f8170400d20489066b81614227e0071846b83a7411b10069845d822f41ad60f75045c80e9c118608cf055183a5411a60e990179839ac1a3a08bf02e08011406ba0303017e80be4130608d500e48511c119a08c101fa8259404a601ad01ec80f7c0abe0501082080574069604ed004d824dc123e113706ae836d4249613fd047e823e411ae109f0687807d411c608d9076280a4c0d4e00710034801f404da00c909bf80fcc0b1504ed845e8452c0106049981d78231a07eb03a7045e835ac1eea08c90467822ec118608b9032281934228e042f091d82a8c07ea13f88217c3d7c03d20a6c81fac22f4118608bb046782a8c11c203a706b583dd4119208b9028b819140c6a064d08a38072405ca02f3017e83d7c1cd60c3b074a8347411a608bf00ae80f7c140209b500d68264c28121137099c8026c263e00898044847c202bb08bb045e835ac1eea08b904648451c074e01c9017280bcc1cd60d1d017e80be402ba012b01da80fbc075e114b004d40fbe263a08d3049a824dc1d9e011d091182464055b007109bf40576117208bb045e835ac1eea1041045f8072409220e1b06b78277c13520b9508f3823f42146109f0471401f6074e0645003e835ac00f6123b0467822ec118608bd045f82a1c142e0e95046983a6406ba02fd01798260c187608d5028b81244081e011307ba8511c1172064d08a38094c02ba08e3038d806b407be13470820826a413ba06d708f3849042146034a80d6c2444136a0c99065082e5a02bb03a70322801f41ad6007b091d8233c117608c3045e822fc150e0a17074a8234c1d32038301ae8260c187608d5028b8124424c205030283807ac081e01130034801c424e202c700d680574273a071b01a380d14055a131e80d6c22ac1c360b6904ef80d1c2871015d845f835ac0a2e064d01c98451c01f208e1077a837940922042f00d6801ec02ba0323850b848ea035b08bf0467822ec118608bd05438103c081a08db017b80bcc05d602e500d680b2405960561046a8231c14d6062503118282c0be209d1091c832341d7502f7845e835ac1eea08bf0467822ec118608b9095583d7c24760a17089f40576117e08cf045d8230c117a0a8702078238412ca144706b580e4c228e00f9003d801c400d2123b093083a5403d608d308358094c05ee035d01a680d2c068e0345092084dfc0dae03ef01fa80c8c229600ce8060c03e401820e07008e801dc127a0935002281934252a12368060c0b24010600f9045e835ac1eea08cf045d8230c117202f9009380dfc0252102b046c8168c02ba0045068e807bc056e00c1074980b9c11aa01e900f5813a424760aa3055340306117a0d6b07ba8233c117608c3045c824c41272098300608027411a60ae7071f813a409e208d50209c002c172901ef89ec80baa02bb0127017c81934252a0eef01754037613020f7a8027c233c117608c3045e82a1c270608c906b58496c0e5e0723038c81ccc11ba08e104718232c12a614550a298451c01f201290027848ec0abe0d8b05478231c010602c9005b8021e077a0c808027c4e0c0e4608e10397823740e6608cb038c8238c28aa012704a981cd424b608bd06b583dd4117608b907af84a54010e004f00ed807bc11ae015d0469400de006e0719006e8238a006f048909c18254427d605c10467822ec118608bd0543835ac1eea08b9024c8231c006e007304658104c0a92055102af8467a0827007306c08127c094a00750676829ac0c4613c504e58285c13a200210209800041ba9003789c18254427d608cf045d8230c117a0a8706b583dd41172001f056b800940f8607c10003800040c4608d505ca813ac132203f702898104c0ae20037025ac27442255049989c18254427d605c10467822ec118608bd0543811cc00e6001f056b800940f860a0d03dd8004414d60e8304f8826d4136e147e8239c232c08e30a0b069b40126288e048902e081b4c0d5e06b1071783bec119e08bb0461822f4150e00490535818940c4611a504df80fc41f1a0573085d84e94133e11a3028a40126008a0847002440fa6270609510467822f4117608c3067f80b9c1dfa02b704c08234c11c20b430024839d201bb08bb045e835ac1eea08b909c18347412a20fc104678230c150e072f039181cd40e6608dd04708232c130200e5003982594003e0ad700128046c1f9a0011017c8231c05ce0a0d03e283a3c1d050087838c8021c11c50049846a81704119e08bb0461822f4150e050d028584e0c12a20d6b07ba8011411720d1d003a81f0c039613e900248234c09a60e6f046b8264c172e0051889b8242c1c95004980c380114108608d502e08511c119e084b0486832a411c2072300248232409120e2f08a4849fc11ae0c0f035881abc132211a28024c061c1086084b0486832a411c20723010c80294108a1383092d82544117608bd06b583dd411720d1d04678230c01ba021d04c982e5c226e09b304d6813c41c96009d05d18236411ae0083002880124063e0d4f077c84542063f026b09614087611da099109258000c22e101dd82e08233c117608c3045e82a1c0a1a050b00ee8021c0439) (ReplayFast.packedGroup 3 0x145e24960b970483839b40a2b0161046840dce003e0cf5049b8242c25be12888057c2544074e01e90172824fc127a10130470833fc00f613eb0467822f4117608c300578007c1aa60f99019a8048c0242010b02808237c06e60229011e808cc048608d904688235c117e0ae70283c122c24650373846f8042c10c2085f014680cb406e6085d04338140e1a1a08e28280c2844091a0e1a8057c2544074e01e90172824fc127a093904a283a6411a610130470833fc00f613eb045e835ac1eea08cf045d8230c11720a9b03eb81f4c142607d904dc83d34023601270091805d4013e0e8300128024c0aaa03cf02a3802bc120208d1046a8231c24960da500d0811ac1c6e08e3014680a3c13de))
def a3 : List (Nat × Nat) := [(27,0x11007c83841920b705a028013205001a006402200c), (36,0x10007c83a01c20d0067032416e0b40500264068011), (39,0x10107c83841920b605a0280132034), (40,0x44418a0b404382100aa02900c8044010005), (52,0xf906703241680b00540280122071034018408203801a00c0052010), (56,0x5801c00d606a02d0100061028013c09a034), (62,0x9482000e206e03601a00a0030), (67,0x1680ae048823c06800f), (68,0x6b832413208e04380dc052027), (87,0x17007802d01520a003881a00c204101c00d0052011), (96,0xfe07c83c01920c005a02000fe071030810407003701a00c005e029), (100,0x12904001c40d8068028013c06002f), (110,0x3c018008003e81c40dc06802080f8070030), (174,0x155015008a04001c40d8068028013c07003001780a4014008), (214,0x5540a604a01980a8048823411406c034017009e04d01c00c005200a), (238,0x3e41d00e1068033c1920b405002640fe04d02400dc068011), (247,0xb804a01e008003881b80d003801800a404c008), (250,0x1f20f106482d01500a004882000e206c034014009e03801a00c0052010), (270,0x1550222085027811806e02900c8044014008), (342,0xb404f01840b404101d00d004201e), (379,0x9403841b00c105c02d01500a003881a007003701a00c0052018), (399,0x2ac0d603f81840b0057027811806e016), (401,0x2bf0304162010), (441,0x15502200f004802000e206802800e00600290100044014008), (500,0xb803e41e00e807083401920b405002641000710370140068011), (503,0xa605001980c005a027810006c030813c08203801b80d0060025), (505,0xa281ec0ea06a0330190084022), (506,0x2aa05c415006802800e00600290100044014008), (521,0x155011408602780bc01e00a), (535,0x15501e00a804502000e206c034018407003701800a402200a), (568,0x4001f20c105b82bc140040), (569,0x8003e416e0b40578280080034), (588,0x168091047821c06802e), (602,0x1ba0d405a0254108014), (630,0x5b02d012208f01b80d0052027), (633,0x17007803241820b4054028012208003881a00c205001c00d0060020), (635,0xb803c01920b4054028012208003881a00c203801a00c0040011), (640,0x1fa0f906082f81520a0), (641,0x7e83d81dc0de05f02d00fc034), (643,0x6b83541840c105482881400990490228110018), (650,0x14806402d00d00580280118068008), (651,0xaa814806683081680a9051025012408a03401600a003400b8028010004)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x124b05cb845a40292003b0000827940bca077107e4805840e92005b03a0825ac1fb2043d0096804dc026602dd016a800cc005a01fb00f9826540eaa045703bc8234c0ede079703ca802e40e8e078d010a8084c13f209f502ed8249c124a0601057182ab40f1e06e1046a81e7c04e2027505af817ae1ede098d03ae4081e026a002f00b38016c0403020701004179611a208c5045e835ac1eea08bb045c84244172a09e500a4800ec0bc905e7854d8284c245d05e5846884ec411c208c5045e835ac1eea08cf045d8230c1172123b00f18000422220fc905dc804b41a3208d3022b827d41fd104b184648238c0d5208e1046284e0c117a0d6b07ba8233c117608c3045c8282409620435023b8168c0c82063700a3830bc1346130506a682e5423c605d1801d823620b4708c505808115c1346099908484051e0c820fd90354812c4086a0f39022c819a4267900cd89d88236c221608d9045e835ac1eea08bb045c80bec0606015f00b080a34028a0147030582e5424960403009a802061b5208d68026c071411b6023f081f4003e118e00fb01638071407261383045f8231405f602f9017a8255c276208bd06b583dd4119e08bb0461822e4019a00b7005e8003c000e000b0495824b424760b95092580484163e0a9b0509826440102004c8066c231c01f602c700e280e4c270608bf046280bec05f202f504ab84ec4117a0d6b07ba8233c117608c3045c83464019a09230495824d41af200b9009082c7c2476000f04808020400ee0a11054d8492c151e08db022c823dc0abe048d00af8091c11bd00cd8462822e4117a0d6b07ba8231c11760d19007d80b1c038a039309c1822fc05f602f9017a8255c276208cf04618168c125a0d79005c848ec001e0901054d8284c172a124b04c88033415aa00790026c01dc151e1069046d8157c009a08d28066c259411c2093b049e8250c270608bf046280bf405e2011306f88235c019a048d0392811641eaa09ff04698390c025e05e5064c40336117e0341017d80bc4276208df01238015c065a0055006680c3c11ea08c9046c8329402bd05a389c1822fc118a0341017d80be4276208bd06b583dd4119e08bb0461822e402420b1f0040801cc00ee0a11091d8236c15360d3d04698168c11be024706b480cb40abe11d9073280c44151e099304fe8232408fa0d2482d1c284405f6048d022c82c0413ca064d05cb801362276004d06b44125605ea02f30110c3ca4013d00ef817d80bcc05de13b1045e835ac1eea08cf045d8230c117208c5069d803bc022a00e508a385284117e0a170546816ec1aee0cd707a88304407fe08d7046c84244172a119708de849bc010a10dc80a0c2314118e094d067f80bb4160a0931049c81204092a0d2304644014e11a201c5046d805b411be05bd055a84ec4117a0d6b07ba822ec117202ef01798050412a600530471847340bde138f046c808b4044208bf046b81244228210d1083f8439420a2055906c08231c294204a1808a834ea028301c5046d805b411be05bd055a835ac117a08bb09c182314117e0a110246808e4045a08d7046c8174c0bda062309e28156412ae123b00398528200a708d100e28236c02da08df02de84ec4117a0d6b07ba822ec11720053046b808e404420141098684974117e08d905ca8492c09220a85089b8484c006a10bd091d4014e12a602ef00e28236c02da08df02de82ad4276208bd06b583dd4117608b902e9836840c460559091d85284094208bf0116801cc00a608d90a02817b414220551824684f12094302ef04a98071429420d6b091d809ec058e02ff017984ec411b608bd07ba822ec1172049108a084344280a011506c08128411b2014300d18001c00060b6305ca844dc1c2d04a186b5848ec117a08bb02f683e0c191a04a10115c413c118d016d89d88236c117a0d6b07ba822ec11720247011580924046e016d045f82364156a08d709c18450421a211cd07c18421c20fe08e3046e807940ab202c701c5848ec19fe140509df8037c01d608c9024f83602086708d3046d81ccc0e3e072b02198237c11c608e104c08423c118e0a0b02a882344048e022b011b822fc11b208d709c18485c12a6058d82c4823520aa3098108478231c11a608db06b58233c117a08bb0461815440b1a058904a982564118a123b05738362a0b1b08d306b58233c117a08bb04618235402b6095304ac8231415ce126480adc235411a608db02a882604119e08bd045d8230c166e02eb00ad80b2c0ac208d7011d8088c117e08d905eb82a1c17de0b75027482ae20ac308db02dc8234c0aa208cf045e822ec118604d302e98485c218a08d90709808bc150e08be8213c236c11a205b90469835ac0b0e04310213848ec11ae095902b081624130208d5029880baa0b0f08db02dc8234c0aa20d6b0467822f4117608c305798188c11c205d3046b8161c0b12094104a982564118a123b057383a520b13098108ac82cda0b0f08d3046d816e415e608e104c0815440c4605dd053581894117a08bb046a82f5c1dc205fb01118089411c6143d046f822fc2706049104a98414405d6052181648231a084f08db0468816e411a6055106b5822f41176042d020e8109c086208bf091d808ec044a095902b08237c11b20981059b80bac039a08d505eb850fc287a062b04e58148411c6066d0353815fe191e07068290c234411aa04e909d080b24059609bb026b8231c0a7a05130505827ac0a42057784cc8281a0a6308db046981544287e08bd045d8134c0ba60e2706808296c0c560da10299814c40bf20427047180b24118e05718646811a20ac308db02dc8154411c2143b051181cac0bb60af30315810b417ae08bf0117808940ac1056f804b823120acb08e10123808e40ac308df02aac3d5411ad054784708236c0e5608d3051182b8c0bb608cf045e822ec118608d1057384d240aa205b904c9846a40c56143b03118276c11aa042705fa818e420bd051789c1822fc1bc208c5045e835ac1eea08cf045d8230c117200550017800cc0a2d) (ReplayFast.packedGroup 2 0x4b304c68495c08f101fb846381d6c11be06a903cd81dac11c207a3039a81ea42706074d03a781da4118a075703ce822f41ad60f7504668233c117608c30460822e40ec60793077f81b640b7a05b502d48167c0d26068f03c481ddc11a20783046b81e1c11b2079909d8830340e7a05e703a2848ec03c6077f088880184018a020500b780864040e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x529030c8085c11aa11f5047180b3404e2027508748069c1732051d00bd82dec170e0b8f05c282dfc17060b8b05c682cac170208e505c882e2416fa08e905cd833f4138a) (ReplayFast.packedGroup 0 0x16c00cc005a01f302ed8294413760e89010a8084c155a))))
def a4 : List (Nat × Nat) := [(7,0xb882d015c07f03881a009e04902080e0068028), (22,0xab05381fa0f607903841b20d606683101840b805b82d014c0a204281c40cc06402c015c0aa050026011808a04201b00d005e02200c805802a00e), (38,0x78038016808003f81c40d004f02480d0040019), (41,0x5c42000f006683201820b405002000e2068030016409e034), (64,0xf606f035c18c0b404b01580a8034), (102,0x5c41fe0f6070032016e0b404001a00b00500278124068020), (119,0x5c41f20e106082d01500a0034014009e04902080d006002f), (160,0x17007c83041780b405702a014008003f81c40dc0680280100068008), (163,0x8003fc1fa0f907483081700b705802bc1520a204401f80f8028), (173,0x17007803241680a004001fc0fa07903881a00c00590270130068030), (182,0x40019a0c105a02800f206002c813c092034), (253,0x1fe0f0070036c0ff07403841700b705a02b810207c03c01c407c03401800a0040019), (256,0x2a80d403a01600ae055023811002e014), (259,0xaa05202300d406402600e805802b81540a00490100064010005), (272,0x9704a015c06e03400f807003001780a404c008), (277,0x5c41680ae04801c40a004f01f00d0022008), (531,0x17008003c01820b404001c40d006002c8130090034), (537,0xb804041e00c105a02000e20680300164098034), (586,0x5c415c06e03400f807003001780a404c008), (592,0x2aa04a01820a804501a008202f0148084014008), (600,0x8003e41c20b805a02bc0fc07c01b00d0050019), (651,0x14808c033416806802c01540a003801a00a0040008), (656,0x1680ae03f81c40de034), (664,0x8003601aa0cf06483041680710378180098034), (675,0x5c01e00c105a02a410007c03881a00c00590260120068011), (680,0x4001f20df06d03041600a90500248114040), (682,0x10007e83e419a0bc05a01f00a8034), (688,0x35419e0c905a02800f206002c8130090034), (690,0x10006682f016807c02c8124068019), (695,0x12805a02a00d003801a00c0048008), (696,0x3b81b40c105802bc15409c049023811402e), (699,0x3b01780b00550230112085), (703,0x4001fe0f607703781b40c104e024811407e), (707,0x2e010007803241820b405002000e20680300164098034), (708,0xb803c010007d03881a009e030), (710,0x2e00f006702d010007d03881a0068030), (721,0x7402e01680b0053025c068028), (744,0x1ac0b401a006402e007), (755,0x1d00c205c02dc1520a20490244114028), (757,0xd981dc0d4066032016808403a011007803800a)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x130a823cc237411be08d1032a83c8c146a0ea5046b40b56117a08c30467822ec118a0a9b09c1822fc042e09b902ac8049414260d6b07ba822e411be13bf016a8179408620d8f07ed84fac12aa001101f18259407320121023c8180421220b9504f28114c1b62047d026481f2c11920d13001c8454c175608dd03f580ac4192210b48300c22f4118608cf045d8231415360d7504d58231c160200f702fec11f4119105e5816a8237c277e08bd04618233c117608c5054d84e0c117e021704dc81564024a02f1050982d7413fe09fb04f68279413ce099301dd823840bb6051d04ab80e8c02360ad502d68179415d60d7501d7810dc093a0425020d83a5c26360c9d023741796127a05db045e8230c119e08bb054d8231c193e071306e782b7420460dad0a11416b611c205db04678230c0e4e0dcf03778454c14aa0c3502cdc3f8c193d051d84708233c1186119b046e40eee117a08c30467822ec118a0a9b09c1822fc1bc612b104a480b761d3608c6816ac237c277e08bd04618233c117608c5054d84e0c117e021704dc81564066e017100928284c1ad60f75045c8495407760d8f016a80b741bc6095704a482374118e0649052783a6c15d208d1084882e5411aa13b1012382d3c028a08d700b0806e41d4902dd846f84efc024a08bd04618233c117608c5054d84e0c117e021704dc8156407760d8f050980b5415aa0d3d020d81094066e08e102ed829440a3a0957008d8258c12be02dd04718327c01fe0e9b09bf84244122a054384f2814ce24be09ca828ec238411be08c5092a84e0c117e08dd0393845e40c66063f0468850b4048e04b3899080caa05ab03a301c780e6411ba08e3047082934189605db04638252405a903bb846f8231424aa08bd04618233c11760a9b01dd810c41fb603e301cc811e6118a08bd04618233c11760a9b021883f6c07c6096504aa8237c277e1383045f8085c13720559019b8049405e201210085810e4062a05d3021ec235c220a0f0e821cc10c40e3e0737064f82374259a058c818ac1fec086208df09df8284c117a08bb03118189c0fea0591019682364062a030f04648238c08fa138f026840f8e0fe207fb0218826e40ab208cf04708176c14a20a2303958189c0a560ae30299828ac0fde03cd8522847ba07770955046f8231424aa13bf045e8230c119e08bb054d84e0c117e021702ac80cdc024a02f1050984ac411c205db052880b5415aa011b049e80b7411c60c9f0080803ec01f208c9021a80eec0e4e08dd059783b9c05d608d109a480b2c188e099281ddc250c11c208df046284954277e0a1309c1822fc119e08bd045d8230c1b9e06ef052a828dc2642069d01958091c0b5a02430468818ac0c46063901e68109417ce132c816ec250c11c208df046284954277e1383045f8233c117a08bb046181c4c180e0dcf051b84c8415ba06dd036f80cac22360f77056d8166c04860f0c816ac2384277e08cf045e822ec1186072d01d180e3c11ba0681094d8238c0c7e0c35060b8199412860a25050f82b7c14a608c7008f82bc418b10275859d8237204e308d1032683802043308bd04618233c117608c5054d8284c07ba0d6b07ba822e411da099104f28492c269a0459022982ba4077604390326823541756014504684085e00f2007308114017e0e6a03a709d5818aa001b109104dd80394118a09e504688036c119213bf046f8017c01ce09570467822f4117608c30006808e4045a08d7046c813940ba612c905b7836ac11c20217029380e7422ae08d5052480bbc1a3605e70a504085e155a13a704fc828cc1a360133821e8115a001b1091046884ec401b608c9007380394001a016100998085a02d7023900b54085e02de02fb04dd80394118a09e5006d82324277e08df002f8039c12ae08bd06b583dd4117610df000f8231c127e0a09021a82c7408b2064704cd80b941d12021381ce82382040b08d109d8805841bba016b8125808fc11ae008f82e9818aa005b08d1006d8232401ca08c509df8237c00be00e704ab81c8c005a08d903588167c24fe106500478077c038a01e500e982f5c1b7a08d28047c00340266016a8016c0394118a109104f282344276200db046484e0c277e08df002f8039c12ae08bd06b583dd4117608b90047800b4001a013300b58194424fe0b1d035881ad4118e111107e4801840432017b88e78016a02d708c5084882794117208bb045e835ac1eea0b95046884ec402c211930793805bc11aa08d3086f8150c0bb60a51046383d9414120ce48099c2314212209e5045c822ec117a0d6b07ba82e5411a213b104678230c15360a1302f38116420ca0435021f80584118e000105da40036118a109104f2822e4117608bd06b583dd4172a08d109d88233c1186000c8047c2314212209e5045c822ec117a0d6b07ba82e5411a213b104678230c038a01e500f1805ac03a608d5091d8234c15360a1304da83cd408b20e89021f804dc1f71002d807282314212209e5045c822ec117a0d6b07ba82e5411a213b1006d8232401ce08cf0461800b4001b123b054d8284c0bce09b5022c84194086a043f00b08231c176a000d068a800ce07c603de8016c255c01ca00e7002f8036c277e08df00168167c0e4608c508488279411a213b1046484e0c117a0d6b07ba8233c117608c3045c800cc02ce008f058e8179c1f9208c68047c05bc01ca08c508488279411a213b1006d82324277e08df002f8039c117a0d6b07ba8233c117608c3045c841940c8e008f046382824086a0459054d8416c0726039d02584023e172a1111000082a6c14260ddb07dc400ce11be0723045c822ec117a0d6b07ba82e54212208d109d8804b4026e08d302ed8294413760e8905568156411aa14a108c98018404320651002d81b6403e606b50109400b60b3e08c5084882794117208bb045e835ac1eea0b95046884ec41192138304668233c118608c1034481b2c0d820b1d02f38231c247601e30000844441f920bb90030806bc0432012d009b804cc1a32008f002d800b411a5) (ReplayFast.packedGroup 2 0xa1306b583dd4117208dd002e8279413260b97086a8242c0b1201cd08234017611ba08df09df826e40ab208bd04618233c117608c5054d8363c0ffa043107ed80f8c0ff6095509f581fc4270608bf010b8284c1ad60f75045c8349408b2109105ca828fc08f207ed026b839b40f5e005d072780154007208d903fa8232425a611cd021a82354039a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8c5016a822fc042e064904688091c038e00550741823d4152d005d84dc81564117a08c30467822ec118a0a9b06c781ff408620fdb01f18255427d607f109c1822fc042e) (ReplayFast.packedGroup 0 0x11e60fe20a1702188233c11860993086a8237c277e07fd04aa84fac2706))))
def a5 : List (Nat × Nat) := [(6,0x70834019a0c805a02180e2068028013008c04101c80d0032016), (22,0x1fa0e106402d010c07102c015408c04101c80d0032016), (25,0x7083441600910470230110010), (46,0x2300f807803a41c20cd06082e01680910400104068028), (47,0x3e41c20dc06c035c1a00b404081c4082034), (71,0x8003841bc0d806a834019a060), (153,0x74039c1700b705802a4148028), (181,0x2000e106f034019a0b402c8124068019), (189,0x2ac11806b02600ec05802b815408c045010006402c008), (258,0x14808003841bc0d006683201680680280118068019), (265,0x1f80b404081c4082034), (267,0x7083341520910440104042019), (268,0x2320f906802e016c0b4048823010a0340140058020008), (312,0x1f20e106b83401680a9044021c090034), (314,0x3e41c20cd05a02a40e0034), (362,0x11907c038419a0b40488104068028), (366,0xd005a024411808804380d005c010), (394,0xbc04001f00e106e03401820be05a02a41220800340104068011), (477,0x1400680300168091046021c0fa07902080d0050020), (486,0x1f60da067032c18404a), (497,0x1c20cd06082d012208f03e0104068011), (540,0x5c02020e106082d012208c04402000fa06802080fc068030), (542,0x5e01f00d405a02000fa07903400e0068019), (572,0x7c03c41d20e106803341820b4049024411808a04402100820340140044018005), (601,0x2f00f807a82d01000790340160070034), (654,0x7083341780b405801f00e0034), (665,0x3f41d80da05802bc14809e04e024811808a), (673,0x7e83b01b40b005782a413c09c0490230114085), (717,0x2000fe07903c41d80e807203401840b4051010407e034), (726,0x3c41d80e807203841a00cd05e02d016007c02080fc07a034), (766,0x1820b905a02a406c034)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8cf045d8230c151a03f0812bc22e4117a0d6b07ba822ec0032001d046f84efc039e00a500638049c11a6011505cb8233c11860993048680df4031202f305468255427d60a17021883e3c07c20a05012b80fac07e308dd01d18019207d708d3012b84efc0ff60955050b810c40e6e080109cd834e40d0208e3064f81ffc071e01210994824f41f6603e5869580d26216608d6812bc285c086201d500ed8234411ba05b7039b84e6c271a0d3903408238c193e07ff09e440456121a13bf045e8233c117608c3054684e0c12aa13eb050b810c41ad60f75045c823b4136a124b008980f841d06001100df8076c11aa08dd098784e6c118e08e3064f80214071e0c0100904044e27d6002902a6845b40049001d800c822f4119e08bb046182a340f7e138303fd8255408620d6b07ba822e4092205bb07488361c0f5e07b5000e8235c044608d3008a8073c228e0117060884244172a0d0301f28044c04ae056702af8153424f608dc812bc1efc151a0d8701f8816ec0e6607fb0218829ac1926062a8111c22f4119e08bb046182a341b0e0e9102dd812440e660a170218815641bf60ab508fb829ac002209a904f18274413961091050e8134420a211cb09c940456014a05bb0248822f4119e08bb046182a34270613eb050b810c41ad60f75045c82434006a08ed04da8340c24960113001283a0c0006054d046a4044e117a08cf045d8230c151a01d500ed82344279a08dc801ac22f41ad60f750467822ec118608b904c982e5c226e1296800ec1efc117a08cf045d8230c151a0e9103d78361c0b760491000c84e0c24b6095509f58285c08620d6b07ba822e419ae03e709198451c1192099305cb848e4039e113704d88242c1c520dfb005281fa411a60e59046882b5c0a250019845e8233c117608c3054681efc270607fb050b810c41ad60f75045c80464003a011500e780bcc02e60189000c81ccc100a049102dd83a4400ca0b2104008159c257a0645001a817540ba605d9046880f9c11c208d305cb801b6130a0ff68032c2554142e0431046e82cdc1dce08d301f1837ea006b08d703d7820140e6607fb09f58285c086208bd06b583dd4119e08bb0461822e41642080102b384af40c8a138d04e882344225613a506ee846f4172a014905eb40066022a01cf01be80ce405e6001d008c822f4119e08bb046182a340ff60955050b810c41ad60f75045c8237c0caa08c9000c823b424960035046b8095c1fd6072b046c8168400ca080102b384e6c271a0a4d047181fe40d0207ff05f64019611be0feb046c823741dce12fd04698473411c5003589c1822f4022a0655000c82644229608c9046f8073c01ae02f3000e80464119e08bb046182a340f7e07fb0218816ac07ce040d0208813240f6a0ff5047184e6c203e08dd02ea8174c21c50019846f80454039e02f3000a8043c0226006d0032800740032011909c181fec12aa04310467822f4117608c304c9844dc006a05ab01f5823440abe0f15047080d240e6e022281a4c16ac0ff60431078a8238406aa0189006384e0c12aa08cd0460822e40c46107f02ec8234c130a0b0b083683d84069a092904ae825e4060a030907b98201c1eda0f6f01a481f7c199d03eb801a816ac270608cf045d822f411860993089b822e41ad60f7505cb804540caa01cf019c80464151a07bf03fd84fac0862113d01fc848cc082204c901f58396411a6066982ac841fa006b08b9045e835ac1eea08bb05cb8233c11860993008a81954119208df00e780ce400320119054684e0c24b607bf03fd8255427d60431046b83fac11b205a101fc82a14082204c909d2800d413a20e290311804d426850655846f80054003a01cf00b98049c018e02f3045e8233c117608c3054681efc142e043106b583dd4117207e1032a8264c172e0caf07398235c1b8a08d0832ac11fc021e01130036801940232138304aa822f41ad60f75045d822e411da065109258095c238a0635074682d8c093e04a500428272c017e0915030cc249426fd0257846f8255411c206190111c3e9c11b901cf845e8233c117608c3054684e0c24b607bf03fd8255427d60a170218835ac1eea08b907af834ec2776056f052e82324118e091f03e5811fc24960b97031a8194411c208d7012b8237c039e0399000e8186411ba0f23078e82344044610c0812bc11fc142e04310399816ec1d220d87026880f9407e209ef050e811bc231a09ca80e7c22f4119e08bb046182a342706125b09f5835ac1eea08b9069d8231c12aa056f048f82e5c261e08d502188285c27760f5f0464811fc0c6a08e103df8194411be025701cc8073c0ace03f502c4823720ca305ab0320c0f9c17f10635851181cac09a1062b823f82a340f7e07fb050b810c40e6605bb08fb83a4419ae0e1b053581fdc23310257846b822f41ad60f7504aa84e0c24b608b9045d83d7c1192047f03df810c4119e08c3046f80e64220a025705a78329c218208d0812bc0e64101208bd0467822ec11860a8d09c18496c27d60d6b07ba822e41a7608c704aa815bc123e0b97098782354136a0939066181fec142e043101a080cd40676035f073180484250e01c7021c8095c14f208d0830cc235c11be039909df8259412aa13eb046682304117200730032801b4117e1383092d84e6c11c6060b019c80d7c0ade0a5d049c8248401160f7e8305c22fc11be1105046b82d3c194e1181046882364183a08c88301c22f41ad60f75045d822e4118e008509c8418061372055906c781cdc149e0a17040081a040ffe08df09df810c407c203e3040482594002207fd03f881fec12aa13eb045e835ac1eea08cf045d8230c1172099305cb835d421aa03ad04858231c08f207d3069d80294018e0127019c80d540bca00730032801b4021e08bf005c841fc126209250882834b426fd05e585278237c277e09b902ac8363c08620a1701f080f8c12ca07f104aa84fac1d06012100e38327c11a2139b0790810f4117d047984dc815641b1e08b9045e835ac1eea08bb05cb8242c08f1) (ReplayFast.packedGroup 2 0x3ea808ac22e4117a0d6b07ba822ec0032001d046f84efc039e00a500638049c11a6011505cb82434031208cf046182a340ff6095509f58285c08620257046a806fc1d060a05050080fac0e6e080109cd819fc11c6038f01f880484021600f909cc8134207e308d304678230c127a0965047084cac0692129a81f5c007411be13bf00e780bcc117a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1d046f84efc039e02f3009380ce404ae011504dc81fc41bf603e304b280e6402420439083f8235c0c16110505a78238c065608d109cd80fae0b0e08dc812bc00a40ace) (ReplayFast.packedGroup 0 0x3b))))
def a6 : List (Nat × Nat) := [(12,0x1c20c105a026412206802080d0042011), (14,0x7083041680b0050026412208803401800820340180080030011), (26,0x2520b4042015409a0340148050018008), (50,0x17007803841820b404882201000680280104068011), (54,0xa603300fa05c0268124022005), (137,0x4401c20d105a02440680300100044018007), (273,0xf9070835019a0c105a026412206001a006002c011), (420,0x2980dd06a033016806c0280134068005), (498,0x5302000e106f03741a00cc05a02800d80600280134068005), (501,0x17008003c01920c105a02801000680300164098034), (572,0xf807883a41c20cd06082d01220880420104068028), (754,0x5e028011007c03c41c20cd06082d015c09104402000d004f02080d004000c), (768,0xf807883a41c20cd06082d01220880420200082034), (769,0xb405702a00dc06801f00e00680300148038010007), (773,0x2f00f806a03041680a004402000fe07d03400e0068018), (780,0x5a02780b403401780ac03c01c), (794,0x3f41c20c105f02e01600a0), (800,0x6c035416e0a004c822010a018), (808,0x70835416e0a004c822010a018), (820,0x8003841aa0cd0500264122060)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1109074180044014a01af09ef84e241a760a5d09dd81fd4123e08c703e584e34249612cd023681fe4121208d503ff8318a015708bd0461822ec119e0aa3000c822fc118a00e500e781fc4121a001d02b3820040e6e007303fd8255427d60a170218835ac1eea08b90340834bc0ffe08df01f88235c0b4e0d2b078a8188c0ff208e103fb8175c073200ab088483a0c002205390052806bc271208d5063182974123e043984848492a01570073045e835ac1eea08b9048682314117600e5073f8255411c2096500908261427d608cf04618230413e209b504c982e5c226e138902b782474031203550585805fc03020f6100558256c12f608f505de83db207e3090d011d84f7c1d0609b5074382e5a039f001d02b3820040e6e0019045f801cc12aa13eb050b810c4117a0d6b07ba8233c117608c3045c8234c13720a4f05308073c118a00e501f882a8c0c8a110907908237c07c608d7088280e640476060109ef80cac1cc6033902b740fc6003208bf00e78231401ca001d039b820040ace0a1704698293c0d0207ff0690829841372007303fd8255427d60431045e835ac1eea08bb045c8234407a60439092582e5c07e20ea5046b846fc1e820d39064f8180a087308d104628234c149e08bf07ad8029c1be208d702e982dbc26de06230329816f402bd03f184688234c117a0d6b07ba822ec1172124b05cb8240c1d4a0ddd046b40f4e01ca007304aa805cc02de0e77052e83d6c126e13e08185c2404004901cf800e81cdc142e0801046982984149e0019045f801cc27d604310467822f4117608c3054d81f4c22f60b3b07ed8192405aa13bf023c80f8c11a20ea501cc8091c11ae0517019e82d3a01cf001d02b3820040e6e0019045f801cc12aa0a17021880bbc05f6025b00738234c22f609b905308192411a20247008a4039e117a08c30467822ec153613eb06b583dd41172090d074182814136a067f05cb819240c8e08d1046f800ae048e0e08800ec0064117e007303fd8255427d60a170218822f41ad60f750467822ec118608b9046e80074121a07f100ed8260c039e0ee7017780bec05fa002b0468808bc04b60a9b0741826d401ce0b97046b808e420b1025b803982554118a00e501a1408be11a2090d09f580094117a0d6b07ba822e40a9a0113046a8492c025e119d00b24039e11a208dd04c18076c121a0431045e835ac1eea08bb045c80f4c136a0b97082c804bc048e024b00bf8237c0bb207330311400ae003a090d09f580064117e007304aa8237403b601cf077380bbc004a001101ae80bf405f2098303f881fec142e04310467822f4117608c302af82a8c0fda0d270500826d41326030b046b8169c1e2a08e104b283d84005600e7009080d0c0fa60345046f808bc11b204f102898338c02fe025b031182ca4099210ff064f40d160e66048d05b240d0e27d608bd06b583dd4117203f504624039e277e00e500738237c068608c48015c22e4117a0d6b07ba822ec136a0b9704f88230c119e0aa3048684fac117e007304aa80bbc004a07f10460801940fa6002b09df8039c11be0343832682d42005702fd017c80bc402420055048e823d4005608f300c182f040156031584ad8462a061708b9045e835ac1eea08bb000e8243427d60019045f801cc12aa08dd00ed8073c1dce02ef001280044086208c3046782a8c142e0d2704da82e5c14020a0502af80d0405fa098303f881fec1ef2013b08598238402fe0b410395846dc11be06ef03fa84efc096501cf846e8007403b60019045f801cc0ff6095509f58285c086208bd06b583dd4117608b9039c80e8c073a011701c98237c11c208e305118073c0abe05b505a0838740c4a0a6b02ef8235c27560c8f046c8426c0a0202250240823141192030787358095e014e141280e7c2384117e13eb045e835ac1eea08bb045c82344029e08d702d4838741e160e3d0786846cc07a605ff046c8235414fa022d06a482c3416ae0171096282e5a029f0239078383e5402e2005706f884f92003b08dd03fd8285c086208d302ac826e4003a03a301ce80e4c11be08e101f18238c1c3a0a23073a8176c14a20e8906fd8301c1eca07e90029c1a3c1ffd001d84698237412aa04310467822f4117608c3000e81ccc0e3e072b046f8238c11c2098100298423c0b120b2f04638235411a20aa308c74014e003a0733046f84efc0e5608e1038f8238c099208d3046e80064117e007303fd8255427d60431045e835ac1eea08b9017880be41bca08c900298231427ee03f50123808ec039a08d1002ec235c0ac208d48029c285c119e08bd045d8230c153607d3002e848ba003b08d304dc8156411ba0019045f801cc12aa0a1702188233c117a08bb04618007405de02f9017f80d0406ba005305518349c002203e304b28053c00ca07d309ff8237c277e032b009084414021605d3018a4053e1302080904b28234c13720559003981fec12aa13eb050b810c4117a0d6b07ba82334118208b903fa818940c4607f902e981fdc11ae034b01a680894060e030b046c82f5c0be211cd00e68238c1d0602c701a280d0c121601a500d18492c0fde11f900a782f3a00a709b902ac82374003208bf03fd810c411a201e3008a808b402d6005305eb4045611a202fb017880bbc117e007304aa84fac142e08bd06b583dd4119e08bb0461822e402be016103f48019415360e8304858492c172e090704f28016c0f5e0c188032c22fc00e6095509f5822f41ad60f75045c8231401ca13f6800ec234c13720559046e80064117e095509f5822f41ad60f750467822ec118608b9000e8234403c60b2f003282cdc12720a9b04708231414460e89073b815940fd20a80800ec234c13720559046e81fec12aa0a1702188233c117a08bb046182a8c1a4e03eb003280f8c039a096504048260411aa10d5017580ee4212207ff04638135c059212e5047182acc16c205f902da8169c0fee05dd046f844141ace0c8f040181c1a003307fb04aa8285c086208cf045e822ec118607bf0546800640039) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8d109f58161c014a002508648000c045a0bd682c3c1cdc1a5608d1046284fac117a0d6b07ba822ec11720f5f052e84eec1192090900b08091c0496022d046f8188c11b2048102eb83e0c08f30a1d0905402ae003208bf046280394039e090d000e8159c0e6e007304aa84fac142e0431045e835ac1eea08cf045d8230c11720aa30055827cc140a) (ReplayFast.packedGroup 1 0x15708c50072802ac11a2014f01e98235c1a56058705ca8492c226e0f5b0097838242712018905638059404960bd70311806640fee0b0682c3c1cdc1a56))))
def a7 : List (Nat × Nat) := [(12,0xe106082d01320910340104068011), (14,0xf007083041680910340104068011), (21,0x14806401e40d004d0248064022005), (41,0x7e83e41ea0d40640314108044), (46,0x3241680a003c81800b20540270130090034), (50,0x17105a02a013006802c0104068011), (85,0xaa810007883841a00cc06082d01500a004c0244114068030014009a04101a00c00400190088030014008), (115,0x2e20e106082d01220680280104068011), (138,0x5c41a00c806082d014009804882300d00580280104068011), (167,0xaa80c804c01a00aa04d02480e006002000c8044014008), (231,0x1c20c105a02440d00500260104068011), (279,0x14c0a404401c20d1066032016809103601a00a004d01a00c0040011), (299,0x2aa04a413005802a80e006e02000c8044014008), (301,0x17105a02a00d005002080d0032011), (387,0x2aa02a013008a03401600aa03801b80c005202000c8044014008), (389,0x11002800c004e0200088030010007), (394,0x15405a02580fc05c02b011007803800a), (417,0x2e20b405401a00a003801a00c0040011), (418,0x14007c83841820bc05802a414008001e00e0032011), (489,0x5540a482a0114068028012408202900c8044014008), (504,0xaa80d005802a0140098048822811007903401540a004d01c00c005202000c8044014008), (540,0x554023809c014004), (572,0x3c41c20c105f02ec1700a0)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b046e8036c11a20aa303fe81fec01ee08df039984bbc0b6a14210312403de118e08b9045d822f41ad60f7505ca84244118608cf02188005c003608dd006d82344154607fd050b84efc056613830462822fc13ca00730229836c408fa07cb046483ad401ee050d03fa8167416e208d9006a83812079703c7045e8230c117608cf02188005c003608dd006d82344154607fd04aa84fac142e116901d8826b41c02090b046a84bbc0a1a0bdf046c8073411be05b7046b84efc117e002f00398393c037f006107414036e0ffa0a170467822f4117608c303f680adc216a08c5024682a6c16a205e7057582c0427e203e0800dc005c0ffa07fb04aa84fac142e0431045e835ac1eea08bb045c81cdc1002056708f9829840cfe0a9f04708234c140a07ff04868006c241e0011006d823540cc603b10966814dc0a7208e3064f82e54118e0625069580e240fea08d700df81fb403aa101b00968062c0322016700e3c2424016d01bf84708259412aa08d10723816dc11be08bf09df8460c00e601af81ab8048201b7001b000b81ff40e6e0a1704008298411a6090d02b3819fc140a11f304aa84fac086201bf006d82344038e00730741806bc06a203cb02da8169c11be03d188c18235a079707f3050b8159c10020737033f828140862120f000882a7c0ffe138d028681fe40fd601a280e3c036c11a207f3050b8005c0ffa0567040081cdc0cfe0a0502188006c241e07fb045f84e6c0b6e138d05358513402ab09e308d24036e002e07fd039b8285c10020a610469806fc0ace067f0502810c40036120f00088243412aa13eb04678230c01b600250039822fc270602bb046f8124426b900db800b81ff40e6e0a1704008298411a601bf03f98159c0cfe0a0502188006c241e0011048682a7c0ffe094508f9823840ff601af00c38406c11ae0d2b03fc8068c02860155046c82bd401570595098b4006e142e001703fe8159c10020737033f827cc23e608e104aa822f41ad60f750467822ec118608b9055182a34153603cb0468822fc118a0073007280aec11be001b046a802ac0006000705ca8492c118e09a50789811bc11c604bd05b184af41bca05a909de402ae003608d5000b822f4118608bb046782a8c11a20a9b046280aec11be0a8d045f801cc0ffa0737050b8200414c208d300ea824340ace0a9f03ff819fc128a11f3047081fec12aa13eb021880094035e0187080d8235c1a5605a903fc8188c034607f700aa805fa00370017045e8230c117608cf055182344153608c5015d8237c151a08bf003981ff40e6e0a1704008298411a601d504868159c23e608e104b2819fc128a0a9f03fd8255427d6043106b583dd41172066303338238c118e0c9f01c482c5c0246018f00128406c000208d70925816a4025e062303fb82bd2002f07fb04aa84fac142e0431045e835ac1eea08cf045d8230c11720019045f801cc003a073704008159c01560017006d8231401ca001b055180f4411a201c700ea8235411a60f41052781a041a7207ff04638327c1a76060300538492c1be208d702e98387c1a55001b800c822fc01b608c50072802ac002e001d02b3820040e6e095509f58285c086208bd06b583dd4117608b9000d829840cfe0a9f0469828140ffe01bf0907823540cc603b109668327c0223060305ca4006e003208bf006d8231401ca00ab000e81cdc00e6095509f58285c086208bd06b583dd4119e08bb0461822e400360a0305028293c148e0a4d046982384037e01d504b28235411a212cd032282fec118e08df069d80e64024e0b1705b28042c193e00fb024d81ae41aa1001b800c822fc01b608c50072802ac0036001d02b3820040e6e07fb04aa84fac142e0431034081ffc0222099108b4844dc0ade037d023280f8c11aa10d50331807541d0e08e3064f8234411ae0645069584f2411bd03e38055800740e6e0a170218806fc271608d3046f841d407c60399030041196259e06670469806fc11a90111800e81cdc10020567050b81a0401560431045e835ac1eea08cf045d822e421220b9504da80444259a065b046a806fc038e08d304688135c0a4e052d02e5808ee0fde11ee8088c00740e6e080102b38285c0d0207ff000c822fc01b608c50072802ac002e001b00398255427d608bd06b583dd4117608b904638180c1a760111064f80294024e0339065682354037e138b02f28234a01b700ab000e8159c10020737000c822fc00e6095509f58285c086208bd06b583dd4119e08bb0461822e4153607d3006d82014277e01cf032482344038e01d501238235421aa08d307a08463c172a0a4f07ed80b5411c60c9f046381a0407c6005701c781ffc12ca0df3009480482039f08bd04618233c11760a9b02b381cdc142e0431033f82a7c13fe0a0506ec8114c1b62120f023e8119413560d42806dc22f4118608cf045d82a6c0e6e08df08c28191c091a13110722823420157001d000c822fc142e08cf045e822ec118600ab054d81f4c039e13bf006d8237c1192064709754073e015607d3045e8230c119e08bb054d8073c121a001d02b380064117e007304aa84fac142e043106b583dd411720535092582e5c136a09e507418018402de058703fa817fc11be0247011d8234422e608d682ffc12342621058784f2826d40fa608bd04618233c11760a9b045f801cc27d60055002b82dc40f5e090704648306408fa07e906d18059411a10535805581f4c117a08c30467822ec153601cf0486800740ace0801039b80064117e007303fd8255427d60a170218835ac1eea08b9047582e540bba08d102c38053c02e2016f046b800941d060d2b00088281413e209fd033f81a040c8e08df0123837bc0f6a05ff022c82b3c097a0535046a8001c228505ff821d810dc119208c7001f8001c17ad05dd854d81924185609ff0502836c41356110882c3c233c118608d107048091c049608df032381234257900ab80e781fc4121a001d02b381cdc003208bf003981fec12aa13eb0218822f41ad60f75045d822e40155) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8d500e6800440ff613eb03118142c0a1a0e6f03fb813740fd608d3046b82eec1db90453800d82374117a08c3045d8233c08620017006d82344154603c7007b84b3411aa01cd01e5842440ffa07fb04aa84fac142e004502da82d0400e6050b073781fdc09ba08d3046b824341f5203e380c383a0a01ef03cb0008822f4118608bb0467810c4002e) (ReplayFast.packedGroup 1 0x39b0db1022f8281c128a08b906b583dd4172a1383045f811f41192003903e581324259a))))
def a8 : List (Nat × Nat) := [(11,0x7083041680910340104068011), (13,0x7883841820b40488104068011), (85,0x8003841ae0d506802800c005d), (109,0x3401820b405002440e20690248104068011), (123,0x1c20d006082d015c0910478104068011), (136,0x2aa02d015c0a804502180dc06801f00e00680300148038014008), (170,0x1fc0df06d035819c08f), (215,0xbe820008203e01e00e0060020), (223,0x8c83401600a004602200a00300100044018008), (227,0x12e05701b808e03e01800bc01c007), (230,0x1d00e106c03401920c206082f01720b405802bc1520a40510280124091047823011408804302140e204802080d0050011), (231,0x1e20e807083041680a904881c0068028), (285,0xea06d03381960c20608244082011), (485,0x1c20d006082d012208f0438104068011), (488,0xbe03f01a80b403c8134082034), (497,0xa683401600a004602200a00300100044018008), (553,0x1f20e106803041680910478104068011), (750,0x2000f106483081600a90510280124091045021c0e0028), (767,0x3e41e20c10548290110028)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c5046880adc129e13b1045e822ec073a039304708238c0bf20edb03138234c0b9a05df00968323c158e0e1b00b98114a0dd70733037380e74072608e104718356c1db602e90374c260c11a506e7839980bb419fe094504c1826040d0e08d304708197c0dc30a2302ed84fb20db7054d045e8230c119e08bb054d82314129e001b02188189414d605f9047180e4c0d6a06c0836cc0bcc05f606cb87ad829740d93043900b041b0605da0cff04c18260411a60f05047041ad6142e04310467822f4117608c3016480b2c118e0d7f01dc827c4132a09b702348397c1325069f82de808fc045a0bd7031240f260e6608bd04618233c11760a9b046282344056e094f0546822fc00360a17021880714079202f300b98067c0b7a023f011c808b411ae08d9035581a7c059e02cd01638231c11c604ab0357c17cc0d4f06a7038341aae073a039309d5823841e1608e2834fc0bb419fe098102b384c52079308d100e281ccc117a08c30467822ec153608c5015b82a34117e00e504a784ec4142e043106b583dd411720d3b024d83d6c0ade0a5d02298231c0946124b049c81104120a04d101e58051413de0a21050e811bc08da03c901da80b3c139602ed017880bec15a6016102de829aa029708bd04618233c117603ab054d8231411a202b70546822fc01ca094f09d88006c142e043101d18091c097a01e500a582354033e017309e18126c0ade0a5d04638128c12720441017280bb40e6e0567034ec48f42889019f846884ec4117a0d6b07ba822ec11720d6900b08234c028a0e5d05ca4052e11a203ab00f2810c4003608bd04618233c11760a9b04628253c151a08bf00728091c097a03a3015b84ec40d2e017300a580584111e019f067f41a5e118a08bd06b583dd4117608b909e183d6c0d2708c70344c2e5c0cdb09b506bf4052e11a203ab00f2822f4119e08bb046182a34117e0247054d82314056e13b106b583dd41172017300af8052c137209950300c458c11a5014b846884ec4075601e5045e8233c117608c30546822fc048e0a9b046280adc02e6016100638029c0a9a0431000d8253c01ca04bd01d18285c1ad60f75045c82c641afe03db05ca8231c077a03b700428052c0292090705eb8015c00d6006300878180c017e02d10164824c4124a053d047180b9426fe088b038f8454c0d0e09150523847b203cb08bd04618233c11760a9b046280adc151a08bf007284ec400360a170218835ac1eea08b900ef80794038a01d3046a8234c13720e5d06bf80f6c21220b95046380ef41336008509e183a24067203550300823640cab01490315c00ec17590601847082604242e08d7097b84a1c0e66059f06ff412f6118a08d1015b84ec4117a0d6b07ba822ec117202f3017d84f0c1eb60a5d04638492c172e090904da805841afe048d80e282352075708d109d88006c142e0431045e835ac1eea08cf045d8230c11720d3d07818234c11aa01b9007b8260c01b603ab025e8161c117e0601084c8123411be115d090f418060b0e08bf04698260c12ae08d1046a806e4117a08bb08af8237c091a0601017480b94059a02c701ce8231c11c610a304704180611be048d03998217c0b0e08bf04c182344037213b1045e835ac1eea08bb045c80bec06ba038306b4816f40472022d036981b4411ae08d9035981a9c10ca0e2d03588238c11c208c901c980b1c12ca106d007c8179614ea062882c3c496c270504bd8468810c4003600f7006d80eac142e0d3d04698260c12ae08bd04618233c11760f03046a806e427620d6b07ba822e4118a04bd09df8487c22be02f3017d822fc0a6b0f5b0261c15bc14ba124b05cb8248c121209b50984412f611a208d50469806e41306027304638255c276208bd06b583dd4117608b9046f812f405d202e5016380e74074e03cb04718238402e604ab0511835a415f205bd045f808e4045a08d7078682362097b08df03998234411aa08d300dc84ec4117a0d6b07ba8233c117608c3045c80bcc05f60d6902de8114c0da6049b0358823642172022d046b8335c117d049b8462822f41ad60f75045d822e41192114707354114e118a08bd06b583dd4117608b909228120407ab0e6b046440f2e118a0957045e835ac1eea08bb045c80e74022e03930470839ac11c608c902408428a04e70957016680ba404e600ef046f40eae142e0431000d834f411a600f704c18255c117a08c30467822ec1e0608d500dc81cdc0ace1031089882b34270a0d8b05ff831ec135609fd04db8231c272e068700ed809cc11be00ef017680e74072608e104718195c0cba0a9905ed409ce12ae13bf01d1801f4278501db8431836c201ef0a170218823740e6e0eac806dc2344117a08bb0461842d4056e08c50014c12342131001b850b8233c117a08bb046184fac12aa001703fe8006c11ba00db00148157c0ab2054d01ea82344216a08d3046a80adc121a13830462822fc091a12eb003982c0415d608c903e5846ac118d00db800d82374002e07fd03fd8285c086208cf045e822ec118600db046882a8c01ee0dfb01f08234c122209f104fe826d4136e01db04c18264c1c0208d901e58142c1c62050d03f4823540fd609b302298001c059a049b01d581ccc0e3e08df047180c3c04e60f88824dc1fec08620623031281fdc0ff20465864c806de036e01a28229c231c08de04bf05358397a079708b9045e835ac1eea08bb05cb8233c11860993046e8076c12aa13eb02d3816d40b6e08d7046f822fc0276002f09df80e8c05660073072782e7c118a02f1003080494126a0b390a1480094024201cd80588231a01ef08bd0461822ec119e0431000b8006c11ba00db046882a8c0ffa13eb06b583dd4117203c7000880f2c21220b95007b84b3411aa0453046f84efc05661383046282bac117e09e5023e801cc1b6208c903e5800e4039a07f502ce8507408bf014d046c40736078e0a17000b8006c11ba0453046f80acc118a08c3007b8233c117608bd03fe810c401b608d1055182bac098603cb0848827940399) (ReplayFast.packedGroup 3 0x1bb6117a08bb016480b4411c605f90559841c4191e06c7836381c1a0dd704310468822f4119e08bb046180eac151a08bf00a58237c0e6603c9046a815340d3e0a9b046280adc01ca094f09d88006c142e0d6b07ba822e40db206eb01d38226c1a0e06e7037e823820dd708b9045e835ac1eea08d109d88230c119e08bb01d582a6c118a094f0546822fc01ca02b702188052c11be073301e4823540a9a069f036c8006c142e06db02cf816a411b208d7037581bb40dfa08e1059b848f41d161153058c835fc240608d305ca8231c077a012d004283eea0dfb08bd04618233c11760a9b046280adc0dee02e5089c8251411a60e5d02ed8510a0def123d06ac41bb60e66))
def a9 : List (Nat × Nat) := [(13,0x3841820b40488104068011), (20,0xf907403041680a9051028012408a04400d0050010), (109,0x1d00c806082d014008803881a4068010), (123,0xe8070830416809104401c0068010), (165,0x1d00e1064030416809103c81c4082034), (207,0x14807083201680b005002440d0058028013c068010), (219,0xa683380dc05e028013c08c00e), (230,0x1680ae03780fc06800f), (237,0xf107403081820a9053029014409204882280e2041), (242,0x3841820b404882240f20710288124082034), (313,0x3c01c20c105a02a014007103601a00a004f024810406802f), (469,0xe807083201820b40488220082034), (484,0x3e41c20c806082d0122089038813c082034), (485,0x2500f906082d01600af05402801020710340104068008), (490,0x55409402d81680a804501a007003401800a4014008), (553,0x4a01f20c105c82d015006802080d0060008), (559,0x1ac0b4027811c068007), (562,0xce06601b80d805e02e014009e04d023011001c00c), (582,0x19c0b40388144092034), (589,0x12805b02d015006802080d0060008), (606,0x2e20e106402d01500a004881e40e205801c00d0060010), (609,0x2aa05202500c805a02a013209104502200d005002480e00680300148028010004), (666,0x155029012806402d01500990488228110068028012407003401800a4014008), (707,0xe105a02a4132034), (754,0x2fc10007f03841b80d805002000fe076037018009e03e), (768,0x55406602d0114084024811406800a), (789,0x129043015c08c02600c8038010007), (810,0x129043015c09202600c8038010007), (822,0x38419e0af050024410a010), (836,0xaa80e106782bc1400910450040014004), (841,0x2aa038419e0b405002441140340170040014004), (843,0x2500e106782d01500a004881e40d004901c00d0060010), (846,0x2000f1074034017c0b005782980de02e), (847,0x4001f20e106802d01400590270124068019), (851,0x8003fc1f20ee06f035c17c07e), (853,0x3841b00d706a82d01400810388180082034), (855,0x8003fc1f20ee070835c17c07e), (858,0x70836819e0c105a024411207f03881bc068010), (864,0x17007083601680a004001c40dc0680300140068030), (867,0x10007f83e41dc0de06c82f817207e), (868,0x15502900c803401600a00490138028010004), (869,0xaa8148094032015006802c014009203801800a4014008), (876,0x5540b8832015006802c014009203801800a4014008), (877,0x5c02000e106c033c1820b404882240e20680300140082034), (880,0x8003f41f20f107783981c20cd06082d00f8034), (883,0xb803e41d00e1068033c1820b405802000e206e0340140068030), (884,0xcc05a01c40da034), (885,0x1d00e106403041680910388140082034), (886,0x10007c83841b40cf06683041780b40580280138071037818006802f), (891,0x4001fa0f1074034016006f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13b1045e822ec025a0131046b830640b5203ed001e8012c02c202fb017480b94058e00ef81ce8453a009708bd045d808fc045a08d90314817b4218e0f82801ec1724218e0ac48005c22f4118608cf050b8006c117604310781834f411be01bd004e806e40e6613b10045835ac1eea08b904a4803bc0ace08dd04c180b3404e602e902c3811740c6e02fb017f822fc033e05bd011f808e4045a08d7046c8012c21220b9504da82794028a000b01ef84b4418c611eb0098817dc1832062902b9815ac0dae058f0358800f41c05004b846e8237c0b7a023f011c8235c045a08d9035580b340372094904c180ba4070602fd017c84ec413221169090a8243c025e017f09688060c0bb2017700cc806540c520b230876817d411c60691007d8238406f20965012c80d1c26fe006305df8012c024100ef84a48285c0862001b069e806f4013a01b9039984ec4117a0d6b07ba8233c117608c3045c8362407b20a8f05ff8264c172e091104fe826dc1352012f0077823741d5208c5089b8095401ca0e770743805cc031208d700cf816a4047e0157078a8238204ab0d87045f403be075a0949004e806e42762008b02188233c117a08bb04618260c059a02550323818bc118a00ef089b80bb4073a0117047084284012e05e10182c06241931025581668260c129201bd004e806e40e66008b000d8285c0862027301748117405f602fd06928067c1932085f02de8076e2892062280dec02740372008b000d810c4119e08bd045d8230c0abe0aa30326819141b1608dd04638260c04e5009d80458006c142e0431045e835ac1eea08cf045d8230c117208d102af82a8c23b20c3b074a8362c151e0993046a8234c118e09a904a48027411be064d0322816d42782064f046e844dc037a0983016680ba405e60e7706b7822fa013b0431050b8022c11a2055f045e8230c117608cf05518006c1d2a0d8b063d822e41ad60f7508ec82e5c187608d508e982444151e0c8104c9826ac135209ad01d680274118e08d305ff850bc277e01db046b831e4027605b902db822fc005e027d01cc8441404aa0f87044f840a204fb13bf0a178252411a608b9045e835ac1eea08bb05cb82384057602b500de8260c059a03a3013e80bb2057708b9045e835ac1eea08bb05cb8237422f2064b0462834741d0d027d81a080bf411c213bf046980ad4037a098301d180cac2166027b899081bba03b70431050b8022c11a2055f045e8230c117608cf05518006c1d2a0d8b063d822e41ad60f7508ec82e5c187608d508e982444151e0c8104c9826ac135209ad01d680274118e09490469826dc17fe05a700ed8238417ca0f1502ea82af417fa0a7d01d2822640c5a08dd04718327c1d32027d0166829ba03b708d1045e8230c117608cf0551810c40036055f054784764132609ad02d38144c09be13bf050b8022c1d2a0d8b063d822e41ad60f7505cb830ec11aa11d3048883204135609a901d680274118e09490469826dc130a039900ab80bf4031201db015a806f41ca101db8468850bc117a08c3045d8233c15460d6b07ba822e411ba0cb1032482314034f0d1d096e4055e130a0c99065484c5a013b08c704a48234c11a20733038f81cac0e6e0739025f8132411be08e3064f8238411ba124305aa84efc058e0ef104b2806f405ea02fd01ae80e0c1ec210fb005c83de4124a08d702d38144c09be0ca907ab84d6c26fe08c9023b80c4c21e1008b800d8285c086208bd06b583dd4119e08bb0461822e40116055f0551847641d2a0a8f04c982e5c11a609ad004e8517c185a0511097782f7c02ae08bf02dc8338c11be08d70395800bc02f30f87047040276013a001b045e8230c117608cf004582a8c01ee0a17021883a5411a60983061d82354037a055f054784764132609ab06c58231c1ad611d304fe805e4118a02b70139405e610b20db080abc0274003608bd0461822ec119e008b0551803dc142e0431074a8234c13060c3b046a806f40abe0a8f08ec8264c075a09ad06c58231c1ad611d304db8244411720f7505cb831ec17fe145f06168144425de0bdf045f816e419c61103046f8235c147203a30017839041cc202fd04708052e216606ee804ec10c4117a08c3045d8233c01160aa3000d8157c151e11d904c9826b4135600f704ab8285c1d2a08d306b58474c13fa0911045c83dd4172e088700ed8517c1c8e0bdf0462822fc11be08d7068e803942829008b800d8285c086208bd06b583dd4119a08cf045d8230c118208b9046884ec407560a8d054d822fc118a094f00728052c11ba073702b382c9423e60a61033f82a7c11c208d30502848f4163203db084882e5411da099700ab8027411aa104100a2809ec11be0399015d8091c1ad2017100b980cf4036a056f052e82d3c065601a70490824140116030500bc8015c00b20bc9003583da204f708d1045c822ec117a0d6b07ba82e5411aa01450469823840e6e08bf007284ec404f608c708f38021413c205390268808fc00ee04810a0e81bae007208c8813dc2344117208bb045e835ac1eea0b95046a80514247a0737045f84ec4119e066103328119c1dc608e30268812041192114b001c829cc175e0bb707018355c21c20c63046c809ec0b17059f02c5414e6138e09bf04f18062e0c4e0d2b08c34027612ca08dd02b382a7c247a08d3046280394129e13b108be8199c077a053904718327c118e03890042802dc018e012900c58027402420937003b8406c05d70d2b046b4055e117208bb045e835ac1eea0b95046e8159c153e123d046280394129e13b100e8806e411aa117d033380ef40a720c9f0463818940c060085015d8055c016e08df05d88167c0ba1014b845e8233c117608c301d582a34117e0a9b046280394129e08d109d88006c142e043106b583dd4117202b700a58237c0e6603c9046a815340dd601df00e98234c13720e5d06bf8480c21220b95046380ef4076e099704cd834ec1b1a0e89097280bcc287a08e101ce826040dda060301758327c0cc611528376c1ccc0dd9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8e301ef842bc07260a0101728414405f602fd00cf805fc0b7a05cf0025405de0b0e08bf00458237c08ba08bd04678006c086208bb04618002c118e0d8b02b3823741306095700de80274037213b1050b835ac1eea08b9084882e54136a09e500a280f7c076a0131096880594058e02fb047180b94214602128098c23741306095700dc8237c0e66) (ReplayFast.packedGroup 1 0x2ef0d3d046f806f4013a01b903998022c0b0e045d045f805dc22d20f2d01d78243c025e))))
def a10 : List (Nat × Nat) := [(5,0x70830416809104401e00d004f026810406802f), (30,0x8003841ba0d506082e015e0a004f027012408a), (37,0x2000e106e03601820b805a02bc14009c02c8124068019), (69,0x3a01c20c105a0244082034), (78,0x3841820b40488120082034), (119,0x2000e106a82d013c09c049022810207e03c01c4082034), (152,0x3c01c20c806082e01680af052028013c08c04402140f006802781340920460228104068019), (165,0x14c08003f41e80ec06602f00f806c02a814009a005), (171,0x14c08003841b00d5068033014007d027813408800c), (187,0x3c01c20c105a02c015e0a9050024812208a04401e00e206c034013c09a04101a00c005c010), (188,0x3f01a80b403c81600aa04d0220104068014), (197,0x8003f01c20de06d03401980a004e01f40c004d), (211,0xaa812806a83401920c6054022811007901780a403200a), (222,0x3e41c20c906082d01220680278134082034), (237,0x2000e106c03401680a0030017409a034), (317,0x2000fd07603701780b403e01e40ea034), (318,0x4001d80e907083301920bc05a02100f807902c015409e04101a00bc03200c), (349,0x1fa0e90708324168084038015409a03801a00c003200c), (373,0x10007083781a00b405001800a8034), (386,0x9483300d805c027813408800c), (668,0x4001f80e1068033014009f04781f40c004d), (709,0x7c83d81c20de06b831812c056), (885,0x16c0b401a006402e007)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x143839b8159c142e0681091e82354086208bd06b583dd4117608b902c8823640286030f013b8238c03460ca3038184104118e120b08188113c2785023982188285c00360567058c826dc0e6e1169004e8397411a6012f0487806e40116000b015e822f41176095704c180e8c11360673064c80bb4112a02cd01638189c118e08e301d78086e1b860af0810ac4ec411ba01c184ab846d20077009d00458142400160249046a80af42762001b050b810c4117a0d6b07ba822ec11721091001d834f4226210a704698237403820d6904c180bec243d003b8848826d4013a008b02848002c0d9e0249046a80af4277e001b050b810c4119e08bd045d8230c1536099b078c8159c00760173019c8067c037208d307448293c11c20ea501cc8064e169e08d6801dc006c0862109104da8285c0016008b0367802740a1202bd045e8230c119e08bb054d83c640ace03db039b82314129e09990546822e41ad60f7505ca82354277e13b109e1815bc14ba08c7049c82414076a0193001d823640b2a0591010a400ee11aa08bd0467822ec11860a8d045c835ac1eea0b95054d8002c277e08c5004e8022c057a13b1052e824140326001b021884244136a0a170367814241e32056701ed84f0c118e03b500468253c1eb20b6302b7824e40e6e099b04cb82664028a003b02c181654042b0627046b8016411c201c381cc83d7200b30a4d0a13400ee11aa019304638159c0e6e08bf004e8022c0a12000b036780924057a001b050b810c4119e08bd0461817140b021229001d834ac00b2003880c9c22fc013a008b02848002c049202bd09df84ec400360a17021882b4c0386017100cf4016604ee0a2902f7815ec11c6132101c780c3c1966121c801dc231c0e6e13bf045e8224c1a560891001c817bc11c6038f0187832cc06590039852f819942349000b804e84ec40116001b050b810c4117a0d6b07ba8233c117608c3045c8237c0e66016500058234c0ab209b9069e8397407b60aa3054682a6c21220b95045f823141332099704cd80394129e0d8d001c823540792104100a282374149e0f65034083a940a5a05cb046b8290c23de0c75044480c4c156a06cd02cf8236400760059024d834ec1eb20a5d046382d8c011a03b508f1833ba00b308d9045f808e411aa13b1045c8029c02e6021b08df8058c0326005900f9c07cc0429031384f18472417d611e6801cc002c11a609b902ac8285c0862001b069e839742122099b07448238412ca099706c6822f4118608cf045d82a6c118a094f0546822fc01ca08b906b583dd4172a03db00458027411be0165039984ec41afe03bd01db806f4287a08c700538049c010a0655046c817c40b3e0ab5003b82b4c073e0039009082324021601d38240813420017008b004e8237c02ca0733000d8285c086208cf045e822ec1186000b046a81534245a0aa3054682a6c117e08c5007281a7c129e01bd0179805cc0572006300e981b6c11360ea28031c027401160165045e8230c117608cf000d810c411aa054d050b848b415460a9b0546822fc118a00e5039981a7c129e01bd00b980ae4014e13b106b583dd4117208dd0031823b4132209b5092580f6c1afe03bd0463802140caa08d9081080bfe03a20279885882b4a00c7008b046e818ec013a0165045e8230c117608cf000d810c411aa054d050b848b415460a9b0546822fc118a00e5039981a7c129e01bd00b980ae406fa13b106b583dd41172099305cb83974163209a504d18243c025e0e29074383b64140a09b700af800c411ae06810656807441a560f15091e8395411c60b2107ee82f5c04f205fb047081a2c0712144904898332c130a057d04648018c14b202d3824f811ea057308c509d8822f41ad60f75045d822e40b52059f046b82364025a016300a482e54249609910125c243c1d0d01bd846284ec4117a0d6b07ba822ec11720f5b069d81a4a02cb02b909284002e013a01b9046f84ec40116001b050b810c4117a0d6b07ba8233c117608c3045c806f400160a8d054d80f24117e08c5046e80394129e056700b28092c0d8a06cd02cf835a402e60f5b024d834ec1eb20a5d092582e5c22d208c705b181104120a09b5023b80f6c045b03b508f14059611be01bd000580f2411ba0567045e8230c119e08bb054d82314129e0a8d045f80394013a01b9039984ec400360a170218835ac1eea08b900b2835a402e2017307ad8114c1a760f59052e8492c172e08c705b182414136a04d1056980f6c14420a1d0535805de076a09ca80b2c237c037a000b01e4823740ace08bd04618233c11760a9b04628253c151a08bf03998027427620431011f808e4045a0b2103128235c11b2144902eb817540bea05f302fb83e0c11c208e304898287412ca098501c48018c2416003d00858127c118e049b016980d5406fa013181bb82c5400d706b305604018e11c2038904b282314129e00e502408114c1192012701aa83794069a006b0031850e2001708df00de80274037213b1000d8285c086208cf045e822ec1186000b04638362c0ace08dd04ab8260c02ee025900cf816f4026204910229822fc05e6023f011c808b405ca08d7035582362026308df02188285c003601bd004e806e42762000b0463822f4119e08bb04618362c0ace08dd04c1805dc04b2019f02de835ac1eea08b90098822fc28ee02e900b282b1c028a08d9017cc2a14172902e9845e835ac1eea08bb045c804b4025e08d7012ac0f9c172d0131846f810c4142e001b00de80274037213b100058231c117a08cf045d8230c1b160567046e8260c02ee025900cf816f4118a0957078181ccc1ad60f75045c8095407be03af01da84244172a014508df8059411ae013104fd82c34007a004a812cc237412ae02fb00b980f2c05c90255846282374130601b909d88285c117a0d6b07ba8233c117608c3045c82804122209b502688264c172e04ab089b804bc11c613ad00ccc0b1c05d10177845e8233c00360431045d8230c001608c706c58159c11ba098304ab8285c02ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8d5045c806e4117a0d6b07ba84ec411760d69017d806440472068105008243c277e0c9900a180e3c073203a5047182384034606f905414050e11a6090f009782354117201b9012481424117a0d6b07ba80af4276208bb06b48064419320567039b806d4067a01730367810c40656032d09908050c0346027786548410c11c101a3846980f940c4d) (ReplayFast.packedGroup 1 0x1bcc22f4117608c3054d8161c0c7e1385045f8443c286d035d804e8002c011602bd012481424142e0431000d800ec1cba08d308b4804bc042a073702b382c64140a))))
def a11 : List (Nat × Nat) := [(5,0x3841820b404881e0082034), (28,0xf106f83681ac0ce05f02c015e0a604f027012402e), (29,0xe106c83381820b40488218082034), (44,0x3f41e20e106e82c015e0a404f024811808a), (49,0x1f20e106082d01220700270134082034), (53,0x7c83d01e20d806b82e00f0077), (152,0x5f82f80fe07c83c41b00d706a82e010007f03e81e00dc06c02f017007c03c), (161,0x7883b01d20e106c83381980c105e02d012208003c81c00d804901c00d0020005), (178,0x7c83a40d2049), (187,0x6d02e815e09c049024411e08a), (201,0x5e01f00d405a02000fa0790340124070034), (204,0x17007801fc0e206c034014009e030), (209,0x14c08003841bc0d006602d014006c0300140068005), (222,0x128070833c1680a805002440d004901c00d0060010), (224,0x3c019007903881a00b004d0248110082008), (225,0x3f01f00dd03e81e40d806802a8124082038), (233,0x8003e41820be05e02dc1600a0), (249,0x2ac0d602f01600ae055023011402c015), (266,0x3c01900b403c81a00b004d0248110082034), (269,0x3fc1dc0e106f82c015e09c049023811402e), (278,0x6b02bc130097048823c10c016), (284,0xb805301e20e106082d0122087038813c082034), (293,0x2a010806802a81340700300148064010005), (298,0x15501aa09904a8228014004), (300,0x5241f20f006082d01600af05402800d80680280104068008), (315,0x29810007a03b01980bc05a01840ba04f026811006800c), (316,0x29011806402600d006102c014009204101c0064010007), (348,0x5201f20e106c83201680a8034016009a04901c00d0060019), (361,0x6082ec1700b7059029812c036), (372,0x2d0132095026812408a034), (380,0x15501b00d705c02801320910450060014006), (383,0x29011806402600d006102c013409204101c0064010007), (393,0xef07603841be0ce06683101820b0052027011e08c043021409800e), (430,0xe106c83381820b404881b0082034), (444,0x1fa0f107483981c20c206082d01520a004e024410e07c01a0054020005)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e302fc82cf40cc60c2503838491c15890031845f80394129e08dd050d8159c001e08bd06b583dd4117608b9069c846ec0d020d21033f834bc118e08e3064f8191c11a20d3b00538049c1be2011f05318235c128608e102ea84fb2003708b9045d822f41ad60f7505ca844dc1322124b04a7823741436056700078233c1186122d072e82c6415460a8d054d8234c140a09110468822fc025e0d3908dd81a040cfe00e5073b8238c193e0659091e83b641c520e87009380df4006208d7000d8237c0b520c750345815e40baa08e104b2800ee0712011c800dc238c071e12250994834aa001f08bd06b583dd4119e08bb0461822e408620a17000d8022c013a13b1000584efc057a000f02a6848b4151a0a9b045f82314129e01bd01be800ec11ba073700f28234c038a01d1003182e5424960991058c844dc121e129905028235c1a720cad0340834ac11c60c9f091e84f2200c70431000d802740116000b015e8003c117a08c30467822ec0a9a0a17091682a6c277e08c504a7806f402e60a8d045f8091c27620aa300f28234c038a013f00b1800ec0372006300e8823740e6e03390053835ac1eea08b9047580524120e090305cb82f5c00ae09b5069580464021e0d7f046b848740c0611b9091e829341fcd01c580f28234c007608dd039b810c40036009d00458002c057a000f045e8230c119e08bb02a68285c245a0a9b09df82314129e01bd00b98029c151a08bf012382a8c27620d6b07ba822e422c2016100e2804bc2496014904838236415a6102080f2c00ec11ba0737045e8230c119e08bb000d810c4001e054d050b848b4153608c504a7802740116000b015e84efc27620d6b07ba822e413720e5d052783d0424060d7f05ca81a04193e03bd091e8180a038b08dd039b822f4118608cf045d810c40a9a0a17091682a6c154602bd0367806d411a609b905278480c0d020fc7059a400ee0862001b004e8022c001602bd0007822f4118608cf045d81534142e122d054d84efc118a094f00de80ce402e602f30546822fc048e0aa309d880e8c03ca116100b0800ec1e36121d039b8226c0cea0883036d806d411a609b90744839f426d901b5845e835ac1eea08b90096804bc11ae124b02ca846220077009d00058006c086208c3000781534117a0a170467848b403ca008b015e822ec153613bf04628253c037a02f3039981b3c113a06da8007c02740116000b015e84efc2762001b050b810c4117a0d6b07ba822ec117208d500da8237412ae01c501ce834f411a60e25017980bec001e08c50124829740ade0273092582e5c121209230a17826d42612115f045f4003e013a01b5046e8255c00160a1702188006c073a0d3d04698389405fa02fb04c182354038a003b004580af4277e13b1045e835ac1eea08cf045d8230c11720587045f8091c1ad2055f08ec8474c110a085906c582a3c13260b970488827f4001e012f06928238c193204c90a2482ca204e701b5046e8285c0862001b01ce834f411a60983004e82354038a008b000580af4119e08bd045d8230c2552027301d5c362c118d039d80da8237411aa009d00458002c057a08cf045e822ec11860aa3054d80f241e3101b5801d82354013a008b000580af4277e001b050b810c4117a0d6b07ba8233c117608b9039b8159c036a08d304dc834f41cba0a4f01ed842442082099704cd83d941d4a099906c683a240a5a05cb046b823840706068101898290c156a03938444847ba0707039904c08228c1eb901b582b3800ec11aa000b004e8022c003604310467822f4117608c301c1806d41306088d01c982a6c16e60633089882b3422d20911009780d72072708d501c1806d40ace003b021881cdc11360625044b8188c112a0a6b04468022c0ce6009d04438002c0746095700dc80af42762001b050b8233c117a08bb0461823140726019f05348091c11b208bf02f982a34198a08e30898840c41b16047f016380ecc118e0bf3046440e4e118a000b01d18260c12ae009d00dc8022c057a13bf09d88006c142e0431045e835ac1eea08bb045c80bec02e6019101768092427860a5d004b839ac035a02c7092582e5c118e0b630046824dc07b608e301da805fc271e0a5f009682c3411ad0383804e806e40ace008b000580af4277e13b1000d8285c086208bd06b583dd4119e08bb0461822e413e60a0505ff819c416320cbf055182a6c172a08bf04628091c129e0d6900b984f0c14ba0e6b046382d8c046f008d0236406d6013a08d500dc8159c0e6e003b00458002c057a13bf000d8285c086208bd06b583dd4117608b90690808dc036a08eb0487804bc172a0e5d058c826dc06ba024900b98062419321449031182214047a019e81aec06e40ace02bd09d8810c4119e08bd045d8230c153605870324818fc270a08bf01ae8091c1539035d839b8233c117a08bb046183264289211b703118235c1952110d047040926118a023984a783d6a036b073702b38285c0d02123d004e823540372003b00458002c057a13bf09d88006c086208bd06b583dd4119e08bb0461822e424960b9700a2826d421120cbf01ed82a8c153608bf082082314048e0d6900b8805cc036a13c3052e8318c118e090506d382b4c18ee08e2811bc06e40ace0737015e84ec4142e0431045e835ac1eea08cf045d8230c11720933049c824fc130a08e1051184a6c0baa08d7011b804b40472124b05cb8051421120169054d805cc0add023984708230c119e0a17039b8159c1446129b02ea8235c0bbe01b909d8810c4117a0d6b07ba822ec117208eb047682e54216e02150462815bc1d0e0173045f8067c232e0a8d060282362042b08b9045d822f41ad60f75047582e5411c213b108bc80de421b5003b846a802740116000b015e84efc2762001b050b810c4117a0d6b07ba822ec117202490284800ec22d20e5d0469806e41ad2012f017d805cc03220215039b8159c16320a05011c8348406ba093904c28436c06f2093302b740de611c20431050b8159c163209b708b48233c06f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11981968083c11b1010f889b8253c117a0d6b07ba822ec11720a05052684ea411c2009d873b8018e024e0de28018c006c085608bf00728106c249e08b9045d822f41ad60f7505ca844dc0762099109258253c11ba056700078233c1186003105028293c14960a47052684ea411a608e1073b8243c12ca012707438046c023e0e21046b80e240b52) (ReplayFast.packedGroup 0 0x13f82258020c266a08d104648234c025e024705b58058c00ae))))
def a12 : List (Nat × Nat) := [(7,0x1c20c105a0244082034), (13,0x2000e106782d014009103801a00820340148040010006), (24,0x2000f9070833c16809103801a00820340148040010006), (29,0x14006001fc0fa04101f00f0070030), (49,0x9483000fa07902080c0040019), (78,0xaa80c005402280fa0790340104060029012008003200a), (135,0x7883b41a00c005a024411c08703c81a00820340148080032010), (140,0xbc03e01ac0b404001e40d005802380e0068017), (159,0x15f82f014808c03e01d20cf06402d0152098047022010e08003c81a007003401780a404e02000c8040010005), (218,0x70836416804d024811c08a034), (266,0x3c41d20e607083041680a904881f00e006802c014009a04901a0090020005), (283,0xee05f02c015e0aa01700a404e007), (284,0x9402a00d004902080e0052005), (292,0x12805a02a00d004902080e0068005), (430,0x7883a41cc0e106c03301820b40548270122079036013c09a04902200d002000c), (444,0xf107483981c20c105a02a412208703e00d002a010), (449,0x7e03c41ba0c103e81e40e206802a8124082038), (457,0xea070836819c0cb06103040c2041), (469,0x6803081680a2050024812208a04400d005c010)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8bb045e835ac1eea08b909c18231c1a760173006b8232c142e08cf046182a34140209b901e3826d4099604cd04698264c08fe010900ea823241936031100418402c019e08d901fd83124256500eb891e822f4118608cf050d822ec08560a8d07818232c272a08e309f584e0c24b608c706b583dd4117208d103228237c01d60d3b006b80444241e0a0104da8132c1326047f02758232419360acf01888020c15a200ce8088c4fac118e0947045e835ac1eea08bb045c80044076201108075c23440b6e08cb045e8233c117608c30546810ac2706054d006f803ac01d208c90265839cc1402109101f08340c0a6e05128039c238c193e0072808ec0afc0c9608d08039c22f4118608cf046e8286c1176042b054683c0c27d6138300138063c02510027800d8253c11ba0a1b02b38003c119e08bd045d8230c018e01270039822fc08560a8d00598231c004e11bb03408238c193e123d009f8237c277e038f056a80474002a0bdc8013c237400e608bf0215822f4119e08bb046182a3401660127000d8253c001e0a4f052382934004e08e1046f82594029205bb01be8309c1dd6018f0471402ce1a720a050966401ce024e00a5000d8253c11ba0a1b02b38003c00e600e501238237c061e03b90333834e4153e0a4f05268191411a608e104688243412ca01d505968047c004a038900598071411c5030f8007823740ace0a1b000d80394048e08df01878327c06fa11ba8187c003c11ba0567050d8006c01ca0247046f801cc129e011f00c78259411c60c4d04704091e00e608dd095882384149a0c4d069c850c2025308df09df8006c129e08dd050d8159c001e08bd06b583dd4117608b900dc834ec238e07cf045f8009c00e611bb0340819fc25c208e3064f848f4089608d101c78091c15aa08bf03e7822f4118608cf045d82a6c11be0d6b07ba822e4024a033b00948015c065a07b306f980c3c172a03578638823620373094f046e8159c118e03b90333834e41b6e0a9f059f8112c088a049a8013c2374149a08e101cc82594149e08d309df8006c129e000f045e835ac1eea08cf045d8230c117208c70013806e41a76011d08e382a6c0246017501ab822fc23060073046b80f6411a205a701edc192427ad03d98486807540faa024701e5c3824075b10c909254009e149a08e101cc82594149e08d309df8003c024e035509588047402361183045f8327c004e007b046b816ac1dd5018f84638006c129e08dd0007804fc149e0a4705268238412ca038900a480474024a012300c78049c003608dd05278291c149a08e100a48253c0ace000f045e835ac1eea08cf045d8230c11720d3b08e382a6c0c8e07dd045f82a7c00e6065f066880eb411a20e4702da813ac09d213d705ca80f2611b203b5846b80896044a0b5281d6c234c121a08bd06b583dd4117608b900ea83cac004a08d70000816a40d160b950717844dc073b0dc104644052611a608dd050d8159c117a0d6b07ba8233c117608c3045c84efc01ca11470922822fc08560a8d02dd8335c257a0b27046b8191418ea0b95046881a84260e0fe4809fc231c129e08dd050d8159c117a0d6b07ba8233c117608c3045c81a040cfe0d2f091e8191c11a2013f069d8126c01ca1245045f810ac151a05bb020783d44164e03ff046c82e5402920001015cc021404e70bb1005b404fe11ba0d2f04688231c117a0d6b07ba8233c117608c3045c804fc01ca11470922822fc08560a8d02dd8103c1ea20b2701ff82364172a014900008058e010a0bac809fc0624024e00c7046e834bc11a20a1b02b3819fc0c8e0681091e83484129e000f009f8047c14c60943049e823840a3a13ed0469817540bc20b4d046b404fe118e094f045e835ac1eea08cf045d8230c11720073001380054117e00b7030182a340b76008305ca801e6164e08c8800dc253c11ba0a1b02b38003c117a0d6b07ba8233c117608c3045c8006c11d60b9704da832fc117e00e5009f8237c00f20d3908dd81a040cfe08c704718327c247a064700428180c1a7603bd00638049c07b60fb509278374200f3013f046f822f4118608cf045d8237411720d6b07ba8006c11d60b9704da832fc117e00e504a78159c001e0a4b05268238412ca01630093805cc00f20d7f03338493c084a041b054f8047c0236062f01c48238c0bf204b7084b401e611ba0a4d047082594149e08d3045e8230c119e08bb04da832fc117e0a1b02b38003c04e6037d058f8047c184e0389003c8238c245a0eeb0551816f4057208d081bec231c148e0a4b04678230c193e00fb007e830941aa10273846e835ac119e08bd045d8230c25f20647008f845f4193d0163846e8293411c20965045e8230c119e08bb045c835ac1eea001b047582e5c136a0cbf045f80394129e0a1b02b38003c037202730463802141a76009f054d84be412560d1508038047a027f08bd04618233c117608dd045c835ac1eea001b047582e5c136a0cbf045f80394129e0a1b02b38003c027e0a4f05268234c11c2096501cc8058c0372011d0094809cc118e0085069d8027c1536092b015ec3454017d0273847582e5c136a0ae901dc8199c15360d3b052e8083e011a0b3e80dcc2374037208e3064f8040401f601e581dc807460cce0db680dcc2374148e0567045e835ac1eea08cf045d8230c11720cb90331806e4118e03b900e2c12dc1b6d01b98331817e401f600fd069d83fb41aa10163847080e6412ca000f009380d541bc60b1f08c1801e400ee08d706bf834ac0bf20c9e809fc22f4118608cf045d8237411720d6b07ba8006c11d60b9704da832fc117e00e504a78286c0ace000f069c846ec0d0208c704718327c247a008501c7800c41a760d1f009383c92021f092d058f400c6136a0a1b02b382a6c25f20d15063f4006e129e08dd050d8159c001e08bd06b583dd4119e08bb0461822e4172a124b01d8844dc0036124f0215822fc01ca0031046f8043c1a7211bb033f8231c11c60c9f01c782b54024a0127019d805d40ade009f054d84b84027d) (ReplayFast.packedGroup 2 0x8c7000880ec41a76109105ca8031c0312033900428040c022200bf0164824c41fce09ff05018293c149a04cb05a58234c11c2047f099380e141e5608c9057a838ac227a025307f7840820207010304654042611960a17045e8233c117608c3054684e0c247a0667032f8231c023e03e100888040e0206010900c7c2324027f047f06c04047e27d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x983023f84eec025e08c900c484c9417ae01a28088c15342706125b0215822f4118608cf045d82a3411960a17078184e5411c6010904a884fac1ad60f75045c84b3407c2) (ReplayFast.packedGroup 0 0x11f850282804137209b503408132c099a0b4b046982e5c03c6081304128207c0716))))
def a13 : List (Nat × Nat) := [(13,0x80038419e0b404881c00d004101a00a4020008), (19,0x9484001c20cf05a02440e006802080d0052008), (24,0xafc0f107083081800ae0548288124091045021410006e02080f80700300178098020007), (57,0x8003f81c20cf05a02b813209103801a0082034), (60,0x1f20d805a028013208804380d8068018), (89,0x100078838419e0af0500244110070), (117,0x8003c41de0e9073038419e0b40570264122068024010007c034), (129,0x10005a028013207f02000fc06802f), (132,0x2000f1077834019e0b4054028013209103f81e40d004902000e0068011), (135,0xa0030010004101f00c0056019), (136,0x2000f1070833c16809904882300f20680248100070034), (142,0x1e20e905a01a4068029), (143,0x15502000f107703841a00cf06082d01600a8050026412208d04501fc0f206802481000700340148044014008), (148,0x12808003e01c20cf05a02440e006802080d0052008), (159,0x4001820be05b8280132040), (164,0x8003e41d40e106602d012207d03801a008203901a00a4022008), (177,0x129043011805e02900b0038010007), (199,0x10006082f81680a004c810006c034), (220,0x128080038419e0b404881c00d004101a00b8052008), (232,0x3c41da0cf05f02bc11c02e), (242,0x3c41da0cf05f02bc12202e), (263,0x7703b415e08e01700a404e007), (274,0x11804c015c0aa0380100064022007), (291,0x5002000e1068033c1800b405801e40e004101c00d0032011), (313,0x5702180dc04601f00c005e02600b0038010007), (348,0x5702180dc04601f00c005e02900b0038010007), (350,0x12e06802c015c091046022007c03001780a804c007), (427,0xcf05a029812c091044021c0ac034), (446,0x1f20f1076838419e0b4057010407e034), (462,0x4a016c0b403400e006803001780a4048008), (470,0xaa814808803200d005802801240600200088030014004), (474,0x4601a80b404c015c0700340100064022007), (484,0x4601ac0d405a02600700340100064022007), (485,0xaa814808803200d00580280134092030010004401800a), (493,0x1e20d806a833c1920b40548220090034)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a3834881a6c0655023f825b812ac2449019784c18065405da019d00cb80a340546018280cac0bf40606018300c2c0654051900ff8121808fc04a608e1051182314142213b101d2801dc277e024f046b85024030a1383045e835ac1eea08cf0461822e407160a4d0394803fc0a9e1043019b80cf40d32005707e280ac402be0161009780e3e120e124a81c5c4ec4277e08bd06b583dd4117208dd04ab80ac4071301c10712804bc05e202fb092580e1621620056811fc2314142213b101d284efc049e08d701298238428120d6b04678230c2476090d04aa844a405de0335007f8389411b900ff85118094c149a072907218410c01fe069b029f80cac249a113280f6c2314142a13830467822f4117608c3046882b9c0c920bdf05ae813ac212500ff85268094c2086069b034c80cac01f702b107e2403d611c60c9f007d8040401ea00ff021a8199c152603c309bf4059e118608bb0467822f4118a0a150465811f4255a08db011f8078400ea016f014b80bbc27d600e309e980a2c051a140900f68235402ce0d470470829340e520a2302678410c1e620b63034c8238c12960fc5015880c3e05920f1080b3c230c117608cf045e82314142a08cb023e84ab4047e08d3015f8238c04ce08d90527828540c1202f302718139c09ca016700af8264c09f6124d01588100c1b520683017ac1aec1ca902f38527828540a4e0a5b04fe826ec0a360993020184bec09f20d17035d836a2057f0a4f038e8339c0cc60f41050081a1c05820f9e80f6c236c03c20297046584f4c051614090146805bc27d608cf0705809ac04da08d9047181af40e3a0ce702538280c14020a23038381c2c11c20663032b84ed411a6052b0293828bc23de04e700f3c065402cd005b84628285427060061014b84fac03ce055702a28236c11aa0075011f84b0400aa005b04648121c080a043b00f684efc119613d301468382c04d608d9047180a160d7a0e1480f6c2314087608db050a8237c0c8e04570580827ec134e01ed0470833cc04d6026501368238c11b206a906d4407b60c8e0721034883b1c1eaa0acb035884b1a026b08ed0017804d4174501e384aa807b4117a0d6b07ba822ec11720d5f09b38446203ab0727094d832ea01c30943051182cb4119500cf84088209420b10083846e807a412b213eb045e835ac1eea08cf045d8230c117214090306803ac0baa05db01728235c11a602ef017e842cc121a0fd305cb82344010613830462822fc15ce0ced001283e2c002209b5050980f82010705db04698183427d608dd00418161c0fae08bf067683e2a010705db04698237403d20959007580b9405fa140902ea8235c1fa608d1045c822f41ad60f75045d842cc172e0fa908b48492c05ea02f301778177c0b9a060d09f58020c019e08c908a38452c1c2e00e105618232c12560d81064683e4c118d00cf848684fac117a08bb006783a04004208cb00008288c090601c588288231a019f08d109f58233c117a08bb0461826d4154607e302898142c147a00cf045f8039419da08cb0088c285c1d0500cf845e8230c117608d1046782a8c27d607c306c28468c008e12cd003d84c4a010708dd00f48256401d602e501798183427d608bd06b583dd4117608b902178501406860d3b0a0082324003a0ced04638285c14460d97045f4011e008608dd09c1822f4118608cf045d82a34085608cb050b83c0c12a2125b02a6835ac1eea08b90468816dc008e0083047183bb40bf208c9031685024019e08df09c380e84020f042f0075c260c130208d3006bc176c11c100cf846583bb411ba08bd04618233c11760a8d02158285c1e0601e903e1823440b6e138304a8815341ad60f75045c8364c09220d87069a8238423b607b7068380e6c11a6103b017e836ec23ca0ce305f74020e008608dd045e8230c119e08bb0546810ac11960a17078181534008e01e909c18254427d6125b06b583dd41172008306c98124411c204cb04c082804259a03e1046380044076202c906e984bb201070043046e81534085608cb050b822f4118608cf045d82a341e06004701c8807a40f8608d102db84e0c12a208df00418132c1b02040f05b68287424e609df07118272c11ae05c903164020e11be08dd01c884e0c12a20a1702158496c117a0d6b07ba822ec1172047f024982324256a042f018880ce427f6028501964011e11a205b7046e84e0c12a208cb045e835ac1eea08bb045c8189414d60ee102f884f1411c60491023f8124c11be08c9086980e2c256a02f3019c83b9c084e032c8021c22f4118608cf045d82a34085608cb050b83c0c27d61383092d81534272a08e30088823440b6e00eb0265813341696047f024984eec11be08c9006b80ce40622010700e2829ac008612cd04db83232008708d102db810ac204208d90464822f4119e08bb046182a342706125b02a6835ac1eea08b904638020c019e0e0500218011c289e0b950624818c4193501c584718237c119203110468816dc117a08cf045d8230c151a042b09c181534103a082501c683114016608d905eb8231c17e204e90041818c4019e0401062a403ae022208d102db822f4118608cf045d82a34085608cb050b83c0c272a08e302a68280c14020b6d050e84b341fba08c704128040c1fce0b250690803aa022308bd04618233c11760a8d02158232c142e0f0309ca8238c27d6054d06b583dd41172011102498132c1d6e0a0304a18280416da0a1d047080f84076203b705ca8272c023e05bb02df816dc0b5605a1046f8235c220a08d901c2844bc226a112707db4047e117a08bb04e58388c27d6054d07ee818b4255e081105628234c11ae023107de40446117a08c30467822ec151a042b04658285c1e06139509f584e0c24b6054d06b583dd411720111046f816ec16960491050082db4143a0d81096680f841fba13bb01d880edc102201e103e1805cc172a127d085640446117a08c30467822ec151a042b04658285c1e061395047184fac2706125b02a6835ac1eea08b900848047c0221) (ReplayFast.packedGroup 3 0x42e067a02a104678230c051a028b07cd850241f421321019580ccc0d861339038781a3c06de06f102008487c19fe093d03358046c0242010b068641006186a08a306868220415a903ed89df80ffc11c201df015080e9400ee024301f6850240baa0b3281ffc0ac403be0175019e80a8405f6095701d2801dc0486096509138378c1302012104548228c1136071d01768042c065a03fb8146848f411420897038340fb605620175019e80bec12ae02a301c580f94180e122704538378a07cb094505268487a07bf098301588255c11c20a4d09d884efc117a0d6b07ba822ec11720d69017d80cf402ea02ed01638238c0e2203d9815180e660dde038b84a18288c0235))
def a14 : List (Nat × Nat) := [(33,0x2000f1070833c16809904881a0080034), (35,0x2000e106782d01320910340120080034), (45,0x11107883541a20cd05a021c0920340140064028011), (65,0x2000fd07803841ba0d806802d01400800340184068011), (103,0x38412208003881a00c20580268124022005), (107,0x1c20dd06682d00f8034), (112,0x14007e82f416808001c00d0032011), (117,0x1c20dd05a01c40da034), (122,0x3f81e20cf05b82d015205a02080fc06801c), (125,0x2000fd07883901b80d006102f01600a203e01e40d2049), (127,0xcf0640304168079030817409a04902080d0050019), (131,0xaa80f007083741680a804502000e206803080e006e03401800a402200a), (133,0xb805242800ff07e83b01c00bc05a02000f807903881a00c205802a814009204101c00d0060020), (136,0x110068030414009104602200a00300100044018008), (143,0x10007883b01c20d806782e81680a004f027012207d0340124068011), (154,0x88815409202400c8030010005), (179,0x4441e20e006a834016e0b403c812408003901a00a0032011), (194,0x2c00e004001840b0050027812c08e020), (202,0x2e20e006602000d806102c014009e04d023811004000c), (203,0x38019808003881a00c2058028013c09a04702200c004000c), (226,0x8003681820bc05c02d014009c049022806802e), (234,0x3f41e20e106e03401840bc05802880f8070), (241,0x8803c41a20b403081240820340178080022005), (243,0x2900c802f81600a004f0258124088008), (246,0x3e01e20d5068033c1800b402400e0068028), (287,0x14007f82fc15e0790308104060019), (322,0x7f835c1820b805b829812c036), (337,0x17807e83d41aa08003c81a00b0038), (351,0x5201fe0f106e03541a00cf06683201820b805b82c00b00500260124080008), (377,0x7883781b80d706a834019e0cd062030816e0a9051024811407902b0130072019), (378,0x7b83c41de0e406b833c16e087), (391,0x17004001fc0e206802680c005e011), (450,0x14808c032013006802c01400920380100064010007), (452,0xaa80f006402600f207103401600a004d02481040700300100064014008), (453,0xa003f417a08002080e0060020), (455,0x554023805c014004), (460,0xa004001fa0f4076037010007c02080e0060020), (492,0xbc05002000fd07603701aa08003e01e40d005802080e0060020), (495,0xf106e03541900b404001f00f207102c014009e04d0248104068020), (498,0xb803f41da0790388140092041), (502,0x5241fe0d505a01e40e20610248104068019), (509,0x16008003fc1e20e006082f810007e03b81c40de06102c0140082020), (511,0x2920ff03e81e40e20610248104070019)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f805a8081405420d6b091d807a412b213eb01d08505c007e1243082d83e2c1f3208d3020184e0c117e0243082a837f4281202e7028b80bc605e2045d80308510205cf08bf06b5848ec27d60f8b0467822f4118608bb057382564119a08c1046b80b9c003e144104888242c05e2116909fa40b9e05de0061019a80b941f4e0cff01738015204bb0bd1012e4100e1ad6123b01d084fac007e124307c58234c0542063903218233c117a08c3045d82b9c282e00b500f4825641eea08b901b58114406e60243011980914045202ef045f8235c11b202e507d3845d407f210d106fc83cfc15fa0945047082fd4144605e30378843dc1bed003f81508233c117a08c3045d82b9c282e0d6b091d80e84007e13d5046980dac047a0243011980914117e08d7071f84ccc22e9036b805a80acc1ad6123b00f482564117208bd07ba84fac07420373017783e9c11c20a2301728251419fe033507cc8081420aa028d019580cb42812132101b580f16180e08e2801fc0a84119e08bd0461822ec15ce1417005a808141ad6123b00f48256427d603a107ba82334118208b909c1811d4117e08c90121800fc05620f8b07cc841541bfa1409006a80bbc00c20335059783e9c19fe00550a0980b9e0656032d04bf825f4056b09170760403ce130e0ebe806ac48ec12b210cf0a2082e5405e20b70801fc4e0c117e0243045d822f4119e02a1046182b9c016a04750464808141ad6123b00f48256427d603a107ba822e401e608c7001f80bc405320061006a80a2c003e0e67067a8528428120911049f8242c11a608d501738492c172e0541026b82b94078a066f04808149c0a220db7027f812b41c0a08d8801fc22fc048608cf045e8230c11760ae706b5848ec27d60f75045c8015c16e214130020800fc172a124b046b82364266e13db02cb82a2201e71383045f8090c117608bd046780a8411860ae7005a811d41192020506b5848ec03d2095909f580e841eea08b9086f80bbc052e0061014580a3400ae005505b88504c28120041001f82e54249608d7046c823d427b60c6905a38165c15120541026d8182411a6112506d48163c285208e102b680b2411c60715058981b7c15bd00b58150835ac247601e904ac84fac074208bd07ba8233c117608c3045c8232c276e0b77015980ac4056a13830468822fc282e0ae701218100c059e10df017780a5c00c2012301738390400ae0055056a84ac4023600b5016880b2411aa091b074b803cc11c20963064f8117424960b53046c8181c08f706bd068641176119e08bd0461822ec11a20ae706b583dd4117208eb001782e5411ae043b027582f7c25aa05490227c37f426fd02cf86b5848ec12b208cf045e8230c11760ae7020184e0c117e13eb046582ddc1eea08b9046382824086a0b5d04f68279413260b9704858007c05de0061009180b9c00ae0ad5020283a5c1ea6046d01678235208071383045f8232c1ad6123b045e83dd4119e08bb046182324093a13e705758231a040b0d6b091d84fac05420587045f8090c08ba0061002a8015c030e044f0467822f4118608bb01d0807a407da0ae70a0b808141eea08b9020180acc056a0475046482dc428260041001f82e54249608d7046c823c411ea05a705a38380409e20e3102698187c0c1e058f046a8234c0ada0ca9075782384118e0a230377811de13fe0b38823ac284408fa122e822ec113c054208cf045e8230c117603a106b5848ec03d20587045f8090c07da0ae70a0b8081412b213eb07ba822e4003e0e67067a844442942093f04858234c118e08d5092582e5c141203c50480823fc13ca04d7002b8340425a602f1006a8236405ce0e71075c819bc15d60b5d0234811f4095a0e0505b14113e07420d6b091d807a405420587045f8090c07da141701028256427d608bd07ba822ec117202b109db8100c219e0cf50a2082e5405e20445847f8015a080701e904ac80e8405de0335080980b94065608e104a284c8408030a2301ffc1cac0ddd03ed845f835ac2476095909f5822f41eea08bb045c823440562105b00af8058420c60061002b8015406e309070a06408161ad6123b00f48256427d60587045f8090c074208bd07ba822ec1172061503068184c01d603ed015882cbc20b60f8b01b880bbc11a613cb08318081207db00eb03098184428120d6b091d807a412b213eb02c3822fc048603a10467822f4117608c304688505c15ce0371015a84fa40a16006100c38015407da090d02928338c02fd03ed81778233c117a08c3045d8234415ce061104ac84fac0b0e08bf06b583dd4117208d309818174c172e08d70478823cc1c95037180758184c0c220617030a835ac247601e904ac84fac0742008305ad83e2c11c208d302e98441205430d6b091d84fac280608c480c8c4efc00ee03a504ab805d411c2038b009682344282e016f019e80a84048608cf0461829340e2202af00c88226c1432036f019584c84180e06f30a0481b740dbe0c7d05fd8356c11a9036f847081c44149a08d10467822f4117608c3016f80b040566028b03438356c118a1409032e8235415ce0c0705f38310414720ab1046c813fc0a15019180968234412ae016f003b80abc11c20711052684efc074a017501c58505c02e20243045e835ac1eea08cf045d8230c11720ad5008d824f4032202c1015984e0c118a0a15057381a1c16ba0665032b8197413ca09e709988231c235a099305cb828cc119200fd06f78295c0d72043b0202811d20323016f0157823840e220a4d0a0b80cf41ad608cf046180cac065a1321060381bcc281206dd036f82fec032201e900e4848ec11aa0a1b06ad4064606e202a1017d80bb40516123d045a821fc0c1a0d0c8096c064402ea033d017d8255c074a007709df8090c03be02b101ff82384071603e501f68235c0216036f019584c84180e0fa102ed803ac11a6121f00968226c18c1036f80ef805d405f6095701d282274116e0333808d824f4243d010b817d8077c11c203e509df80e9412ae017501c580ac40215) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9590468822f41eea08bb045c84fac20b60161083180bbc05ca093904a283e2c11a6015f084a804dc24960b9708b484a9c137611d507198502420a9003f86b5848ec03d2095909f580e84117a0f75045c802d4040a003f0468808f4056203ed082a8416c2706140900b080dac06e60ee901778029405ca0fa709368251411c2124b072183f3c11ad) (ReplayFast.packedGroup 1 0xa86128a0cff07cc82f541422125b079880a341c6608e300ce84f1c059608d504638081607820e8e809bc492c172e12a704dd80f9c1bd100b586b5848ec03d2))))
def a15 : List (Nat × Nat) := [(31,0xf005a02400f207103080e0068020), (90,0x1e00c805a026412008003881a00c205802a80d0052020), (106,0x15f8aa8110078026012008a04001c40d005802801240700370100064014008), (121,0xae81dc0ea06f0350190084022), (133,0x2920ff07002d00f807903881840b00550248104068020), (150,0x2920ff05a01e40e20610248104068019), (155,0x554088835419a0c8062030814409904902280d005802801240600290120028010004), (200,0x5241fe0f105a01f00f20710308104068019), (258,0x3b819e0b7057823410e02e), (302,0xdc03e01c80d406603201740b4054026010804401c), (336,0x17007e83c01b80cd06403101820bc05b82d0152099048021c10007903881b40d006102c014009804702000e40680300148080022008), (346,0x1b807c03b81d40de06a03201740b40540260108044015), (359,0xf807803a01920c005a02a412008003881600a003801a00b8050020), (376,0x2320f004802000e20680280080022008), (409,0x1700a003c018008003c81c40a004902080e0060020), (439,0x2c00ff07883801a00bc05a02c010007c03c81c40d206102c0120068020), (440,0xaa8047022805c02a00a), (482,0xfd07a03b01b80bc05a01f80f8034), (502,0xf006402d013009004001e40e205802800e0068020), (511,0x7e83d01d80e106e030417807c), (512,0x3f41e80ec070837018207c), (546,0x11804c016007002000c803c010007), (551,0x16007002d013c08003081600a003a01a008003c01c), (558,0x5c02320f004802000e20680280080022008), (570,0xe8061030416e0a90490228110028), (571,0x3b41d00af054822010e028), (573,0x7f83f41dc0de06b82f816e07e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x123d06b5848ec27d608c500f483cdc286613b904ac80e84117a0f75045c8492c011a000500908228c114a0367047181c740e1a070904508164c065a0229046c40236118a0d6b091d84fac117a0f75045d822e4277600a5000f833d4222209370480823fc118e0b630251812ac095a0d3f01b08238a000b08b9045e835ac1eea124b001f848f4247613eb00f48231427720a1904ac80e8411760005014b802941a760e6b052e8231c1192008d023f811b413de107905708238c06ca03748002c22e4117a0d6b07ba8492c12e6003f091e848ec27d608c500f483cdc2772095901d082334117608c1000f833d42222093700028231c0ade0dbf014d841e411c602c501b280d84201203750184822dc065d0263801f835ac247613eb00f48231427720a1904ac80e84117a0f75045d822e4277e124900748037c117e08c90165823ac172e042d046382d8c1e8608e104c080bb4247a0329047180b14058e08d501a38365c099e0ae1020b819dc0cfa0263000f833d4126e093b0480802640536035501ba80d9409050263847080a5c06a203750131809bc06ca048304b08259c26fd0483847082aec273a034d046b8234c281204418272836ba0787099904ce831ca06eb028d0147808f40452139f046c40d1e14320f4304708231c117208bd06b583dd4117608eb05cb82314247613eb04668233c118608c105018250c13de09fb05008287416da0dbf02368001407860441067a843ac014a035105bd80264171e092101b480d1c1dbe101905c940da611c20abb09ce80d3411ae08d30a048405c1b210329891e82864277e0f4304708231c11de0d6b091d84fac117a08bb077681c7419ce0d99088f8250c14020dbf020b8001423c20cf5014b80d4405a2036901ba80d3c0652028c8216c2864118a0d6b091d807a412b213eb045e83dd4117608b9088880214014a0351004c824e4126a02ed091e80b34059208d504718129c0e3a0ce706cc83d0c223e0a010168c23840c0a0709037284e74245608d28165c231401be08c90074822fc249213bf001f835ac247613eb00f484ee41432095901d0822f41eea08cf045d8230c11720b950925844dc1216001f0052848141d9a02d10468808f41f5a0f81046b8234c21a20a4f01e0802d4059608e3083b8238414460c3d07a181ca4085a041708528127c17ca1085034681a6413960bf50516823541caa0403827e83422078308c9050c8231c16c60f4304708260405da123d0549811b4078209ef046a8339c05cf11d1047140b461ad6123b09f58256403d2090b000f80a5c119208bf001f82864074208cf045e822ec11860a87073984f6c15da02cb046382d8c1daa0ed707a18235411c20c4104c08236405da06bd0a0340b2e018a0a1904ac80024016a08e30164841dc05da08e1049883d0c095204a3005c402d6143204a7067383d0c128608e104c080bb4015300a905e1400fe1ad6123b00f48256427d603a1045e83dd4119e08bb0461822e4007e13bf046582f54016a02cb09ea8028401d200df07cc822fc119202e7020181204288202e507d3833fc014a0945049c8238401320483047582e541ce60487047181c541a0a0d9b02538231c084204170168829f420ba07090a04812de1f36028e8243c233c117608c3045e82a1c074213c706d28231c1daa08d48241c232411a608cb045e835ac1eea08bb045c8492c172e008d0042826ec118e0b6305058365c1a0a0421020b8238c1b4a0a77046a827ac0a8210368240c0bbc15520459800f833d4121612de8201c233c016a08bb0461822f4007e02cb0074822fc150e00a109df8232c1ad6123b00f48256427d603a107ba822e413f60a010511849cc11c208d70809831ac05de036b855082e5a05cf08cf005a822ec118608bd001f80b2c01d208bf05438028407420d6b091d84f54277e08cb00f48256427d602e70511849cc11c208d70809845d405de0aa108b440b9e007e13bf046582844059600df04648028417aa0d6b091d807a412b213eb045e83dd4117608b901738444405de0fa709e3823841e6208e28173c00fc277e08cb05088233c016a08bb0461822f4059600e9045f82a1c01be08c9005082f541ad6123b00f48256427d603a107ba822e4118e0b63021a8133c05ce0dc70734827b413260b97023683b5412160f7d046a8007c21f208e28173c2324118e04350465828441b2e0b6306b5848ec27aa08d30467822f4117608c3022680b9c212209bb0736841340812108a8173c2324118e0435046582d8c14220d6b091d8256427d608cf0461845a407ee090b06778007c1eee02ef082683e9c19fe02e7047040b2e016a003f09df8232c17aa0d6b091d807a427d603a10467822f4117608c309c182314117e0a1105738090c01c608c909178490c1f1608d301508231c16c60435022c827fc13f609fd04f68279415c2046d02378264c20aa09a90a04833bc21ea0aaa8150c232c1ad6123b04ac822f41eea08bb086f80bbc1f4e13c709e8402d6007e13bf046582f541ad6123b00f48256427d603a1045e83dd4117608b90468808f40562105b07c58058411a61063017780b941f4e0cff04a282384144600b509c182314117e0a110071823241e6208e309e383694059608c705b182354086a0ae1053b82a4c20aa09ed01e08502408b2013787d184242016b003f09df8232c11a202b106b5848ec03d20959045e83dd4117608b909f5808f40742105b00b08418c05de0fa704708288c05ca093904a2833fc014a0f8b04698057c17aa08cf0461803a401be08bf005a8235c09ce05e3009b823ac172a02a1004c83b3405ce12c9071982ab40a520621030f84e1c15c60a2f0522847bc11620d81071a82954219502e784648232c144609f104fb83cc411c613c701658231c16c6046c8150c22e4117608bd06b583dd4118608cf091d84fac12b201e90468808f4056203a107c58234c20b60161083180bbc05ca0939001f803a4117e00b5046b8057c09ce0137047582e541f4e08e102f18037c119213bf04658288c0541) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2cb092584fac118a0f37001f84ee4143203a100028238404de0f4309dd80234014a0f168137c23840e520a4d051180e84114608a5037982f9426420c51046b40016117208bd06b583dd42476095900f48098c0596124b09f582314277203a104c080bb404de008d04b280012059708c506b5848ec27d6090b048f80b16003e00a502b7409be007e) (ReplayFast.packedGroup 1 0x8d800f833d4222209370480823fc118e0b630251812ac095a0d3f01888238a000b08b9045e835ac1eea123b04ac807a404c6))))
def a16 : List (Nat × Nat) := [(2,0xb802d015009904801ec0f20710340184068020), (31,0x7802d01200790388184068020), (70,0x15502200c105f82d015009004501e40a003801a00c00520200088028010007), (84,0x11103781b0078030017809c04800c), (90,0xb804441fe0f106082e016e0b404c82000e20680280100068030017809c04800c), (155,0xf007603801b80cd06402d01200890430140098034), (305,0x5c01680a804801e40e206803080e4068020), (336,0x3c01700b705a02c012007903881a00a004001a00bc040019), (354,0xb405402400d005001c00d00600240100044018008), (357,0x1680a804801a00a003801a00c0040005), (360,0xbe04001fe0fc07883b81b60cf05f02d011808003f0184078034), (371,0x2e00fe05a01f40e20500278124068029), (419,0x7883b819e0c105f02f416e0b4054026412008003f81b00d0066030814008003401800b8040007), (436,0xbe03f01e20ec06782d0148099046021410007a0360184078034), (437,0x155022009004502100a00300100044014008), (442,0x160078838016809904001f40f206102f0140068020), (480,0x5c01e20c105c02d014c09904382000e2068028012408003601a00c005c029), (481,0x6b83541700b7052826410a018), (513,0x77039c1bc0cf066823810e04e), (534,0x2e00f106082e016e0b4054026412008003881a00c204001a00bc040007), (544,0x3b01b80d5068033410a04c), (556,0xaa811004801400600270100044014008), (576,0x2aa05c415009003401400600290100044014008), (577,0xbe03f01d80d005a021410007a0360184078034), (603,0x16007f83801be08003081700a0020)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32b07d78082c03f208d9046b80d4e07fa0da88198c50242706086b011e821ec074208c9089e8037c188a1011019684c8403f20879046b836a40b3203f902bc80c5e07ce10908020c0014007e000109c1821ec117608cf0461822f4156e125b0419835ac247601e904ac84fac07420f75045c8192408a208d1011e80104119200df013781454015a10630436821ac052e0335014580a34227a0c45080880cb4281208750990807e410f208d706d4816642466040902bc409be1ad6123b09f5822f402e6016f00cec007c219e0937005cc452c013d00418002800fc0c9208d1011e80004270604510226819d40ce60679033d822ec119e08c3045e82adc24b60a1506b5848ec03d2095909f580e841eea08b9042a802e4052e016f002080a2c015a0a010a04821ac217e012f8097802f6264e0b96805cc23441ad6123b09f5822f41eea08bb045c8007c222210cf0831824dc069e0b95028a84efc25250041800084e0c007e0005042a80e8424b6067b031f818cc0c920679033a82344047a00b902288112c0ce608bb04678230c117a0ab706b5848ec03d2095909f580a5c02de028b014681454015a1409043a8067410da086b046a814f4008208e106a582a9411a60527046b814640a3609bd08ba8345c07ee13a3096a833bc198208e28020c19d40cf20633031f821f4008100b986b5848ec03d2095909f58233c11860f11078b80bb411a6029700b782604051600ad04708502410d60527052d82804008306ef0378829541d410001801f80014142a0d6b091d807a412b213eb01d0822f41eea08cd0467822ec118608c1045f8090c008213bf0074803b401c608cb046484ab411a2026f033d8191c0c7e0633033c819cc069e10df018b80cd4018a016f078880bb40a2a08d30498825fc1302097d04708288c187a0ce702678276411c604a302548498c017200bd099080004087e097107e880cc4061b030d05e540d3e119208cb046382d8c069b04350197c11b413de04ce818bc038c119213bf0465803b401d2003f06b5848ec03d2095901d0822f41eea08bb086f80b24059a029701a88238c11aa04a706738360412860a0105118287416da08e101688272c083a016705888235a04df08c3045d8233c117a003f000282854117e00410076803a401c608c9095682344277e08cb0121835ac247601e904ac84fac07420f75045c8016c24960b9704f28115c163a043f04638437c000200c500b7835ec225a08d9046a84a44247a02c9047181af40c0e017182538057e0e3a0706802dc230c117608cf045e8285401da00e9007182324255a08d109df835ac247613eb07ba822e411d60d5f07c083f3c172a016f04698235c25f600ad0527827f411ea136f002d8059a008308bf012180014007e0d6b091d807a427d60171014b80184014a03350091805bc00aa026f047a802b40c9200408056c057c11a10041845f835ac247613eb0121805c400c20055000280a5c014a03350091805bc04de002f046b822e4117608bd07ba823ac172a0057001f807a4074208cf04618505c15ce032d002082324080a0faf018b825bc015a0bf7046c813c4275e028d02ae822bc1c0100ad845c822ec117a0d6b07ba82e541192043b0202848ec12b213eb04608238c065208cb05bb82b54023602ed074b8246c015a095f06aa40ca608fa0e14818bc0e8402e20335045f8090c282e032d001f80a5c00c20d6b091d84fac00ae000500528048c02de026f002a800bc11ae08cf045e8230c11760ae70020823241f5e08b907ba823ac172a043b019584c8411e60a1500f482564013e0329023a8232c16ee0ad506f180bb406da08e1091e8238c235a0311827a8306a008308b9045d822f41ad60f75047582e54117e0243072d8010406220317046c8238c09e2059706d4844041f3605f3062e8234a065308bf09f58090c00aa002f046b822e4117608bd06b583dd411d60b9504858015c03d20959022a82ce4087609af04d98231c119200cb072d80c44062e0e39046c8238c1b520607046a409be1ad6123b09f5822fc04860055002b800fc03d208bd07ba822ec1172124b05cb82dc416a60905048382794119208d9028a81924117e0243001f828541ad6123b04ac84fac074208cf045e822ec11861417057380cac04de08cb05ae80c261e12011a8137c233c117a08c3045d82b9c1ad6123b00f48256427d6047d023a8465410ee009f04388231c0516093900fe83f0c11ae08d502cb84f5a02e308bf0121800fc000a0a1506b5848ec03d2095909f580e84117a0f750467822ec118608b9000f8399c19ea14a1078b824fc126e093b04858234c11aa123d092582e5c149e05450480823fc13ca0057014c8029c02e2033701a98027c0612141705738192416ba026f034340c261ad6123b08338234204df0731039481cdc0e3a032d024180a3406c608e28131c2854099e04490343400161ad6123b00f48256427d608bd07ba822e4118a026301658492c000a08bf01218025e27be001f067a824dc11fe141f02b7400161ad6123b04ac807a427d608c509dc8098c011a02cb08b4822e4117a0f75092583cdc007e0a1901d0822ec000a026f0511829340e520f43004b80294003e0e67067a8444429420f1704888234c0f5a0901046382354247a0545023482a4c0dee09eb051f847a408fe04d102108105c206d0097850c83d0c114e08a3039482934144608c5045e835ac1eea08bb045c8126c1a76009707358297408fe08c7049c8214c09a202ed02108105c247a0a5f067c84c84194e032f046c822841915026f845c822f41ad60f75045d848ec12b201e9016582e5c249608c5001f84fac074208e104c0809bc014a016f01a88330c14ba0abb01a780d34273a0909046b84c84281208d301f3813940af209bb065e816cc0a29026f847082604117208bd06b583dd41176123b04ac807a405960b9709f58007c1cce14a1049b824ec11a608d502b78293c0a8a0355024140236117208bd06b583dd40596124b0462848ec27d608bb09dd802940119) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x361845e835ac1eea08bb045c80ff407ee1269046c40b46090a08bb04678230c117a0ab709c18496c142a0df90168823641b520c73035e81aec0d7e03e701748238c19a209930469809ac087608d5086c8116a05a308cb045e822ec1c160267046a8238c0cc60ce7025381c74223e094305008288c05a1020b87d78082c06ab0da9046c407e6065a) (ReplayFast.packedGroup 1 0x1b3c21ac10e20041043d820cc27d608bd07ba822ec1172033500b780d440a2a086d0198807e4277e036101688235c212a0ea705cb8234c237e0a4f01b1c26ec1559))))
def a17 : List (Nat × Nat) := [(0,0x2e00b404c02400f20710340184068020), (2,0x2e00b405402400f20710340184068020), (32,0x2e00e905a02400f20710340184068020), (45,0x3c41d00b405482400f206802c01400720340180080032005), (70,0x6082fc1680a804801e40d005001c00d0060020), (75,0xaa80b4054026012006802c014007003401800a40400190088028010007), (86,0x14806402d00d00580280110068008), (92,0x9402d816809204301a007003401800a4048008), (94,0x55405a029013208c045022009a04902280d0014004), (151,0x2aa02d0148099046022811004d024811406800a), (175,0x7f83d81e20ee06f030417c07e), (184,0x7f83d81e20ee06f030416e07e), (206,0x57e094044016c0b404902400d005002480e00680300148080022008), (252,0x17807c037818c0b705a0264100079034017c0ba0580238114070034), (261,0x3781aa0c605b82d012c07903b817c08e034), (305,0x4001e20ee07603401820be05e02a414e040), (311,0xa482d8168090034014009203801a00c0052020), (360,0x17c0b003c41d00de06e035418c0c405b82d015209904b02000f206102f812408a04001a0080030011), (388,0xa004a018008003401040700300148098040008), (390,0x12703f81e40ee06a0330190084022), (392,0x3d81dc0e8073832414c087), (395,0x1aa0b404c825410c034), (404,0x7f83d81820b7054829812c036), (407,0x2000ee06082f81700b0057829808002e), (408,0xbc03c41bc0c605b02d015209903c81c40d006102e812408a034), (422,0x4001dc0c105f02e016e0b005782a408002e), (423,0x2000ee05c02d01600a902000d806802e), (425,0x7b03781ae0d506302dc132056), (426,0x7b03781aa0c605a02580ac034), (432,0xa4032016e0b404c825c0d00610280124068008), (433,0x3b01b80cf066831010a04c), (435,0xafc1700b004441e20de06e02d015209904802000f207103401840be05d02c014009204501a00a4040011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b304d4823541b620b030463827ec01da0def00a98520c11c21117039481c441196103904714054e11aa02ab016f8235c074208bd045d807fc0406132101938441423720209012f8238c04d6109d07d28308c23fe091b00a983daa04bf12cb05ed4069604c2096900d240936206a08d28114c2314117a08c3045d8233c1546061d0898840c41662017d84d58028e13fa0db0801fc007c05661383045f8231405be08d70122822f4118608bb00008233c154605630a0b8286c07420d6b02e380a341c9a13f3027f8234c0a221027026b8264c26d209ab046a836c404d609fb01b78238a003f02b309c1822fc118a08d70122822f4118608bb00008233c154605630a0b8286c07420d6b07ba822e427d6082502e3813fc0a22080d01b38102413260b97001780014024a0b9f049182ce425f60b5d014c80004104a02b309c1822fc05be0a1b01d080a2c1c9a13f30a048238411a609b900708444a000b13eb09c1822fc118a08cf045e822ec118612c1002a823240fca05e68000c0e84117a0d6b07ba8233c117608c3045c848ec27d6095900f4800fc000202c1015980ac4270608c50468822fc142a0ae701218007c000a14090202801840146019b05cb84f6c02fa0229046b800bc258200550464803b42559022984688165c17be08d902a584d5a02fb03a106b5848ec000202b1046884fac12b201e90051822e4117a0f75045d800fc058202b309c1822fc048600050a048101400c2019b05cb84f6c119e08c304c98231415ce001f014680b6c196a08d5071f8310404d608d3081a8236411c60d4b046b805f411c1019b8467822f4118608bb046282b9c142a1383045f835ac1eea08b904768279424960da3022a803b40886140a80bec2b9c056202b301608264c172e0b47027884b6c0ada0c0904d78101c160600ed06f74028e1ad6123b00f4800fc000202b104688001428120405009180184119e08bd0461822ec056608c5057382854270608bf016d80b0412b213eb01d0815740146050b0286822b402fa04d3026e8136c22ee08d307c2826cc09ea10fd00768115411c200e104ff81c9c17ce068680bec23440aba08cf045e8230c117608c505738143428121417050a8235c049e02510469823841cde072708d780586168a09928051c5024117e02430a0b822f41ad60f750467822ec118608b902d38186c11ae024f012882384269211af04c982e5c25f614248002c35ac2476095900f4800fc000202c1015980ac411a208cf045e8230c117608c5057384e0c117e0243000f82854000a02d7016d80e840516029502ae8028c06a2016102d3818740c36059d046b823641ae2026501348097c11c608d5020b8198c11c211b909438360c069608cb05018258412ce04cd025784dfa02c3003f000080b04056208d10467822f4118608bb01598231415ce0d6b091d807a407421383045f8090c12b2001f01458028c00c2055d09f583dd41172050b04568102c1cde0aff05cb83e1411ae00ed0a124028e11a20d6b091d807a412b213eb02028184427d1001f89c1822fc118a0d6b091d84fac117a0f750467822ec118608b9014b80a64003e0cf508888242c118e124b0575823fc01da00568000c00fc1ad6123b00f48256427d608bd07ba822e4000200a30468800140c92048104624028e1ad6123b09f5807a4000202ef067a822e4117a0f7504ac8007c1216124b048180c0c05f6003f01d0808f402c204050457801062812028a8002c00fc1ad6123b00f48256405de14a1046a822e4117a0f7509f5822ec222208c703338399c11a60a4f0507815140d0e001f018180e8411a2040501b3850240c2a028b0122808a4169208d88000c00fc1ad6123b00f48256427d603a1045e83dd4119e08bb0461822e4000a000109c18496c156e004100518234402fa086b01df8234c1306090d06f383c44049a029700c3841840302028f061f809140336143480bec028c11a20041045d80014119e08c3045e80004156e1383092d800fc1ad6123b00f48256427d603a100be8102c0aa60c8901df8235c06ce0233082b4102e1ad6123b04ac84fac11a60983075940efe11a208bb04678230c117a0ab709c18496c007e0d6b091d807a412b213eb01d083dd41172055302888142c27b60b9708b4839b4105a040b0946405f6014608d10020822ec000a08cf0461822f400020ab709c18496c007e0d6b091d807a412b213eb01d083dd41172140900be8093411a60a4f02a9842fc0a2209bb09ed82e5a049b0d6b091d807a4007e00a3046885024080a02970020822ec000a08cf0461822f400020ab709c18496c12b213eb01d083dd41172024f07888094c11ae08e102d784f5c0a16050f046a819f427b60c41016382e5c11b208e301f383ac409de0579050081a640307068d07d8405f61ad6123b00f4800fc014608d10a0481014030e0123014b801041176000504678230c117a0001055b84e0c24b60833050a8256427d603a107ba823341172036702048264c172e113705d18245c105a026704698260c049e0f1101268060c11ae0f670439825d40b5e017d090083104059a08d9046383194234e04370245847c4077e14968133c2344119e08bd045d8230c0aa604d306ca8235c11b20a7b01288382c04ce043584708108611aa041d84718105e0e220d5a8204c233c117a08bb046184dd4133e0e6d046940d9e117a0d6b07ba822ec1172090d01b3410161ad6123b04ac84fac117a0f75045d822e4003e0e6701fc80d9e121612bb04694028e008208bb00028233c118608bd000082adc2706125b001f835ac247601e904ac84fac07420f75045c808f410e203fd0a0480d9c015a016f000f84444219e03f9049b8231c21220b9504d084a4c014600df08ca8232207fb123b01458420c052e10cf05ca40d9e000213830002800fc10d60d6b091d807a4281203f9014b80d9a07f30d6b091d8256427d6001f073385284122208d3046a80fde149e0aac81b3c00fc0002138300028496c047a03a106b5848ec03d2028d043a8502406cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13d084882e541b1209b504f28135c09c203dd06d88368c11a6044300768093c1192049d080780244098a04c10263812ec12760d1301318293411c211b901a5404f600020563045e8230c117608cf05518144405661383045f8231405c202d7016d80b7c11ae1417050d80e841ad608ef08b4800bc027a024d052783a54204e136904eb826ac075e) (ReplayFast.packedGroup 1 0x3f08bb00008233c154605630a0b8286c07420d6b07ba822e405be02b3016d84e0c118a08bf000f808a40b8e003f027f80a64054a02a701ad80e040a22))))
def a18 : List (Nat × Nat) := [(0,0x2d01200790388184068020), (2,0x8c03c41d00b404881c40b00340140080028011), (15,0xf107403641a80c905a028812407903881a40c205802a8120068020), (32,0x2c00e006e82d010006102c0140068020), (81,0x1d00c205482981440920488234114028), (176,0x74031c1840b005482901440920450220108028), (190,0x3a01840a9051024812208f046822810e028), (193,0x4001fe0fd07a83981c80dc06a82f010a07c), (205,0x8c03c41d00c905a02140f205801a00a0040011), (210,0x14e06701b80c205b029814009e00e), (294,0x70033016808003c81b00c205502800d0040005), (303,0x3fc1fa0f407883b01780a104f024811407c), (307,0x2c00f1074038019a0c505a02c013208003c81840ba05002400d0040011), (435,0x1920c505a00d002200d), (507,0x3c41b80cf066831011804c), (508,0x2200f106e03101680900388140068020), (510,0x2bf15501c00c8048022810006803081700b005002480c004000a), (514,0x2200f106e03241680900388140068020), (516,0x70032418a0b4054821410007903880d0040011), (517,0xcc05a02400e205c0280110068020), (523,0x3fc1fa0f1074034019e0b0), (526,0xfd07883a01a00cf05a02c00fc034), (528,0xfd07883a01a00b405801f809c034), (538,0xf107403401680b003f01f009c034)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d7011980e840582026700eb8093c0cf2067503248231412a6026d009d820941436141702b1822f4118608bb046782a8c130602a5003d801d4117e02a701498232c102613eb0318818f42642110508dc843341b3a08e309dd849c403120fa9090340a9e119613eb046280a6c067e13bb019583d0c237102a5848684fac117a0d6b07ba822ec1172024d061f80a76172e029707c8409b611ae024f03248231404661417092984ecc04da041b020c83084187e0c5b046583cf4053e132101cc846e204db0649046284ecc24a60631031e8235c046614170467822f4117608c30136810ac086206170212822fc1196141905fe83e5c15be0dcf0147c4c841905026d846b8093c119e08bd045d8230c187e0c5b014f84c84220a11b908b78273417c20a230134c0e2c1195026780eb81924118a0631031e819e4058208bd0461822ec119e0aa30a0b80e841436135904598206c1d2a085109d98275c187e0245819f803f2029b06490462818c40c7a0675033c80b0401da08d70119822f4118608bb00008233c154605630a0b8286c074208d304dc8091427660267085f8502404d2061700a680a2c205e0419020a80a6c053e13eb046583bcc117d0267800081924118a024509d98234c12a60631031e819e4058200ed046b808cc117a08c3045d8233c15461417050d80e841ad60f75045c8135c09b2099305cb844dc04ce102f09f58209406ce056f071480a6c0672028b00fec07f4065502678462844dc000213b304a9808cc074208bd06b583dd4117608b904eb80ebc076208c7046a80b3401fa0341019c80bb40ade093d04c083474285a08bf0990810a4190608ca807ec08cc01f9024580008234c1372064904628254c0cea02c100768235c117a08c3045d8233c15460563050d835ac1eea08b9088483a54048a13eb085f8141409ae04d901b38264c172e0e83089b802941c960ba302b7822fc0fca12b68122c234c0c9208c50318818f40cf202c100768235c117a08c3045d80004119e0aa30a0b8286c0742140901348099c11aa10d501228424204d309d700a64099e000209b903248231412a606750339819e4058200ed046b808cc117a08c3045d8233c15460563050d80e841d2a13eb041280a2c06060297014d83a0c127e093706c1815bc1c2e02c709df803a4119208e3046583664117d0245845c822f41ad60f7504768492c2812064904628254c0c62063d033c80b0401da08d701198230c11760001046782a8c0ac61417050d80e84077203b7046380214029a0e9509f58209405160297014d8054e1cc6009880a6c5024046613b3030b80a2c067e00fc8076c235c046608bd0461822ec000208cf05518158c282e0a1b01d0835ac1eea08b90171807a405be02d900e48077c03ae1355046a8234c21220b95061d84bd4149e102704dc8135c13ae08c7090480ef41c1a10bf0297814642812061704e68144413960ce90324819e417f6063d031882314276600850076810a4117e0d1d052e80ce401fb032b097f84c84285900ed850f81b8c118e08cb063f83fc41f560c9f007e8377a00c3001f045e8230c11760001046782a8c0ac60a1b00a98293c00c201c900eb8024626aa08d508488482409ae0f4e8030c235c003e0153003081874048a08bd0461822ec000208cf05518158c282e0a1b01d0835ac1eea08b9007682e5c029a04d704c1830fc0a220303019f813fc012208d902e3823842706095309d980bb417ee0229813381bda01db0001045e835ac1eea08bb045c823ac172a03af0463825340742000101228235c003e015300308187413ae08b9045d822f41ad60f75047582e54135a09a901d8823540ac608c3046782a8c0a2204d5013480ebc118e02cd01d9826ac282e0a1b0176824c4127a093f04c0808a40412029d014f82d9c1192026d06ca822fc1a3a08c50580811d401da02608136c1874048a08d902e384e0c085213b3062f8232a04d30563050d80c0c0682009101044053611ae001f00a9801840c3a000104dc8293c048a08bd0461822ec119e0aa302b18286c07420d6b07ba822e424960b9708b48135c0a2210bf0296813fc0a5e140904e68236411aa028b06748053419ba104101528427426a5026783888238a045309d7045e8230c11760001046782a8c0ac603a106b583dd4117208eb047682e54135a03af01d8826a40a2208c7046a8135409b202cd011480a2c0606029f0176824e4127a0b9d0017822fc2706042909d980986023608ca8114c23b4000205630a0b8286c07421483010480c0c067e02ed049c82e74005e01fd045f80cac276613828104c2384149e08cf046180a341882026b01368236411c6071103438305c0cba06b705f1850b200c3000104dc8293c048a08bd0461822ec119e0aa302b18286c07420d6b07ba822e41d2a129d09f582564104a0011040d80824004a0297003080a2c281210bf01338135c117e0b9700178392c123e00048104c206c13720a4f045e8230c117608cf05518158c1216036708b481444217e052d027f8205c144e052f08f7828c423450153846b822f4118608bb00008233c15460563050d80e8411a601d701278054c027613eb04ac82094078e090d061f80a5c1d05015384698075c130608d7000080e84117a0d6b07ba822ec1172061d00a980934187e0923092582e5c053609e504628254c2766020382b78026e11f6009a809dc234c130608bd0461822ec119e0aa302b18286c1ad60f75045c848b41b1610a7059882354118e0b97048882534059a013b064c807fe05fa02ec80a9c235c11a6024f00eb8260c048a000102b18505c143603a1030e830fc0606029f019f8024411c2013d019680cac2642015304a980bb40dee072903888232c15aa036d04714054e11c20a4d045e8230c117608cf05518286c270608c506d182d74098a04c1021182f82027b08cf045e822ec118613bf09d98232c118a048f06d140246117a08c3045d8233c15461417083984bfc119213bf09d98232c007f047504624007e11ae0245045e8230c003d) (ReplayFast.packedGroup 2 0x24f0133809b4027608250152801ec00ea08cb045f80a4c17aa00df094584d2c1191029381d08235c0582026700eb8093c0cf2067503248231412a6026d009d8286c0ac608bd0461822ec119e0aa304c182094054a0075045f801ec119613eb0339808cc282e0d6b07ba822e40526032b019c834ec14ba0f5f09dd8231c0f9a08c90685811b20527))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x141701d081f9401be129f0464823841826026d84c084a2c11b1026783248231412a60675033c80b0411ae0233045e8230c117608cf05518158c282e03a1050d8260c03ae) (ReplayFast.packedGroup 0 0x149c235c0466))))
def a19 : List (Nat × Nat) := [(15,0xf107403641a80c905a01e40e20690308120068020), (31,0x1d00c206082dc1680920450220068028), (48,0xf107403641a80c905a023c0f20710308120068020), (72,0xec074034019a0c905a02c012208f04401c40c20510270130090034), (77,0x12805401a00700300148090012007), (118,0x1e20d406482d00f20710308144068020), (126,0x5e02000f8073039019a0b404f02000f20680308154070034), (157,0x1e20cc06482d014009104001c40d005c02a8140068010), (158,0xf106482d01480a104881e4072034), (166,0x3c41d20d406482d00f20710308130068020), (169,0x9404401a00b0054028011008503401400600290130080022008), (254,0x2f00f804001e40d005d02c0154070015), (255,0xa682000e206e03601a00a0030), (257,0x2500b405401a007003401800a4048007), (260,0x16007883a01c80e0068033418c0b4058027812c08003e01e40c2058028013c068020), (276,0xfd07883a01a00b405801f80de034), (290,0x5842000f8073039019a0b404f02000f20680308154070034), (304,0x14006002d010003c01c00d0060020), (307,0x3c41d20d406482d0122079038818409a034), (308,0x2800fd06002f416808001c00d0060020), (310,0x7c03c41c00d606a03041700b4058028013208003e81c40d006102c0140080034), (327,0x1f00f506002d0100079034016008203c01c00d0060020), (329,0x1e20e006a03241820b4058028013209104401e40e2068030814008003901a00a4030011), (334,0x2aa05841a00b0050024411408802800c00400110060028010004), (338,0x3801a00cc05a02c014009104402000f206c03081540a004d01a00c0040011), (339,0xb083e01e20b405802a013208003c81a00b005502000e0068011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81109c18254427d6125b02db810ac117a08c3045d8233c1546056306b583dd41172148304c28009409ba0ce304c982e5c02fe113700c482e940f62145b020881f8c1362056f041182f7a036312e30469400960ac608bd0461822ec119e0aa304088358c11be039706b28192c27060951092d800940e6e08cb09df8259400f601748012c158c117a08c3045d8233c1546081106b18237c072e0d650325816dc0a26148303e184e0c12a2082509f58496c085600250502826d41fce0993091e844dc136213330278813ac081e08d9046a8492404ca056f014d806c422ca02948012c286c0ac6064904628520c04ee07c309f5816dc0856064b045e8230c117608cf0551835ac1eea08b901f0800440526002504058144c101e09ad0848831ac07ce06510491810441192114b07b18385a052705d3040c82c3a004b13eb04628234c121a098500bf80624030e0025003d8232c099604cd024984eea04ef07c309f5816dc085608bd0461822ec119e0aa306b583dd4117209fb0500831ac07c2099305cb83324135a03b104d4844dc121608d302898235408220985067181ec420a60c988121c2314143608cf046181c9c0baa0829094d84a8c128608cb09df805d60606011a8074c16dc08560645046f81924118a063d0325822f4118608bb046782a8c0ac60a1b06b583dd4117211310781834f4197e117f05ff831ec151e1385089b8235411a6091104db826b419d60513068e803a419c6110302b78062406720ca90195823842642072702ea82ff40de9016982db810ac0c8a08df0324823140c9608bd0461822ec119e0aa302b18286c0cf2067504a9803f4104a084d089883c0c1a7a0cbf06c5831ec151e08d5046982444118e09ad04d48260c272e0513020880bb419c60575017e809dc02fd012589df8255c060603a30092822bc28350125819d850ac06560175009380a7c117a08c3045d8233c15460563050d835ac1eea08b901458520c11c20125046c8083427620f5b02b78297424960b97049182424136a0c6b099f805a2041b05a50467822f4117608c309a28367c11a601a181278235a024b033b014f8310417ee0420804fc0cec053e08bd0461822ec119e0aa302b1850ac074613bf050d821c40c920587004f8264c26aa0c8701458236429060c4105fb810d2013f05870324822f4118608bb046782a8c0ac60a1b04da84b9c07ba08d7007680184187e005786428234a00ab142b01d184efc0676032d009380494053e08bd0461822ec119e0aa302b18255c14360d6b07ba822e4117e0077068e8015410e20649043b8015c105a002f047582414172e009f04da827941cda0d11049a8234c11ae00ed0053c093c15b1002f845e8230c117608cf0551835ac1eea08b905ca8492c26aa002f01468235c041a0c69046c401de117e0077045d822f41ad60f75045c83474048602b304ab84efc014e012500938015c019713dd073b4029e07420957015984efc117e0077045d822f41ad60f75045c834741cf2024302b18505c1436011b056a83724127a0cc304708029c0672005701968032c11920e9707d78068405da01d700768234c1372148a80d0c2934119e08c3091e80db411c60711038683b240d0d00b181598255c277e03a1045e835ac1eea08bb045c84fac104a01e9003d81f6c07ea02d7017680c0c02360ad5049d8330c12be0963014d8029c014a002500088247401620293045f8090c051a0dfd002b806841ee208ff08fd40a4e277e09570159807a400f607db0181801d411ae13eb01d081f1c052602668181c4fac117a0d6b07ba822ec11720127073f80b7e126e056e8149c255c117208bd06b583dd427d607db01fa822ec05ae02ed091e8286c02360ad5049d8330c0fce00a5001280044016208c70623811a423ba10908133c22f4118608bb046782a8c282e13bf04648126c23be0127019c836e41b920c4504718238411b207110526848cc293e041f0071c105414f9007580f48209412b213eb0a0b80e84117a0d6b07ba822ec11720821003a84e0c0fb602b104648099c01be0e6b003d84d441002029b009380ce4149a0ff301c580a4a00eb0821007e808cc03d2081304128256427d608bd0461822ec119e0aa302b18505c1ad60f75045c822fc01c60075046480b7c1196003f03ed803a427be0299002b80154005e124b05a9823fc11b2002501b38142c05f704ff028840a66046603a1014c80cdc14fe0e4d014580cac11a608e10a0484c84149e02e3851180b860e5206ee801fc233c117a08bb001f40b7e117e00750410803f4046601e9041284fac117a08c3045d8233c1546141701d08286c1ad60f75045c84efc100202db046282d74124609e505cb8242c005e0005014c80cdc1e5e0b9e816dc200412b207db078f84f7c00ae005500178492c11fe090500128297405b3093b062740ac60fb601e904098209412b200fd046b808cc117a08c3045d8233c154605630a0b80e8414360d6b07ba822e4056213bf003d84d4410020343016b80bb40dee0711047180b1c11aa0bf1079d8236205af093d049f80b061cfe011a8158c1f1c03d208cb021480ac204cf08cb04128235c282e00e309c1810a404cd00e380f484fac046603a1045e835ac1eea08b9045f801d401c61413083980a64024a033704708038425fa0a4d0149c4d0411c5026784658256427d600fd046b808cc0ac6141701d08286c117a0d6b07ba822ec117207db006f839ac0672032b097f84bf4264211b90471829341b3a072906fa81bec0d0d00fd846b808cc117a08c3045d8233c154605630a0b80e8414360d6b07ba822e40c9202c1033c819cc0c7a063104628254c04ce08d300a6826e4269e12a50929844241d2a129d014980ac411920f5f019c80cb401fa12fd04158278c13c213ee8158c2094117e08cb0a0b80e84119e08bd045d8230c1b32047f06c28238c253e08d90155c423411c10293845e8230c117608cf05518286c04ce08d300a68494c1d2a082504dc84a740ac612a5045f84d3c11960649046280b040525) (ReplayFast.packedGroup 3 0x2b011b003d8005404fe08cb06ce830f408fe139b06468232411c60bf304634093e074a038d00c4c232c273608e2808dc4e0c12a2125b01818237c0466024f09f58286c117a0d6b07ba822ec1172011b04658010c054e139b046a84ddc0529011b84a882064121a07fb008d80b5c198600a500c483efc04cb10b305cb405d6143608e10526820940e4e0d2107f384e0c12a2125b04678230c17ce12a304a1805d41195002589c182544104a125b02db8158c143608cf0461806c403b200250470829340e4e05d5065d834bc253612a303258237c128608cb09df805d6074a100100ba40096036208190486807640f86))
def a20 : List (Nat × Nat) := [(10,0x10007e83e01e20e106e83681680b00500270132092048822811008003c81b80d006102a814009a03801a00c0052011), (18,0x1e20e106a83241680990488184068011), (23,0xb003a01c00d006482d016009104001dc0e206102c012006802000c805c02a006), (31,0x3a01820b705a0220068028), (42,0xa083c41920c005a026012207903881a00c205802080d0052020), (43,0x3a01b00c906102d01600a204902441140880260120068010), (58,0x3c41920b404881e40e20680308154068011), (59,0xf106483001680a804c02440f20710308104068029), (79,0x14107883241680a904c82440f207103401840b004101a00a4040010), (83,0xe006002000c205802a814009a04101e00e0060020), (88,0x7883241800b404881e40e206102080d0052011), (101,0x55409402a011406802080e006002900c805c014008), (113,0xff07e83ec14209c04c824812208a), (116,0x3c41d20e106482d013209104001c00c205802400d0060010), (126,0x1e20e906a032416809103c81c40c2034), (141,0x4001f00f10708374168099048822010006803081540a004d01c00d0040011), (146,0x2820f107403241680a804c82440f207103401840b005002080d0052020), (180,0xf107483841920b404c82441000710308140090034), (186,0xf107203841b80d806802d013209103e01e40d006102800e0068011), (196,0x3c41c20b404c81f8080034), (208,0x1a80b4030817409a034), (216,0x7883841aa0c905a0244098034), (262,0x3a01ae0d006482d01320910308174090034), (289,0x3f41e20e907083541a00b4054024410007903801a00c205001a00c0040011), (295,0x78838416809904081e40c2034), (306,0x15502980dd066022810806c02a814009a00a), (307,0x7883541920c005b02d015009904882000f206803081040680300148080030008), (332,0x8c83e01e20e006082d00f207103401840aa05001c00d0040019), (341,0xfc07c038016808003f81e40d006102b81540a0034), (344,0x1e20d406482dc16809904881e40e206803080d0052011), (352,0x2aa030015008a04001a00a004101e00e0060029010004401800a), (363,0x15501800a804502000da0680280104070030014808002200a), (364,0x94830010004101c00c004000d), (365,0xaa80f104c024410007103401600aa05002080e005202000c8044014008), (367,0x12805a02a00d003801a00c001a008), (368,0x7e83d01e20ec06e030417807c), (369,0x3f41e80f1076037018207c), (381,0x7403641ae0d00648310110048), (385,0x5041680a8034014007003401800a4040011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35100c380a5c092e0587050a8029400f6085b00e4815a41c9209450526836cc11c208d701cf8259404a605b100e5c2c540da101c9846f81cc4119e08c308f984af411c20241009fc0e7c1a890127809180a5c11be049703238161c142a00a5003d84e0c12a20e21009f8238411a60a4d03908049c1c9208e3046a80e5404d60c5d053d8170c29190173846f823840e420a4d024b822ec119e08c3045e82adc0c8e0a1509c18475c014a007b04a884fac1ad60f75045c805cc11a201bb03ed831b41c920685096b80f3c11aa08d3048683a141ada0003046382e54086e0deb0332819840cb609fb04f68238c27da0a99023784de4072a140907a581f4418a501bb8052801ec2706095109f5852841d0200c3046a405ce11be0497032382854270608cf046181704055e0045041984af2027f0123014b8237c11c2072105278191c142a007b072482354024e08e301ca809ac07160a7b02aa4049e11be0647050a81c840d0a123d072482354024600c504678230c182a0ecb032b8231c15320007093b84cbc119100c384698293c0c8e0a150052801ec2706095109f5822f41ad60f75045d822e40a8a00c3006382344074e02b705bb8049c11c20721034381bdc0cce02ed046380bbc22210127845d8233c118608bd055b835ac1c42029f00918394c219e137a8063c151400f613eb045e835ac1eea08bb045c831b420f608e1046384ae41c4100c389c18233c117a08bb04618011410620b428052c233c117a08bb04618072c03b201e1046a8005611a60f450468400462706095109f58233c117a08bb046182a3408560a1b02b3820940f86001500528049c02e600c303fd801ec1c4208e1052681c9c004e08d500e58031c11be05bb069782344002211690485838dc1d0608d705008046e0baa01d48063c030c104a13eb000a84e0c024e007b04a881fec1c4208e103938009c11aa01cb02b38286c197608bd0467822ec11860a8d092d8209c074a024301c58235c0a3a01d5008d8234a018707c304128286c085608bd0467822ec11860a8d00108232c0176139b046f8238c049e0bf7046c8008c08fe08c90042808f4046608d100128235a004708cb0467822f4117608c3075b848cc0c1608e0800ac10ac2706095109f58496c117a0d6b07ba822ec11720f5f0464800541196073709dd804fa002b08bd0467822ec11860a8d09c18496c1ad60f75045c84fac1a7608c704a8815bc123e0b9709878235403960f5f0464810ac0f860651046b824dc0ff6007b018183efc1c42016f000a846fc11a1002189c18496c117a0d6b07ba822ec1172033900108008c018e082503e1825441ebe00c304648237c09120293005d4031e0042002302b3810ac117a08cf045d8230c151a033909c18496c1ad60f75045c844c4197e0cdf08198362c18f6116904db8234c11aa08c700dd8251c1a760f5b068e8234428360ce1006f805a2004700210215822f4119e08bb046182a3411ba00230063807ac039201df00eb841bc17fe08d504688234c076205b70848807a6241204d700dcc14bc0a2500c7801184e0c11ba09530010810ac117a08cf045d8230c151a034106b583dd411720d0704708031c1ac208d102af816dc1b160c7b04638037c19fe02e5016680b2401d60145846a84c8c11c500df81d080e9c072208df04658238c09220a1707994031e00461383046e8254c0042042b045e8233c117608c3054680ce40682125b06b583dd411720d3b02b7839ac118e093904648362c05ca0eb9030f80e9c08e608de8011c4e0c11ba0953019c80d0424b608bd06b583dd4117608b909f583d7c03d2056f0464824e405ca03a701c88232c1dda08e28010c0cd406721383092d822f41ad60f75045c848ec27d60951052e815bc126e091f0925824040046028700104030e0ace042b045e8233c117608c305468286c067a0335019c84e0c24b60d6b07ba822e427d607c304a883d7c1a760a5d02b782324118e091f092582e5c1212065109878235c11aa023300e58398c0a2a001504148235c2706095103e18496c104a13eb0144801ec050600bb046f84bfc220a033901af815bc19860cc6800ac009411ae08e1000a84d22017708cb045e8233c117608c305468124401be0d868042c29c411bd001184688159c08560a1b045e8233c117608c3054684244136a03e10008822e41ad60f7505ca84e0c12a2125b09f58021411aa01b900a28104417f208c908a583d8c2569008582b3810ac143608bd0467822ec11860a8d0848826d407c20011045c835ac1eea0b9509c18254424b613eb09668231c1a76008500528031c1f7e101d04978234c017e00bb05278030c237608e28149c01ec0ff608df0397816ec2706095103e18496c085608bd0467822ec11860a8d041284fac0ace0a1b020781034257a07b104118191411a201e101818388411c20a4d013f806e411aa0c4d069c801ca04ff099108b4844dc13520f5b072c837ec11a501b9846884e0c12a208bd0467822ec11860a8d09f5835ac1eea08b9084882e54136a099d00a284c2402e6016f0731815ba0133138304a881f0c24b6042b045e8233c117608c305468209427d60567050d835ac1eea08b903f18028411be05bb03978103c257a082303228234401be1147003d82c9c06c2109105ca805cc02de09b506818398c203a0099046980214149e052d00dc83f9c217e0815013bc290c02eb0a2708f74037e0e5e042b045e8233c117608c305468159c143608cb002183604169609df0501828041fce03e100088119c135211e68050c1f8c0f861383092d810ac117a08cf045d8230c151a082502b38286c104e13bf00508037c270e08cb046481cdc1b0204cb00218128c094a0b63050182804164a08d5000384e5c1fce0d2101f082f6423ce0e7303294005608560825050d82384149a072706978237c002a07e309df83adc11950015841282384149a072706978237c049e0fe7091e8158c14360cbb031e8192c2706095102db810ac117a08c3045d8233c1546017502e68177c0029) (ReplayFast.packedGroup 2 0xa2307aa8235c046201df01ca8238c182a0657088e84fb4153209e700f0c148c187101df8323828541c9208d50342829ec0516026b0a048238c182a13ec8090c048c052e08df024b822ec119e08c3045e82adc0c8e058701cf825941ca60121046b816c422ea06d1034a81a2c22ce01d9854a8327a03af08df032384e0c105e1487046881cc40fa6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa4f03988288c10d20f55046b808c403bd0121814b8237c0c8e0587050a8029400f6138304a88233c11860127041781cc4290e08d100eb8234c149e067f03428048411c2) (ReplayFast.packedGroup 0 0xf5c219c0d6208e305f480dda024f))))
def a21 : List (Nat × Nat) := [(8,0x1e20e105a026412206803080e0068011), (10,0x7c83c419e0c205a02881320920450130090034), (16,0xbc83841680990340184070034), (17,0x17807c03841ae0b805a02c014009904402000fe06802000e0068018), (66,0x2f00f805a02000fe06802c00e006e034), (76,0x1e20e105a026412206102800e4068011), (80,0x1e20e105a026412207903080e4068011), (82,0x7c83c41680990308144068011), (93,0x7c83c41c20b404c82440e006802000d0030011), (97,0x3e41e20e006783001680a904c82400c204c02080e0068011), (99,0xf907883a019e0cd06002d016009003801840a004101c00d0060011), (111,0xbc05a028013209104081c40c2034), (141,0x3f41e20e106a83401840bc05802880f8070), (144,0x8883c41680a904c81e00e006102080e0068011), (147,0x2c00fd07c83c41c00cd06082d015208003801840a004902080d0052020), (159,0x16007001f40c20580280134082020), (162,0x1fa0e106e03601a00b405001f809c034), (185,0x11007883001680a904c81f00f006102080e0068011), (186,0x1d40dd067032c18404a), (220,0xd8068033c1960c9062023c110048), (221,0x2200f907883801800b4054826412006102080e0068011), (228,0x2c00f107403801a00c105c02d016007803801840a004d0248104068020), (229,0x17c08003e41d00d806a82e010007d03c01b00b803c), (235,0x11107883041680a904c81e00e00610268104068011), (236,0x3f81e40f107783901840b4051010407e034), (239,0x2c010007c83c41d80e005e02d015208003e01c00c205802a8140068020), (240,0x7e83d01d00e506e834419a0a4), (244,0x3b01b00d0067833419208f0440214098048), (245,0xbf03f81f20f706082dc1680a904001b80c204f02080f8068029), (315,0x1de0dd067032c18404a), (319,0xe105a02c01500a004b8244110087034012407003401800a4028008)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x6470507841ec0cce08d306f3824342602025304c28153c242207cf01dc8521c153e09f304ff8281408d208d10398837ac0fa208cb084883aac264e0c948049c161c11b608df005282384092e08bb04678230c117a0ab703238283c052e00c500c380024012a08cb03988001c00ce08d50724841ec0cce094504ff8281411a60a9f06f58243404a6054b0848805fc264e08d08033c237c1196073102c38236c092e08bb04678230c117a0ab703238283c00ce1079047180e1c290a026b012980944051a08d3046b8170c149e1175036881a141bd60a3b0037c1a2c1529006782c38236c117608cf0461822f4156e0a0304fd841f41bd608e30a428094c04a2137a8009c12a4020a08c88003c4e0c12a20587046d822ec119e08c3045e82adc142a0d33067b8280c13f60e4903428116c11aa123d00498118c118e0007005b833c4095208c88004c061c05de0587046d8237c014a138304a882384092e08bb04678230c117a0ab70323828540fb6083304c080e6c292608d1015b80bb4247a00d900728232c022e084f0699833dc10ae0a0304fd8280416da0687022d8024c001208e3083b80b1c118e08d506f581514212208d30993849aa0013006f00338232c130202ef01cd80bb4247a0187006284fac117a08bb04618129c1a6a0f49064783ad4118e0915089084dfc11aa092502a281814017e08d300048004c04a6053b028f80602022f08df0470803640b0e08db005284e0c12a20981017780e6c0c8e08330a4982344056e02ed091e80a5c27d6049704678230c154a08d702d881b440da6124103458045c11c60cfb035282364257e022701458442c04a60121846a8151411a50117891e8238411b6039b01a880a5c0c8e08cf046180b1c1fae08d5046c81ab4257e054504698094c021b12190080c0d94157d00e5846f803640c8e138304198524c11a20123014b8161c11b600a504a88125c00f60e5304318388411ae114702d881b4c290206b1047183f5c11b100d989c18191c10661493046880adc0b0e08db01cd8048c052e00a504a88125c0e62071704658238c00f60fd50a2a83f5c14c6010104638045c11910095809180a5c11be049703238161c014a007b09c182544024200e5006c8451c290e08d10086802540e42071704708238c1d560fd700808327c022f13cf046c40256021a08df032384e0c024200e50a4382344228e009500b78048c052e0497045d8233c118608bd055b8161c142a00a5003d8254403b208e107558394c022e08d70342816c413fe148108ca8327a03b308d1046f8191c142a00a509f5822f41ad60f75045c829341c9208d500eb8235c04620e3709b54075e092e06470093c16c41cad0117809180a5c11be049703238161c119e08c307558394c11ae05b10368852040d2a068b00ec4043611be064709c18048401ca148704688451c06f60297024b8161c142a00a5003d8045c021a073100eb8234c149e0e49034282354247a012704708394c11ae05b103698520403d5) (ReplayFast.packedGroup 3 0x8d50a508000c0fa60731021482d2c1b0200c58501827ec0d0a00bf82318116a000708df032384e0c0b0e08db005282544016e08d50a5081ee4290e08d1024b822ec119e08c3045e82adc141e08cb000181c5c0cca0ccd034280f5c0ab609ff0469842041bd608d709338424200070587046d8232c073e1383046f8029412a214a103e78125c0c8e0a0f04678230c11c6026b0001827b413ca09e7022384dc408d6046f091e82a540fa20eab081680dfc11ae037702d881a2c0d4606d48001c161c11b608cb01cf84e0c12a213eb045d8233c118608bd055b835ac1eea08b906f584654172a08c908a38000c01f2102d09b084dea016f0587046d802942706095109f58125c117608cf0461822f4156e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x497045d8233c118608bd055b8191c141e00030078801ec119607310699803141695000382c38236c11be00a509c182544092e08bb04678230c117a0ab703238283c016e) (ReplayFast.packedGroup 0 0x2de11ae02b7011880944225e1123003dc151411a9000382c38236c11be))))
def a22 : List (Nat × Nat) := [(1,0x4401e20b405782a413207d03c01c0068011), (3,0x12e08003c41d00c105c02d015209903800d0042011), (4,0x2220fc07882d015209903c01c4068011), (9,0x1820bf05a00fc06802f), (51,0x2c00f105a02bc15209903e81e00e00500278100068020), (55,0xf907a83c41de0e406a830815e0a2), (61,0x1e20d106682d009c034), (73,0x2220fc07882d015e0a904c81e0068011), (74,0x4441e20b405482640f00700308104068011), (91,0x1e20e006a03441900b404001fc0fa07103081400920340148044010007), (95,0xef07402fc1700b005782a4148088), (128,0x17c07e02000fe07d03a01bc0be05c), (134,0x2f816007e038010007f03e81d00e206f030817009a020), (144,0x1e20d105a0138098034), (147,0x7e83e41e20e806a82e0132078), (235,0x3f41f20f106a82a4132078)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2645 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2645 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2645 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2645 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2645 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val) < 2645 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val) < 2645 ∧ newAt (outRef (384+i.val)) = (384+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val) < 2645 ∧ newAt (outRef (448+i.val)) = (448+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 29, outRef (512+i.val) < 2645 ∧ newAt (outRef (512+i.val)) = (512+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 541) : outRef (i) < 2645 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_4 : i < 256
  · by_cases hp0_2 : i < 128
    · by_cases hp0_1 : i < 64
      · have h := routePg0 ⟨i-0,by omega⟩
        rw [show 0+(i-0)=i by omega] at h
        exact h
      · have h := routePg1 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
    · by_cases hp2_3 : i < 192
      · have h := routePg2 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
  · by_cases hp4_6 : i < 384
    · by_cases hp4_5 : i < 320
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
    · by_cases hp6_7 : i < 448
      · have h := routePg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
      · by_cases hp7_8 : i < 512
        · have h := routePg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · have h := routePg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 541 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 541 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 541 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 541 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 541 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 541 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 541 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 541 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 541 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 541 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 541 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 541 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 541 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 541 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 541 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 541 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 541 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 541 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 541 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 541 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 541 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 541 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 541 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 541 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 541 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 541 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 541 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 541 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 541 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 541 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 541 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 541 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 541 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 541 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 541 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 541 → wantedMask (newAt (2240+i.val)) = get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 541 → wantedMask (newAt (2304+i.val)) = get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 541 → wantedMask (newAt (2368+i.val)) = get4 s23 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val) < 541 → wantedMask (newAt (2432+i.val)) = get4 s23 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val) < 541 → wantedMask (newAt (2496+i.val)) = get4 s23 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 64, newAt (2560+i.val) < 541 → wantedMask (newAt (2560+i.val)) = get4 s23 (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg41 : ∀ i : Fin 21, newAt (2624+i.val) < 541 → wantedMask (newAt (2624+i.val)) = get4 s23 (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2645) : newAt (i) < 541 → wantedMask (newAt (i)) = get4 s23 (i) := by
  by_cases hp0_21 : i < 1344
  · by_cases hp0_10 : i < 640
    · by_cases hp0_5 : i < 320
      · by_cases hp0_2 : i < 128
        · by_cases hp0_1 : i < 64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases hp2_3 : i < 192
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · by_cases hp3_4 : i < 256
            · have h := newPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := newPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases hp5_7 : i < 448
        · by_cases hp5_6 : i < 384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases hp7_8 : i < 512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases hp8_9 : i < 576
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := newPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases hp10_15 : i < 960
      · by_cases hp10_12 : i < 768
        · by_cases hp10_11 : i < 704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases hp12_13 : i < 832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · by_cases hp13_14 : i < 896
            · have h := newPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := newPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
      · by_cases hp15_18 : i < 1152
        · by_cases hp15_16 : i < 1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases hp16_17 : i < 1088
            · have h := newPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := newPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
        · by_cases hp18_19 : i < 1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · by_cases hp19_20 : i < 1280
            · have h := newPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · have h := newPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
  · by_cases hp21_31 : i < 1984
    · by_cases hp21_26 : i < 1664
      · by_cases hp21_23 : i < 1472
        · by_cases hp21_22 : i < 1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases hp23_24 : i < 1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · by_cases hp24_25 : i < 1600
            · have h := newPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := newPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
      · by_cases hp26_28 : i < 1792
        · by_cases hp26_27 : i < 1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases hp28_29 : i < 1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · by_cases hp29_30 : i < 1920
            · have h := newPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := newPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
    · by_cases hp31_36 : i < 2304
      · by_cases hp31_33 : i < 2112
        · by_cases hp31_32 : i < 2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
        · by_cases hp33_34 : i < 2176
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases hp34_35 : i < 2240
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := newPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
      · by_cases hp36_39 : i < 2496
        · by_cases hp36_37 : i < 2368
          · have h := newPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases hp37_38 : i < 2432
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
        · by_cases hp39_40 : i < 2560
          · have h := newPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases hp40_41 : i < 2624
            · have h := newPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := newPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f h i hi
  by_cases he : i < 6204
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-6204 < 541 := by omega
    have rr := routeEq (i-6204) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 6204+(i-6204) by omega]
    change Replay.Sat f (wantedMask (i-6204))
    rw [ne]
    exact good _
