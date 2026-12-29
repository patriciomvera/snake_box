import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x16bafe3bec42b20ad91f20ae82cc50583860e043800dfd224be81288047411e4a8d2a24a3528c4a112834a08657459c7df1f78e4539107951e50793bec025909682600988eed0dd836c0dac1c30730425078c7e10d5833d160034104305cd162c58616103880e2436f0db835a0d6434f else (if page < 2 then 0x41f106a418915e4585160456515c586d5fb6eb161758599dc675d5fa39c0eea505141139bd3df39a98af4f793fc39b19bf3b493fb4f69888c0d301ac036fe6bed19dd31a4c6a3210c6c31b52c24b07019c032fe5beccb6f2dc8b7562cefb214392501504528172c5ca4a9c5b016bd2a4 else 0x87288f522d88d4234e07e22b1f0823a08e785048b37c688d181befb8850c5e817cdfb11799e07c17b042c0df01011ec4aa1245fa27e8705dc03efe8bed9d600c783120e8039b0e4dd877849e1477fddfe77e5df676a9d9776b1dab7669d987647040c0d701bc03afe7bed504d413d6a2)) else (if page < 5 then (if page < 4 then 0x829a29e8a7208b35e4f693cacf293d9e3913d8df473ca1f468a50f563c91f323d562907cc63483d7cf267cfcf5e8d11f3e3d4e2867cc2285c2af080c187045c0eafecbeea3463254ca73258c99788de22c24b07fc183044c0e701fc04afebbee62922ef8bd62f04bc876f1dbb76e88f7 else 0xc056feebef16de5bf56e45bd56ee8756547874654496bd53e593166959c564b96c566f85d1665949566895d54b9517145a52bdf5f515d4a9943145852ae521c2c7094c18b014bfb6fbb869110944a911d4459110858a351853a43c857634e8d3614dc016ff93e9e0ac8a8e08d82323ff) else (if page < 6 then 0xc05afefbef5a668df1a8669d9a6f6ade397956239c955dabe956a39e6aea39b9559a1a6809a138d81a00684a35f686636468063579b59a168d8e529684635e99fa6aa640e2ba640a2ab8add901645e2aa9aa19268ad992464022b2648a2b1c3270b2c2b709cc257082c18f047c0f3022 else 0xec5cf47365cfc737a65f73b64cb73840019339cf8996dce373c64d173ea65d73fe660c3530b5c2c3066909db8f6e25b866e09bc66f35bc26f4dbca6f11bcb6f4644ac34f0cbc197049c0fb017bef9b286d01b3b6cd9b319031b559029ae695f27a195ea682c34b0aec193048c0f7023))) else (if page < 11 then (if page < 9 then (if page < 8 then 0xabdebddabeeba4ae8eaf3afbaafeae9eba6abd0fe8aeca9dc3788de3387cde737f8df03e3ea043e36b41a80aa063e42b84a806b3ba6e6b8bae1a9b5a6d2b82ae06b442f80be32f8a94aad16945acfa9441c6493824d6affa7f0933ab4c576187c617a6b8616a6b061b1866ad218569a9 else 0x6f9ebf66f8ed6eafced95b5adac4aeeabc0aef6bb7b52ebbcaefebb8b5a6bbeb526bbbb52197e6671992660198bae5da1eb2eab8eacc983761c18386111933ad5d739b4dad355c01682ab9568b5a1aadf4db54d8535d4d4b2b69c54bbd2f5a70d2ee4bcecafa70513a4651190463ebb0) else (if page < 10 then 0xb8a2e27878ab0fb966e24ba061128466ae8b84eab280ba04480e60d6b78df957e59fd8b92ee48b8cdec57b25ed57b3ee2ab77ddeb78d5e3ba72de34a726e1078e29c8b82ddd6a571dcfa56ddd4a569dd3a566dd8b75dd0b7412c127426d27742ad29b046bf2afd2d0eafc2d10b5b2d0c else 0xb98eee5b98aeb68e0e37d8e9a3a28eaabc58e963b0af2ebc4b8cabc8af0ae2f8eb2bc7bad2e2e8e92bcaaf0ebc9bb36e308eaee2dbac2b7e8cda32a8c5e3238c66e1f89f6268ad86df1ad9edf0b7ba1f1ba82e9f86da1dc879e1e18782b0db8ae1e3ac42e5dac2ee26b8961dbb9e6b0c)) else (if page < 13 then (if page < 12 then 0xba1256b94ea53394e2cd6b36ee38b34ecd8b8d6e34bc56cd4b36ae37b8daf1e94164be92864b092aa4a79292c1fb072e8ab092c20bb6ec1eba26c23bc0642c9156bfa913e458aff2e7d916ebfe9152bf9ba02457afeeed1b9f2ee7bb3eef0af9ae61908ebea9072be5b99241fbae2e60 else 0xbd0ef57b5ea7709da27679d8a7659d927869e26787bcae788bcb2f2abd6ad709b8ad73b5d66e1b5cad749baed78bb5ed76bd566959a366b59af6d57b5666b8b55ad589b0ad5dbafaf1cb56ed5a99a266bb4b6669b4aed2f99aad2e968e59e97165c99736d17b4665d1b46e5d2ba1af21) else (if page < 14 then 0x81adf9eb88ee09b749d83b6e9ba0b5ed9a8620d746b412cc3b03ce2832ecbe7abc8334c3a28dda36a8e3a396dbca3b2f09b6f6dc2bc32f4fb6faf0bb70ef0dbd42f0ebd46f67b6b28c7a3068bda2f28bba2e6db1b6caf4cb686850a12e84abbd27919eb67b09ebe7b1b66e7b5b67eeed else 0x48a4b142a649962654af3298c94d25204c82d50182031f156c540b4f2d28b382cacb1c2c00af72b98ae32b2cb592afcaaf29d8a6b28f4a082d609d5258c6552d4c4069979fce7dadcd23e10f6c3c3cf0e3bf4eb63a0af85be12f77bdd2772bd8e699995e5ac90daed9babe1f886fae76)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0xb31ed07ac22d06b312d30ab06d28b27acf8ab6ebefafb6ad9ad46bdead3aa63aff6be9af82bd8a71a9baa6e29afa6b69aaa67e94ba3d690c82fe0be961a51195c9519546d51a95dd2d54b9e5279a1a57d94b251562f5b4b62ec8475c804e86d604da49144d548f551c5459230543122d else 0x854a6f59d7856e674a969a7b6884a9ca9f18bd66f78c029029049a3838e0eb12ea2a74b3996f0440e183920aa8c0ca10811f508f00b6aeaeb512eacbd52f52bd06cbeb88ae21b2fef1fbc76df4bc5ac75bc8ef20bc6ef17baaeee8b94eee6b94aea9bb92d42b65ab0ab4aab09b322b07) else (if page < 18 then 0x4df1eee41590a9594a9715ab55e4acd02e639ba53983fe820a5e97249d5030e20caa894fe96d56c79f22b1429f0b1024914091585578573f01329151f247cb80cc02c43fd81e604822952d10cba7bd0868b084ec3f9e87c994e49a12d0bc010c6c80b13443407ca8ada208d58569c72e else 0x5aac47572696bb691c1f522c48ae7bd5ee77a9a48592e611d1c95ede1c9265021047a2c5251fb08ba4a337156fcaace4a59d10e9b8d89ddb1e5ec7238f0faa5b2267992b907a9539873a13537e382670f92068be72ea489a9f8231171ce16a5e0235a0fa87b1f2204837ea9a6a8b44d4)) else (if page < 21 then (if page < 20 then 0x5aa42eda10d50e9f527d86b86730716d1b40fdc3f40fc97345cc172f5cb17335cd572a5cc573253f52124865218117c46886eda32541254040365aa3f44fac93e64fe8eff13cc4d712ec4b712cc49711ec46710ec4044bba37e1e95b3424791fe48caa9a98104347ff94fa6a09248bd4 else 0x6991b32a47586e6c485302788dbb124e817a499039665ea4bacdde8fa0bdebb40d85088a74dab36a9817b21a91c6504df4a61e7d661d2961a45965436f67fd41d103142e62fa6df99d9a6190d9b11ec781ac569eb1eac6253229b0a436c7c383e318a124db84ef8b7cb184dec6989ebe) else (if page < 22 then 0x8e28ac44e6841a2c824096ed16916b1014a481ebc3a756ae22ee16d386249c6de6c3920a4fe9577211663ed6db36be1ad93ddead364a84408187fe0b922b96c6d012413198a1e58c6812fc6656ce27422dfe1531ade241376d99814d981538382f19935e9f3834dc24ef68637734dcc else 0xb3d1384159689c41da9a09d064b7369228835a501ab3a67274089a051bf51ee383023da48596e8918e4ea0548797b941f48c0696468bec4b92656aca531eea5bedc30388651c3888d7b3615ee8aa19c31a45e828a20651919b4e1a3636a8b717990d38648f3208941237114b37ae811a))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x9d2d04337d887aa8c503ca0e274c07506af386d9ab614605c5ae422c7699c0938710714239413abf182261ca48f9ca1eb0b1807039c182c39fe1ed19da5e3f8031ee49f326ae1f6c20ea6f9c599ce5ea28a86018806424ba07106d4150dfda1669389c36806a4d023f2daa0320c6aa3d else 0x18f0349292063852d4b112c3ca756ec9bb30de8a2326cc6302ac063929a8998283cb402eecb1f276c9d628393e10a1e03b200027b380c2a00a8c2a992298fc9ced81b372cdcf20ccdd92378fcb5be5e7d0924729113e72c86b026aa73a73f076ce3b97ae1eb1219e93a0c1ed91fad646) else (if page < 26 then 0x2bf01e4291cb512b187752cc0a2f329076e26f0ca82684a594104ab62a74afb2a7109904989b02b0671c2ccca3126b49a82a7c9d3272cacf2b009cc2c28af92958b122a499882d5cb4d268ca1155cc64a18f434a2a00ae818c53ad5b3062f190c6372978b562680626263863b91b4ab8 else 0x1f34a93257c9511d7075b2588b0718d8a4f2ee875a2b20ae52c5ca722a2464f194894e25689525794955322e10629b0a494f0896649e4b3525ccb2627ec7d32b1cb342940c824200ade2b30a872d202502d0d29e0d18ad72c8876f1d809ba133cab125a09b52cdc439a05904626aca78)) else (if page < 29 then (if page < 28 then 0x9c4499125d0988900cab327d4b0b264caf415ed08426c4ab9260498c268899e27449641940a41094c9ec2a8c9f9266cae227489f626649e52c81a712ced8652580ad12b68acd382c64e62a0a1a2930a1b2784b0c273ca280958bbc2a302eb2928a105af0a3f1da4ad62d10ae026b09df else 0x2d689cd9c150fe0860a462ac876619246421d8ca3826909a618509c515e89dd2c8499713bc9d047f89dc2718a904078a8a2a448092b40b092b14b082a089926578a45260cb5b2d70b5d0d7c43a276129726267292d4097d25b49b727e898b1d88a3c2668aa226089e79ca896727e272e) else (if page < 30 then 0x2cf476828f87fa29b8b0129a0b232c68a942b9ca0465c476527dcb2c2a80a16251ca2b293476727d0ad32c90a1da644a172cb4a132850e4029547712bacaea4045260618e6ab2c10b0641249d42aecaa40c88aa6296c9e3202cb052948a9b2c08b462bb0aed296a2a9283494928a675f else 0xc7e476c)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x1eacc0216f47a5a2d4a3709bc2721e54be92cf0d372264b92234ca8f045c7b5cc68bb4ae5e6c7294c821cc68c1d1e8331a2b9420f2e34baf5a5731a5d765815d7cbb92fc57951eb0a887444b742db844e0889d0b0890ecb2a1c27304307f216e48950000ef12bd0bf22bc9a7f224cab2 else (if page < 2 then 0xcc6b31acc69b17097c7a2cc690eb6d2b31aad8731acc6a9992fdb31acc6b31a29f431427af31acc6b31a2b10b98288b31a2ed8afacc68a562a1479e2bac23a28a427a28a8b1b2d58a81cc687981e707aa83753d69aa284bae6331acc68226268a4922f461342eed9276f9423008faba4 else 0x97e331acc6b31a2d32596a1b1bf5089c3392c8c21c2aa43082bcc5a109f8b04b5d1bf61ea25592cf423b95682755f8e947a4959db90c98e2a1309be073f31a7dd8a582e2ca7e0e2683a1e1cb4d2b8331a8030ac5cc68b5ecc685aecc6b31acc6b31acc6b31a1e84b461fb1a5e5d8331a)) else (if page < 5 then (if page < 4 then 0x2f3331a2ddc92ecc68b7129fc2742800a556cd6ba36fd331a7e6331a841731a1eec9b1cc6b31a5a589f62b36bab2a4ab7fcc6b31acc6b31acc68b368e2d2f4cc69e72433eb4bcc6b31acc68b42705ca8aa04cb47cc691a4cc68be5a0f49bdcc69b211e7f31acc6b31a45a9a05cc6b31a else 0xcc6b31acc6a586cc6b31acc6b31a844331a2914a3eab5f31a7c64212cc6b31a2c0b31acc6b31a9e9f31a96149aa2e5331a1ef331acc6b31acc6b31acc6b31a4c0a5ffcc6b31acc687a9cc68a86cc6b31acc6b31acc6b31a2d6731acc692a2cc68b8ecc68acfcc69884cc6b31acc6b31a) else (if page < 6 then 0x271de716d04896cc689bf2a0331acc6b31acc68af1626b31acc6ab94cc68b43cc6b31acc6b31a271b31acc69c4ecc689b3cc6b31a279331acc6b31acc6b31acc689abcc68267cc6b31acc6b31a27c731a11a331acc6b31acc6aef111a731acc6b31acc6b31acc6b31acc6b31acc6b31a else 0x2a7331acc6ab9a213731acc6945bcc6b31acc6826094b731acc6b31aab1c4f9cc6b31acc68277cc68d35cc6b31a2d8b31a716f31a2830abd2bff31a206dfd0289731acc69bedcc6b31acc68aca681b31acc68b8c1289c15270f31acc6b31acc68266cc6b31acc6ab99cc6b31acc6ac55))) else (if page < 11 then (if page < 9 then (if page < 8 then 0xcc6b31acc6b31acc6a9b7cc6a9b4cc6b31aa7081d4cc69d371e398f263eb31acc6b31a2ee02d7318731a16c079a352731a1ee731a946b31acc68b7dcc68a592ac48307c1331a207914ccc6b31a1e8f31a98247a49630220cc6878d5d057af2d60a4e6820aa242268351fc422f2e95a07 else 0x2d2b31acc6b31acc6b31acc69bf2cc6b31acc6b31acc6b31acc6b31acc6b31acc6826dcc6b31acc693f6cc6b31acc68e30cc68bc519ef31acc68a8ecc6942a284731acc6b31acc6b31a2bb8a0d2dd731acc6b31a1e6e98bcc68b09cc6b31acc6b31acc6b31acc68b13cc68261cc6b31a) else (if page < 10 then 0x9d4f31a226331acc6b31acc691da767ca107d6ca26cc6b31acc6b31acc6b31a2c0731acc6b31acc6b31acc6b31acc6b31acc6af50cc6b31aa3d0aabcc68a52cc6b31a141b31a1f9b31acc6b31acc6b31a442f31a199731acc6b31a205b31acc6b31acc6b31a2aeb31acc6b31a16bf31a else 0xcc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31a964731acc6b31a87df31acc6b31acc6b31a2ee8a0b7670b0a430c219cc6b31acc6b31a6fc5e9ccc6b31acc6b31a87db31a2900bfccc6b31acc68a20cc6b31acc691a8272731a2f360d1cc687bacc691a9)) else (if page < 13 then (if page < 12 then 0xcc6b31acc6b31a139b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31a2ddb31acc6b31aabdb31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31a5e0f31acc6b31acc68a42cc6b31acc6b31acc68b6fcc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc69b42 else 0xcc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6abb3284f31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31a987f31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31a2dc2993aa0731acc68b50cc6b31a) else (if page < 14 then 0xcc6b31acc6b31acc687a7cc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31a272331acc6b31acc6b31acc6b31acc681facc68276ae9f31acc6b31acc68a09cc6b31acc6b31acc6b31acc689bc else 0xcc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31a5d6731acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31a5ee82e62d9ca07cc6b31aaea731acc6b31a2f6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31a)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0xcc6b31acc6b31acc6b31acc6b31acc6b31a2c6731a2700223cc68793cc6b31acc6a39c2e98467cc6b31acc6b31a207259a6c6331acc68c10cc6b31acc6b31acc69b2b2cdf31acc6b31acc6a39dcc6b31acc68a3fcc6b31acc687a6cc6b31acc6b31acc6b31acc6b31acc6b31acc6b31a else 0xcc6b31acc689f5cc6b31acc6968c1edf31acc6b31acc6b31acc688cc268f31acc6b31acc6b31acc689a4cc6b31acc6b31acc68269cc6b31acc6b31a089731acc6822809a81f7cc6b31acc6b31acc6b31acc6b31a38c6641cc6b31acc6b31acc68a1fcc6b31acc6b31acc6b31acc6b31a) else (if page < 18 then 0xcc698ddcc6b31acc6b31a84af31acc6b31acc6b31acc6b31a9e7731acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31a988731acc6b31acc6b31acc6b31acc6b31acc6b31a1e4b31acc6b31acc6b31acc6b31acc69b1024b731acc6b31acc6b31acc6b31a5a2f31acc6b31a else 0xcc6b31acc6b31acc6b31acc6b31aa09f31aa0a331acc6b31acc6b31acc68b7acc6b31acc6b31a1eb731acc6b31a273331acc6b31acc68a0a281b31acc6845e117f31acc6b31acc6b31a113f31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc68b86cc6b31acc6b31acc6b31a)) else (if page < 21 then (if page < 20 then 0xcc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc69c0acc6b31acc6b31acc6b31acc6b31a else 0xcc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31a) else (if page < 22 then 0xcc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6a590cc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31a else 0xcc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31a2c3731acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31a))) else (if page < 27 then (if page < 25 then (if page < 24 then 0xcc6b31acc6b31acc6b31acc6b31acc69757cc6b31acc6b31acc6b31acc6b31acc6b31acc6b31a1e5f31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31a else 0xcc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31a0c0731acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31a) else (if page < 26 then 0xcc6b31acc6b31a5d5731acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31a else 0xcc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31a224731acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31a)) else (if page < 29 then (if page < 28 then 0xcc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31a else 0xcc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6a29ecc6b31acc6b31acc6b31a) else (if page < 30 then 0x1ef4a4acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31acc6b31a2b9331acc6b31a else 0x331acc6837c28c1159cc6b31a1e5a57826c331a1ec9b1693ac66f2c607afcc6b31a)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x3f017809c01f2908cca42232803400e006002901300900112805400e006002901300900112805401a007003001480980492805401a006002901300900112805401a007003001480900115206901c80a7480e4052009a9014809c013a4052027004f20290138027480a404e02593843f901b80a404f26053019806c028013808800d26053019806c02e013808800d4e037017809f380dc05e027a701b80a404f9c06e029013d380bc052027ce02f014809f701780a404f20050018004201e00e006002142061020808684082021008e1020808402342041010806708104042019a1010806402384042019008c1010806402319088c600b0038010006402c014004460130038010006402c014004460130058010006402c01400446013005801c006402c0140044c81640720199902c80640133202100c8026c808403200988024006002000880380180088802400a003000880380180088802400a0030010004401c00c8802400a0030010004401800891028808402344042011004c201100680268808402200f8402200f004c3811c04e017007801e00a00347813c05e00f8f027804401f1e02f008803e780bc02200fd2049014802624092029004c480a40320099202900c802624052011004c9014804401348064022009,0xec20e950e7f0e690e050da10d3d0cd90c750c460c180be90bbb0b8e0b600b4a0b1d0ab90a550a2609f809c9099b096c093e091108ad087e084f082107f207c4079507670739072306bf065b05f7059305640535050604d80474041003ac0348031902eb02be0290026301ff01d001a101720144011600e700b8008a005b002d0000) else (if page < 2 then (0xa0030010004101f00f0060020a0030010004101f00e0060020a0030010004101e00e0060020c102080f40438204101f80860408203f010c101f80e40430407e03d010df81fc07e02ffe03f01b80befc0fe04101fdf810407e02ffe04101f80befc08203f01bff02080fc06f0407e037017f901c80a4033e408203900cdc8104072029f204101c80a6080e4052019f203901a80a7901a80a4033e408203901ac101c80d4053e4072037014f20370148067c81040720378203901b8066080e406e029e406e035014c101c80dc06b3709acdc25f37094cdc23337088ff03b80fc06f3603b00f8070037019009802d3605b00f8070037019009802d3605b01d807c03801b80c802d3605b01d8070037019009802d3605b01d807c037019009802d6e03f01b809fb80fc06e0279a84be6a1299a84666a1119a01d007803801a80c80480149a02d007803801a80c80480149a02d00e803c01a80c8048014b503a80e406b2f088cb815c03e01800bc0540260074b815c06e01f00c005e02a0134b815c06e01f00c005e02a0074b815c06e01f00c005e0260075780fc05e00fde03f017803ebc0de02f013d780bc04e00fde02f013803f780fc05e027,0xdc40d600cfc0c980c690c3a0c0b0bdd0baf0b800b520b230af40ac60a970a690a3b0a0d09df09b009820954092608f908cb089d086f0842081407e607b8078b075d07470731071b070506ef06c1065d05f90595053104cd049e0470045a0444042e041803b4035002ec02bd02a7024301df017b011700e800ba008b005c002e0000) else (0x3440e2061028f10308144023c40a2049008f10288134023840a204d008f1030814409b4409a049008f10288134093c40a204f008e1028813c023c40c2051027d10278124023c40a204f024d10278134023c40a204f026d3c223c40de051027df027811c01f7c09e04b007ef02f813c0973c096047007ef027812c08f4d0a0d3426f4d09ad342534c06601b00a004d02501100194c06601b00b805002681280194c06601b00b805002681100199604f026812f5813c09a04ba4850692129a4846692111a403200d0058028012408c044a403200d0058028012408c008a403200d00580280124088008c90348124013640a2049004d10248114013a4092047022df02b813c08f8e057027811f1c0ae049023e702b812408f8e04f024811eb813c092047ba0550268116c8154092045c502a813408b940aa04d022e28154092045ca0550248116a8134092045a084de82135a084be82129a0846682111a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00f0070030,0xc060bd70ba90b7b0b4d0b1f0af10ac30a950a670a390a0b09dd09af09810953093d090f08e108b3088508570829081307fd07e707d1076d070906a5067606480632061c060605f0058c052804c4049504670439040b03dd03ae037f0351032202f402c602980269023b020c01de01b0019a0184016e01580142012c00c800640000))) else (if page < 5 then (if page < 4 then (0x1f40c205d026ee81840ba055fa06102e8157081740aa04dac03600f006002c8150090018d903c8164033b20590248067c8164092019d90308164033b20790308167c81840b2019d90308164093840b204900cf90308164093b207902c8157c81640aa019b20550248067c81640aa049c205902a8067c81840b2055c205902a8127640f205902bf902c815c033640ae04900cf902c815c093840b205700cf903081640af840b2057024d902b8154033e40b205702ad902b8154093840b205702ad5c2ab570a4d5c2835709bd5c26b5708cd5c223e40ee05902bd581ac05e02c015c0a404600b5581ac07602f01600ae05200b5581ac07602c015c0a404600b5581ac07602f015c0a404600b6b817c0ae047ee05f02b811eaa14daa8526aa141aa84deaa135aa84beaa129aa8466aa111f207502c8156a80d402e01600aa0520220052a80d403a01700b00550290052a80d403a01600aa0520220052a80d403a01700aa0520220053a81740aa045d502c815408bd40b2055022e881c40a2011,0xbf10bc30b940b660b380ad40aa50a760a480a1909ea09bc098d095f0931090208d408a60878084a081c07ee07bf079107630735070706d906ab067d064f062105f305dd05c705b1059b0585056f0559052b04c7046303ff039b036c033e0328031202fc02e602d002ba02a4028e0278024a01e60182011e00ba008c005d002f0000) else (0xb884a6e2119b88446e008003881b80d806802800c2e00f004001c40dc06c03400c2e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40d806802800c3c40e206f028c081c40de069e206f0368147881bc0da0698103f81c40df6e07701f80de06a033013805dfc0de04f017ff03781ac05fde07103780bf881bc09e02fef03f81c40dffc0e206f017ff03881bc09fc40de067017ff03881bc0cfc40de06b017ff03881bc0d7d207903480a7c81a4092029e206902480a7c81c40d2029f2071034812748194092029e206903280a7c81c40d2065d206702480a7881a40ce029f2071034819ec2157b08536c2141b084a6c2119b08446c00e004001840bc05c02c0142c00e003081780b80580280082c00e004001840bc05c02c0082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b805802800837c0fe05f027ef81fc0be057fe05f02b813f7c0fe06102fff030817c09fbe06102f815ff81840be057c205f02b813eba127ae8486b80dc03e01800ba05a0260073740fa05d026ee81f40ba055dd02e815409bf40ba055026ee81f40c205d,0xd440d2e0d180d020c9e0c3a0bd60b720b0e0adf0ab00a820a540a2509c1099309650936090808d908ab087d084f082107f307c507960768073a070c06de06b006820654062605f805ca05b4059e05880572055c054604e2047e041a03b6035202ee02bf029002620233020501d601a8017a0164014e00ea00bb008c005d002f0000)) else (if page < 6 then (0x2f2129bc8466f2111bc02000f207603a01a00b0038bc03e010007903b01d00d0058bc03e010007903b01d00d0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f903c81a4073f20790348167e40f2075034c081e40ea0598103c81d40d3f207903b80e7e40f2077034c081e40ee059f207703a80e7c81dc0ea059f207703a81a7dc0fe07701bff03b815c06fee07703980dfdc0ee07302bf7039815c06ffc0ee07301bff03b81cc0afee07903b80dfdc0f207702bf903b815c06fe40ee06702bfb81fc0f2077fe07903b80dff81e40ee057fe07903b819fc81dc0e6037f2077039815ff81e40ee073f907a81e40ebea07502a80d7d40fa07502afd03a815406bf40ea06502afa81e40ea055f207502a80d7c81d40ca035f20750328157d40fa07903afd03c81d406bf40f207502afa81d40e6035ea07302a80d7e81d40e6055f207503980d7c81d40e6055b88586e2157b88556e214fb88536e2149b88506e2137b884d6e212f,0xb6a0b540b3e0b280ac40a6009fc09980934090508d608a708780849081a07eb07bc078e07600732070306d506a606770649061b05ed05be058f05610533050404d604a8047a044c041e03f003c1039203630335030702d802aa027c024e021f01f101c3019401660138010a00dc00c600b0009a0084006e00580042002c00160000) else (0xc9044821c0130104081c40830207103081060208103c8106040f2061020c04102079038c081e40e20418103c81c40c30207d0308106040fa071020c081f40e20618103e81e40830207d03c81c6040fe061020c081fc0e20418103f81c40c30207f03c8106040fe079038c081fc0fa0418103f81f40e37f0b8dfc2af7f0aadfc2837e07f02000fe07a03b01b80bd7e07f02000fe07a03b01b807d7e07f02000fe07a03b017807d7e07f02000fe07a037017807d7e07f02000fe076037017807dfe07f02f80fffc0fe06f01fff037817c07ffe07f03b80fff81dc0de03ffe07b02f80fff81ec0de03ffe07b03b80fe040fe07b02fdf42e37d0b0df42837d09bdf426b7d094df42237c04001f40f407403601700797c07e02000fa07a03a01b00797c07e02000fa07a03a01700797c07e02000fa07a03601700797c07e02000fa0740360170079fa07d03a8177e81ec0ba03dfa07b03a8176f40fa03f01f00f606a02d00ebec0fe07b035fd81fc0fa07bfe07d03d81aff81f40f6073bc85c6f2155bc8506f2137bc84d6f212f,0xc580c290bf90bca0b9a0b6b0b3b0b0c0add0aae0a7f0a500a2109f209c3099409650936090708d808a90893087d0867085107ed0789072506c1065d062e05ff05d105a205740546051804ea04bb04a5048f04790463044d0437042103bd035902f50291022d01fe01d001a2013e010f00e000b20084006e00580042002c00160000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x708284132091e1060828413bc20a104e82478414209d04ce0828413a099a104e8264123c20c1050827f8414209f048f0828413e099c1050827c1334209f04c82477817c0a004f825811c01ee106c8284133b00b8050026412c0940445c028013209604a0220031b00a004c825812808800c6c02e014009904b0250031b00b804c825812808800c6c02e014009904b0220031b00b8050026412808800c6c826412a019d904c82541134209904a80676414209904ad0826412a089b904c825c1134209904b80676414209904bcc825c12a089a104c825c12bae0b704b821f5c16e09f04beb82dc132097d704c825c10f6e09904b821f5c13e09904bdb827c132097b905a826412ba809c04c025412408400a6a02d013809804a8248029a80b404e025412408400a6a82d412a085d505a826412b6a09904a8216d413a09904ace826412a085d0050024411c08c044004344162091008d88284122011d10588284123620a10488226c412208f008d8828412208fce057027812008f045003b3c15e08f007d7823c10e00fcf057823c10f3e08f043803f3c13e08f043e7824411e00f9f048823c01f9e09f048823e4411e087007e7824411e087,0xdbb0d8c0d5d0d2e0cff0cd00ca10c720c430c140be50bb60b600b310adb0a850a2f09d90983092d08d708a80879084a081b07ec07bd078e075f0730070106d206a306740645061605e705b80589053304dd04870458042903fa03cb039c0346031702e802b9028a025b022c01d601a701780149011a00eb00bc008d005e002f0000) else (0x3fc1820bf01fff830417e09fc105f82dc07ffe0c105f82df0417e0b704fff830417e0bbc105f82ec16f720a904c80e7e41720a904cfc8304172099f905c82d4133720b50548267e41820b905ae082e416a099f905c82dc133720b70548267e41820b905be082e416e099f905c82dc16b720b705a8267041720b705adf02e016e0b2053025806dec0be05c02dc1640a601b7b02f81700b7059025806dec0b805b82c814c09601b7b02f81700b7053025806dee0bf05b825edc16609701bfb82dc1660a7b7059829c12fe80bc05c02d41640a404a5e02e016a0b20520250069e80bc05c02d41640a401a7a02f016a0b20520250069e80bc05c02d414809401a5a82cc12a035f505a82cc12be40ba05a02cc1440920197982dc16a0b3bb05b82d4167e00c005882b81500900185882bc11e02fef05882bc11f7e0b105780bec415e0a7017d882bc14e08fe805c02a414c0a404400a3a41620a9014dc82c4152029b1054829c053d20b1054829f9c16e0a7043d7829c10e027b7057829c04f6e0af053821ea414e087013db82a414e027e705b82a414f6e0a9053821f801800a104f0270120020e10608284043c20a104c808704142099010f08304142099,0xde20db30d840d550d260cf70cc80c990c6a0c3b0c0c0bdd0bae0b7f0b500b210af20ac30a940a650a360a0709b1095b090508af0859082a07fb07cc079d074706f1069b064505ef05c00591053b050c04dd04870458042903fa03cb039c0346031702e802b9028a025b022c01fd01ce019f01700141011200bc008d005e002f0000)) else (if page < 10 then (0x78834419e0c9e1068833c193a20cf06681474419e0cd048f0834419e0cdd10678334193fe0ef06f833fb81a00cf065031811c04eee06f034019e0c6047013b3c1960c7047ef833c1960c7ec06e034019a0ca0620233b01a00cd065031011804cec06e034019a0ca0460133b01b80d0066831011804cdd066832c09bba0cd0658317a81b40cc065830811404aea06d03381960c2045012bac19a0cb025f5836c19a0cbeb0678334197f20e906c8327601a00c90630310110048e806c032418c0c40440123a01b00d00648318110048e806c03401920c40440123a41b20d1064f483641920c5e6067032018e0c2043011b3c18e087023eb833c18e047d7067831c10f920c7043811f5c1920c7043f3835c1920c7cf064831c08f9e0c9063821f5c19e0c9063ea833418a045d5066831410b920c50428117941920c5042ea832418a045d5064831410b9a0c90628117341920c5042f283341920c5d5066832418b0106082c4083820b10508106020c10588287041720b1020c041820b9058e082fc16204180830417e0b1c105f82c4143fe0bf057827ffc17e0b704fff82fc16e0afbf05b82bc13ffe0bf05d82bffc17e0bb05bdf82ec16e0af,0xdbf0d900d610d320d030cd40ca50c760c200bca0b9b0b6c0b160ac00a6a0a1409e509b60960090a08db08ac087d084e07f807a2074c06f606c706980642061305e405b505860557052804f904ca049b046c043d040e03df03b003810352032302f402c5029502660236020701d701a801780149011a00eb00bc008d005e002f0000) else (0xfd06e836c19bfa0e106e836f841ba0db066f083741b60d5f807003641ac0d40640163801b20d606a0320130058f906c82640b3b20c904c8167e41b20c902cfc8364192099e106c82640b3f20e106c8167e41c20d904cf08364192099f90708364193f20d906a8267641aa0c904cfc83641aa0c9e106c83540b3c20d906a8267e41c20d906af083641aa0c9d906b82640b3f20d906b8267641ae0c904cf083641ae099f907083641afc20d906b8327641ae0d502cec835c1aa0c9e106c835c1abec0de06c035c1a40c604b7b03781b00d706903180adec0de06c035c1a409602b7b03601ae0d206302580adec0de06c035c18c09602b7b03781ae0d206302580adee0df06b831fd01b80d806a8348188054f406e03601aa0c404a0153741aa0c504afa83641aa0c5dd06c835412bba0d906a8317741aa0d3062f903681a80d306102480a5e60d706a834f6c1ae0d5069f803801a20ce06402400a1c20d10488147c41c20d1028f88344192051e106883240a3c20d10648247c41c20d1064f0834419a051e10688334123e20e106883374419a0c9048f8834419a0c9e10688334193a20cf0488147c41c20d1067e8833c192091,0xd940d650d360d070cd80c820c2c0bfd0bce0b9f0b700b410b120ae30ab40a850a560a2709f809c9099a096b093c090d08de08af08800851082207f307c40795073f06e90693063d05e705910562050c04b604870458042903fa03cb03750346031702c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 13 then (if page < 12 then (0x7883bc1d60cffa07703b01d60ca05501abe01e00e90730390150068f007483981c80c805401a3e01e00e90730320150068f90748324153f20f107482a7e41e20e9064f483941920a9f90748394153f20e90728327c41d20e5064fc83c41d20e5e90738324153f20e907382a7e41d20e7064f883a41ce0c9f907883a41cfe80ec07403941880a40324001c20de06e03601a0060e106f03701b00d00500182000e106f03701b00a00304001c20de06e03401400608003841bc0d806802800c10007083701b00d00500182020e10688287841b20d1050c041c20d9068c041c20dd050f083741b20a18083841ba0d9e106f8344143c20df06c8347841be0dd050c041fe0e106fff037c1b40d606702780bdfe0df067817ffc1be0cf04fef835c13e05fff06f835c0bffe0df06b827ffc1be0d7067ff83841be05fff070837c13fc20df067817f841be0cf04fff83841be0cfe106f835c0bfc20df06b827ffc1c20df06bf0837c1ae0cfff070837c1b7c20df06d835e020fd0708377f41ba0cd04efe83741aa0cdfd07083740bbfa0e106e8277841ba0cd02ef0837419a09dfd070837419bc20dd06a8177f41c20dd06af083741aa0cd,0xd9f0d700d1a0cc40c6e0c180be90bba0b8b0b5c0b2d0afe0acf0aa00a710a420a1309e409b5095f090808b2085b080407ad0756072606f706c7069706680638060905da05ab057b052504f604c704980469043a040b03dc03ad037e034f032002f102c2029302640235020601d601a701780149011a00eb00bc008d005e002f0000) else (0x7f83f41f60ebff07e83ec1e70007c83d81e80e806c02e2000f907b03d01d00d803c4001f20f607a03a01700788003e41ec0f406c02e00f1f20f607a03a01b00b803c4001f20f607403601700788003e41e80e806c02e00f10107c83640f30107c83a40f3f20f507481e6020f907a83a7e41ee0e903cc041f20f7074fc83dc1ea0e98083e41ee0f5f7073835c16ffe0f705b81dffc1ee0d705bff83dc1ce0b7f907b82dc0eff20f706b82dfe41ee0e705bff83e41ee077ff07c83dc16ffe0f907b835fe41ee0f305bff83e41ee0f3fc07c03d41e40e406a01d3f01ea0f20720350168074f506a82d40ebfa0f506a81d7f41ea0d505afe83d41ca0b5f907a82d40ebf20f506a82d7e41ea0e505afe83e41ea075fd07c83d416bfa0f907a8357f41f20f5072fe83d41e60b5f907a83cc16be20d105881c6020f105881c6020f106882c7c41d20b1038f883a41a20b18083c41d20b1f107782c40e3e20ef07482c7f81e00ef075039815c06ef007783a81cc0ce05701bbbc19e0af037ff83bc15e06fff077833c0dffe0ef06782bffc1de0e7057ff83bc1d606fff07783ac15ffe0f107781bffc1e20ef067ff83c41de0e7,0xd7b0d4c0d1d0cc60c6f0c180bc10b6b0b140abd0a8d0a5d0a2e09fe09cf099f09700940091108e208b308840855082607f707c80799076a073b070c06b606600631060205d305a405750546051704e804b9048a045b042c03fd03ce039e036e033f031002e002b10282022c01d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 14 then (0x1cd02672c095c906471c18dc5062714089c10606fc07db905c6dc06db501a6cc065af0576a4151a10506640319700b654029910486240110007f83f81fa0fc07d83e81f00f707a03c01de0ee07603a81d20e807383981ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c806383110107f03f01f00f00600202020fe07c03c01c00c00404041c20c1040c041f20c1040c041f20e1060c041f20f1040c041f20f1070c041fa0e1060c041fa0f9060c041fa0f9070c041fa0f9078c041fe0e1060c041fe0f1070c041fe0f9060c041fe0f9070c041fe0f9078c041fe0fd070c041fe0fd078c041fe0fd07cc001fe0fa07b03b81bc0be8003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f7f83dc1be0bfff07d837c17f0107f83dc1df0007e83e81e80ec06e02f2000fd07d03d01d80bc03e4001fa0fa076037017807c8003f41e80ec06e02f00f9fa0fb07a8377f81f60f2075036817407aff07d82ec0f7fe0fb06d81eff41f60db03dfe83ec1d607bfd07d83ac177fe0fd07d81effc1fa0fb05dff83f41f60db,0xdd50dbf0da90d930d7d0d670d510d3b0d250d0f0cf90ce30ccd0cb70ca10c8b0c750c5f0c490c330c1d0a2509ce09770947091708e708b708870857082707f707c7079707670737070706d706a70677064705f00599054204eb0494043d03e703b803890359030202ab025401fd01ce01780149011a00eb00bc008d005e002f0000) else (0xd4052025b6013ec027f009f40274c0279804ee013a804e6804401b260139801e6005e046efd886b1fe03f004ff00f8013f803c004fc00e0013e0030004f580ac013d402a004f3809c013cc026004f20090013c3009c3009e001000276c036009da00d00275c02e009d400a0027460138c02730018009c8004c021160139802ffc1f20f103f81e40e3f20f106581e40e204bf907883240f2071024fc837418207902e8107f41f209903e81e4033f20dd04c81e40ba019f906082640f204100cfb83041320770208067241820990248104033820b504c810406a019f105482640e202900cc02100ff83fbfa0fcfd83ebf2078fb83dbea074f881c3de06eef817bb20d8ea8353a6052e881439e0ce,0x868084808340821080f07fd07e907d607c407b20791077c076a075807400728070606e406c206a0067e065c063a061805f605d405bf05ab0589056705450523050104ec04d904b704950480046e042503dc0393034a030102b8026f022601dd0194014b0134011e010800f200dc00c600b0009a0084006e00580042002c00160000))))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then (0x3041620a9f105882bec415e091c105882bec415e0a9ed058d88236f4163620a5b1055df827c11fbe0a104fdf828413f4209f047ee827412bba0a104ed0827412bb40ba04f027012408adb04fed8276ec13b3e09dc7053821f1c12e087a704b821f1c11e087a7047821e5c11e087c7044821f1412a085c20510248114086042438217e81b409bc40da04dfa071036f10368197881b40d7ac09602bf606b015ef03580afd81bc0d79c08e027de067013f7037819fcc0e7d606be7033f28197e80f406bf408203d8203d01ac10188046c4063b401bb407be8037680965006fa025da02bf405758097580bc05794052025,0x77607540732071006ee06cc06b706a2068d067806630641061f05fd05db05b905970575052c0517050204ed04d804b6049404720450042e040c03ea03c8037f036a03490328030702e602c502a4028302620241022001ff01de01c901b4019f018a016901480127010600f100dd00c900b600a2008f007c00680055004200210000) else (0x3981ac0ce063830810c057027ff83e41c20d806b830817c0b805a82880fc0788003fc1f20f406c035c170078a703bc18e06e02f015c0a004f0074001820bc05c028008003f01be102d414409904a8248114086c205102641240910450226000ff07883ac1bc0be04f027012408a03f7f83ec1d609e04e0248115920c2051026412408a044fb03781b00d7064825810e0568003fc1f20f606f03601840be05c02d414407e03c7b03781b00d7067830816a0a2050826412a092045015b5c1840a204c825c12408a0424001fa0fa076038417807c02eff03e010007f03c81d80dc06802f016007c038b0038010006102a814009a02000cde01f008003c81a00aa03801a8066680b403a00e006a03200a7f83f41f609e04e0248115f40be05e02ec1640aab803c010007f03881ac0a0030b0038010006102f01540a0020fe07d837c1ac0ce04f01fc09f0007c83841b80d006082640c1fa0e106e82e813c092045520190079034015c0a004f0248022800c003f81f408203e018008220090027813405e020008e7027812008f045021809e0119402a00d00380148098011f60f3069fa83cc167ea0f3069fd83d41e7ee0f5079fd83bc1d7ce0c7053fb839c18fde0e7063f4839c14fee0e9073f783a41cfd20e5062fa83a41cbe40ea07303901840a2f3073f5839fcc1cbd60e5fb06d834fec1be0dbdf06d832fec1ba0dbdd06d832f741b60d3df06e836fec1760b3fb05f82efc4162091f106082c704162091f105882a6c4152091,0x113210cf10380fd40f630eff0e9c0e460dbb0d650d0f0cac0c070b560af30a8f09f80987091608bf0869082007bc075806f50691063b05ca0566050f04ac04550433041103ef03cd03ab0389036703450323030102df02bd029b02790230021b020601f101dc01ba0198017601540132011000ee00cc00aa00880066004400220000)) else (if page < 18 then (0x1f20c905a82a414c0880146c03401920c606202a4091c00c004001840b805802801040780380180082800c0040010407c0380106702b812e08f045021809e02fc6053025811c088043fc03c010007903b01d00e206c0340140070030f007002000fe07103601840b805802b814006002ff406082e016a0b20520252500a803c81a006a0300148022f00f804001e40e804901c00a4033e00eb0748320150068ee06f033c194089043813a000fd07d03e41d80bc05a81f35c1920a604c8238110087f905e02e81700b605a829014409404900d00650007f83e41ce0d806482e00f14806401a00ae0500248110011dc0de068033c1940ae04f024011404e0178047841ba0d505d027812408afc072037014f8038010007d03881b80c205e02c01540a0030be03f010007d03d01b00aa03cb0038010007d03081780aa050024ff83e41ea0f107783981840b50516102a41440990490228113fe0f907a83bc1cc0c205a82bc1450007f83841b00cf06682800c1e00e003e81c40c20550280124052020ee06382f815e08701778038010007103601840b805802b814009e030017fd82d81660a204900cb5419a0a404a023011008500266832416a0a404c8230110085f0054024010007103601400920300148098040011f00570240100071036014009e0300178098040011ec06e033c19a0c40460133500fa06102e80e803c0060025801c008003e81840ae0550280083d01840bc05c02d4144099049022810c034f405e02e016a09904280d2e20a804801a00a00290130080022008d8068032418c08803881a40536007002000fa06102a8140092020c906102881240910450227c01c008003f81c40d806102e013c060020ee81f40ab7105702400dc05001800bc04c020008803bfc19e0be050027c12c08e00f4001fe0f907a83b81d20e606102f816a0a204f027012408a03f4001e20ee07403400e10007f83c41c20d806782800c14c064831410a06c02e01540a004d0065c41a805c02c01540a404400a78024010007103601400920290100044019fa0f907a83a81cc0c20517c83d41d40e606102d414510048023c0a0030017808002200c8802400de05001f80c005e0110060022000ff07d03d819e0be03f4001fe0eb06f033c17c09e04e024811407eee06c030817c0b805a82bc1440a004c82481140880170063b817c0af053023805da00a00488238110010,0x1b451aef1a991a0219ab194818ff186817c4176e170a1699165015fa1596154014a9144513e1134a12f412c7123011cc115b10eb109510250fc10f440efb0e570e0e0dab0d480ca40c000baa0b470ad60a4c09f60978091508a4084e07c407a1071606b305e7059d053904bb045703cd0377032102b0023201db0150009200490000) else (0x7c03c010007903a01c40d806802c0140070030fc06601f40f206c02a814009a0440208032f80fc03e81e40d80550268106e00f003e81e40e205002481040617807c02000fa0790340154092038a40440190090034014009e04b02481100600110060022980cc03e81b00aa04d0248046980cc03601700aa04d0248047a01b00d706783341920c40247c83a019e0cd06483081440990490228091d00d806803241880870247c83841b80d00648304140060ff07c83841b80d8068033c0c1dc0e106b834019e0c9047013bc419a0a00488230110010f9078835419a0c90440123c41920a004882301100108003fc1e20e8068033c0e17007802000e206c0340124060011a0030010004101e00e0032011d606899402a00de06801f80e006002f01480925011005402400d005001c00c00520200088023fc1c20dc06c0340140060f906c02dc140099044021c0314107802000e206e03601a0061d80dc06a834019a0ca0648233fc1f20e106f03601a00a00304001fe0f907403601700b703c50018008002080f807803000cc001f20f406c02e00fe07803b815ee20ce03701780a004f025011a500a803400e00600290120064023fe0f707503901ae0c20515801c008003e81840aa0500100067f41c20a004e825011801cb803c0100071034014009a030e860f20394001fe0f907083701ae0a00307e030010007d03d01d00d804101f00f0060020b8054829811007903881a7d01e60bc05c02dc16a0a401a7e83e81e80ec07082f00f9d00b80548298110028d806b830417009f04c82200310007c83d81d00c906082640f10007f83841b80d705002640c10007f83e81d20e705f01faf80fc03e81e40d805c02a8106000fd070836019a0c90500183fc1c20df05d027012408af0060024010007103401240820380148080022008ff06782f815e0a6017003fe41b00d706102d41440a004c824812208a00c6302dc14c099047022010fc009004001fc0c2058028013c06002f01000440110007e83e81c20cd05e01f2000ff07b03981c80de06102f815e0a204f027012408a03f44012006902800c00520250100047b01c20db068033c19a08c0266c02d414009904b0220031fe0de05b828013e08e043ff83f41f60e1050824812208aa0030010004101c00c004000d,0x1a1b198418fa1896182517b41702169e163a15d7154d14f71494143113ce1378132212cc1275120411a01188110a1072101c0fb90f550ef20e8f0e2b0dc70d560cf20c810c2b0bba0b640b000adb0a7709e0098a092708d10888082507c1075d070606a2063e05e8054404ee04570401035d0306024701d60173011d00c700640000))) else (if page < 21 then (if page < 20 then (0x2800c004001b408203e01c00c2500a803681a00700300148022000fd07d03b01aa0bc03e50018008002080f8070030015ff83f41e20d505e027813809204501f3fc1fa0f407882f013c09c04902280f9a20c6a0c205d01080750007c83a01c20d505c02d40f10007f83e41820bc05b82800815d03901a80cc064021008af60aa03500e805c02b011002ade0aa03500e805c02b011002ab20aa03500e805c02b011002afa0f203d01d80e807302900caae0f203d01d80e807302900caaa0f203d01d80e807302900ca6a0f203d01d80e807302900caf20f203d01d80e807302900cafe0f203d01d80e807302900ca320f203d01d80e807302900cac20f203d01d80e807302900cae20f203d01d80e807302900cae20ea03d01b80d806b02500aa6a0e403a01b00d00650220092f20e403a01b00d00650220092e20e403a01b00d006502200926a06c01e00c00540240065c40d803c01800a804800c8644090680143b81c682f017003c01c6c833b05500aa4c116c1d0068ce861e0a405000900413089320ee0375d02d2828813c02200f5a62be8270039c0c1d40e607201a80cc064e8470307303900cc064ddc6c506d016b1a1837061746d215f6be155675130e2d10ce040f87e01dcf18365c385a76902300193ac200080de06d03601ae0d4063030812c09202b014bc01c007f03881b00c205c02c014009e030c004802000da05002080e00400110047083701ae0cf0668280132060e106e035c1aa0cf06682800c1b80b5050027413208cd706782dc14c08e044021e1c0cf057813805c01e007802800d2805401a009203801a80a4023f00f007583a4190068bc05c02d414809403e81e40eb0007f83841b80cf06682800c15406a01f40e805802a8134092014,0x140a13a6134212eb1287120a118d114110dd107910220fbe0f5a0ef60e920e2e0dca0d660d020c9e0c3a0bd60b720b0e0aaa0a4609e2098b0934090208b708860854080907d7078b0759070006b40682066a0652063a0622060a05f205da05c305ac05950571054c04c2043803bb035802f502ac025601e50181013800d500710000) else (0x2f00f804001e40e806802b80e2f80f506a82d410007d03c81b00b803cd506482d4122088042ea82f01700b505902900697c07e02000fe07d03b81d00d803f01e4b815c04101b80c005e02a014803ad805e029013804f6016e0b504c825011008700c58419806c02e014009a0440064001fa0ec06a83341780b503e66832416a0990440217f81de0c004001fc0ec05e02080e005e020f606b82f81700b7053026406db40b705a82cc13c09c049022bf41e60b805b82d4162094e806b8340192099044021c091fe0fd07d03e41d80b503e6a834019a0c90630264110048f806002000fe07903401840ae04101c00bc041fc0c005702000fe07602f013c08202f010003bf41d80d0066831011806102e8157e41b00b5050026411008500c6c030416a0a004c822010a018fd07c82d413208501a7c83c81e20ea0748308145880b504c8244110085fe07b03001700b7057029813c09601f00db5c1aa0b805b826412808800c6b833c14c096048822010ffe0fd07c83d01d80bc04f027012408a03e7e83cc1700b705a8290069aa0c9061029014409904902301140880436a8324148099046022010b8f02780bf5c1920b804c825011008700c7f83f41ea0f1077830816a0a203e500180080036810407003001070030010007f03081600ae04d02080e005e020f807002000f207403401840aa05002680e0041ec0de06b832413208702b5041fc08003f81d80dc05e01f7f03b814c08e02080fc06f9e0c90530258122088043d801c008003c81840aa0500268083fc1fa0f907a83bc1840af0517f83f41f60e60720308145d00d806a83401920c205102801240910450220090010a003000c204101f00f0070030ff07c83dc1d40e4061028be41e40ea07483241840a2f807a83a41cc0c805401e4053bc0be050027c132091043e2029012808c0440217fc1e40f107783901840a2d706482e016e0a004c8220031fe0d806b834818c09602b7f83f41e80ec06e02f00f9ae0c9050026412808804380634e02f014fc02d010007903a01a00b003c01c00d4048014f207883a81d20c9061028b6016e0a004c8250110018bc03e010007f03c81a00c205701c74035c1a00cf0648264110048,0x190e18aa182c17e3178d170f169e166215ff159b153714ee14641401139e134812e5128f122c119510fe108e102b0fc80f7f0f290ee00e560df30d9d0d130cbd0c330bdd0bba0b570ae70a8309ec095508ff089b084507ef077e071b06c5061405b0055a050404a1044b040203ac034902f3029d023a02170180012a00d400630000)) else (if page < 22 then (0xf0060024010007103401400820380180080022008ff07b03c41c20cf05f01fb801800a104c02400410007e83e41d80e106a82f00f90007f83e81f20e106b82f80fdc009003e81e40c205802801340600200088023c41de0ae03f01bf001420910208086800c005402000e206c034014008203801800bc052020007c441800a804001c40d8068028010407003001780a4041880b104a022010bc20d5066832418c0990440122520f006002000e206e034010407c03000cfc03c010007903a01c40dc06c0340160070030b0038010007903081780b8049008f0303901c40de064027ec03081700a7051028013209604902280310007083781aa0d00500183f81f808003f81f40f407403701780b803ef907903a81d20c2054828bc015c07f03881ac09e0410178047fc1c20be050027c12c08e00f500180079030810407803701800bfb81bc0cf066831811c04ebe03f010007d03601840aa035b803c00fa07103401840a0030d806282e01400990428062e00f004001c40dc06802870303901a80cc064d5066832418c0990488220091f00e006a03201700a004c825011005800c4001fa0f4076036c17807c8802400a002000880380112805401a009203701a80a40232805401e409203501800a4011f20b805a82c412807d03a8156f80fc07c82e016a0b104a02000fa06c02e01540796c08003b010407c03c01c00dc06403001300826e08002080f80780380180083cc17c0b805b829812c0368003841bc0d806800840320119b03dc16c07f01c00dc05e02600b4b815c06e01f00c005e00e006c48120030010be03e41ea0b504001f40d805c01e7f83e41e20e806c02e016e078fc05a02000fa074036017007803801a8090029de0d6067031c18408602b813fa01b00cd06483081440a004902441140480087a03701b00d5062026410a054f906c03541840b705102801320920450220031f20d705f02e016e0a604c80da5c0ae03f819c07c03001780a401df20f405e02d413208501a7c83601aa0b505002641100189402a00d003d01c00a4011fe0f107403841a00cf0387883a01b00cf064822010e048d806a830416a0a004c8220031aa0c105b828013208804380639815c0a8053821805e029fe07e03ec1e40ea06d01fc0fbaa0a404c8230110085022ec035416e0b504c822010e018,0x1a7019cc1976192d18c9186517ce17921756169715e515a9154614bb142413b3136712dd128611fc11a6113610d31062100c0fa80f440eee0e970e580df50d6b0d140cbd0c590bf50b920aed0a5609f2099c093808c70863083407c3076006c9066605cf056c04d50472040103ab034802f1029b023801d50172011c00b900630000) else (0x3fc1f40ec075836c19e0aaef07382e015208801453819c06e02f015c0a004f024803a000ff07d03d81bc0af03f50018007d03c81040700300106783241840b70530288132092047022810ffe0f907403841b00b805b81e3fc1fa0e106f03601a00cd0306c02d415209904b022010a018bc03e010007f03c81d00d005702aec03081780b805b82d41520a7051026412408a01a0062800c0040010406a0300148083e817c0bc05d82dc16a0aa8003fc1fa0f906c02e016e0b503c50018008003f810406e0290106b02d812e092047815c06fa00cf05002441180880438042500a802c81240700300148098049aa0c906082d414009904400622009002681240600200088023541920b104a022010bec0be05c02dc15209904380dbd01b80d806a833416a08502a4a015006802480e00600290120067f41f40f406e02c40f94006002000c204101f00f0023ae0d006783241880c2051026412408a02444012006102481040600110060023d81bc0d706683241840b5051026412408a02b6683241840b5051026412408a044021bf01f008003e81e80f207603a01b00b003c01c7a83a81cc0d506102d41450007083701b00cf0500183e01e008003c81d80e206c03401600a003801870837017809d04c8217a01b00d706a83401920c2051026412408a0247030b803c010007f03c81c80e20500187f83f41820b70500264081ae0d505c02dc14009904a00638181f40e406d0336b83541700b5050026412c018e806c03401920b805002641100850240063d01b80d806a83081700a205002641280920450150031d00d706803341920c2051026412408a0247e837419a0ba04f02481150007f830416e0a004c81035419a0a404c82301100858003f41d80e106a82d40f9fe0fd077038419e0b704f027012408a03f70303e81e40ea06a0336c03401840b705a828814009904902441140180086b83241840b805b82881400990490228031ec0de06c035c1840b8051028013209604902280ac018fd07083741b40ba04f02481150006082f81700a00205f01f808003e81e40d805c01aeb83241840b805a828814009904902280316006f828410006102f01600a00119702b80e204f01f00c005e02a008ec02801320960440104072029f906482dc140099044021c031b00d0064831011007103480a7e41e20d006483101320880245f02980fc06601f80e806c02e013808803c006,0x1b661b101ac71a5619ff199b191118ae184b17e8177716c61662160c159b153714e1147e140d13aa134612fd129a123711c6117d1119108f101e0f870f0a0e730e1d0dc60d2f0ce60c4f0bcf0b790b160ad70a7409ea093908af0859080207ac075506cb067f05db055104a0043d03f3038f03050294022301c0015d00fa00970000)))) else (if page < 27 then (if page < 25 then (if page < 24 then (0x7e83e41e80f1074036016e078a003000f207102080d4060020f906b82dc1320940440062220f006002000e2068030814008203e008f083681740a104e026412408aa0030010004101b80d40600208003f41e80d506682f00f90007c83d01d00d805b81e22009001f80c005e0270100044018008d506803341920c20520288140099049024411808a0440120021aa0c906102dc16a0b1051026412408a00c5e01f008003c81a00ae04901c00dfd016e0b50588250069c20d5066832416204cb803c00f20710268124082030c0054024010006802801040700300148080022008ec06e035419e0cd046013008b0007c83d01b00c105c02dc1660a003c0103601aa0c906102dc16a0b1051026412408a00c50018007d03081040700300105001620a1038818408203801a8083d016a0b104a0104072029e106a82d416209d048fa03681780b805b82d414809e04e0248114034f405e02ec1700b705a8290069fa0f9070836019e0cd0500182000f906c035c1aa0c105b82d40f1b00d5066832418c0910440123fc1fa0fb07c83a41cc0c9061028b3c1920a0048822010e0108003e41e80d806b82dc1320789402a00d003701800a4048008ff07e83e41d80e6072030816a0a203e6c035419e0cd0648318110048f907b03d01d00d806081e3e41b00d706a834019e0cd0648308144092046022811205602a0130091d60cf06683241180850266a834019e0cd064830814409904a82481140488003f41f20ec05f82f016a09e04e024811407cff07e83b01b80d505a81f00eb6007002000f206102b813c0400118803841820a1028004401c008e1067830416e0a004f821e000ff06082dc16a0a00204001f20f606c03541820b503c7403841ae0d0064822010e0488003841b00cf05001f40ba055ec070834019e0cd06502e813c0920460228099d80e106e834019e0cd05d027812408c0450132b812007f027812407c03d0178044011fa0f907603841b80bc05a81f38018007d03081600aa05002080e0060020e006002000c205c02b814008203c01c00c0041aa0b8050026412c08800c7f83f41f40f407603040f99a0c906102d4144099049022810b0007e83e41ec0d505c02640f10007f83f41f20e606e03081780a203e6203081520a204c825012408c045021620090027813406002000880230016804101f00e006a0320148080029d80eb068033c19a0c40460132900c803401540a00490230023fc1f60f507303901840a204f027012408a,0x1c3f1bdc1b781b221a971a3419d01979192218a417d9174f16de1695164c15e8154414e1145613bf135b12ea1294124b11b4115110ee107d101a0faa0f540ef00e8c0e0f0dac0d560c710c1b0b840aec0a890a1809b4095e090708a3084007dc074506ae063105ce054404ad045704010391032d02af023201ce015100ee008a0000) else (0x6c032414009d04402040820130087c82dc13208402400d80520130080027380e206f017804ee00f906c034014008804382000900300098043e41ec0f406c032417007103480a6ac0f907b82dc0c2058009d501f20f505a81840b0013ff07c83601920be05c02dc16a09603e00d80277e0b702080fff817e0b702080ffe41920c005b826412208702080840133405a0104070029009d001f20ec07303901800b504001040700300178080027f20e906a03241800b70588284138099044021c10004101c00d80520130087403601800b105082641220880438154090041009fc83b01d20e006a03401920bc05c029013c09c0470230110087027013006c0340098043e41d40e607202f01700b705200d0027f20f007003241800b7057026410e071034015409e0410180098040013f005b02000e206c028013c08203801780a40270007c83c81d60e606a82f013c09c03e004e320d402e01600aa0520220053f8102071030804fc016807d03881a00c205001c00d4060024009db02d015c06e01f00e0060026012004e6c0b601f00e005e029009d0018006102080f806a0298c02540c205802a810407001900b0023f41c20d0066831011804c9402a00d004902080d40520118c02600f205701c00dc0320140047083241820b804c8258110018c005402000d004101c00d40600290100023c01800a804001c40d005002080e00600290100022e20c005402000d004101c00c00520200047e83e41c20cd06482800c17c07e01f40e206102a80d7f41f20e806c030416a078f906a82f01700b504280d3541920b705a826411008700c7083241840c105b8288132092045021c0317007802000e206802780bc023c20d706102e016a0a2050026412408a0440062e00e906482a4100071026804777169c1840a202d010807402200f5c01d20c905482000e206c02800c3a01c20d806683241100850244401200710268080022008e1064830412208c04400435019807d03c81c40b005502801340880140067c83d81d00d806a82dc16a078b083c010007103701a00a150098034016006a03001480800320140047903c41de0e4067821e000f907403601ae0b805b81e33012006c02e014009a044018008002200c0045801c007d03881840aa0500100067e41ee0f507883981c20cf05a821c0e1ec0f206f83601ae0d4063030812c09202b014a980cc03e81c40aa0500268110019b00cf06683241880880438122000fd07d03e41d80b503e7c83c41c20c906302200912e05701b809e03e01800bc04c011b803c0100071036014009e02f,0x1d471cd71c5a1c1e1b861b161abf1a6819d119a2196618e9189f17ed16fb1657153e14c113dc134512ba1256121a1183110610af10580fda0f840f200eaf0e4c0dc20d1e0c930c3d0be60b900b3a0ad70a4d09e9095208ee087b080a07a7075006fa0663060005a9051f04d6047203db036a02ed025601e50182012b00d500640000)) else (if page < 26 then (0xf907a81d40aa0138c82400a00300100044018008b803f81e008003881a00a002f009f483501900c5042004e000f907a036016a0a903c012002780098040016008203c014806402801180037019a0b503e01d40277807c03a40e806102c0104052013ab03580c205802b814809e04900b5a02a00d0049020804c023800a804802000d005002480d4040013bc83580ec05e02c015c0a40168003e41d00d806002e016a0780308160060029010004ee00f003e81a00c2050018004fe018008003c81a00b005502080d4060020fc06a01e40e2061020804ff01a808003e81d00e205c02c00f00270007c83a01b009903e81d40aa013fc06a02000e806c02e0160078013f806002000fe07903401600820370107603701a00cd0648214098006f907b835c1800800148080027b80d006482c4098045009c001f20f406c032416a0a903c4001f20ec06e02f00f8075009cd01f20b904c81040520138c03841820b10508160052020009c6013005802080a4040013fc02080f402718070828412207902c0080027e20b105401e40c2049010004ec40c2051024804f701a00b102a812408a013b805002200b105481e40c2049010004ea80dc06a0340162074030816002700076037017807903a8154027e00e906e03501a00b104202000d006102c0124060013b705a822010e07903081640277807f83e01ee0b704001a00c2038009fb02f816e0b5053025806dfe0da05f82dc13801380838418207e009d002020f906002000c204101c00dc052020009cd816c04101c00bc052013ff07382f815e08e04380ba000ff07d03841b00cd06482200f80600098042000fd07083601a80a0044021c0c00480098043e416e08402400a4026010004c601f20d90648184082038009d581920c705b82d4110087030813c027f20e906002dc110087040012008203801b80a4026010a004a01800a804001a008203801b80bc0537007802000e206803081340614007c830016e098044021009004101c00d80520130086802801220880438138026010a0034018008804001fc08203c01c00c0026010b803fc1e00e1064824410e08003881b00d0030009fe83ec1f20e90648278138013c005a020008203801800a4040013f905b8220108081024010407002900c804c021ac05902a80640270007f83f41f60d80648220102060020804c0210007f83841b00d005d02801380920450183e41920910408184082013,0x1ba01b641b001a8f1a4619d5195819011890181f17c9174c16e8163615d2154814f2147514041394131712b4125111fb1197113310dc106b10140fe50f810f1e0ee20e8c0e0e0d9d0d390c880c250ba70b510b080acb0a3309dc098608ee085607f3078f0711066005d5057104bf045c03c4031f02bc024c01b5017900e100560000) else (0x11007802b812008003881b80a003e01e80e406002f01480800237807c035010007903b01a0070013f906c030816e0a2050026412408a04401500300139b04d01f20d805c028013208802080bc052018009c600b00410148080032013008c600f206101c00a40400190098047601700b705a828013208800c004ed80f207702b804f841920a004400b8026010b803c00f206c0280124082030009c441a805c02c01540a404400a5c01b00c905a828013208002680a0030013008f0835419a0c905a826412e048009f0834419204e009e482d413209104281840ba0138003b01c20d505e01e40ea035009ea02d00f205c02c00e0027c20c9050023811001300870832415e0a0044004c0210007c83601920a004c81e0050018009c001f20d8064828013207802080e4030013f906c028013208802080e4052018009dc01e008003f81c40d805001800be6c0f906c02d414009904401fc08203800c004e6c0b603f81d808203801b80c802ddc0de068033c18c0af043813be016808003c81a00b005501c00d4027fc07103780bc0277007801e40e206c0308140060029a804801a00b005001c00c005202000c804f1c16c0ae053828804d0007c83a01b00b805a81f00f0013c005402401000680280104040019009d7024411e08703881bc0277007403841aa0c905c02a413208002400a0027e009004001c40a004f02680bc040011e8070835c1aa0d00440120027ee0d703c81dc0277007c83a415206c0308124082030009fc02d810007903b01a00b003e01c00dc064016a003000fa06102080f8060020f907a038416a07c026004f841a20cd024004e680b403c8154070013e106e83340f8013b804401e009003c81840520200098022000f4070833416a07c009dc01e008003881b00d003f01800bc04ff20e106a82d405201900980400135607c83dc16e061024804fa40d2013a603c019807d03081100260119402a00d00350180064026011f907483241800b403080e0060020009cd01680380098036e00f003c8134092041009c4012006102680a4040019009d0018007903080d4060020009c001d00e106a82e016a078009c4012006102481040520110064001fa0f406e02c40f94006002000f204101a80c0041f20f706002000ac029010004e680b403a010406e013,0x1a35196918f8185417af174b16da166a162e15d815671503146b13fb13bf135c12eb1295123f11e9116b10e010630ff20f5a0ee90e860e090dcd0d5c0cd20c890c180b9b0b450aad0a3009cd09910913087c081807c20786073c07000682062b05ad053d04e604c4046003fc037f034202eb0287022301bf015b011100ad004a0000))) else (if page < 29 then (if page < 28 then (0x10007c83a81b00c906102dc16a0a203c6a01840b2019009f883001620980400104040019009e002d816a09803c018409204100c804ff41ba06102efc83d416a0710308160082013e806c02e016e0b503c01840b004101f80a0027560aa03f41e20d805c02dc16a07803081600275406482d41320910428184032013f9074036016e0b503c01580a8013ce047804c02200ff007002000e206803081600aa04d0180082800fd06483001700b704c82000f004101c00d006002f010004f241700b704c82040c2041009f803000c204902080a4032013ab03a01b00cd06482d413206102400640274006c03241800b805a81e00c204101c00dc068029010004ec00e806482dc16a0a904c82000f206102800a0040013b003801a80cc04001e40c2050010004ec00f906482dc16a0a904c82000c20500140080032013cd06482a41400880098042e00f907803a013208003881a00c205002400c005e013b883e41800b80548264120087040018409204101b00c00400130047c83a016e0b505482641280710308160082034014004ffc17e04101f804ffc1f20b8054829013208702080fc050013bc05802a80f805a82a413208504001e40e206102c00e0068028010004f2416a0a404c8230110085026004ec0154054825011008503e81e40e206102c00800276a0a904401fc08203f014004f0016c08002080f8070026010004ea414e037013804f840c20139b83e010007903b01a00b0038fd07a03b01b80bc03f01f0027fa0d505a82a4132034e105c02d41400990440150030013d40308164092013ec06e033418808c02701300275406a018409a049009f083541700b50500264110018f107082801180880098042f00f803e81e40d006102c00e006b2805882bc15004901b80d4052013a0030012007d03080e006001394026411206802480e006a029009cd01f20f506a82d0048013aa03500fa07903081600276006b02000fe06102e01540a0020009f0828013208802080e4052013d406401a00c20580280134026008a483500b805802a8148088014f806a02000fa0680308160070013f807802a010007903a01c40d005802800e00600290046702b812e08f045021805e013a0030016c0a804001a008203801780a40277007801e40e206c0308124082030f105880b80274006001f40c2038018004c0237005882440fa0680308124027f20e106682d40f8013f907082d40f804c009c001e20d805c02d416208103c01840b0029010004fe010007903a01a00b003c01c00d4048013,0x1cc51c471c0b1b9b1b1e1aef1a8c19f5195d18ec187c184017b616ea16871624159914da142813aa12f812a211f011171066102a0fa00eba0e4a0da50d420cd20c960c740c100bad0b640af40ab80a550a0b09a8095208e10870080c079b074406ed066f060c059c053804c8041703b4032902b80289022501c10178012f008a0000) else (0x36819c0cc065804fc01ac0cc04801fc0ec071034015c0aa05002780800270007c83a01aa0b504c81e2aa0e004001f40c205702a81400411006602400e202000980440110007883a01c20d606882e016a07f03c01d80dc05702800bc027f20f505a81c40c2057020804e000ff05b82640c20210098046e00cd050026412208804382000e2068028004c0219a0a0048822010e04e0098042820c005a821c0f20710308124070037010004c02336077032416c0a604c823811008703c810407002e009dc41920c0054024011008703c81a00c205001c00dc052020009e4830016c0b5054826412008804382000f20710360140070029010004f5c1920af0530264110087007e002dc16a0a1044021c0f207103080e00400138f043804c02200f94031816e0a704c822010e06801c00c0048013b805b822010e07903881a4027920c005b824011c08804381e40e206c03401840b003801480900400138802400a003d018008002200ec9063821c10007903081600a0020009ca018c0b7051026411c08804381a00700300148092e20c905b826411c08804381a00c205801c00c0048013c005082440f206101c008002778076037016a09e04e02000fc07c03c81a00b0038009f8038010007903881b00c205c02c01400600290107f83c41d80bc05a827813808003e01e40d006102c00e00277807f83b01b80b504f027010007c03c81a00b0038009d2019006803081600920440148046a80fd07a831416a058024804ea80f007483501a00cd064830016a08c03c81840ba058009f4034019a0c906102881320920450158090013aa032416a099048822010a05c02c004e680d506682501180880428104070013c003c8184032013ff05f02e016e0a904c821c0ee036b602080fc05e013c003c8184052019009f84027e9009d54009fc821009002900c804c01320079030814007003001480800320130065c02500b1054024410007903600fc0700300148090027500a7051021c052027c003c01840b004100c804ffc1fa0f907a032416e0b503c6a0284130095042004ee01600ab05001aa0c005c024411008703c018409004101c00a4032013f407883001780b5058828410004101a0080032013a0030016a07803081040780380180080027fc0b5054822008203f014004f00140061020806402710067024009a02f010004c023620a9017004e800c004c82200c204101c00d4060028010004ed815c04101f804f0016806102080a4032013ae03780fc04e0138003fc1f20f406482dc16a0788c02d413008803081200700290100064027920b503f810407e028009ff83e41e80f107402dc16a078,0x1e0e1dd21d211cca1c591bf51b291ac61a6219bd195a18b518031737165215ef1558151c14841421133c12d8125b11b6110410a10fef0f4b0e8d0ddb0d6a0d060c470bb00b320ab40a780a0809cc0983096d0957093f08e9085f07ad0764070e06ab0662057c04d8044d03ea03a1033d030e0276023a01e401a8014400b900630000)) else (if page < 30 then (0x8003fc1f20f707a03b01c20d005e02d413207c009c001f20f4070830016a0b005782640fc07801f80e005c013008e082c405c0139b82a00d004901c00dc05e029008fc83d0132089034010406a013ff07c83dc0ac013a603e41d20e106602d414009904481f00d8034009fc838419a09904881b4027f20d805002440e206d030004e680b403680e00277007802000fe068030813c0276e0b50578220050013f605f02e016e0af04c821c06db00b805b82d41320880208084026011b504401fc08203f014004e000fe07e83d01b00c005a82640f8078038804e000fe06c030016a09903c01c407c013a084001fc0d806802d413208003e01e008203e01800a40275406a03300b805802a8148092014009cd81ee0b603f810407c029009d002000d806b830016a0a404c82000f807801f00c00277007c82d413208003f81c40d804901800a0026011a004001b00d6068030016a09903f81e00e206c01f00f0050013ab03580ec05e024804f2416e099044021c0fe071037804e6807d02a810406a029009e7832416e0af04c822010f4008003f01f20d806a034018009904001f40e806c030015c07c030014804e000fe06c03441800b504c81e00e2013f906c030016c09904402000ec03e01e00c0052013a003e41b00c004c822010003e01e00c0052013a004a01800a804c82000d004101f00e00600290108066000f407803841ba0b504001f00e206802c0140092030009d301a80cc036017009a0490098046c00fd06e82000fe06102c015c0a0013fd07c83dc1ba0b704001fc0c205802b8140027e00c005702000e206e028010407c02f0130083c015c08003881b80a003e01e80bc04df20d505e02d414809901a7e83d40f20758003601a20c005a82640fa078038815c0270007f83601a20b504c81e00e2057009d0018008002080f006e030010508264082021009d0026c12807f833c1800b6054021c10007603401040270007f83601a20cf06402e016a09903e81c40d806002b81000274d06401a00ae05502801340920088003fc1b00b504c81f00f0040009dc01e00d805a82040fe07803881b00a0030009d700dc052027009f8032010007103601600a004902300a4023a20c905a82640f007102b804e000f0070832416a09904001e00e205802b814009e04d02080c00277c07c83d416a08003e81b009a03c009d582000f406c02e016e09903f81e00bc05802b804ffc1f20f7073039016a07c009f8038419c0cc06482d413209004081e00e205802b81400277007c83c01d20c904001c40d8050009dc02020ff07a03c01b00b803c01c40c2050018004f8181f40ea06a03301900abe00b603b01c40d8068028013c06002f014804e6c0b603b00dc06402901300580273605b01d8072029009ff83e41ec0f40708360170078,0x1fc41f1f1e531e241db31d501d141c6f1c191bb61b791b151acc1a6919ec199618fe188017c1174316df162d158814bc1472140213ab1355126211e4114010a80ff60f370ec60e480db10d1a0c9d0c470c180b8d0b0f0aab0a6f09bd08f10880080f0777073b06b1064e057504f7045203ef033102b3020e01b5011e00ad00630000) else (0x4001fe0f907b83d01e40f007603a41c20d806b03401840c005f02e016a0af055028813209204501f40f007603881b00d006002080f0070030017004c023fe0f907a03c81e00ec074838416a0aa05082640fa07802080e0026011,0x2cf00e50000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1922 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<12793 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x182951202014100054120840402040400214211010000000211014000000a0000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<12794 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<12794 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<12794 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<12794 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<12794 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<12794 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<12794 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<12794 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<12794 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<12794 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<12794 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<12794 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<12794 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<12794 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<12794 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<12794 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<12794 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<12794 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<12794 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<12794 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<12794 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<12794 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<12794 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<12794 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<12794 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<12794 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<12794 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<12794 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<12794 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<12794 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 2, refAt (1920+i.val)<12794 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1922) : refAt i<12794 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<12794, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1922) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<12794, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1922
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b08288c1d7401b20247018081fcc0fe207f503a681cdc0ed6073f017a806440eaa052104a081ef40f76075f031f816441a0e0a0f031282b240da6051105f2831240e9e04af00bd807c402ce07c3039c81cec0ea6087301ff82d7a12830797013b809e41012073900bd805e402fa074f05f281d620a4300f103ab81d740322075502a38091c01b2079703a681cdc0ed6073f013f80a0c050a028706348190409b604e903a782504028a04f5024f81cec096604d1047e8229c00120739001e830f209d3075503a681cdc0ed6073f00f8807940e76075901d58160416a607c305408369417cd04db83b881dcc1a9e074680a2c1d4c0eaa075d012381fcc0fea079703a681cdc0ed6073f03a78127c1282073b071c81d640b020be5028382d4c09d2053303e1805140a42096b026d8188408420821040ec20740bf5094183aa81d3c093e074d039b81dac0e7e03ab043682e440a6207c302c0816440976075903af82b141b4d00f183ae8091c01b207f303fa81e5c0e9a073703b581cfc057e00f1018080bcc140601d300e28073c176a0759039d81d540e9e075306748160410da0507052e8086c0f7a016304a5804a404f2014504a040c060f2e030b017f80c04060e0cd9079182b2404ee078f03c98040401ce074303fd81fdc0e720f25800f801c21e47079703fe8200c10120743039c8039c02020787054883c860032008e866cc0c1c06160797007d823e40f2600e706c6809da01e3075d015f8091c01b2079703a681cdc0ed6073f012c8095c0e86075303fd81fdc0ffa0739007882ed419b202f303a380c2c05fa02ff018180c1c19920c69007d81e4c1522095b000281d3c1a570a6b076581f0a176b01cb00e782ed41a560758878fc1d74057e02f305a180c1c1e3b0341047c42ed60e9a073703b581cfc03a601d500e28073c0e76075503a782ed410da049f05ab813ae181207c28078c09640e8607fb039c81ff40fee025703a981d7401b207f303fa81e5c0e9a073703b581cfc007a0049002381cec0eb200f1027b8264c1e3601d500e28073c0bae075503a78252c10da04eb052e43c6e0eba02bf01238036405e60b43017f80c1c06820101078cc1e4c1522001f059e433a6038a01cf03aa82f940e9d0b4383ae81dd40ee20ce90179403c60eba02bf01b1816040b0e0d1103aa81d7c01e2033900e281eec053e0b42878bc1d8406c6004703ac800f40e76004907888095c0ea604f702cd8264c0ba20587036a43c460eba024701b18011c0eb2003d039d801241e220f130564809dc02de07bb03a981d7c1e2b058704c943c4e0e7600e303a380efc01d6075d006c81d340e6e076b039f80a0c06160c69022c82c3c15be0b2f03a7832c40eaa02c300ee80bca1e230247006c8011c0eb2003d039d801240e9a073703b581cfc1a22099303a9805bc1592027f014180a1c18d2010105488000c000a074f053582194120d0861815f80bcc10c2030b010e82b24030205d68787c1d740a9a056502b581d5c0e9e02bf00bd83c3605e60e0d818582b221a23058102c38162c0eaa075f014f81eec0f3a031d05f6c0cbc02010bd383de8011c0eb2003d039d801241a22027103a78091c0aca0d688554c1ad40ab7058704c140ca60eba02ff0085802ec04fe074903cb81eec0f3a0b77008080ca40ffa080304048189c0c4a074303a081ce4195200e700748091c1b160959002481d840eb2073b0282809e404ba0753057e8168c0cb605d102b580bca0a0b075900bd805e402de074f03a881d4c0aca08c88194c1d240f2e010b03ce804040eba0b7703dd80bfc0176027f03f781fcc0e9a073703b581cfc1c1a073903fd8200415e2074303a0832a401ce024703b0809dc04e2025d012a809440ea60505078481d5406520759070a83304192e073b055481d3c17da07508194c1d74065202ff0716826ac0e9a073d03a581de40efa077b03bb81cfc1b7e05a305e982b74137206b5061481d94163a02f1018e8156c1e17058504a843c260e72075d03a681cdc0ed6073f014f80bc403c601e1058d81cea1c1b074903cb8042c0f3a010103ae82ddc0e9a073703b581cfc1b160959002481d640e760f090123809140e82074f0234823340fee05650772838321e13073b03dd81d7405fe027f03cb81d340e6e076b039f809c412b6017903a781d440aca086d05f282e44120e075503e180a7c077a0f07853f81d5a1e0b075b0783809c402f2017d078281d421e0f074903c981ef401f60751002383c161b0e07588781c1d6c0e9200e301b1803f40202004703c981e740eb202710780c361c1dff017903a843bf6009e0ca9005d801d21d0f00c1006181d240ffe07408323c1d140f3e07bb068d81e5c0c8e074103ff81fdc100205f503a481d0c0e72074f01b6803841aaf095b067bc0a1c0201064783a281e7c0f760d1b03cb81dbc0ee6042103bf8026c050600a3008782f0400ea004f03a181fe40ff60da903a481ce40e9e036d007d8007c1d1905f383f881fd40ec2064b03ab8193c0c9a046b0337817cc0eb60ead032383bfa0be70d1b03a381dc40ee6080702f9817c40ffa080903a481d040e9e0743039c80314009e00030070802bc18b700bb04214191e08d6066f068d81fb40fea079703b0819340e8e0647031081eec18b603ff0200810140e72074903ce80db41e020eab006280a1c0e82095b067b4316e0f76046b0337818840ec2064b03ab83ab41b7e064d03a3817440d4205a303a98355c0ff2080503ff82c4c0e86073903a080db402de00c5062d4355e0ec20dbf032581d5c1d5a05d102d181d4c0b5607bb0235819bc0c420d1b03cb819340e8e064f03b881dcc0e92079d01b683a1c0e8600e1012e809dc050a02870148802bc128a0ed106ab81d3a1d0f074903cb81d840c9a0747032781dc40ee607fb03fb81ce40e82016f0062809c41d0e0285005781e660ace046b033a81d840c96075703278191c0cde0d1b03a481e641b7e074d039b81dac0e7e0dcf077e81fd40fe207ed03fe81d6c1d5a0eff03ce81eec1e05) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x511015e814840eca02b7006c803c40eae02dd016081d1c0c7e024704a080a0c18d2079703ea816440c7a0185056381e940a8e074d039b81dac0e7e074f00a28078417b6073a80a2c1d3c093e075d006c80a0c18d20287007881d5c048e079703a681cdc0ed6073f05a9814cc028a07c30291812cc12de04f5060480dfc140e08fd0453830f40faf0f11039c40616050e027f02a381d74048e079703a681cdc0ed6073f03d081e04139a04b100c2813a416a6074f00a281f0c09ea04b3060480dfc11fa007083eac0ccc050e075f03ce81d8e14ee0100831fc1edc0f720ac68290c38b4135609ad03a681cf40e96077903be81dec0eee073f0614826e40fb207d703ea826cc1376076304d78255c13e6) (ReplayFast.packedGroup 0 0xa2c18f4028a01dd0274405160eba))))
def a0 : List (Nat × Nat) := [(120,0x3e019a0c005882000fe07102b8104052013), (162,0x12807e83e01b00d5066830016e0b505882000fe07903881b80d005902080e0052013), (384,0xbc830016208003f81c40dc06802080e0052013), (404,0x2520f806002d416208003e81c4070013), (621,0x4d816c07f03b0104070013), (629,0x6c033c19a0c906203081440920450220108048), (642,0x10007f82801320710300144026011), (648,0xf8066830016208003f81d80e206e02c8104052013), (656,0xddc013), (685,0x8003fc1fa0e10678334140060), (761,0x8003e41ee0f4070836016a0b104c81f80f0013), (799,0x70303901c40da066), (803,0x1f20f007482d016207d03880e006e013), (945,0x2f814007e030010007f03e81dc0e806c02080f0070030), (972,0x4001f20f4070830016a0af04c81f80f003f01c00b8026011), (1002,0xb883f018008003f81dc0e806c02080e0060013), (1003,0x7c03c01b00d7066830015009003f81c40dc04101800a4042013), (1038,0x3e01e00eb0748398150068), (1072,0x3f81f00f007083701b00a004001fc0f207103701a00c005802b80f8070011), (1184,0x2e00d506682c410007103701b00d0013), (1364,0x3fc1fa0e10678334140060), (1441,0x1f00d604001d80d005e02c015c070013), (1498,0x33c19a0b103c81640ae013), (1513,0x17007802d4100079038814009a0410180084026011), (1526,0xbe830010004101f00f0070030), (1581,0x4dc15006801c00a404c008), (1652,0x70833416207902c815c098013), (1659,0xb8830010004101f00f0070030), (1672,0x70837419a0c004001e40e204101f00e0060013), (1685,0x6783341920c205b82d415e0a204c8248114088), (1707,0xf006002000e206c034012408203e01e00e0060011), (1798,0x5e41e008003881b80d0050), (1859,0xb101c80dc06a013), (1918,0x2d815006802080e006e03001780a4048013), (1919,0xcc0388144026011), (1920,0x7c838416a07c0388144026011), (1921,0x1700a003e41e00c005a81fc0d003801b80c0026011), (1922,0x1700a003e41e00c005a82000f806801c00c0026011), (1923,0x17807c035810007903a01a0070013), (1924,0x17807c034016e0b505002000fa06802a80e0026010), (1925,0x7f83841b00d506802800c005d), (1926,0x3e01e008003c81d80e206e03401600a0038), (1927,0xf807803841b209904001fc0e206e03400e0026011), (1929,0x17107c03601ae0a004001fc0d004101f80a4030013), (1930,0x7e83841ae0cf0668280132060), (1931,0x3f81f00f006c035c19a0c005401c40820300148084026011), (1932,0x9403e01e00a804001e40ec071034016007a03801800a4042011), (1933,0xf807803581800a804001fc0e206f02c015c0820300148084026011), (1934,0x14006002000fe06f02f8104070020), (1935,0xf806b030010007f03781a00b005702080e0040013), (1936,0x25c0ae03700f806002f0150084022009), (1937,0x50025c128078830016208003f81b80d004101c00a4042013), (1938,0x2500a803401440700300148090042011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f303a681cdc0ed6073f00e580754038a01cf00d881d640eaa074f0436828fc0f86024f0129803c40f7a0ce903a84094e0e6e074d039f81dac0fe607ef03a7821b4147e07c30123803640f2e077103b9809ec04fe0283014280a1c18d20bdb03a3832a4015a00af03a18105c1b9e07fb03fb818441cd208c5039c83a9c072207c9057481d4c120e075100af801240eda00248127c1d3c0ffa062103a182a3418f500f180e781d3c0396075903cb809c4191e015f039c81d4c02f20bb503a84002e0eba0247006c81e5c0016075103de803c40eae02fd019f8093c06020259078f81d0c03aa01c500e781fec0ffa075503a781ce404a60179013840c06067e02fd03ae803c40eae02bf000581d440f7a0247006c81e5c060202f300ea80714039e075503a78094c04ee02790404805e40e71024f819f80bf40eba00f103ab80afc0016075103de8091c01b207f303cb81d340e6e076b039f83aa4049e0301050180bcc0eb201d500e28073c0eaa074f04368094c04ee027900bc836b204a700d903a681cdc0ed6073f014180a1406820c688127c0cfc05fa075d007881d5c057e000b03a881ef4048e00d903cb814840eca074d039b81dac0e7e025901298093c0e8607fb03fb81ff40e720f1b00bc80754038a01cf0479809c40eaa074f00a280a140e8a034185ed8096a067f02fd03ae803c40eae02bf0123803640f2e01d3017982d0c05fe030701808096406820f1f03a180404005a07f7054840bf60eba00f103ab80afc048e00d903b781dc40e760e3900e981d6405e602fd0180833240066037f012c800f4008a000906b781d3a01e3000b03a881ef40eba0247006c81e5c01e20743007380964067e073b071c81d64095e073904048200404ee0ae7014080a1c01fa0101002281e1c1522008f0003800240e9e0d5d000ac0054071207528257c1ef402f2003d0251c09e4075b0287047c40cfe0e860259007381ef4048e00d903cb80cfc0706073900bc800f4000202a7038f82bfa0707079704048200404ee0ae7014383b0401f9033f83a18096401ce07bd0123803640f2e074d039b81dac0e7e033f039c8202410e60277014180a14050e028f06348096c01fa03bf022c83aa4165e0b19061681d3c1b620758819fc1d0c04b200e703de8091c01b2079703a681cdc0ed6073f00bc809e404fe0281014180a14050e0c69012d803f408b20f230023801240eb20c2d043982334085d00f1800581d440f7a075d0123803640f2e07fb03fb81ff40e72017903b6809c404f6027f014180a14050e02930634803c404b602a7039d81534052e074f00018224c15220049078980402054f0739001e834fa052f073903a681cdc0ed6073f043680efc08b20ee5069f8009401f603dd03c580ea400ea07c3020a8398a04b7074701608136a01e3073903b681d340e6e076b039f81d641c660047068481cec14520b6303a78153c0eaa0bdb03a34002e0eba074d039b81dac0e7e00f103ab8002c04b20257012d81d0c0ea60297015381d641c6601e500ec81cec0e9e0755027a80ce6093e0b4a8153c1fec0e7207fd03fb81d4c0e9a073703b581cfc09ee059b015381f0c097e0d4c8153c13dc048e00d903a681cdc0ed6073f015381d1418d20ced03cd8043c0e9e0959025182d2c0e7502a786df8091c01b2074d03b381cdc0ed6073f015381d5403ba01e103a782e440e7502a783f781fcc0fea079702c080eb4095e0991045f822dc0092000500bc830fa052f000b012c81d0c0ff6073903fe81fdc049e0253007881d5c0eba0247006c81e5c0ee20773015380a5c0e8e00e30160834c2054f025703a98093c04a6075d0123803640a420765017880c2c05fe02a7031f82b1c166e095b03d081e0409f6017d03a78273c00e2075902a4812cc094a0005026840a9e0eba0247006c80bc4060e02ff03ba81dcc0f4e02b704ee80ce402020f19007e40a5e0eba00d903cb814840eca0b1d03af83ac4028a074505f380a5c158e02b7014a80bcc0eaa02fd01c140a5e01b20781015281d5407560383039d801f4127d0145814b80a9c158d000b807881d5c0eba0247006c81fc40fea0797029081d9406020145017980bc4058202b7015e80b0c0e8e063f00058250404fa027f014080a0c050e0c69032080e0c17ce079b05b480a8402020f2303af829b401ce033f03a181b4c0ff607f702a181f5a0707074d03b781dc40e6e076b039f80eac075a073b066480dfc0f860033001e81d3c09760009039c8078e0a8a0bc88005c14840eca063f012381e5c0eaa029f015480a940556074505638002c04ee02790404818940e720d2300be81d62001707a503aa80aac0552074505f380a7c0ebe07570123803640fde07f103fa81d340e6e076b039f809f40502028901498078c0e9e037f01df8116407520a43021f81f0c08620383000581d641a46092b035a80c4c0d22081b02cb814f200170247006c81e5c0e9a073703b581cfc1c660cc101ea821cc119a000b039c81016008e0be081eac241c1d520e6081c1c1d3c0a9a03d501e881d641982038307228011c030f0187011040e0e0e9e0759066081fcc0f2e073904b181fec0e8600e703c180244011e005301c18291c11ea075300918265c030e013881bfc1dbc0ee2073b0003800ca03c7075700f18153c0a92073b071c81d6203c70357013e81d7c0eae00d903f781fc40fea076f03b88078c0e760cc9071c800cc008a003d03ac80024123a0d5b0283824ac0b0e06b503a180c4c0bae00e702d080d2203c7074503ab81d340eea073703b581cfc077e045905c88290c0f8604bb0606828c2028b00f103ab81d74048e00d903cb814840eca074d039b81dac0e7e0511016080adc057a02c303a3818fc028a075500ee8078c03b201e103a781d640e76050701df821b4165206210210809dc050602870634811641722090703e180ffc080a042f047c8061601d60ee680a2c14840eca075d028880adc057a063f016081d1c05ba00f103ab8091c01b2079702a38250404fe02830634805140fa9) (ReplayFast.packedGroup 3 0x6830247006c81fcc0f2e052103b280bf41d520047039c8257c1bae07fb059e809c40e8607a9015c809fc050e02510563804040f020954819fc1dac0e7e073703a6821b40016076103ae8091c01b207f3029081d940f2607bd03dd809ac0ea2075f00ea81d6405fa0ea9002381ce40ff6050b01d181d0c04ba025503a9818fc070202b903e180bcc14d603030634407560aca01d48180c1d7c0016076103ae8091c01b20759017e83aa4008e0e6f039c40bf60fe207f503cb803ec172e030706fb829fc04a70eb10507407560ebe07f103fa81cdc0ed60dbf02838161c0d6a0b71034b82544103207e90341806c607f207dc8078c091c0fde))
def a1 : List (Nat × Nat) := [(5,0xf806002c410007f0388104052013), (10,0x9104780bc02600f), (120,0x1fe0c0058826410007903881bc0b205702080a4030013), (162,0xe0607903a81a80cc035), (194,0x1ec0b805b82bc13208703f810407e036), (195,0x2c00e004001d40c205802a814008a020), (216,0x7083681740a104f026412408a), (234,0x7f838419a0c905882640f8013), (241,0x6b835419a0c90630244110048), (295,0xf106c02c411008703881bc090013), (297,0x7f83f41d80dc05e01f00f2075), (301,0x4d816c07f03c8104070013), (331,0x28012808803601ae0c906002dc16a0af0540264120080034014008203801800a402600c), (339,0xc005402401000680280104032013), (382,0xff07e83e01c00c005882000f807903401840ae05002080f0070020), (384,0x2e00f807003341800b104c822010e08003e01c40ae05002080f0052013), (412,0x6b83541a00cf06683241840a204c8248114048), (415,0x1f00c906002c413208003881bc0da05802b8104052013), (416,0x7f83f41f00e006683241800b104c822010007c03c81c40de06c03081600ae05002080f0052013), (447,0x46013005802480e0052013), (449,0x1800b104c824410007103701b00d004101f00e0052019), (470,0x5c418008002080f8070020), (490,0x3601800b705a826412c08804381e40e206102080e0030013), (514,0xc00540240100068030814008203801800a4022008), (593,0x6002000e206e03601a00a004101f00e0060020), (599,0x6002000e206e034013408203e01c00c0032011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xde903b6828a4100e07fd0401808b4046607430577800920b43075d00be836fc0ed6073f039b81d3410da07ef03f9828fc0eaa01d9020c82e4407520751050b81ef403f2076d0514812b414dd03d581358036c0e72004703b581cfc0e6e074d043681fbc0fe605a101ea81f0c147e07d503ebc07640ea903d582b680dec0ed6073f039b81d3410da079701dd81f5c1c7203d5064541f5e0e4e049b058341f560b4202470231815b404d600db039c8011c06f60dbf03b581cfc0e6e074d043681fbc0fe607f503cb828fc0eaa0ce103ea81c9c0ff20807024d8294c0e860de905658357c04ba075106fb836ca0fab037b03f881e5c0ede0773071c80b240efe079b015482da40f83010f004e416b60ca6075700e58148a0b43026b039c805f4008e037b03b581cfc0e6e074d043681fbc0fe605a103e1828fc0eaa05ad03b0809640e8607f903fb81ff40e3e065303d0c1d5c03820522838fc1e5c0e720047006d8151408c6056d00be80dec0ed6073f039b81d3410da07f1063b819cc1a7e0d15016482e440d230b6903a8816de050e0c9682d6c1fcc0fde076b039f81cdc0e9a086d02d081f0c147e04630135819340b6e0743012c816b20b6f064d03f981fbc0ed6073f039b81d3410da0a3f03aa8118c0ada00db039c805f4008e037b03f881e5c0ff207f703fe8151418ee0675069f81ac41d1602c903af80a0c1d9905ad82b6809ac01b60739002381e5c0e86025d012f81d4c0b5a05450339818840842042e82d6c1d540ada074d039f81aec09260925046f819d40d4a06ab02f5833fc0b5a0a25041d81d5c1ce6064282d0c15b404d600db039c805f4008e076b039f81cdc0e9a086d03cb8151c0ec2064d027d81aec0ff207ff02498126c124a074304a78346c04ba025f06a281d4c0d4a01cd02d681d5a0a8f076b039f81cdc0e9a086d0767413ee0f2e073900238036c0a8a046302b6805f406f6076b039f81cdc0e9a086d063b819cc0cea04fb0310810841956042f014383b2c1d160753077581d820a8b037b02a282da417b20745031881d7a0a8b037b008780cbc18d20631031b81d7c0eaa054383dd81e740a6701fb0553413ee08c6056d006d81ce402fa004701bd836fc0ed6073f039b81d3410da0797063b819cc08420d15069f813ec1ae60a7103f3813c6074e0408806dc1ce402fa004701bd836fc0ed6073f039b81d3410da07ef03f881dd401b600d900678031401ae075d03a281d1c0ada0eb306b981d54093602c903e1829c4077603a7020481f6c0fd207e7021b810fc08660525027881d5c0382052305aa813ea0a470dbf0326831d40ec20511811b8140604260222827dc1e5c0ce60ee70310810ba09e30cd5025d81502086f074701bd839cc086e0757066a8114205930745027482a5204d7076b039f81cdc0e9a086d03f8820040e82026b03e180b2401b200cf00628035c0eba0745054a81d1c09d303a9073980c02059307f303f781dac0e7e073703a6821b404d607c3051f81d540ff60743012e81d4c0a02080103a082024100a037b03cb812cc0ada02c903a3832a4068200e10027802fc033a0249068d8370c199a0c6906f783aa4165904b383b581cfc0e6e074d043681d74048e01d9020c82e441ac60751071e80a3c192d041983ae8352c0e8902c9839b81d340e7e076b013581f0c0ff60743012e81d4c0a02080103a08201406f6086d03cb815b408c602c903a2831a41c16077f03cd8028c021e00fb008083aa401020acb0582801d2059307fb03a1809640ec2064d023181fcc0fde076b039f81cdc0e9a086d013581f0c147e0755040081d041012080505c880ea40ea202c906fa839cc03b6030185fd81d5a0593056d01bd81fc40f2e0c77054a8325c0efe079b013f80a1c00ea00810080409ae0ff60743012e81d4c0a02025903b08097c04a20255040081d04100a037b06df81dac0e7e073703a6821b40fde07f503cb814840eca04b501c0813c409de05ad03ab80b240f1e079303de81eec0f72026b013481d440ebe04d501c680d0416ea0e53020c809fc014609b70180831a40c7605eb01d1c12840bb5038d806c8033c018a075d03a281d1c07130631071040b260ff60743012c81d8404ba0753025a8097c0a0203810277816b40eae05b702da813c4102e0251012a820040e82080903b581cfc0e6e074d043681fbc0fe207970164815b4071200db00678031401ae074503a3835541ce603f505e840e260ed6073f039b81d3410da037b0402820040ff6074303cb820240e8202550128809740ea604b501c0809640ec2025f0280813bc0b6e05ad0164815b41156038d03e080d0416ea0e2501d180e2404fe028307298210c18d2078b0635838620713037b0402820040ff6074303a0809740ea604b5028081dac0e7e073703a6821b40f2e0809012a809440702025903b08097c09de05b702d680b240ada08ab01a08325c04e2075100be83304177a096d064d80e2407ea0c6481d1c20040e82080903cb80a1c021602710421805f419820ca081a0c0d040e81038d83a0838e401b2033f04a780d061952011106c840cfe00960e4e8164c1d5c06f6076b039f81cdc0e9a086d029081d940eba00d901238072c168602b9016382b1c0e8e078107288394c192e0d8f017f81d44158a0a7f015281d5201e3075903ae8002c0ec200f1019f81dac0e7e073703a6821b401b2034103c581e440f36074505c881f0c0592004b072783984096502c9839b81d340e7e076b05c881f0c0ebe075d000581d8401e2033f04368091c01b207f103fa80e24008e03a30259811641cb203bb03e580f8c074e038d016480b1c089e0cb1021b810c40fd604bf85938283a071b075d03f881fd40f2e02f3059e80bec1c92038d0012412ce0ed6073f039b81d3410da075d0123803640f2e0747073280b1c1dfa0d8d059e40e8e0ed6073f039b81d3410da075d03cb8202407320b3d0138839441ae1038983f981ce40ff6050b069e80e8a0683075f03ac80cfc0ed6073f039b81d3410da000b03b080d040eb9) (ReplayFast.packedGroup 3 0x7e7871482a040e8a0c690087803ec17ae0a888078c1cdc0e9a073f03b580dec04d6073900238036c07aa075d0123816840f86017d043681e5c0a42076503aa807641caa00f103c781e540faa02f3017881ea60f5207d9814a818fa0fab0739039f80bfc05f60e53072f8009201e303d503ae8091c06f6026b006d81d5403b20d97067081cdc0e9a073f03b581ce4008e05a103e18151c0ec2017d06df81fc40fea07970078808841bee0a0f0155825fc05e206270184832ea01e3026b006d81d740eaa07d503a88091c06f601d906cb81ce402fa004706df81e5c0e9a073703b581cfc0526022f06a3835d4100e062104018189c198600f1071f41f5603b20247039c805f4008e037b06df81e5c0f7a))
def a2 : List (Nat × Nat) := [(109,0x1920b104c82400e206102080e4052013), (120,0x3501920b705882640e206f0308104052013), (309,0xc905882641220710378184082013), (356,0x7c82f016e09904402140e206102080d0030013), (384,0x7c82dc1320940440158030013), (415,0x6002841220790308104070013), (416,0xc005b02a010006802080e005e013), (452,0x3fc1fa0f906482dc16a078), (454,0x3fc1fa0c902080e4052013), (465,0x7a03b01d00e50668324148064), (490,0x3e41920b705882640e206f0308104052013), (524,0x7c02d010006802c0154070013), (539,0x3e41ea0c005f02e016a09604a81c40c204101b00a4040013), (601,0x1f00f0064826412208504001c40c205501c00c0052013), (607,0x3fc1fa0f407603341780ba04f024811407c), (628,0x7c83d416e0b504c822010a0710308104030013), (632,0xe006002d414209e04c8254120020), (637,0x3e41ec0c906002dc162099048021c0f00710308104052013), (640,0x16007002000fe06102c015c0a0020), (648,0x15707002000fe06102c015c0a0020), (657,0x1f20f705b82000c205802b8140040013), (665,0x2f80f907a82d410007d03601840aa03c), (673,0x2f80f907a82d410007d03881840aa041), (674,0x3e41ea0c0038818408203801800a4040013), (675,0x6482dc13208703f81c40de013), (720,0xf806482c413208504001c40d006101c0080026011), (726,0xf907b82dc1000790308140040013), (731,0xa083c0100071034018409a030), (840,0xf00660300100071034018408203501800a4040013), (911,0xf907b03c01920c005b82c415009904802140f00710308104052013), (976,0x1f20f706b02dc10006102a8140040013), (980,0x38181e40ee07503881bc0da055), (992,0xa081d007803801a80c8048014), (1002,0xbc831816e099048022010e06802800e0060029012008002600c), (1003,0xd403c81840b2013), (1004,0x1c0c0f207503881b40cc055), (1011,0xd806a82dc162099048022010e08003c81c40c205002080f0070030014808002600c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74d039b81dac0e7e07f903fd81ff4082600db03e1815140752071f0180c111c0885026b863781d7408d6056d03b581cfc0e6e074d04368039c0ec2064d01358127409360e0705d3835cc1bfa0df48135c1d740c9a00f103a08014c084e046b02b68030406f60dbf03b581cfc0e6e074d043681fbc0fda07f103fa81e5c02660d1b031081784085e0a8701dd8114418e20431021981eec0f3a0a1d013b80a1c01f60b69058483acc07ea03eb03aa821bc0fba0c5d00fdc2dfc0ea50133807881d040eba046b02b681dac0e7e073703a6821b40fe207970099819cc183a054506fa81d54019e00d700eb8355405920c6303e1403c60eba046b02b68030406f6076b039f81cdc0e9a086d03f781fcc0ffe07f704008200c0bea0743039c8011c02fa00f103a3804cc11fe040b020781f0c1d6e0a3f01d4837cc0eaa01db00e080c0202670739002381d740ada00c101bd81e5c01b605450339819340ca6065503b081d5c01ce02130517803f201e300e1075b8013c00b608fe8060c0dec0ed6073f039b81d3410da07ef03f881dc40ee6026b039c8011c02fa00f103a081fdc0e860259012e8095404a2025f03b081d4c02660471019380a1c0466011101978105c084600c103a28258c0eba04e902b683acc0e8e096f03aa803841b8200ab03af807ec0c9e07bb03ce82646154e06728060c03c40e820133023881fbc0ed6073f039b81d3410da037b013581ce40fee0743012a8094404be025903b0809740ea6032701438105c0846032f03f9803440182075d03a3815b40c9a040b033881f0c0d620a3f03af82556187207548193c03c40e820133023881fdc0e86025903b081ffc04d6073900be8011c06f6076b039f81cdc0e9a086d03f781fcc0f2e076f03b9825540e8a079b00688030401fe075d03a3802241b9a056d02fa819340f8606710339828fc0d62075503af80acc1872032b0193802640f1a002484aac03c40e820133023881ffc04d6073900be8011c06f6076b039f81cdc0e9a086d03f781fcc0fe2079704aa8108c13220e3905fe8032412c60747011a8102c16d607c302af82e440752075503a88285c03f307bd00fc8225e0eda089684c8c03c40e820133023881fbc0ed6073f039b81d3410da0955021181fdc0e86025903b081ffc04d6073900be8011c06f6079703b381de40ed2077b03ae815b412de075f03dd81e741a5e0eab06e681d1c0f86064d060e813a407520755045a80cc606620ab684b7c1ac412d706310668413a60eba056d03a080dec0ed6073f039b81d3410da040b0326837640f8604e903394258e0e820ddd04abc03240e8d09558099803c40e8207f703a1809740ea6025903b08097c04a20255040181ffc04d6073900be8011c06f60dbf03b581cfc0e6e074d043681fcc0bea041703ae80a3c05260e39006481d1c10be07c3065a830cc0442075500fc81d4409ea0e40842fc36fc0ed6073f039b81d3410da07ef03f9828fc17220dda8134c28a40ea10133807881d040fee0743012e81d4c04b20761012f8094404aa07ff013581ce402fa004701bd81dac0e7e073703a6821b40f2e02690230804cc01f608f905ec8383c0f22008903af81d14004a0de7013d808b4082e0ddc8099c03c40e82037b013581ce4008e017d0134811840fee0743012e81d4c04b20761012f8094404aa080306df81dac0e7e073703a6821b40fde07f303f881e5c0ede07730143808cc020e010f00a98105c0846040b03e1828fc0eaa07ab0138804cc0ea201f903b6828a410be089700a3808840eba02c905c58060c0752085a8099c1ce40ed6073f039b81d3410da0a6b0689834a40046075d0099825b20f57074d039b81dac0e7e07bd07768168617220750820bc200c02fa07ed03fa81e5c0a420765068d830ac184e05ef02f282b340ea207b904db81d7c09aa067f02fe409a60e8207f703a181ffc0e72076b039f81cdc0e9a086d03f781e5c0e8e00e1007e8370c050e010700878020c00b6002503ca8344c184e04690211403c604d6073900be8011c06f60dbf03b581cfc0e6e074d043681fc40fea0797029081d9401b600f103a381684082e095503c781e4c0f2a07bd03dd809a40ea2075f040d81514127e094103a18042c02220107008781fdc00ea002506348015c0f560b91031f81f0c072208e303ab82e5c05a20df7026d836ea12ab041702d0815b401e2074701358036c0e72017d002380dec0f2e094b023681fe4100e049d03a180964195200e103b080a14017e0111046f83a3418d201050337819c40f3a063507484252e0ada074700be8011c06f6079702a2824fc0e8607fd04a080a1c0222010f0746833340cde0673074581d8401c60ed884a0c15b416d2074502358377a127f093f03a34105e0b4200f103a3809ac01b6073900be8011c06f60797020b81f9c0fd60743049fc32a401c20111007e41fae0f2e073900238036c0a8a07eb0123805f406f6076b039f81cdc0e9a086d03f881fdc0ffa0d4701438399c16d208fd854a81f0a082f0247039c81dac0e7e073703a6821b40f2e078f03c981e540f7a0751040d803ec0216011100838043c04b60ca90012831a40ec2074305c881fdc0c22041703e14206e0e8e0797047e4168601e2074701358036c0e72017d002380dec0f2e074d039b81dac0e7e075d0123816840f86081703c781e4c0f2a081b047ec1fe40ffe083b877e81d0a1037075d012381ce40ed6073f039b81d3410da07970005803ec0ec2010b00888041c1952002503a181fdc0c22041781c8801d4082e0e68840bc1cdc0e9a073f03b580dec0e720047006d81d74048e05a103e181d1c02fa086d03cb81fac0fce0e6501a08399c0e8607fd06a341f9e0f2e07f9040381d0c1a8e03d58142832a201e3026b006d81ce4008e037b03b581cfc0e6e074d043680f540eba024702d081f0c077600f102af81f9c0fd6045901d5830cc07ca049b071c41fae02fa004701bd81e5c0e8a0c6903cd80a0c021e0d470403803ea0fcf073900be8011c06f6079703c981e540fcd) (ReplayFast.packedGroup 2 0x7ef03f981fc40fea0797020b804cc0c4205e1021783adc150e017d0660805d402fe016b03e581f4c110204d103a880fd407d6049f06328033c18c10417807881d04064e0743002981d740ada00c101bd81dac0e7e073703a6821b40c9a0653032883b7c0eae0a8703128198c1d3207d3075b8330409990327807881d040eba046b03f781fc40f2e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x17d0410800040e420eb5054383acc020a03bb03aa8042407ca01db0625404ce064e07430135803c40e82005303ae811ac0ada00c101bd836fc0ed6073f039b81d3410da) (ReplayFast.packedGroup 0 0x105e09360739006d837fc1ae6))))
def a3 : List (Nat × Nat) := [(96,0x6482c41320710378184082013), (120,0x1920b505882a41320780388184082013), (153,0x1920c005b82d41620a704c81e00e206102080d8040013), (252,0x2980c906282140e206102a814009a011), (253,0x7f83e81d80eb06d82a809c013), (308,0x2c00e006602000f206102a8140040013), (309,0x32416e0b5058829c132078038818408203f01b00bc040013), (384,0xf707a02f01700b705a829c148094), (403,0xc905b82d41620af05382640f00710308104040013), (408,0x16107e03e41700b5058825010007d03601700aa03c), (490,0x5c416c04101c00bc052013), (523,0x2000f907803601920c206082f01700b705a82c415c0a80538290144099048022010007803881b80c204101f00c005e029013008002c013), (720,0x1920c205a82881320920450214098013), (981,0x9a032413208503881b4070013), (1011,0x6082d816207903881b00c205002080e0052013), (1013,0x3e41920c005882bc13209003c81c40d806102080dc052013), (1035,0x7c032416c0b104c82400e206c0308104052013), (1037,0xc105b02c40d004101c00a4048013), (1053,0x2d815c0a8034010407003701800a4048013), (1071,0xb0032416a0b104c82141000790308140040013), (1099,0x2980c906282140d805c02a814009a011), (1150,0x3e41e80c205e02d4144099049022810c034), (1183,0x1800b6040010407003001780a4040013), (1184,0x5001f20c90600264100078030810407003701800a4040013), (1189,0x3e41920c005b02c413207803881b00c204101c00a4026011), (1194,0xbe03f01a807d038818406a013), (1195,0xb603c8104072013), (1205,0x8003f41f20d806482d4152078), (1207,0x7f83f41f20d806482d4152078), (1224,0x17c07c83d81d00d805c02d410007d03c01b00b803c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f9040382014093a0743039c832a401ce017d03b082b24048e0d1b03ae819341249016b803581d14046a00cf03b781dcc0f36077f004d802fc050600c101bd81dac0e7e073703a6821b40fde07f303fa81e5c1d520047002181ce412be07fb03a1832a408e207c3051f81d540966056d023182b2c093e0cc100ba805fc02d6075102738220409a204ed03a94127e0e72074d039b81dac0e7e0ac90139809241a3607bd054f81d4208e3073903b581cfc0e6e074d043682c1c0886075d012382b22046b006b03a281e6c0182037b03cb81d340e6e076b039f81d040ffe0801040181ce4008e017d011a81f0c08e200fb01438043c1dda02728238c1d040ed6073f039b81d3410da04710743803440e8e075d0228c102c087305f50494408d60e820801039c805f4008e07f703a18200c0ffe006b03a281e6c0182037b03b581cfc0e6e074d043681fbc0fe60797051f81d540166075d02b6817d408de0423011a83a1c0e8e040f075b8039c0ec2064d033881ac40ebe039783dd830e4072b03330139408d601f60287008781eac04e500b383a2803441a1a010f0694401ae0182037b03b581cfc0e6e074d043681fbc0fe600b301cb801ac0e820801039c8011c02fa039503e1828fc172203a9042f8285c0eaa0751011a807e2072b0741040081ce402fa07ff071c81dac0e7e073703a6821b41dd207430401811641b7e07f303cb8396c0776040b065a830cc1caa0ac90494823d40eaa028f0149800441bd2022103a88390409ea04c901ca81f941ae5006b81cb81164016600c101bd836fc0ed6073f039b81d3410da07f103fa81e5c0a420765006c8091c00d60805040481fec1c72033f03a1835cc1632056d02b88157c0eae000b06cb81d5419c20761025981f0c08720047022182b24061602f1017983ac4052a02c50507818fc1bee08c305e281d4a0887017f0221410e60e6e074d039f81dac0f2e037b0035821b4016600d9040280cfc072e0459071c835cc0ada080902af81d54096607c302b88091c1b7e0de903a88142c0872017d0221c05ac1925043981cb81cdc0e9a073f03b581e5c06f6006b0436802cc01b20805019f811641c720d7302b6820240abe0755025981f0c0776000b03b083384048e057106cb82c640eae07fb03a18200401820dbf05648395405fa027f014380c2c0f160c99047c832cc07230e5d06378113200d700b3012380364072e0459006080dec1b7e076b039f81cdc0e9a086d03f881fd40e72004700be801ac100e049d024d82b2404fa02930185835d41ae6056d02b88157c05e2022103aa807f41971006b839c805f4008e00b3012380364072e00c101bd81e5c0e9a073703b581cfc072207f70401810740e860aff0564801ac052608a1042f80044001e07c30213c2dd40ea50391839c805f4008e00b3012380364072e00c101bd81dac0e7e073703a6821b40f2e0427021782b2404f602870149803ec10be079303c581e440f860025065a80e441cb10427839c805f4008e00b3012380364072e00c101bd81e5c0ffa0621030d8189c0c4a074304cd826a4137a09c104d38271c134a09a30213809e415da0287007d810ce15de0e568213c11640ed6073f039b81d3410da07ef03f681fcc0fe2078903c781e4c0f2a07bd04e2826740ea209a104cf829ac138607c30730826fa072f00b3006080dec0ed6073f039b81d3410da079703a380324072e041703a08091c01b60739040b8011c02fa078f03c98206c1dfa0eab03a180a1c0ffa0ac8820bc032406f6079703ff81fdc10020803023481d0c0e7200e10023805f401fa0eb701438016c125e0ac881cbc02cc0e8e00c901bd81dac0e7e073703a6821b4072e0741047f81ffc0fee080106e081d0c0e7200e100238370a072f0747006480dec048e00db039c805f4072e07e703c78206a072f037b03a380324048e00db039c805f4008e00c103cb824fc0e8607fd03f582b240f2600f1814383aaa01b7080503fd82004068207428059c030406f6079703ae811ac01e20741005981d1c018a00db040281fec0e8600e10027832a4017a0111011bc27e4012100db83a3803140182037b03cb81ce4008e017d006d81fe4100e074300708013c19520eb505594036e0e72017d002381d1c018a075d02b68030406f60797029081d940ee20773049f8252c0a8a094103a182654050e011103fe82b2404760069063b818fc05aa00ac8059c03c40e82075d0235815b40182037b03b581cfc0e6e074d043681e5c04d60327024d8105c17b60755006d8031412820545014380444021a01bb005981ce402fa0211033a831dc0c4a0ac88108c194c18ea013380e081d5a016700c503cb81dc40ee6080903fd81d0c01c2004f0059802440caa0789063b809da01b7074d039b81dac0e7e075d02b68105c17b607550436803c4064e046b013581d0406f60dbf03f8804cc084e00cf006d80b24072e07c305ba8244c11c6075303ab805ac193a0211011b8214a084f076b039f81cdc0e9a086d03ae815b408d6026b00998105c17b60755007880c9c0936074101bd81fc40f2e0545021380b2417ce07c303ef80f140866065303ab807040a46017d00b581ce4145607528219c126c0eba056d01bd81dac0e7e073703a6821b40ce604fb01cf83192084f0797007881d040eba076b039f81cdc0e9a086d02b680c9c0936046b0135815140266041705ed81d540182037b05b480a1c021e019f00dd83b340ebe042703ab807041be20c75063b82b241882027700be833040f560ca08213c11ac19aa03bf05fd810e4089d041783b581cfc0e6e074d043681d740ada00f101938126c08d6026b03a080dec0f2e0e23006b80f4c005e01cd02a281d5c17ce0cd5063b83102064f075d0235809ac0e8207ef03f881e5c1ae60e15006b81c84100a049d075981ce40eaa017d00ed835141bea0d1b05f8409ae1d52004306b9404ce01e2074103ae811ac0ada00c101bd81dac0e7e073703a6821b40fde07f103cb81dc4064e07430029809ac02660807040281274082d) (ReplayFast.packedGroup 2 0xb6905b181d140e8e0dff0318818e40caa07a503af82b1c061a09d48060c1d640aca07f103cb81d340e6e076b039f82b2404e6024701248346c0f7a07bb03ae81d440ebe06c304b68141c03aa0c3b02c38243c0bb20753059481d8407de08508035c1e5c0ede077301bd8030400d6074503cd808d40efe00cf004d80a0c017e010f00b582da4020a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8d3011ac0c3c02ff030d0563405ae0cde016b0338405d6050e028303cb810040ff20d9d03a1831a401ce0c3706638041202d708390143814840eca074d03ba81dcc0e7e) (ReplayFast.packedGroup 0 0x5ae0e8a0eb303aa805ac0d86075f03dd81e7408e3))))
def a4 : List (Nat × Nat) := [(53,0x3241620990388184082013), (89,0xc005a01e40c205502080c0040013), (96,0xb803c01920b104c82000e206e0300140052013), (109,0x5b02c41220800340104070013), (120,0xb8830010004101e00dc060020), (153,0xd603081640aa013), (181,0x7030be05c41f20e807083601920c005e02e014809904001fc0f0071033019008203401800a4040013), (186,0xb883e41d00e106c030416209904402000fe07802080a4040013), (191,0x1c0c0fe07d03d81a80cc064), (264,0x5581f20f705b81840aa013), (282,0xe0607f03e81ec0cc064), (283,0xa004b81800ae04001b808203e01c00c005e026), (309,0x1b00b805b82d41320880308104042013), (403,0xd805b82d41620a805002641100780388184082013), (456,0x12807b03181700b704c8258110087034010407e03801b00c0048013), (458,0xbe83c010007103701b00a0030), (459,0x3f01e008003e81c40dc06102a814006a030), (523,0x5a82c415209904401e40e206e030810406e013), (531,0x64830816e0a6051026412408e045021c09c013), (537,0x28011006002a012008003881b00d005002080f407003001780a4040011), (540,0x3e41920b80548298110028), (545,0xa0048822010e0710308144026010), (552,0x7c83241700b7054822010e028), (568,0x1c0c2f80fc04001fc0fa06c03301900aa03c), (591,0x17007803601920a004001c40dc05001800a4026010)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b902b281dac0e7e073703a6821b4160a08ab00d1816740b4605a903ab81d4c010e05cf01fc8246c090a08c5043f820d4108a08828043c1d0c0ec206b902b281dac0e7e073703a6821b40f2e05bd0043836740f8608c503508373c0ce200fd0087833320347006b03ac815940f2e006f03a181ff40ec2062b00ad810cc02ae016b013881dac0e7e073703a6821b411560b05012080924048e0e8d030881ae40a42076502e88176407de01a303a982b84010e07c305d2823140eae048906e7812140e8e084d016881d7c0f3a0ec48043c1d0c0ec206b902b281dac0e7e073703a6821b40fde07f303cb81dd40ede0a3f0612812b40eaa0751010281db4010d01a383a181d840d72076b039f81cdc0e9a086d03f781fcc0f2e077503b7825b4096a075103e181db4147e04ad03aa80814010f014706098054c029e01a30036812f4031200fd031c81e6200df006b03ac81d840c56015b02198055c0d72056503b581cfc0e6e074d043681e5c04ba025f03a98168c09fa096702e881f8407de006f03fb81ff40852042d0043805ac0d4a08870277822ec1d1a0a1f025a8132c095607c28037c01ac0eb2015b012e81d4c09fa056502198055c0ec206b902d18174407de096703f08097c0f2e074d039b81dac0e7e08db00378204c0c42053f006c81cbc0e62093f04b681374195e0870829fc18840eb206b903cb814fc0222010f0666819c4154a064f0741824fa00df006b03ac818ac02b6043300ab81ae40aca079700b5810bc1d1a0271020f801bc048e06710326824fa0867006b03ac81594080207f9024e81d0c04b2025d03b080b4e0ea6027982d18093e09fa05d080abc1d74048e00d900ad801ac0eb2056503b581cfc0e6e074d043681fbc0fe60797000581d840c56015703fe818840c360803031381d0c17c2025d049f8000c0ea6024f02658168c0f860a3f0256818940ba20c2503aa80fbc07f20751058f81db412fa075e80abc01ac0eb2000b03b0818ac0eba024703cb809c404f60283014380a2c0522030b00ab812f202b7006b03ac81e5c02b60807021980b4c0eba000b012381d8404f2062b83de81eec03aa07508169c201c00d6075903cb80b4c01b20247013c81e4c0f7a07bb007d81d44021e0d87025e40b4e0c4a062703108201c00d6075902b281dac0e7e073703a6821b40fea0797029081d940a7e010f00dd80cbc199a066f033883354107204bd0318818d40ebe07bb013c80904047608ab0419826d4126a079d0169412f60e8a00cf063440b4e0eae075902b2819c405a60833033781d340eea076903b881cdc0ed6073f04f8818c40c72072103aa80c7406460e95010380c340ea205d9066b81d840b5607c3025e806a20a7f07fd03a1818940c4e0621040381fbc0fe2079705b481d141d66046b0337819c40c620639066a81d7c0eae07bb03ce83b241d5600e703a38142e154a07608219c1ff40e86080303108201c0f2e033b00ba81d7206770287013d80364048e00fb03c9810ca02b7006b03ac815940ed6073f039b81d3410da07970060809ec04fe0283014280a1c051602910185805ac0eba00d90123831a402ae040103fc81ffc092e074306548197c1ae5015783ae8091c01b2006b03ac815940fea079703a681dd40ed6073f05bb8002c11f200fb057f81d7c0ec2079303c8800040d6a0dcf001282c840eaa01570155818ac0c760a7f047981d5c0b3a0d35035481a940d020a250292820c40a7d015783ac807540ea2075f035a815940ed6073f039b81d3410da07f103fa81dd40ee2092b068382b040d06058d02c781f741236014901f781744120e04fd01db80ee40ea6074703ab8056c02ae02c700d4405ae06660291014380a140506006b03ac815940ed6073f039b81d3410da07ef03f881fd40f2e0ccd00b58142c02ea042102f5817840e3e0b69021781d141d660755039081eec0f3a00fb0755803fc1b3a074701f780fe418de0c5f021582a540f860ee7033181f2c067608d28215c1d1c0ed6073f039b81d3410da0661074a83b9c168a0750819dc1e9400d6075903b581cfc0e6e074d04368367407f203ef03a281fc40fde0eb303aa815940fda07f503ba81dc417aa067505e1810fc152a03c502f9819540eae0431022381f0c0676031100d481f741d9604bd03a9823d41cfa042b026b817f20f97074503f781fc40fea073703b5818c4191a043f034dc1a6c0e4f0431042641c860e9a073f03af82efc0c6206c3077041c7e05060ccd0142809fc04f60797020081fe41b3a074306bc8197e000209528285c333400d6075902b281dac0e7e073703a6821b401b20c69027d810040ff2072706bc81d0a09f70797003581d6401b204e903b581cfc0e6e074d043681fbc0fe207f503b982da416ee0aff03af800040c620c07052882e6c087e0ac103e1816341182043105fb82c1a09d306cd036180cde16ee075e80bac0a0c199a0333014880a1c00d6075902b281dac0e7e073703a6821b40fde07f103cb813240ec2017505b482d8c0e8a0eb303a381d5409d206c303af81eec0f3a08490469803ec18da00e7019b80cec1b3a074302e6813b41dce067303e183a540b4104ed83a281dac0e7e073703a6821b40eea0771066a8197c0eae0ed1054a806a4099a04bd03e1413a60f2e028703b581cfc0e6e074d0436801ac0eb205650141833340992076100ba82da40e8a07f103f783acc0eaa0b6303a380ccc052207f303fa819bc0ce20dff076f83b1c0c620cd5032a81d7c0f76079d046983a54154e00fb019d81d440b160d9d0768825b409ca05d901f78135c0b7104c9814380a1405060797035c819bc0ce2064d032781d1c1d060c690654818c40e86075f03fc81e741d55016b814183334050e0285013d801ac0eb2056503cb81dc40ee60247068d805ac0ec206b90338819340c9e07470741802b41952006903a18008c0ff204b383c883aaa02d7023b068d80904048e0283066680ccc050e006b03ac815940ed6073f039b81d3410da07ef03f881e5c0a42076500ba82da402d5) (ReplayFast.packedGroup 2 0x75903158091c03460797039c8021c0e66042d80b5809c20347006b03ac815940f2e0515028b8144c0a0e04fd039c8056c0ea20753021981ef404ae0157021481d8402d606b90746809c4048e01a28214c1d14019e0c8a80d1c11ac1d5a0d0303384021e0f2e006f03a181ff400d6075903b0818ac02b6043300ab805ac04e20249012383a340c22))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7970214811ac00d6075903158091c01b201a302b281dac0e7e073703a6821b409ba0809040080ffc01b60c3f0138825441ae60007001780a3c1c560729071e4137600d6) (ReplayFast.packedGroup 0 0x61b8486810ba0a7f))))
def a5 : List (Nat × Nat) := [(55,0x1920b104c824010007e038814008202f0148080026011), (67,0x1a00c9058826412008003f01c40a00410148080026011), (171,0x1f00c906002c413209004001c40a00410148080026011), (173,0xc9058826412008003881b80a00410148080026011), (181,0x5c41f20f006482c413209004001c40a00410148080026011), (186,0x17107c83a01920b104c82000f007102080a4040013), (209,0x1a20c9058826410007102080a4040013), (295,0x8003841bc0d80678324140060), (316,0x8003fc1c20d80678324140060), (361,0x10007f83841b00c9050018009c013), (411,0x14007e03000f204101c00c0040013), (413,0x2e20c00540240100079038814008203001780a4040011), (532,0x6002d010004101800a4040013), (533,0xbe03e41ea0e906482f81700b5057826410007d03600f006c013), (534,0xf9078032416209904802000e206c03401400820300148080026011), (537,0x64830416209903881bc082013), (601,0xa0030010004101b80c004000d), (606,0x13405a0104052013), (612,0x2e20ff07c83a01c20d805c02c410007802080a4040013), (622,0x1fe0f906482c413209004001e40e205002080a4040013), (628,0x28010107c83840f204101c00c0040013), (630,0x2ac10107c83dc1d00d806803241800bc04c82000ec05e01a00a4040013), (637,0xa003e41e00c906002e016a0b104c824010007903881a00a00410148080026011), (645,0xf907883a01b00b805b81f80f0013), (671,0x1fe0f9064830016209904001e40e205002080a4040013), (781,0x8003fc1ec0f007303901bc0c206002f81620a8051027813809204802280fc030), (789,0x7f83841920b104c81c40da013), (845,0x10007e83e81e80ec07082f016e0b5059827812408a), (912,0xf907603981c80e106c030016a09903e01e00e2013), (915,0xfd070837416e0b5059827812408a)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86d006c81fcc0f2e07770017805bc007a0271048380a2c0616060b03af81ad40cc60939053f823cc0eae02cb02ce80ee40c1b085905bc4182e0ed6073f039b81d3410da07ef03f980a7c14fe0757050681f0c14d60a1703a8817de02360c0a821ec1d6c06e6000b03b080f340e9e006b03ac81dac0e7e073703a6821b40fde07f3051f81f0c0bb6002f0024810f20bb7075302d1813f40aa7060d0293c12d41a99043d839b81d340e7e076b03f981fbc079a074f0436828fc0f86075b01b98002c0ec2006b03ac8159400ca077f03a281e340f0a078f03a3803640fe20797029081d940ee207730017805bc007a0271048382834050a028b01858359c0f9207cf03ab81d441cd20a7f0163818440c0e06410056810f400aa08c1038f82c7402860149018b8274a098b06f5025481bda079b006503bf81d140f02078d03c581e3c0e8e00d903cb8197c0eb60373006d81ce40006095b00bd809ec04fe0285014380c2c004600270684832a404b6003d03ac81d0c0ec207f903fb8040410860dcf00538015c122e075300098220c0c0e060b026281cec0eaa03cd021d413160eb607f103fa81e5c0e9a073f00ee80bcc05f206b9044780a7c1d7e0cce821dc1d140fde07f103a681cfc075603e185a0810ea079b073903ad80dcc0f2e095b013d805ec004e0753000980c2c05160289014181fbc0fe6074d039b81dac0e7e046b01da82fa405e6075702a9807740eaa0b4101e6821b411c60a4081e6c1d640eae059d03a981ce40f2e075b00bd8008c009207ef03fa81d340e7e05f701f080f3402460a11029c81a74127a092302938176a024707c70091813120e3f07f103fa824ac0ebd03e1839c81e5c0046003d002481fbc0fe6074d039b81dac0e7e03e101de81f0c1c760a8303a881a8612ea014a832fc1d1c0ffa0803040481d0c0e720ef90654401960f16078503a3803640f2e024701258093400ca075b03a78201c0ffa0743065480384017a01110510802440202075901af80de40a260af3044d400760e8e00d903b581cfc0e6e074d043681fcc0f2e001d0123814f40eb60761040381ff410060dad00718096c0e8600bb005e80444127e004f0080801dc0b030787000c829d2003b0747006c81e5c01b6001d040d81ce40ec2025b0142802fc022204bd018d81d6c1e06000a818dc1d1c0f2e031a829ec1d1c01b207f303cb8091c049a075b03fe81af40a260dad03a182a3c11360ca900708013c0ea60605005e8300a003b0747006c81e5c003a031b83fe8200c1075001d806c8036c0e72081b03a381e5c0eb6001d03fb81d0c127e0ca9002780a140176053d003c400760eb600d9006d81ce410360581025e81d1c0aca076b039f81cdc0e9a086d03cb810bc0cbe02710153809fc050a028701488241c00ea0071012d801540006068100ab800740635068183a381d340eea0771039b81dac0e7e046b052a82a4c185a07c303aa81d5c038a02c700d5806b41d4e012b03a940c6e0f2e075b013880c2c0aca0dbf03fa814840eca073703b580a8c0d6a091d03a880c6c164207550331829fc11e60757016581674124603b905bc819960b1a08588331c1ad40fe207f5039b81dac03220cb9075880bcc0b1a092b01638216407720756818dc09c40516028703ce80404139200a7047980c6c163a031f83da805220547075b013880ccc0516028702b2814840eca075f03ce80404139200a7047980a7c05460b1d03aa81ecc0f6a03ab06b380c7c0ea2058500a5814c609520530832fc03641b7e079700bc814140ea206b900ea8058c06520f2482c0c03641b7e076b039f81cdc0e9a086d03cb80a0c014600bf065481d0c0fee07fd06ad81d6c048e0071013881414003e06b900b140ebe0aca0dbf04a8803640f2e0745025e81dfc050600a3005f8043c033604b901d7832a40e8607f903fb81ff40eb603730123818ac17fa0071029ec007c04e104b983a281e6c0ede058102c1816140ea2075f03df80da405420aa281d7c15941b7e095103aa80ebc0b1e020703af40ebe0e8a07550154815941b7e095103b581cfc0e6e074d043681dd40ede0d5f00c48078403ba01c5050281d5c0fc6059d050981964077e053d01d781744083e0463029c82044095a06bd025c814940996081f068d817ea0c4f062b02b2836fc048e076b039f81cdc0e9a086d03f781fcc0f2e0805040480ffc0a2a074906ce8254401b60627030d809c404ee07c300af828fc0ea6075502d1817440d72059500b181d7c0042079d010380a7c19b6091f00f080cac163604bc8313c20140e92076b039f81cdc0e9a086d01ff8367401b6051502b2836fc12a2077503b780a0c051e030b025e811641ae6062703e180eec07ca03a701d581d5403c2065f017881ca40319065f86df81fbc0fe2073703b580aac053e02a9021f81d7c086206b506414189e0ed6073f039b81d3410da07ef03f981dd40ede0a3f0526812b414d6075503a88081403c2018e8017c1e5c0852006b03ac818ac048e00d900d1815940ed6073f039b81d3410da0627040481fec100203ff006d81d0c12a20459012e835cc04ee02870147830f416ee00070017800040ebe06b502c78160c1c7a0ca303e14189e0e72016f026e8055a0c37079704048323a02c7006b03ac818ac048e00d900d1815940ed6073f039b81d3410da07f303cb8186c0e720c21040481fec07fe00db021481d0c1aba0b1b031381d4c04ba0163013b81d44050e0b7700ea4189e0eb2056501ff825440ed6073f039b81d3410da07ef03f98168c070205d103e181654147e0a6b03af81d540ea2079d014f8082403c20cda830dc091c0346006b03ac815940f2e017900b781d440ea60be500ea8168c0eaa029f01a181004093a05d081a1c03640e9a073703b581cfc08520b7705c880c1c0f860a7f017a81d5c1a6a0a308137c03640346006b03ac815940f2e074d039b81dac0e7e06b9029f8057c04de075302d18259c0ba203ef01ff80fe40e72017900bd81d4412da0d110210817ac0bc2066506e780d0c0c35) (ReplayFast.packedGroup 3 0x21ec07140f9e02f3059e80c2c060a016f013b832a41cd2060f03a940f5600d6075902b281dac0e7e073703a6821b40e72074503f781fc407560eb301da8055a0773075b03cb81fe40866074301ea809da076b0049001e80f6202af0373000581d8402ae073880b1c1d6c06e6073901e681d3c00ca077f03a281e340f1e0747006c81e5c083e0497023580ed4085e0341000581d84087a075501dc83aa402af016300ab40ee60eb60373000581d8400d6075902b281dac0e7e073703a6821b40fde07f301dc81d4c0bb605a3027e81f0c0ba20a6b050b81ad40ea2011b03af805e412f903b983ad80dcc00160761003581d640aca076b039f81cdc0e9a))
def a6 : List (Nat × Nat) := [(14,0xe106482d81620a004c82000f206c02080a4048013), (23,0xff064830016209904001e40e204f02080a4040013), (50,0x5b02c40f206902080a404a013), (145,0x7303381900c7061022409e049), (171,0x7c03241800b104c82400f207102080a4040013), (177,0x3c01720b6058826412007902080a404a013), (311,0x1fe0f9064830016209904001e40e206f02080a4040013), (337,0x7e03e01e00e1064830016a09904b82000f206c03401980a004802080e006e030013809002600c), (397,0xf105b02c40d004101c00a4048013), (399,0x14c06601b00d605c028013405600c), (417,0x7c037819a0c9060026410007d03c81d00d004101800a4040013), (471,0xff07083401920b4058828013207902080a4026011), (474,0x6c02e01320940440104042011), (476,0xf0064830416c0b104c82000d806802080e0052013), (486,0x5b02c40f204902080a404a013), (490,0xd506483001700b104c82400f207102080d0052013), (496,0x3a81cc0d506102f01700b50520288128034), (541,0x7503981aa0b80588264068013), (542,0x7f83e01e00c905b026412e08e044021c10007903b01c40d806802b815408203801800a4026011), (604,0xe106e835416807902080e0048013), (610,0x7141aa0c9), (659,0x7703781a00cf06482bc10e04e), (664,0x7a03701b00d506482500a8045), (670,0x7f83841920b605882801100790348104052013), (681,0x7f83781a00cf06482bc10e04e), (704,0x4b815c04101e80dc06002f0148084022009), (749,0x3fc1c20c9057821c09c013), (763,0x14c06603140fa07102a814009a00c), (774,0x4001fe0fd07b037815e09e04e024811407e), (781,0xb803fc1c20c9058824410e08003881b00d0013), (787,0x3fc1c20c9058826412208003c81c4052013), (815,0xf105b02c40d004902080e0052013), (818,0x7f83f41f60e106e827812408a), (832,0x1560a004d82500ff07c83841b00c005b02d41500a004c82201000790340104030013), (848,0x14c0a404401980c804801b00d005002781340920440180044018008), (911,0x1f40f407082c40f8013)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91d02c581d5c0eaa075f067481ece0f3a029f066f41cb60eb6024701b981ce401b20003024b801c404fe007b06928055a092f017b03c781e34112500f780178126c092e075b012380dcc0e720019006c81fbc0fe6074d039b81dac0e7e0047001e81d6401ee086d03d9830c41632056503b081f0c0eae00a9051f80afc0e8a04bd03aa80aa4060600f980e280be201ef0739002381d64005e00f703fc81d0c0936049d03ff81d6c048e00d903f781fc40f2e077503b781d3c0006017b06768055c04fe0281014480a3c1576007103c2803e416160567075981d4c167e0755039680774026a018d008981cbe056a029f06964055e0eb6017b01b981bd419f500f983ad8091c005e07ff039c81d3c19da017b00018011c0eb200f7007c81fe40e86049b024e80dcc003200d903cb81e3c0f0a078d03bf8256c04f6027f014080c2c06660027042182c2c0106075300ab81d841e1e0b3f010481d5403ba097706ca80aac1d7d020981d58160c0b0a0be7053e81d7a02af0333018580a2c0e9e075900ab815640ad6054d039781d5202af075903fa82cfc1192075100ab81d7c1642058f075e4055e12ee020903aa829f4011303ab05f3400be0eb6024701b981ce401b2079703b781dc4005e073b001e80004006e027d003e8042401fa00fb03c981e2c15220277003c81fdc1c11002f83ad8091c06e60739006c81e5c0e9a073703b581cfc011207c900ab81f2c0fce002f03a1810bc185e042103a9825b40ea204fb80bc824da005f008903ad81ce40f92015703cb80dcc0852076b039f81cdc0e9a086d000c800bc0ec204fb040bc05e402de0751069581d4a09f707e7000c81e5c0eb60373039c802240f920429022c8055c048e00d903a681cdc0ed6073f027d8056c04e2010f03f5c151c0f5607c283f3c02240eb6073903e48055c0f2e03730214801ac0eb200d90143805ac16ee0f0083f2c1d6c06e60429012380364187a0071008581f8616ee0f0483e5c000c123107c983ad801ac0eb2056503b581cfc0e6e074d04368091c06e60019006c80124007a00a903a2812f4060607b303b08002c08c60a9b050981d540eae02a903e3c07140f6b02bf017c41ece0032076b039f81cdc0e9a086d03ad801ac0eb205650054812f405060049012380dcc0f2e062b01d781cce0a2e02708054c11641dc90089804481d6c048e0373039c8006401b2079703a681cdc0ed6073f03a78000c02f60919002381d640152056702318107c119a07f7077281d0c0e8a04bd03cd80a0c0146010f008082b240e630081003c4107e0eb6017b00018091c06e600d90038833b404fe010b04bc83c120153004703ac800f40092075b03a7805ec0006024701b98006401b2079703a681cdc0ed6073f000581d84015208cd03fb8107c0e8606f50141812f41b5e0ee5061681d540ad6072f834e81d5a0deb075903ad805ec06e60be304bc830bc0839069d83ac81d3c0512030b009a8212c12ee0113020ec1d4c0ebe026f855481d420153075b01b98002c0ec2075900018091c01b207970038833b404fe02ff019482f8c0ebe0751035a8161c12460cf30783402260eb6024701b981ce4003200d903cb81d340e6e076b039f81e3c0f16077f03a2811640112086d003581d640aca0ee500ab803ec050e0271013b805e404de075103b08022e1722054703e1402260032077f03a2811640f1a078b03c781d6c048e0373039c803640fe2079703a681cdc0ed6073f03a78000c02f6095b048c809ec04fe0287014480c2c00920047001e8009c0202075900548022c01120011021782334083a0ee50616836bc0ace056b03ab81d5415ca0137009380aac122608b08054c006418de074f03a28091c06e600d903f781fc40e8607f70421810540152053d000583acc0eaa01dd009a8044c0ea20d87014f80be40caa02bf02c0c32c4077e0756829ec02a40e86041503a7811640e7a077903b481dec0ec20b01048b81eb40ea60b83042580c6e0eaa0757000ec0eac16650019806c80064100a080903fd820040eb6074301b98091c06810019800c81d1c01b20797039c80074100e07fd040180c6c0e8602470125809341952004f03a7802ec016e00770002800040e7604dd01b480d7c06ee076103ac807540a26053d03a882a3c1d520e12826ec1d0c19520111005e81d1c01c2093f02c080402003b0739000c803640f2e076f03b881d6c06e60247040d800740e76003d0000824fc006e0743003e81fdc00e1001d806c800640eb60247040d80dcc0e72074703cb813740e9e001d07548055c127e0743001781d840cc7025b029fc044416c5002f83cb80dcc0852006b03ac81d340e6e076b039f814fc005e017902ed8183e0ea2060b85c881f0a003b006b03ac8036400320247040d80dcc003a07bd03dd818ac0ea2075f03b0830ec001504dd806c800640eb60247040d80dcc0e72074703cb8000c12320049002380f340fee074306548013c07ab00bb003c40f360eb2075b00bd8000c048e037303a38036419da0bc1013f802ec021602ff04bc82f8c04b6075f078281d440ec20163835a82fa40b0e0065849181d5a003300d9003280064101200db01b981d6a0033006503c581e140e8e00d903cb81dbc0ee20739000c81d6c02c60373039d800f400020037005c8042419520efb0755400660e8e0797040381ff410060743065480384009e00bb005e8044410860a75000c8040a02c7076b039f80f340e9e073703a6821b400ca078b03c7803640f2e075b01b9801ac0eb2056501dc8058c087a076101ea83aa401f6026f04a6410f60e8e02c1007183b1207ab0163006c81e3c00ca03cd03a781d6c06e603b9003581d640aca076b039f81cdc0e9a086d039c81dfc0e8a0797035c8141404e204dd013f80a14050e0291001e832a41c22068080b1c1dfc079a074f03ad8058c01b2078f003280dcc077203d503aa801ac0eb2056503b581cfc0e6e074d043681ce40e8a074703cb8002c02ae07610024800f4076a0c2d01ed80ea40eae0b6103e180b1c0879) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x743006c8003c004e007b004a8210c14ea005302c0411160e720049001e81d3c10060ced03f381164008e075903fe81d0c100e07ef03f881e5c0ab203ab053c81f2407be04490222816040ea507e7822c80774039e031a83e4c1af41131058183c681e2c0e9e073900078009c05f60107009d80bcc0202084b032d831bc0b01010581df832c201ef078d03c5809ec04fe028700138210c00fe01008017c1ce401b2079703b781dc40eb603730123800bc0ff207ff03a1803dc0e76003d0000800dc04fa007d0084801c41522084303c783484020900f7801781fe40e86049b024e81ffc0eb60373039c81e5c01ee072d03a7801ac086601a303ac8056c0aca017900b7817440b9e075103a98166c17ca) (ReplayFast.packedGroup 0 0x9583c681e140e9e024b039c833b40006))))
def a7 : List (Nat × Nat) := [(12,0x16c0b103c8104052013), (14,0x6b83541700b705a8280132018), (23,0x3c016209003c8104052013), (50,0x10007f83841b80a004c81800ac013), (68,0x3d01aa0b705a82c4132034), (69,0xcd064830816e0b5051026412408a03f81c40de013), (74,0x3fc1f00c806002dc15c0a804c824010007902c014009e04101800a404a013), (84,0xd805b82d41320880208084026011), (123,0x5c41800a804802000d005002080e006002f0148094022008), (124,0x17804001e40ec074034015c0aa038), (130,0x7b035c17c0b705a8298132036), (171,0xb803c0140079034018009204101800bc026011), (177,0xbc03fc1fa0f8070833414009904001e40d006002480e006e013), (260,0x2f80e106e835416e0b5058826410007903600f0068013), (311,0x7f83f41c20cf0500180098013), (397,0xb805b82d414009902b0150030013), (486,0x3c01800b6054028013207903001240820300148090026011), (490,0x9b81a00700300148098048008), (526,0x7f838414007c0300138098013), (527,0x7c83c01800a803c81240820300148090026011), (542,0x1f20d806002d813208804001fc0f204101e00c0052013), (546,0x7f83e01e20d506402dc16209904802000f206802801040700340128084026008), (587,0xf004802000e20490148094040011), (622,0x30016c0ae0400104070030014804c022009), (637,0xb803c01000710340134060011), (670,0x2900c805f02dc16a0a004c81f80f206802800fc05c02700c004c01e008), (671,0x9b830010007f02080dc052020), (773,0xcd064830816a0a204c8248114086), (775,0x1920c205a82881320920450218098013), (817,0x30016c08003f81e408203801b80a4040013), (846,0xb883fc1f00c805002000f206803001600ae05502800e0026008), (890,0x17007f83c0140079034018009204101800bc026011), (918,0x7802a014009003c812408203001780a4040013), (919,0x7c838416a07903a8154098013), (920,0x25006f03400fc07003001780a4048008), (921,0x2e00f0070834419208003881b00d0030), (985,0x3f01a808003e81e40e205c02c0154082013), (986,0x17804001fc0f207403401600ae038), (995,0x17804001fc0f2074034015c0aa038), (996,0x3fc1e20e106c033c140060), (997,0x78030012008003881a009204101c00a4040011), (1008,0x5c02800f9078030016a08003c81a00820380180080026011), (1010,0xf9078030015007902080c0052024010004c022008), (1011,0xb705a828013207902c8124030013), (1013,0x2680c906102dc14409904902280fe07103781b4070013), (1035,0x1920c205b82d415e0a204c82481140880388144026011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa310263c21d407b901cf83b581cfc0e6e074d009f821b4012a002f03fe81d0c100e0739000c803640f2e077503b88131c048e024d00e781d6406ee0e390214811641ae60b1902b88157c0eae075504a981d7c0a32076100738084c057e08f900dd806b20a330759039c824f40d66051900b68226c12bb060303a94254e1b16019f06d0424f60eb2073905cc81d7c0d6603af03a9813fe09fe095c81d7c0ddc175e0939011982402039f076b039f81cdc0e9a013f0436800bc0e720019028981594127a035f03b080ebc039e094b822c835ca127b013f02b2800bc0a2604c701268092c0ed6073f039b81d3410da009503fe81d0c100e0739000c803640f2e0429022c835cc039e07610073823e40212091986bb821e603c201d30302c1d541a6e075680e7c1ce4000204c70126804fc0496076b039f81cdc0e9a086d00178144c0aca04cd06df8091c012a07fd03a181af40f9201cf02e88226c0ea6059d02d581814001e0757055f8058602c208788263c1dac0e7e073703a6804fc10da0095001781ff40e860807000c803640fde0797048c81d6400d60377071c810a408b20d73058c815b40ae2055f03ab81d541b2e0ce303af8290c098e0a5b03b04131e0ebe0759039c81fcc0fea074d039f81acc05fa0177028c805b40ea2075303018226c098e0b85050340bf60ebe06b303ac80ddc0ffa0743040381ce40fda07f103fa81e5c0e9a073f017e81e4412720753027f8180c113605e902ef8281c144a07a502fe81a6409aa02ab051981d4212730baf049bc003c1257022d001242466027e002f039c800640fda07f1039b81dac1b7e051302b28246406d2035f01bc81d7c0ec205d102e7815f40b1a03af02d4c16a412360caf0491c216416cd0919809f815940ed6073f039b81d3410da0095001781ff40e860803040381ce4003200d903cb810a408b20d7301538073c0ec200e7047c804241aee01e100e9824360eaa075701d58174e077e03e480e7c04fc0aca002f0289836fc012a0807039c803640f2e06bd03e4817440ea6059d00b281d5c0ea20ce900ea835dc02120b76809fc0254005e0803039c800640fe207f503a681cdc0ed6073f03a78092c19860ced03ac8073c06d2035f01bc81d7c0ec2013f01f780fe413ea0859051c81a5c0b7a057d065781a9a027f074f00178200c0e72024b06768073c06f20095066181d6406d207f503af82c840eaa01dd01af81d8400320459000181ff40e8600d903f981e5c10de0d45017f8174c00e2007b009f82d64026a0751008b823ce0a1a0c4880e7c00640e9e002f040181ce404960ced022c8025419860759000181ff40e860807006c81fbc0fe607f103fa81e5c0eea076f039b81dac17c20c4100b4805ec02e6051b03a981d44121201cf01f380fbc07f207dd0218829e4087e075501558077411e607610073823e4033e018d00c58162c197d08f385478168c0cd20827050d82dc411c7082303224073e0e72000303cb800bc100600d9012580254100e0be100b981d4402d2075306208330c0eb20ced03fe81d0c0032052103b2822ac0ec200e7047c8042c06a20307008380cbc15220071042181e3c0f1a005100148020c1162099303ab8073c057e02f3017c80d341b0e08c3818782c721163020902c38162c0eaa091f03af422ae02d2075303ac821bc0f92075f02ac8159c16ee0755044cc0c1c12ed0095801781ff40e860807039c8006401b2079703a681cdc0ed6073f00248011c0eb2009504368144c0aca00a903a2812f4075e079b008781d84110f035f0438c039c02010095839c8011c0eb2003d0024800bc0ffa074304018006401b207f503cb81d3c049600030676811640fce009501b480d7c06f2075f03b082c840eaa02ff04378174c00e2013f009a8212c0226026e8437c1d6402d201730137c09bc0ea505d383c681e3c0e9e0759039c820c40ea6050302d182aa40ba6075102c7821161d4609708418c003c1096013b809d8009a05ff0757032c820c2012b0019039c80124007a074f0125800bc10060ced03f3811640006004703ac81ff40e860807006c81fbc0fe207f503cb81dd40ede009500388028c0176010b009f8065c05fe0845017980be40ace06c906bc80ad41dee0eb303aa80a7c1972085f83af8361c10a3058f076d421160e9e0739002381d64007a004903a181d340e6e076b039f820ec0ec200e7015f80b0c0202075705ce81534077e075302cd82c5a1077074f002381d64007a0049032d820c4057e048b041ac1d4c1067016904254122e0eb206bd039b81dac15fa050302d1803a40916048302e980404109a0cc68418c1d340e6e076b039f81d5c0b3a081f82a681126077e0b16804ac00640e720049001e81d3c0496002f0401833b40fce0003002381d640ffa07430403803640fde07f103cb81e3c0f16078d03bf802540ace06c9075981d5408920761007380404020e01410197820c402e6051b03a88207c0b9d083183a781ce40fe607f503cb8009c026a000f00898045c0ea60751045b8207e0b0e0d870277c162c123d0449839c8011c0eb2056703a78092c19da045900018012401b2064d03e481d4c001e01690013801ec020e013b0421832640202084b0029831bc14ce0756804ac1e2c003207390024800f40e9e024b00178200c19da07e7022c8000c008e075903fe81d0c100e00d903cb81d340e6e076b039f802540ec200e700808042c060e084301798014c009e02bf016181d5c0a9a03bf058b8167c1495009583c581e3c003207390024800f40e9e024b00178200c19da07e7002381d640d7a009500b4805cc0a36075303a88168c1552098302c582b740ebe0cdb0222c0a7c0ea9009583bf81e340f160019039c80124007a074f0125800bc10060ced03f38000c008e075903fe81d0c100e00d903cb811140eaa009503a98140c0c0605a303e4815340eae04ef0080831bc01ce0449057e8210c0cb60581817f80bca09df010700a08009c170600110093813ba08930c6f003f82bf4004e065b017dc0bec05e5) (ReplayFast.packedGroup 3 0x603835980714064208410001805a417c10321835e836fc0ffa0743040381ce40fda07f103cb81cdc0ed6075303018168c11b605d9040981f74195e0431042b81a0c0d1e075f03ce82ddc053e0207019780c8210830755035e8144c0ffa0743040381ce40fe207f503cb81dd40ede073703b5820440ebe01d504fa821640ea202ab034b80814108e019300c6420460eaa076b039f81cdc0e9a086d039c81dd40ede0b77014f80c1c020e019f01788211c03160b03025281d420a83074d039b81dac0e7e056505ed811640d7a051306df821b40eea059d032c80efc0bb203dd01d481f0c09760ba502a08186410220caf0292821040d5d06b3822c815940ed6073f039b81d3410da075702ce81964077e))
def a8 : List (Nat × Nat) := [(74,0x58826412007902080a4042013), (157,0xa482400a00300088038018008), (159,0x6402c413209003c8104052013), (176,0x111077831c0dc05e02b814009e00e), (231,0x58828013209003c8104052013), (311,0x7f83f41c20a00300138098013), (381,0x8883e010007903b01a00b0038), (382,0x3fc1f00f207883801920b104801f00f2070034015c0aa05002080e0040013), (383,0xff07082e016e0a004c8158030013), (400,0x3fc1e20e106c034016e0b5058827813809004001e40aa04e02080e0040013), (471,0x1c00c004801e40c2057028013c08203801800bc040011), (546,0xd403e81e40ea013), (548,0x1ec0de06c035c1840b805b828814009904902280ac018), (581,0xa003fc1ec0f1067830016e0a004001f80c004101c00c005e013), (611,0x6c03081700b5051026412c092045022010c018), (631,0x2f80fc070837419a07d03c81b00aa041), (639,0x4001fe0f1074033c192070), (652,0x3fc1fa0f107403801920c004801e40e005802b815408203801800bc040013), (672,0xff07883841ae0c905b82d416209c04c8120030013), (704,0x9483e010007903b01a00b0038), (724,0xff07e83841be0da05e02dc16a0aa04e0248114013), (745,0x6c035c1700b70500264128088), (769,0x7f83c41c20d806a03401920c005b82d41620a804f027013209004001e40d005502080e00600290100060026011), (770,0x7403841a008802b0150090013), (857,0xff070832416e0b504c8158030013), (1032,0x7883501a00c9060026412008003e81e40d0058027812008203801800bc040013), (1039,0x1ec0e106f035c1840b805b828814009904902280ac018), (1048,0xc804801e40d0057028013c0920300178044018008), (1049,0x14806401e40d00570278124022008), (1050,0x2900ce06401e40d0057024804c022008), (1053,0x1480a003fc1e20c806002e016e09904001e40ee06802080e006002f010804c022008), (1058,0x6603200d806802e015c0aa0500268124022008), (1064,0xaa03f41c20dd06a03300b00550290124028013), (1071,0x15407c83841ba0d405a81f00b00550290124028013), (1079,0x7f83f41400600288124026011), (1080,0x14006002000fe04101e00e006002f), (1084,0xe8070834011007902c8120032013), (1091,0x14006001fc0f204101e00e006002f), (1100,0x14107c02000fa0790340154092038), (1109,0xff078830014009904001e40d006002881240820380180080026011), (1112,0x5f01c20dd06682dc16a0b104c82000f206c02080f0068013), (1121,0x1c0c0fe07d03d81e40ea066), (1137,0x3f01f00f507383901a8074), (1145,0x3f41e20e1066831011804c), (1158,0x1b00b805b82d414009904401580a8013), (1164,0x11807403841a008803c81200820290100064026011), (1169,0x7f83f417c0bc05d82dc16a0aa04f027012408a), (1173,0xb082400a0030010004401c00c), (1179,0x161048014009e030017808002200c), (1180,0xe004802000f206102b814009e030017808002200c), (1189,0x6c02dc16a0a004c8220030013), (1193,0x1a80c003e81e40c205801c00c0026011), (1198,0xff07883bc09c013)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ab05ca81584076e03bb000581f0c0ec208bf052681d440a52052d064b8263c17ce030b06d58391a0043074f03b5800bc0e7e073703a6821cc1012075b012380dcc100a0019006c81fcc0f2e077503b780ffc026204590106836bc185a002106b981f9c0eaa075702b38002c0ec2024b009781d7c0d6a0227053f80c2c06120be300c581d4405fb01170137c143c1891024b8017820141012075b01b98002c0ec20dbf012382004003200d903cb830fc0496051d00bd805c402ce0307078481072041b074f0098800bc07fe076b039f81cdc0e9a0873040481d6c048e037304008006401b207970003807c4041a075501378159c07ae024b008580c1c157608eb0173c0aac17cd026f801780ffc1b7e080903ad8091c06e607fb03a18201401b2026f03b08039c00160259077780e0a04df075500f88001c0262002f01ff820240eb6024701b982004003200d903f881fd40f2e026f012580a1c02160307019782f8c15760a910038823ac12ee075103c780aac0ebe08b10507409be03e203ff06df820240eb6037303f881fd40f2e06b90777809bc0ebe0b9b03188073a04df075501ff836fc0f3a072b014f8336c0e52020304a88143c0ea1020d822c81d3c0eb607ef03f981e5c0e9a0767039b81dac0e7e055901d580f94077e03bb03ab81f0c117e0a8303a882f8c02e2016d8144823720263002f040481d6c048e037303fd81d0c10020805006c81e5c0a42076503b781d14097a079b03bf80a0c0146010f003a82f8c157601010028802040ea20e27056481edc1de201310026c051414110021801780ffc1b7e074f03b581cfc0e6e074d0439820240eb6024701b981fec0e860805000c803640f2e077903bb811641ae607e706d7830b40ace075503ab8002c0ec2002100268083404de0977009780c1c02d9026f83aa836fc0eb6037303cb81dd40efa077703b781d7c0d6a0227053f80c2c06120be300c68163c0415012f83aa81d6c0eea076f04bb80a7c0f76030904bf804bc0315024b8017820141012075b01b98002c0ec20dbf01238200401b2079700b681d7c0d6a022706ca805c402ce026e8113c1d7c0eb607f103fa81e5c1d620cb900e7c3afc1a46017103a8405b6005e080903ad8091c06e607fb03a182004100a00d903cb81e74053e032903dd8040415ca016580408210a0043074f03ad8091c06e600d900108000c012b069d00ab400be01b207f503cb81dd40ede0771039c800bc100e07fd040181d0c012a073b001e800041c720dfb001b81d6406d20379001d801f40142010900ca81d7c097a0b2103aa80784027e024b017381d3c031a018b02898047c0b1e0cd2809fc2a4400e20843008181e3417dd0095801781ff40e860803040381ce4003200d903cb81d340eea0771039b81dac0e7e0095009f8073c02ca075901bb838e41986042905f581d5402da01d903b08254c01ce08f9011980c1c0376024d051a8084c057e07510113806b40a120b2900fe817c40c3a0cf306784093608b2076b039f81cdc0e9a086d03ba81d5c0a9e03bf01ee81f7c0752040903e181f6c0fd204bb04cc405b60e6e076b039f81e5c005e0807004a805940eb203770214804fc0e9a0019071c82fac0eaa045900358073c0ffa0743039c80364056a01cb04a9805b40ebe024d028c405b60eb201cb01bb81ff40e860807039c81fbc0fda07f503cb81d340e7e075504a981d7c0a3205e902f88177c0c320ce305128290c05fa0a0700bb805b40f4a05fd03a8813540ea502b5822c81dac0e7e073703a6821b40eae054f032c80efc07ba07df01d4810240f8607e90518405960ed6073f039b81d34027e086d004a800bc0ffa0743040381ce4003200d903cb8144c02ca076101af8039c085208f90084806ec056a024b0126824640aca076b039f81cdc0e9a086d026681dd40ee20bdb03aa80bd40eae01c5015f806ac025304b7009481d4a05eb045902b281dac0e7e073703a6821b4077e0ba5026340ad601b2002f04038025402ca076101af81ff40e8600e7047c80c1c02160109000c81e5c0852045900e780fbc027e0803039c81fbc0fe202b5000080f2c1aee0d1704218078403a60e1b00298013c0eaa0757052583acc0c820d35017a40ad60032045903b080d7c0aca00d903f781fc40fea074d039b81dac0e7e0bdb03aa8120c038a02bf017980be40d9202b50154832e4053e043f039381d7a0907074d039b81dac0e7e0565000c82f6c0eaa045903b080d7c10da00d903ab80efc07ba03a903e1812ec09060191017980be40d9205f1032980ad40cf5019180ee80644180a02f48241c00640eae03bf022c81ff40e86076100738201c01b207ef03f881e5c0e9a077503b580b0405860a4b029c814ec1cba0597029281dfc107a092c80b2c073c07f203ef009f800bc003200d903f681fc40fea073703b581af402ca036901af81d7c03aa09f7042c81d440eaa06970102816f4109a0483042b81aa40862065902a0c357c064301c503ab40596005e06bd00e780fe4027e0565028981dac0e7e073703a6821b4012a07fd03a18201c0e720019006c81e5c0852016501238092c049a04cd02658226c151e060103a98003c0a82000101e5815e40eae087f00e9804a40fa60d770190804241202002882bcc1dac0e7e073703a6821b40aca04cb06df81ce40eea076f02ce82ce414c20b2902ec81d540f86075100f0812b4040a0d6b05c4415060ea6056503fe81d0c100e073903cb81d340eea076f039b81dac0e7e0bdb0359815040eaa01c5009482a84077607d301908211c0ea201d5025282ddc053e03d380cf8062a0643077503b88041c036600fd00d5831bc01c2065b0658405960032079700178201c012a0429022c81af4039e03f901f7804fc0aca051306df8200c0e7200d903f781fc40e6e076b030180004054e03d30620811040862091b03ee817640af2057b03aa81d4402ca03208301c1e5c005e0807004a810a4039e03f901f7804fc0aca0513040181ce4003200d903a681cdc0ed6073f05ed8180c0ea9) (ReplayFast.packedGroup 2 0xd730660807940eb607ef03f881fd41586057701d480e9c0f860e6f018580bc4055202ab021f8283c0862057f0593832bc06bf05af050c40ca60eb60c970147836c2049701e506c480836051e0da08098c006408b2002f0402800840eb20e3903b581cfc0e6e074d043980364067e0d7303a7807941012075b012380dcc0fde07f303fa81e5c0ece))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7570341837dc0b2607dd065780edc07c603a903e1839bc14320293010a808aa06d30797040481d3c0eb2032903a88092c0eaa04590402838e40ed6073f039b81d3410e6) (ReplayFast.packedGroup 0 0x8561582))))
def a9 : List (Nat × Nat) := [(16,0x70832016209903c8104052013), (23,0x16209003c8104052013), (38,0xe060f805a02000f206a03401980b003c01c00d4048014), (74,0xff07c03c01900a004001e40d006002c015c0aa0500248104070030017804c022008), (148,0xc9063815c08e013), (151,0xf8078035010007d03c81a00b004901c00c0026009), (152,0xd506402d416209903c8104052013), (159,0x50025011006002a012006802080e006002f0148080022008), (178,0x12805401bc0d003f01c00bc052008), (182,0xb883200d00570280124088008), (200,0x17807883841920c604402000f207603401640aa038), (231,0x2000f407803841ba0b504001f00e206802c0124060013), (262,0x5c41a807d03c81840b0013), (266,0x8003fc1fa0fb07a03b01c00dd06b03341840bc05c02dc16a0a20500264124091045022010007c03881a00c20580280060026010), (275,0x2000f007082d416208003e01e40ea06802c0154092013), (293,0xd405882440fa0790340184092013), (294,0xe006a03241800b705a828413209002b0080030013), (311,0x3f41c20cd062024411804c), (346,0xff07003241800b705a828413209002b0080030013), (371,0x5b82d416209403c81d40aa034), (378,0x3a01c20d7068032416e0b504c8120030013), (382,0xfd070833412208c02a8130092045), (400,0xd603c81640aa013), (404,0xf006a02000d00610268124060013), (431,0x7f835c17c0a004f8264122087), (436,0x1fe0fd07c03801a80c805b82d41620a004c824410007903400e0026010), (489,0xa083500e805802a8148088014), (672,0x6b035016807902e0154070013)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f903a1820140e72074f000181d6c02f6002f03ac80dc40032045700f28091c0eea077101d582ccc0eae02c301f1c1d8407af0259010980afc159203cb8148806b20587000b03a481e5c100e07ff03fc81d0c100a073903a78000c0eb6017b001781d6406e20019022b80794048e07ef03f882c94166a06bb03af826141b29002f800581d24100e075b040281ce40e9e017b00018091c0ff2074303ff81fd40f2e076f03b8800bc06ce06d101ae81d7c0ec20b2103aa807740586073b006f8351400660041003e82ea414e608428161c1d2408020465001582c4c0e8e047f0066807c6009e0c5b0627400be00160749040381d6c100a073903a7805ec0006024703ff81e5c0ede0771001781cec01be01f10019809f400fa00d984fe809c2005f0797000581d24100e07ff03fc81d0c100a073903a78000c0eb6017b000c8091c0fe607f5001581d8404b20ac9013d809fc0512028f0185823b4005e00df00f8801c4026a078d00138003c0ea600d90104c1fbc0fe203ab075982f9c01df06410178400be00160749040281ce40e9e0003040381d6c048e07ff03cb805ec0ff20743000c800ac0ec202590564809fc11da0357018580a3c051204650200836fc0fe607f503f3804d4005e00cd010481d540226011703a880b0c0ace06cd06c380b94162603830077822dc0baa0347010f81d4a0587074f03a48201c0eb60805039c805ec080207e703fc81d0c00560761012c82b240512013503aa8044c0ea20117008a80c2c051e028103f981fd40586054d03ab8212c16da0753014f8089c0b8608b68161c1d440e9207f903a18201c0eb6002b03b08096408ca040106df820140e7207f303f881cdc0ed602c303af81b1c0b0e090f058981754131e0379840c80c2608e6047703ee40b0e0ea2075503a181fcc0fea0797029081d940e9a073703b581cfc053e038305b680bdc116e0757015b80af40586075301df82b1c001e0adf022681e0c01de008e8104c1fbc0fe203ab075982ccc17ce075703208050e057e02f68017c1e5c00160749040381ffc0ff20743040281ce40006075b00bd80064080207e70123800ac0ec202590564809fc11da03330147809ec08ca07f303fa801c41522084303c781e34004e000f003f81d4c005e00d983aa8044c022e0751045b80e0c1a4d002f83b0836fc0eb607ef03f88156407560eb3010482ccc10c207568015c1004004306bf0592400660eb60247029081d940ee2077303a380334009e0843013f802ec159202710056809540576063e8005c1e5c0a420765006c800bc100a080903fd820040eb6074301b98091c0042073b071c81d640262074f000581d14097a042903cd81dfc050600a301818043c15e2007500388251400a2002b071381ef40f7607b703a881d7c028a0c3b01784002e0ed6002f039f81cdc0e9a0797040282024100207fb03a1800840262074f045381cec1c72075903ad8091c06e600d903b781dc406f2075500f080f5c0032076100738002c04b205630777809dc04fa02810143800cc128a000103c383574002b00150047400660042073b01bc81d5403c203d70017820141c72075903cb82024100207fb03a1804c40e9e051503ad8091c06e60019006c81fc40fea077503b780f2c0ac60549000581d5c0286040903af81ad408b20cb9053f80c2407c5045983b581cfc0e6e074d045381d6c0b0e058d03a881ef404ee0271012e8097c02f2075306ae81076070a0b1e8204c1d540eea076f014f829fc0612038301f1c062c031a011f06694050e0f2e002f040282024100207fb03a1800840262074f039d838e40eb2001903ad8145406f2075500f080f5c0796054903ab8158c0ed6073f039b81d34114e024701b9803640fe207f5029081d940ede0771013e80c2c0066085d017880bcc000202a5015580a7c052a02c506ae82f9c0e3e075f0507818fc158e07e3033f81a140b0e0859012881e0c13a6075101c28050c0ea503d78017820140042073b071c81d641012075b01b98200401b2079705788331404fa007d0084803ec11f2079303c58389a0797075503ac80dcc12a203c303af81e740f76029f01038336a0787075904a881fb40fe2073703b581ad40b1a057d02d4817420707075503ba81dbc053e020700c640de60ed6002f039f81cdc0e9a0797040282024100207fb03a1800840262074f045381cec0eb6024701b98036414f6037903b08039c001602590573838ac00e20a9103c78253412890379839b81d340e7e076b001781e5c100a0809040081fec0e860021009881d3c114e0a7b03e181cec1c72075902aa81d6c048e0373000c80364049601d301bc82bc4198a027d0084828dc191d0379801081cec0032002f0402838e40eb207970404820040ff60743009881d3c0aaa073703a681cfc0ed608a7053d81f0c049601d3028a81d6c048e037303b7825440b06058503af81e740f760cf5030d83574066607cd053e82c4409a2052f05f34092e0eae059d032c80f0c10d50131839d81d6c048e0373006c8001c03e2037f013e801f40212007105488210c0f1e0d2104a240086005e080903ad8091c06e607fb03a182014003200d903cb81d340e6e076b039f821cc0042006b03ac80ffc0c4e056503b08039c00160259023183bbc04ee03830141835cc097900218017820240eb6024701b981fec0e8608010402803640f2e074f001081d641982013103a2812f40f36077f01418028c021e0215803a82b2401020a208098c1e5c01b2002f0402820241002075b01b98091c0e9e002103ac8330406ee001900988092c042a076081bbc000c06d30047061f4092e005e080903ad8091c0e9e002103ac804c404960ce1000c81164100a0e3903b581cfc0e6e074d043980364067e0d7306608079406e607fb03a18002c04b2066d02a8837d415920d0703ab80a4c1d75021583cb820240eb6037303a781d640652075101258338408b20805071c81dac0e7e073703a6821cc067e0d730660807940fe207f501b4819b40aa20df50603808541a0d) (ReplayFast.packedGroup 2 0x77503b781dac05860755019481d4408b20761012c82b2404f6027f014480a3c052608ed00388210c1c8a013706d081e340f020051008b81d7c004e0a430007800440ea608b706fb815fc1d76018d0571814940eae0295010c80efc09820ac70568814dc0f4a065d030b411660e920b25059a81aec08130d9703af40b0e0016074903cb8201c0ffe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x71022cc09fc00f60d248161c002c0e920797040381ffc0ff20743040281ce40e9e000303ad805ec005e075901b88006408ae01e5012381fbc0fe607f5029081d940e9a) (ReplayFast.packedGroup 0 0x8ff))))
def a10 : List (Nat × Nat) := [(5,0xb103c8104052013), (10,0x25c0ae048823c0dc03e01800bc054013), (12,0x3c016c0a804001e40a003001780a4026008), (16,0x3fc1c20c105b8280132040), (21,0x1fe0e106082dc132040), (23,0x3841900b505881e4052013), (108,0xb804a01e00a804001c40d005001c00c0052008), (119,0x2f00f807a835416a08003c81a00b0038), (152,0x3c01800a804c01e409204101800bc052013), (161,0x17807c02000fe07903a01a00b0057), (248,0x16c0a803400f807003701780a4026008), (260,0xbc035416e0b505882641000790340160070034), (266,0x2e014009403c01800a804001c40d0061028010407803801800bc052024), (293,0x7f83841b00c905b821c0ac013), (353,0x1900b5058828013207901c00a4030013), (388,0x3681820bf05b827012408a), (436,0x1e00c005402000e2068030814008203801800a4022008), (443,0x1e00c005402000e2068030814009204101c00c0052011), (444,0x7d837c1820bf05b827012408a), (449,0x5501ba0d403e81e40b0013), (481,0x1fe0fd06c034016e0b505882800c0013), (485,0xb883580ec05e02c015c0a4016), (491,0x1e00d604001fc0f207103401840b0057029014005e016), (497,0x3f81e00d604001e40e206803081600ae05202800bc02c013), (516,0xfc07c03501000680308160070013), (526,0x7f83f41dc0e106782dc138092048823c11407e), (556,0x12907802400f20610148080026008), (575,0xf005402400f206803080e00600290120080026008)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd29042d8074c0eaa0cad06b04037e00520745006a8002c0e92080703ad8091c100a073903ff81fc40fea079703b781dcc1312027f005183bb41a52085b04ad81d540da20d608017c002c0e92040100148201c0eb60247040281ce40ff2074303ff81fbc0fe6079703a681cdc0ed6073f001781d3c10da00ad0618811740f860b19051f80692019b01c503aa402b60e8a00d503bf81dbc0ee2077303a38013c00ea00a3005d8216c05ba00ac8017c1d1401aa075b012381dbc0ee60989013f8028c1dda085b01748256a0053000b03a48201c0eb60247040281ce40ffe0797006681cec0052075900be807ac05850029800581d24100a0739006681cec000200df040381d6c048e07f903a181ffc0f2e076f03b881cdc0ed602e10017800cc04fa003b003e8210c00e2078f03c68074c0ec206bf023c80f9407e6040701fe8308c005207510041809dc06ce075f042c812c203a7025901ae809da005f000b03a4820140e7200cd039d8000401be002f040381d6c0f2e076f03b8807840eaa01f503b6805e403a6040701f4c33f4006d01f585f281d4203a7000b03a48201c0eb602e101f281d8406ba07f903a180964019a073b00e981d5c03c2075500fa8115c1b7e0805039c8000401be002f012381ffc0fde07f103cb81de40e6e076b0564809ec04fe0d170038829e40f1a043100138003c00220753027e8166c15ba05d7024882364078203e881f2c1afc175102e1800581d24100a0739006681cec000200df00178201c0eb6024703fc81d0c0ffe07f103cb81dbc0ee2077303a38013c1086007d005d800cc006e0c450627802b403ea004103ab803b405c203dd03b080064092a059d01bac145c155d00cd80178002c0e92080703ad8091c100a073903ff81e5c0a3e00cd01ba81d6407c7017d016140dd600160749040281ce4019a0001006f81dac0e7e002f039b81d3410da0465040381d6c048e07f903a181ffc0fda07f303f881fd40802056501ee800ac0ec20375028b805ec02f2016f03a881d4c1722090903e180eec096a0bab060480f94099a04a101d381f7408620473042b82c4c0d9a06c702fd81d7c10420823054240dd600160749040381d6c0fe207ff03fc81d0c048e046500668037c100a073900008100407ba002b03b080d7404b2037503aa836fc005e051f03b581cfc0e6e074d043681e5c0eea076f0060809ec04fe028f068b8210c00e2005303c68009c001e001103a982dd40f860a6b01d4822bc0ea20aeb01558046c031503dd83a481d1c009e0843005d8313c10ee00ed065640dd6005e0565000581d2408020805039c80334000200df03b581cfc0e6e074d043681194100e075b012381fe40e8607ff03b881dcc07560b5701f281f0c077603bd03a381d5c009e02c70421802ec015900cd800581d24005e051f040381d6c048e0805039c81fe40e8607ff03f881fd40f2e074d039b81dac0e7e012b03ac80dc402fa0375024780fb4080603f7024c80f740eaa020d06f481d7c0ea20b9103e1803340962085903b0809641592029301858214c04420213010c807f40eae0a31065c816b41a6a02f68066c002c0e92080703ad820140e72075900be80dc4048e07f903a181ffc0fea0797029081d940ee2077303a380334009e03e306a382b240f1e07b703dc8095400ea0ac7005d80aec015903e383a3803340eb20285014980c2c189e02210076807f41c9903dd800581d24100e075b040281ce40ffe07f903a1800bc0a3e012b03ac805f40ed6073f039b81d3410da046503cb80eac17d6055f05ab80f7405e607c301de81d5a06eb075b01b881dac0e7e073703a6821b40e920465012381dd40ee20b0f03ab82d6c041a075f017982cd407c502f383ad8091c0ee2077303a380334009e02c7005680a1401760d4700dcc1e3c00e9012b83b581cfc0e6e074d043681194048e077503b881dcc1b7e0c43020081594185a0d73052981d5c0e8e07c300668013c058e07d10056802ec037203050421806ac035a0003009581d4c09fa05a70266817440cd6037501794147e0ed6073f039b81d3410da046502b88147c03c201eb00e981d540eb2075701d582d5c0802086501f24147e0ed6073f039b81d3410da0465028781d64039601d903ab81d5407560b57051d81f0a0a1f046503a681cdc0ed6073f0200836bc185a01a5819081d52005f000b03a48201c0eb60247040281ce40ffe079703a7805ec005e075900f280b0c034a073a8161c1ce401be003f06a2406960f2e000b03a48201c0ffe07f903a1820140e72074f000181d6c02f6002f03ac80dc4003201e5012381fcc0fea073703b580694091e03ed020180fdc093202c303aa80ca4041a075103af812c410b20761012c8244415920753014480a4c1c8a0221008b8142603fa08b68258c1d7c0fda07f103fa81cdc0ed6069705b382c9a0587000b03a480694080602c3006a81e5c100e07ff03fc81d0c100a073903a78000c0eb6017b001781d6406e2001900f28091c0fe607f501d582f9c0c7a075f067281eec15ea027b01448392c0ea20abf072280804096204838007836ca034b02c3006a81e5c00160749040381ffc0ff20743040281ce40e9e000303ad805ec005e075901b88006403ca024703f981fd4034a0755019481d44041a075f059a81d8404b20ac9014480a3c05260e45008b8120c197e04c7845b8147a09070755022b8201c0eb6075901b880794100a073900bd81fbc0fe2074d03ba81de40ede073703b581cfc1bee0ebb00c682b8c0eae02ab010c8085c077e08af021f81d4c0f8604310593811dc0717038b01f440836041a0ce480d2c0b0c01aa000b03a481e5c100e07ff03fc81d0c100a073903a78000c0eb6017b001781d6406e20019022b80794048e07ef03f981fc40fea03ab075982ccc17ce0757031e819040ebe0ce503dd80a240526030b074d83914109602f703a98069408ff022b0100807fc17be07508161c002c0e92080703ad800bc0eb20371040281ce40e9e0003012381ffc0f2e02c302018125c08fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x73903ff81e5c034a0d17039d8002c0e92080703ad81fe40e86024703ff81e5c00520745006a81dfc034a0075002781d1c0056076101ae811740ed6073f039b81d3401be074f0436810040fde07f30017830c40f860b19051f81d5c0eaa02bf069480aa403d70303017c406960e8a080703ad81fe40e8607f103fa81e5c0ede0773013f8028c1dda) (ReplayFast.packedGroup 1 0x1bf0a3f058c81f7c0f860403024c812ec13f6085903b0809641592027b013f80a0c1ca60d130446400be00520745006a8002c0e92080703ad8091c100a))))
def a11 : List (Nat × Nat) := [(20,0xb505881e4052013), (23,0xe105881e4052013), (86,0x16c0b405401e40d005901800bc052013), (102,0xd403c81640ae013), (111,0x7e83c01d80d706a83241840c105e02e016e0b4058829014409e04c8254124090046022811008003e01c40d005001c00c005e0290120060026011), (149,0x1c20c906082d415009903c81c40b002f0148060026011), (220,0x9402a00da06801c00c0052026), (233,0x17007801fc0f207103601a006002f), (245,0x9a82000f207603a01a00b0038), (250,0x1c20d506482c4098013), (262,0x1e00d403e81e40d006102c0140060013), (353,0x2a012007903401840b005001800a4032013), (377,0x3c016c0a803c81840ae05001800bc052013), (442,0x10007083781b00c90288084032011), (453,0x6f033c17c0a004f825810e01e), (494,0xe105e02e016c0a805001a008003801780a4026008), (497,0x5402400f207103401840b00300148064026011), (498,0x3fc1c20c105b82d4140040), (500,0x4c02400a0038018008003201600a0044018008), (575,0x2c00ec070035419e08c04001f40c205e02c014008a013), (577,0x1d80dc066831011804c017804c02200f), (611,0x7803b01c00dc06883341900c404802300a004c), (644,0xec067833418808c03081740aa04c), (647,0xe106082d413208803c8164030013)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb0088801e40f160ec28014c00140eba046b03a481fbc0fe2079703a681cdc0ed6073f001481d6400d6037b03a78330400ba01b3039c821cc070a0291014980e041a3a00cf075980b240eaa032903e18075c0ea20df505ea80c9c0096039d01e8808840ce601fd065b40c9e0ed6073f039b81d340e720873003581d3c0eba032702a880e4c1cd9038583fd81d0c0fe207f503cb81de40e6e076b06728325c1592075f03a88096404ba063103b081d4c0d620a0f052f82b040b260859065780fac076e0385044f40e06005201b3039c81fec0e86074903ac80dec000a075d03f881fd40f2e073703b580a1c0702004b01fa80fac0a8a08f905ec8039c0ebe0a4503b040e060522028f014380a0c0ed6073f039b81d34005201b3039c821cc0eb20749003581d3c00ba037b000281d740fe207f503cb81dd40ede032700f4815840aa20df503aa80ca40ea2039303a9813e41102038103e180b24149a079b07668045c1922075f00c781d8403fa0a0e81c9c1d5c0eea0771067740dc604fe0287064c406ce0eb20749003581d3c00ba0cc101bd800140eba046b03f781fc40fea079703a681cdc0ed6073f002380ddc019e00c5075981d5403ae08c706fa81d7c17aa08af01d381f0c077601b303a1810bc0732039f01d080dc415920c2f012c81d4c0ec20a4502da8241206e3075903a78075c19820289014983914044201fd065f406ce00060cc103a480dec000a075d03cb81fec08260371013881e541a1201b305fc80844071f0c6f065840dc60e92027b014380a441692021101aec1e4419620063863782d3200bb0cc103a480dec0f2e074700628036c06ee07388014c00140eba046b03a481e5c0e9a073703b581cfc0ace00df01eb801740e72042f0014821b400c60ee502168091e0ed6073f039b81d3410da08168031c00140e9200df002e81ce400520797021781d7407ae0747006280d04010a004900318000c048e0a9100538210a010b074903a380314000a075d01eb8037c0f2e074d039b81dac0e7e01a30042809c404ee017900b781d440ea60b9106c38184c0f86079d01c78176c01f602e984b281d8402220757016b8136a010b000503a48037c0eba056703fa81e5c050e01750755817ac0bc2079d03904018e0e8e076b039f81cdc0e9a086d000281d7407ae0749006f8159c08d607f503cb82c3c120e0a5503ab82d840f860e9903e881f3c09a204cd0414817840e42079d0031809c404ee016f03a98176c0c260761051680b5c1d89006383a4803140eba0567023581d340e6e076b039f80a14050e0d51076181d8401ca06b904428232c0f31005d800281d740ace046b03a481d340e6e076b039f81fec10e603ff03a1836741ae603408014c1d3c000a075d01eb81d2401be046b03cb81cd40e7a077903b48000c02f6002901b8803140e8e0e9b04ad809ec05d203ff0754810bc06ba08ad055f810540f5a0085002e8018c1532075700908262c0ea502e983a7800140e9200df03cb81d7407ae095b01b8803140e8e00cf0014805ec0006074d039b81dac0e7e0d9d0174821cc0726042e81ebc1ef40f760d8481c9c1fc40fde0eb303aa81d3c0ace0dbf023581fcc0fea052103b281d340ef2073703b581cfc05120333009b804d4024a0121008a8045c0226075303a8813dc116e090905e68361c0b16058903ce81eec11a60cdb055382adc053208af021f80f1c158e07c3021880c3c071e07dd03b08121c15a9037183a7800a402f60003000281d2401be075d02b381e5c0e9a0735039e81de40ed2073703b581cfc187e002f0024801c41522084303c781e34014e0e9b04ad81d1c05d207ad013d802a40242087303a9810bc01ee002701c981054002f005d00318005a01bf075d02b3811ac06da036301be8037a014f017b000181d740ace0dbf023581d24187e0d5704ad8012401c600a7000580a440ec20757076881ae41d5a036782d5817420053017b000281d740ace046b03a481fbc0fe2079703a681cdc0ed6073f00148033c018a0eb303a381d5405ba01c303ab80efc0ca602e901ff83aa4085e035d065883b9c082a07c3045d829440f76075e81aec1d240eba046b02b380b7409120c6f03b083b7c0d86075f03dd8212405f3028704ad40ba60e8e0757032980efc0ace046b03cb81d340e6e076b039f8245415be03df058b810bc196203a70170c167c0b2e00eb824081f720053017b0001800140eba0567023581d240f2e002903a380b74187e002f0024803aa05bb075d01b680d8c06fa075f05b281d8201d7079703b581cfc0e6e074d000281d7408d60567001481d1c1ae6087302178000c0e9207ef03f88311c00e20a91042183acc0f1e041503aa8070c0eae02ff01df8194c0ec20cb101b1803ac1aad0029800180014048e0843001483a72048f075d02b3811ac0e920797013f8042c1e060761035c800bc06da00df83af818c401ab05f3033a400be0216027f04ad81eec1e0900298001800140eba0567023581d240fde07f103cb836a400e20a91075981e3c0eaa01c303ab8002c1aae036d01b180df40ebe07610318821ea0017075d03a681cfc01ca00e3043e81d82000b0797000581d24100e080503ff81d6c0e720247001481d14005e075900be8072c1a2e073b000581d240ff20743040381d6c048e07ff03cb800a40e8a00d503bf800bc0eb20805039c805f403960075002781d1c08ba005304c481d3c11da0005062981d7c06e207f103fa8037c03b2048f024c807b40eaa0d5f020c834a403fa0283034a819a41ba901ed83a381d7c0fde07f303f881fd40e9a073703b581dcc0e7e0a3f04fd81f0c07760ab1022a82034086901d983a4811740eb6037103ba81dc4166a0a1303b080f5c0ead01cb83a2803540eb6027f0051806961dda0d46806fc00a40e8a077f03cb80354005e0759000581d24100e075b0123820140e72017d062981d7c06e207f903a181ffc0fde07f303f881fd40e9a073703b581cfc03ca01cb00ec807b4015a074f03ab81d5408ba086d05248249c01bd) (ReplayFast.packedGroup 2 0xb54803cc20040e7207f703a1810840ed6073f039b81d34119a000503ae811ac0e92079702b38037c07ae004b0772801e402f6095b044980a1c0992079103b0806ce01ce00fe803cc20040e7207f703a181084000a075d03cb81d340e6e076b039f81d3c02ea02710617805e400bb075304b681d420097074303a481d1c018a00e10027813741952))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x29046681fdc10020743039c801e40eb2006b01bd8011c02fa074f000181f2c019e00c503a380b240f860dd3013882b240f2a0259068481d8417f20381832680c9e18de) (ReplayFast.packedGroup 0 0x42c05ec010a074e8014c00140eba046b03a481fc40f2e074d039b81dac0e7e))))
def a12 : List (Nat × Nat) := [(2,0x5881e4052013), (5,0x1c20d806b82e016a07802080fc06e013), (11,0x5302380cc04e01b00b804e02200f003c014006), (20,0x1e00c005a82c413207103400a4030013), (23,0x12907c83c01800b504001c40d004901c00c0026011), (37,0xf906c030016c0ae04c822010006801800a4026011), (46,0x7c83a01920c2051026412408a0270130090013), (49,0x14006002fc16e0800308104078011), (60,0x3c01c20c005a82c415209903881a0052013), (66,0x3c01c20c005b02d41620af04c81c40d00510148080026011), (83,0x7803841800b5054026410007803881b00d004901e00e006e030014809c026011), (106,0x8003e41e80e106c02e016a0b104c81f80f0013), (111,0xe105a82c413208103c01c4082013), (117,0x6d02fc16e0af04f027012408a), (210,0xb804d01e00b403c81c40c205001c00c0052013), (217,0x14006002000fe04101e00c005e020), (229,0x12907802d00f206102800c0052013), (236,0x7e83c01920b7050026411007903401840b005002000bc030013), (246,0x10006a832417c0b805a02c414c09904401f006c013), (291,0xc905b82d415e0990388144026011), (366,0xd805c02dc16a08103c01c4082013), (368,0xe106f835c17e0b7057827012408a), (372,0x2820fe07703841a00cf06482d811c04e02080e006e013), (380,0x14107802000e206c0340124060011), (403,0xf605c02dc152099043810407e036), (430,0x14007b030016e0b5053025810006102080d802200d), (435,0x8003fc1c20d806802800c005f), (440,0x2e20c005402000d004101c00dc05e029), (448,0x1fe0f905c02dc152099043810407e036), (455,0x7b02dc16a0a604b010407e036), (457,0x5581ac06102c013c092013), (491,0x1f20e105a81c40da013)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63103a881d5c022601c3010e82374037a0e928131c1d740d9207fd03a18187c0a06067103a98194c0caa0263073a81d5a06a7000503ae81fc40fde074900288033c1d660755045181c0c0012075b03fe81d0c1006002d006b820240e72000300d081d8401ce0d9d037181b640e0e06e1006281bb40dd606c902b3836fc08d60a0b038781bcc0f2e073703b5817440b9e080f010380c440b3605a502d381d5c03860355009280d2c17aa043f01d3829920697076103aa814840eca077503b7818c40c720ec900c682cc406a6030d0166c0b340695035583ab81dd40ee2013701a8c06f4035d0311840781d840ffa074303ae81d4c04c6021f01888194c0caa0ed101a3c0d54068d0311838581d840ffa074303a98098c0e1a0a3d038081bc40e3606fb038e81c240dde0809036d8200c0dca06e703ae81c540fda07f503ba81c140ede06dd03b881b7c0ee606e90718838bc0e9a073f0389819d40ce206310314818e40c3205dd052781c6415b60711009181e94062206f9038b817f41cfe04e1026c8137c0dfe06fd014cc1bdc0dad0261813d80a04155600268028c00240eb6080303fe81d0c005a000503ae81b240ace046b040481ce40e9207ef03f881e5c0ede07710028800f400020c41075981d540106003900ef8071c0e9e0757009fc17c418290083801d801f40212013e8028c00240eb6080303fe81d0c005a000503ae81b240ace046b040481ce40e92074d039b81dac0e7e005103a7821b40be2051306ff83b9411360671055280bd40bfe065503b081d5c0ea6021b0534401460012075b040181ff40e86002d000281d740ace046b03a681cdc0ed6073f0041835cc10da00508041c00240eb60809039c8000c100607fd03a1800b4000a075d023581d240fde07f303f881fd40f2e074d039b81dac0e7e0ea901f780fe417c20c41028d805cc02d2075103a98361c1212079d03ee803ec0862010b021f81104108603a901e28013c00a607c3022781944181d0051800481d6c1012073900018200c0ffa07430016800140eba06c902b3836fc08d6074903f781fc40f2e052103b2835cc034207610073805340202010b00868041c065e0c470421801c41d66005103c781e140f1a078103aa8020c011e002701308098c0a360173056381d4c1dba0751014c80c34179a03228041c0cbc06a20761007381d740d92056706df811ac0106000f03a98140c167e05d1076e8166c0b4e020703ab80d1c154e094280a6c1d740ace079303ce81e6c1522075f06c3805340c620ef305f8406860eba06c902b3836fc08d60809039c81dd40ede07c9017f82a940c9a0753030f819d402d2012102e780f0c0c6e063903af81d54040e0b8300e180684031900db839c8000c1b7e0749013f80a1c187a007105488012401ee0101028d805a401ce05d10014c1d4c0b4607608004c1d24000a075d03a681cdc0ed6073f001481cec01ae000903ac80dec00860e15071182bec03ce01db006d80e6c0e9e0755022d8381414f6027d011780424036a0e1d03e1400260052000503ae80edc10120801000440ede0e92073b006b81dbc0ee2073900b3800f400020751001b8361c070f0109000ac1e7406da09588004c1d240052073b006b800140eba07f103fa81e5c0eea076f039b81dac002a036d01b180df40ebe0d8703b08301c17360631059081d440b1a058f052281d5402ce07fb04818002408b602dd0703815a40e9e009380898315c06fd000983a18035c0e8e0ca900708013c1dfa00bb005e81e141086009300048001c0002038706ae81d3a02cf073b006b81dbc0ee20739001e800041846015f801d800da002b000503ae80f5c1b7e0749001481cec01ae079703a681cfc0742073903fd8036c0e86045b00b381d3c0ac60515000a809c404ee015f012c8097c0ea6076102d181ae40c9a096703568174410d2081501fd832ba002b076b001480e840e72073f039b81d340e9e08a703fd81d0c0e92073b006b8036c000a075d03f881fd40f2e0281014380ccc06e20c95053d81d54002a0af101f880fec01f608f903ce8039c0ebe0761031882912002b0739028a81dac0e7e073703a68229c0ff6074303ae80f5c0e920797044080edc0ec20c910073809640f0e001481dbc1d740ac60dbf035c8381c12a203c303af81e7402e3020705534059e005203a1039c81fec0e860749039d8035c01b6000503ae80f5c1b7e07f303fa81e5c03e60271013b8147402e20167012c8097c0ea2075303b0824240d72064d02d181a94195e058901fd8260a03e7073b000381d7408b60749006b81dbc0ee2027d013f80a1c00660a9100f98077c03a2094503aa81d5c01ce0637032983a040ec103a183a481cec01ae076f03b8800f40002003701c2c01f40212008585488256200530749000281d740f2e046b001481ff4100608090312818840e860739073d81d54010a0759003580dec008e017d03a7800b403ae0df50673819dc0aa2052303ab40216005207fd03a1818840c4a0803000281d7408d6074902b38037c005a0aa5003cc1d8401ce0ede8016c1d240e8e00c501a0400a60052008503ac801e40059008583a4801ac1bc6074e8016c00a40e92000503ae81e5c1b7e0567006f80f5c010a038503fd80ffc0e86039901d081d3c0a2a002d0138809dc02be025903a981d8402eb05a304a4400b60e9e07fb03a181dac0e7e073703a6821cc000a0749006f8035c0eba07f503cb80a1c06e2039d063e800b4149a04ab00ba8178418cd03a183ae80f5c07fe074301cc8159c1b7e0749006b8001c073a0271013b805c402ce025903a881d4c0ec2039f835c82322073b074301ff81dac0e7e073703a6821cc0eba056706df811ac0e92027f014380dc410860a9107618014c18de00e7054c81d840eae06b9032683ab40ba2044d04408168c07760d9281ccc36fc0e9200d7001e80004187a0c3f013b809640ec206b9028240e160e920797039c810bc054e017b012381d3a010b000503a48037c005200d701a08036c0e8607390153800f40109) (ReplayFast.packedGroup 2 0x77503b781cdc0ed601bd028d8006c02e6016902e88173c0ea2075304078361c0b12058b02cd816940b4e075703ee8070c0862043f031c80d2c031a0199054b406f60e92000903ad81ff40e8600050401800b400a200d7040481ce4000601a103b08039c0eba07f103f78033c1d66075503648159c1b7e046b03cb8098c0ba2035303af8361c1dae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1c300c680ac41d25001b83a4800240eb607fd03a1800141006002d00288035c101207390001806840ec200e703ae81fc40fde00cf075981d540d92056706df811ac0f2e) (ReplayFast.packedGroup 0 0x6660ba205cf076e8228c040e031102cd8169c0eae))))
def a13 : List (Nat × Nat) := [(4,0x30016a0b103881a0052013), (10,0xa003000fa07102080e0032011), (13,0x2800e1064030016a0b1050026410006802480a4042013), (20,0xe106f81f809c013), (22,0x6002d815008003400bc052013), (40,0x1c20c005a82c413208003400e0052013), (60,0x4001fc0d806002d4132078038810405e013), (65,0x11906002a012006802080e006002f0148080022008), (66,0xa004a01800a804001a00820380148064022008), (73,0x6a02600b805802a814809a04901c00a4028013), (109,0xb884001e20e106c030015009004001a009203801800bc052013), (159,0x10007c83c41b00d706482e016e078), (166,0x80038416e0b5054028013208903c01a008203d01c00a4026008), (175,0x88826007002000c8058028008), (179,0x2601200710268104052013), (184,0x2f80f907a837416a08003e81b00aa03c), (186,0x7f83e41c20d8068033c140060), (204,0x1f00ea07403801b60da06983401980c405582a814108003f81e20e106c03501a00c805c02dc16a0b1050026411208003f81e00c0055029012408203e01800a4028013), (208,0x3fc1e20e106402dc16a0b105002640f00680248060026008), (222,0x2800e1064030016a0b105002641000680280124052013), (249,0x5c41c20c005b82d415009804001e00d004901800bc052013), (304,0x5c415c090037014007c030017804401c008), (305,0x7883841b00d105c02dc16a0b103f81e00a0013), (332,0x8003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d40e9074039c1cc0e5072038c1c00df06e036c1b40d906b83501a60d0066032c1940c806383100c4), (358,0x17e07f02000fe07a03981780ae03e), (419,0xab83f810007f03b01b80bc03e), (424,0xa483580bc05802b814808c016), (426,0x1ac0c803401780b00500248118026008), (450,0x4641800a804001a00820380148064022008), (451,0x8c83000fa07102080e0032011), (460,0xf907803841800a8050026410007103601a006002f0148064026011), (462,0x5c41c20c005b82d415c0a804c824410007803881a0070030014804c020008), (463,0x7f83e41c20d80678334140060), (464,0x6002a013008003400a4026011), (475,0xf9070830016a09804801c4052013)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x805039c8000c100e075b00bd81ffc000a075d03f781fc40f2e052103b281d9c0ef2076903bd8339404fe0281014782f04157a084303c281e041d6608d7004881d54116a011d0128809541d110127803081d6400120805039c8000c100e075b00bd800140eba046703f881fd40f2e049d01bd8011c092e012700ff81d7c0c62069506fb8086c03d202210149808b40623095b0158c1e541691021b83ae819d41786064d03ab81d8403920eb880ffc01840eb20009040281ce4008e080703ad805ec0ffe000503ae81fbc0fe2079706728231c04fe0755062383aca024f074700628206a00c30009040281ce40006080703ad805ec0ff20743000281d7408ce0797039b81dac1b7e056703668100407ae012705898018400560473023b811ec0ec20259013a80984051e000f03a982cfc109a08d903af81d541746011d015780ac402e5011d83aa81dd40ede018d008e8062202e7046703f781fc417ba043e8030c0024000a075d03668119c0802012705898201c0eb603d702b3836fc100a07390001805ec0ff2074303ff81fbc0fe2079703a681cdc0ed60773039f81d1c07ba00cb00618018411ae0eb303aa805cc12b60275074f809740ec2075307508168c08ea05d10470813f41d4a03a903ab81f0c0c9603bd058b405ce0eba03d702b3836fc00060743013f80a0405160bc103c282c2c01220753012c81d841d4208c904b981d42024f000503ae80024100e075b01eb810040d9a0567040281ce40006017b03fc81d0c08ce07ff03cb8037c04e2027f01428311c003601bd0093805ca037b074d039b81dac0e7e086d0391835ca024f079d03ae81fc40fde0eb303aa81e5c100e075b01eb820140e72017b006f809c40666029101448124c080206cd02b3836fc0ff20743023381ffc0e9a073703b581cfc1706017700738096404c2000f000881d4c167e0ba30553819d417860bf1045782f9c087e06510326819540eae08e903e180e9c0862044707688049c0c2e0bab03ee8169c122608130473405de0eba074d039f81d840c9a086902d1816740ea6012103ab4006e0e8e00c50654400260f2e076f03b881d240012075b03fe8200c10120743039c8006c0e7600d7001e8000401060036800dc00240eb60749000281d7408d6001b03ac806f40e9e056d02f8805dc06de06cb06a0405de000a075d000481d6c037a074f02f8815b4003607fd03a18200c005a010780838054e0ebe063105ff4041e0e9207fd03a1800140eba074f02f8815b408d60aa503b08039c1012073903ac8011c0f2e079d0424808cc020e015300cf806ec065e01770338839ec0307021103aa405de0e9e0759040481ce4000a075d03a681cdc0ed6073f03608188c0436075100bb8343c0f7e01ff03b682fac028e0221018e8060c0ea9021b83b581cfc0e6e074d03a7821b4160605f103ba81d9c0ef2076903bd81dbc12c20b29025281d54116a075700e08063a037b001b03ac800240eb60749000281d740fea074d039f8086c037a036f036580d940ebe0c0703b0818c40cfe067d052783802037b000903ad820240e720003000d81d6419820749002381ff40e860803000281d740fde07f103fa81e5c19d60eb303aa8075c037a075f031881b040d2a0df70110808b40462023305a482afc0f1a07910039801fc01fd01bd80018011c0f3a08a90116808c404660b49055f803fc0f1a0169803f801ca0037000503ae811ac0012075b03a481d340e7e056703648006c02d2074f02f88144c1136066f0318818a40c6a075f050a80d6c0ec10169800d800140eba000903ad81b240ace046b03a48086c02d205f1033782a940c6201a183b080d6c0ebd016983a4800240eb6021b040481ce40006001b000281d740d9205670235805cc06b6076100b483aa407de03f900de405ce0eba056703f881fd40eea076f03af8361c1736063105908163c0ea20bc303aa805cc0226075700e18366411b9016983a4800240eb6021b040481ce40006000503ae81b240ace0dbf02358200c0f2e07c90326806840ea60675006b800f402d2063706a28077c0ea9021b83a3803140cbd001b800481d6c1012073903fe81d0c1006000500168042c0036074e8085c1d740eb606c902b3811ac0e86074903a681cdc0ed6073f0436817c40a260dff07728226c0ce20aa502ff833540caa076103a981d5c00a3000f010d829620037000903ad820240e72000303a480144019e080303fe81d0c005a000503ae8159c08d607ef03f881fd40f2e073703b58006c1d5203ef01fc806f40ec200e70085821240ebe0b9b00a0c18c4179e084c8085c0fe407de075b040481ce40006000503ae81fc40fde0eb30364811ac0fe607f503cb81d340e6e076b039f8041c16b2075102868042c02d20753048481f740862043f0220818a40c6a03a903e18305c11360a4f067c82e1202170809039c8000c0f2e010705ac81d440a1a0141008580fe407de000503ae81fc40fde0eb303aa811ac0ffa0743040181fcc0fea074d039b81dac0e7e0abf001182e0c001e001103c681d4c00e60909002981f740862044101d480f14079e07c30131c130c11e901bd83ae81b241012073903fe81d0c0e9207ed03f881fd40f2e074d039b81dac0e7e0aa50326818640bba05e7033a8223c0c620b8103d281d7c0bfa0199007382124020e0b5903a88135c0fba0caf05b3406660c9a074d039b81dac0e7e089d035681664195d001b800481d6c10120739000181d2400a200d70370803140dda00cf040181ff40e86002d038781bcc000a075d03cb8367403420761007380664037a001b00b9821241b09019983fe81d0c0ec200e7000281d740fe207ef075981d540dd606c902b3836fc08d60809039c81e5c0eea076f039b81dac033e0199028d805cc02d205d102e783b740ea2075304078081c0b12059b02d281f740eae043100e1810fc0c72018c80ccc06ec033e07fd03a181d8401ce06e3040481ce4000606d903aa81c1c000a075d03648159c1b7e046b050581e5c0eea076f03818098c0331) (ReplayFast.packedGroup 2 0x74d03b381de40ed2077b039b81dac0e7e0755045a80474118e01d7046882ae4007e08f1010c835cc0eae03c7058b407fe024e0009040281ce40ff20743000281d7408ce07ff03f781fc40fea076b03b981cfc0e8e01ff03af81b140c6206990460823bc087e0e87055e802ec189e00ed043b81d8407a20ea080ffc00240ff207430027801840eb2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x73f011680eac0c6e0eb3068b82b3c0f3e098905958025c063b0201018e408b6000a075d035d81d840932080703ad81eec0eb2036b040281ce402f607f903a18119c0f2e) (ReplayFast.packedGroup 0 0x45b))))
def a14 : List (Nat × Nat) := [(4,0x1800b505881a0052013), (13,0x26c0b602080bc052013), (40,0x7f030015c08003f81d80ae04f02080bc040011), (48,0x7082d41620990340124052013), (131,0x3e41e20e807003601800b705a82c413208003c0120052013), (133,0xe1064830016e0b5057026410007803800a4026011), (142,0x2a80d403a0170092013), (147,0x5a82c41320680248104052013), (160,0xfd07c83841ba0bc05c02dc16a0a404f0248114034), (169,0xf907883a01b00b705a81f00f0013), (180,0x2500a803400fc06002f014809001e008), (185,0x8003e41e80d806082dc16a0b105001e0080034), (187,0x8003841b00be05c02dc16a07e03c012408e013), (193,0x5581f20f706a02dc0c2013), (204,0x4001fe0fa07c83d41dc0e9073038416e0b504f02700fc013), (208,0xfe07e0204082013), (222,0x3601920c105c02dc16a0a004c8124082013), (255,0x5b02d41620990340124052013), (269,0x2000fd07a03741b00b805b82641000780308140092013), (278,0x17c0b0055025010107e03e41ec0e006c03081820bc05c02dc16a0b10540290140099049022810007d03601a00c204901800a4026011), (305,0x33c14c096047022010e047), (344,0x11004801b40c204902080c0022008), (392,0x17008803c012008003881a00c204902080c0022008), (398,0x17c07e037410007d03a01b00c203c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f303fa81e5c0e9a077503b781cdc0ed6073f00ef805ec0302017900b781d3c0ea201f503a9837fc176e04d50273824240eaa07c3027281294040e058901d982ae403120197068b81104086207dd0133c0fcc175501df8004800140eba06cd040381d6c0f7607f103ff8119c0ff20743040281ce40062006103cb8077c04ea027101338097404be076103a980fd608f203f1832680fae0b4606a480efc0024000a075d036681fc40ffe046703fc81d0c100a07390018801840e760001040381d6c0fde07f303fa81e5c0e9a073703b581cfc04f6027d013f8345c074e01df06ff80f4407e6040705d68308c001e075100fa81d4c0a0e0bb7026a8387c174203df82188110207a307f903a18201c0eb60805039c809ec07a20259014781d740d9a0dbf023381e5c0eea076f0589805cc08f60637031c809840eaa000f03a9813f4174605d100c68166c190d03d183ae81b3408ce074d039f81d8408f2064d01f2821a4175a05a301e7c003c0ea501df8004820140e720031013e80e9c0e7607ff03cb809fc1a2e0289000281d740d9a07f1023381fe40e86006100008201c0eb6074f005a80964079e040706658074603be01d103aa82f2c0ead03cf814781d740d9a0805039c81fe40e86046703cb82c4c02e6047b031b818e404c20755008e8003c1746075281d3c1cec0002076f03b88035c007a0036805ac1d3c0eba06cd023381d8408f2064d00bb82e9c170607548030c1cec0002076f03b881d1c009e00cb0421801f401760037000d800fc008203dd03ac400c600120805039c8201c0eb607f903a1800140eba046703f881fd40e9a073f003081d3c0ada00b5001881d7c0d8a0631034c837fc1c0e067505e181a240ec2065503ab80964074e075900be80d8404260ac901e1c0d5c069d03a7840381d6c0eba056d03af81b140c620bc303ab83a640e9a073f06ff81fd40fe20699034381a540ed607370436820140e72046703cb836fc08020d870590821340ba20d7303a881d5408ee05a500e3805e416260753074783a5a006300b5000281d7400c2074f02b681dac0e7e073703a6821b400120805039c8201c0eb6046703ff81e5c0ece077903b481dec0f7603c3001881d6402fa0ce501b5809fc051e0291014980f1c074e0d7305f58100c0eaa08b50108822cc10a608a503ab808640ea6086705fd40e9e0eb207ef03f881e5c007e03a681e3c1d640eba056d023381d340e7e0761023c839c40c9a0e0705d3821a418e6075500e08214c0b6207568018c02d40e9a073f003081d3c000a075d02b6800240ed60737043680f0c1bfe080703ad81eec100a073903fc81d0c08ce07f303fa81e5c0eea076f06df810041ae6003100c0805e402de050504b4817440ea201f503a981d840b36058b026a81d5404b2035903ab8139c04ee01c702528225200630009040281ce4000a075d023381dac0e7e073703a6801840e9e086d005a815b408020d73000080f0c100e075b03dd81fe40e8607ff03f781fc40f2e077503b7801bc04b20359013a809fc051e0333068b83acc0eaa03c50589805cc08f6063901308003c0ea60ba305538063400620a9081e2c00140eba056d03b581cfc0e6e074d0436820140e72080703ad8119c1dca015a8037c1004000a075d02b681dac0e7e073703a6821b4100a0739040381d6c0ff20743023381d84164a00df0772801ba07870805039c8201c0eb6046703ff81fbc0fe207970366812640d9e075906b9805f419ca003f013f80a4c074f093b068b8049e1d660754805ac00140eba006103a7815b4001207f903a18119c0ffe07ef03f881fd40f2e077103b581dcc0e7e07470027802d40ebe06c5031881a64186e06750460820b40bd6043f074881dfc1d0e0761003a802ec155900b5800481fe40e8607470027800140eba006103a7815b4100a0739040381d6c08ce079703b381de40ed2077b03dd8049c0eb2017d067280dac050a028f019980d4c077203a7005a80b6404b2067505d383ad4116a0aa681d3c1fe40e860747002780ee406a6080703ad801ac100a073900be800140eba056d023381fc40f2e074d039b81dac0e7e0761046f80e9c091e03ed020180fdc117207530327819d4124a08690279822720773074703b881dcc1d0903a783a38013c0eba056d03b581cfc0e6e074d04368119c0ee20773043b8313c015600cb032782a2c161e067503aa81d5c03820c7281a9c1fe40e8607470027800140eba046703a681dc40e6e076b03b981cfc093206bb03b0803b4189e00ab006580b5c05a70b0f03ab4049e0012080703ad81eec0e8e000503ae801840e9e056d040281ce40ff20743023381fc40f2e0dbf036681004024e0b13043b807fc050a022d01ac81d840a0a0275012e80b4a045b075b0138809dc0a0a0d4880ffc10040eba06cd06df81d1c009e056d03b581cfc0e6e074d04368119c0ee207730627802ac019603d9058780e9c0eae0e99016b817440ec201e9823a8246a024f0009020081dac0e7e073703a6801840e9e086d040381d6c000a00df06ce80ee200c30009040281ce4100e075b03fc81d0c000a075d023381fc40fea017b0001801840eb2012700ff808b40ebe06c5031881a540d32035302b6807a40ac2055106cd81d5c0ea2059301cd81d8404b2036101dec1d6c18360eba81cdc1cdc0ed60b2501f68216206a7075d03af818c404360ea1062a408b603fe006103ac80024100e075b040281ce402f607f903a1800140eba079703b381de40ed2077b067280dac0f76028f014883474045a034b00f4815840aa20755045a81d5c118e08f1073881d820697075d023381d9c0ef2076903bd819d4174e0639045a80472045b0009040381d6c0f76006103ac80dac100a073900bd81fe40e86000503ae81e5c0ece077903b481dec0d7607610116807a40ac20551045a823c40ead022d800281d74001206c5024c807fc00c2075903cb8201c0eb60805039c805ec19ca0291068e80ccc0526028f013f81eec06d6046703ff81fbc0fe2074d039b81dac0459) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13d046e40ece100e075b040281ce40e9e017b000281d740d9a07f103ff81fe40e860061039d800040fe607f503cb81dbc0ee2073703b5809c41d36027d014480484074e0035046e81d4c00820117008982c4c0ea20473023b8077e09ee0b9f02714065e0012000503ae81b340fe207ff023381fe40e860805039c800c400c2073b040381d6c0fde) (ReplayFast.packedGroup 1 0x19783fc81d0c100a07390018801840e76000100cb8158c0ad2055702a581d3c0eaa075700bd80ecc06da035903b080f94080e05c502e58332c197e))))
def a15 : List (Nat × Nat) := [(24,0x16a0b104c81a0052013), (48,0x1780b805b02a013006801780a4026011), (55,0x8003841920c105b82d416209903f0140052013), (90,0x14807083601900c105b82d40fc0780340140026008), (147,0x7c82f016a0a404c8150068013), (203,0x1f20e106082f01700b505882a00fa07103601a0052013), (232,0x4001f20d806082dc16a07802c8124032013), (239,0x3b01c20cf066831017409e049023011404c), (244,0x7f83841be0c105f827012408a), (255,0x26c0e1064830417e0b605a82640f007101f00bc052013), (278,0x17008003c014009904001b00d006001800bc026011), (307,0x1c20cf06082dc13e087), (361,0x6483081700b505102801320920450158030013), (421,0x5502000f606c030416a07d03c0184092013), (425,0x26c101064830416c0b50588264052013), (461,0x2000ff07e83ec1820b704e0264080013), (467,0x23009802080a4026011), (476,0x26c0b603b00a404c013), (478,0x7e83c01ba08003f81b80d006102c015c0a0013), (481,0xb883f810007f03d01d80dc05e), (482,0x64830416e0b5058826410006e0280104052013), (483,0x5802a810007003241820b705a826410007e03c0140026011), (487,0xce017804c02200f), (488,0x17107083601920c105b82d41620a003e81e00a004001a0064026008), (495,0x5e02ec1700b705a8290128034), (501,0x8003fc1ec0ee070833c17c07e), (504,0x10007f83e41dc0e106782f816e07e), (506,0x10007f83e41dc0e1067830416e07e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75903a481d7408b60aa503b080d9401ce0153005bc1d640e92075d0697808cc037608a9068e830740ea9007983ad81d240eba045b068d814840eca074d03ba81dbc0ee20773039f8159c0d920197055282fc41cf6067103af81d840c520635031c81d540ca20653032a80d6c104a0757008581e940e9e01c3011e8090c158e030d04f1827840356012d00c54010e0e92000503ae800e408b60009068d80924017a074f03ac8158c00860743005b819c40c9a0078805bc010c0e860749000281d7400120d1b005e81d640072045b012481d3c0ac6019703af81e7407ae00df03b581cfc0e6e074d043681e5c0d9206b903b08096401ce0ec3014380cbc01820517002e81ce407fe0c79054f8288c0f86075103aa80ea4010f0203055b401760e9e074d039b81dac0e7e017900b78017200870749000281d7400120d1b005e81d640072045b012481d3c0ac6019703af81e7407ae00df03b581cfc0e6e074d0436808ec048207ef03f981e5c0a42076503ba81dcc0ff607fd039c83b94048e016b00ad8068c010e0547042a81f0c158e0a3f01d481e9c061a0755055c824c411a6033d04f2400e60012079703b781dc40e8e003903ac8010c0ff20807040281ffc0e86075b039c8013c02fa00b7039d8032c007e0001001b805460076007d005cc242c00ed00b780048010c100e075b012481d3c00720759040281ce402fa074703fc81d0c009e000503ae8119c1a36079702b6830dc0ebe07bb01b5802dc1cf6066f033881d54017203b90062c0b6403fd00b983ad80a14033a027306398096403820ef503b0402de0072075900218201c0eb6000500048346c0eba024903a7815b4186e075f01b581eec100a073900be81fe40e860797035d80d4c0ec2028506a94010e0072075903a3800140eba079703a480314016e073b070a837e40086074f057d81fec1902093f03a1402de0e8e07490062800e40eb20009000281d740f2e00bd03ad81ff410120743039c8006c01c200b9005b804441442079100a883424193e074e80a8c00140eba0009001c81d640e9200bd03ad81e5c0e8e00c503fe81d0c101207390023824fc0d96001b0088803841442078b0626802ec009e080302358377c1b060b5d03a7402f60492006b03a7400e60e8e0009068d800140eba07f103cb81dbc0ee2003903fc8201c100a07ff023381b340e86075b039c8342c009e024903aa81d3c0ac6067100a881cec0196000100c7808a4017200bb005e800cc006e007700e3801040f0a0757043b8192c1a9200908114c1d1c009e0771055680ee403ff064f03b040546000a0009068d800e40eba080703ad809240e9e0563061b81d7c08ce06cd0338819bc1a16075501eb81d1c0ff207430027820140e7207ff03f881e5c0ee60401009e8032c000201510589821dc03fe00bb005e80cb400ee078503c5802441616026d03a98079e17460aa680a8c03840f3a036d0392800f41569003983a380024000a075d03a4803140072056702b1815a40e9e024901bf81d6c017207fd000d81d0a00730749001c805440eb607fd040481d0c0e72018f800d802e4074d0151801c81cec0e8e07490062836fc00120d1b000281d740fe207f503cb81d340eea076f039b81dac0e7e024901db81d3c0ff608a7028a81d0c099604cd000d803840222019d008181d7c1b0e063105cd81b0c1642058f03a8819e40eaa011b00c78071c0eae064b029a81d840ba20363057882d8a0207079d01b6804020073074703a4803141b7e0009068d800140eba079703a681cfc08d6019703af81e740072075b03fe820240d920743039c819bc1cf6001b0070818a40c6a0755005e8044402a2010300808012406b6076103e4828540ea6089b00078144c0a1a0a7503a781d440f120972801cc1d24000a075d00048346c08d6019703af81e740e8e07ef03f981e5c0e9a073703b581cfc04920241011d80f5c01be074f0436800e40a2e04cd00f381d840d7208df0337819c4111e064f07628039401c2074303fd8181c0e7208c500bc837240f8501e783a481d7c0f3a075d023581d1c0a420765007183b0c1d8a032f016c80b3c0ce60ac7031c8069e061e032280cbc18c402e706c30337400e60ed6073f039b81d340012024903a7821b4000a0749006f81d1c0eba0797001c81ce40ff60743000d8038402220ec2801cc00140eba0009068d81e5c0482023b03a48037c0ed6073f039b81d340492074f0436801841cf607550235819c40e8e00c503b781dc402e6013d000082564007a0109066a8321c0071017383a381d24018a079707548068c01f6011100ae80ffc010d015d83a380b6409b5013d83b581cfc0e6e074d03a7821b40eba046b048382c3c14aa075703e183a64026f07d10266401860e920747029081d940d9206b903b08038c1d860ec5014380b3c00630855056340026000a075d03f781fc40fea079703a681dd40ede0771039b81dac001207f90403820140ffe046703a181d6c0e720031039d8000400c2019703af81b140c620ac1034a805cc0eb2017d001f837dc03ce0675033b807bc09a60c19001a81d3c14860be7021f808bc0076013d03f1814ac08620229055f804dc0a4a057503ee805740b6601a701e081d4c076704c1029b4079e0ca6064d03ab81d84039a0361075c405ce032e07f1000281d740ebe0631000481b140fea069503ff8119c0ff20743040281ce400620061039d80004100e075b039b81dac07ae0d8702c681d4402ce017302e282c4c08ee0bb280b9c20140e72080703ad805e40ff2074303ae8119c0ffe0797033a819340ec20259013a809ec04fe0c23068b8010402e5019783f8800240ffe000503ae8119c0ff20743040281ce400620061039d80004100e075b03f981e5c0e9a076f03b881cdc0ed6073f00cb81d6402fa0ce501b5800fc04f6027d013f80a4c115a093b068782afc006a0d17002981d540ea2000f00088079c03de01cd061a81d4c0e9e075703e1813d41772098c80cbc0024100e075b03dd81fc40ffe000503ae8119c032d) (ReplayFast.packedGroup 2 0x56d03aa81d5c0e9e0cc100854041e000a0009068d800e40e92004303ad81ff410120739003c81d6402a6075d0083820240e72074903ac8011c0ffa074303cb833040195015383ae80dbc06ca075f03b0804b60c620e008085c1d640eba045b02918042c0cee06310639839e40ebd010b83ac81d240d6e06c103b081d7c01ce0d2f0119822ca0197))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7c500434042e0e92073b006b80e9c020f010904ac4010e0e92003900048346c000a075d03cb8010c0eb607fd040481d0c0e72007903ac8011c02a6010702b9815840aa2) (ReplayFast.packedGroup 0 0x5ae09960797063c82a7c144607c300adc1d440eaa))))
def a16 : List (Nat × Nat) := [(4,0xb505881a0052013), (24,0x1c0c2e00f004001fc0e407103301900a0030), (28,0xb605a82c4052013), (33,0x1800b50588264052013), (46,0x7c83a01320710288120026011), (48,0x10107c83841b00c005b026411008003881980c805001e00c0052013), (60,0x70830016e0b505702640f007003480a4026011), (67,0x17c07e03e41700b5058825010007d036015409a03c), (91,0x3a01c00d806002dc16a08003e81e00a004901f00c0040013), (92,0x12808802a012006902800e00600290130080022008), (94,0x5882640e20690308104052013), (98,0xf907b81dc06e013), (101,0x1e20e807003601800b705a81e00a004901800bc040013), (129,0xa003000fa07102080f8070030), (131,0x8c830010004101e00e0032011), (133,0x30013008001e00a4026011), (150,0x7f83f41f20f107402dc16a078), (155,0x7403601a00c904b822010e048), (158,0x1d00d805a82801320780388120030013), (168,0x8c82a012006902800e00600290130080022008), (169,0xf107402dc16a08103c0184082013), (173,0x5f01f80f906a033018a0b805a82c410a08003e81b0078013), (174,0x4d81ee0b603f8104070013), (181,0x17c0b803f01f20e806c03401920c205c02d41620a2050024812208a04402000fa06c02400f0026010), (185,0x7e83e41e80e80708360170078), (199,0x2d813004101780a4026011), (203,0x7e83e41d00e106c02e016a078), (211,0x17c07e02000fe07d03a01b00d603c), (243,0x2f810007c83d41c20d806782d414008003e81b00aa03c), (255,0xf907b81f80ee013), (276,0x9b03e41ee0b601c00bc052013), (473,0x7b03781ae0d206782580ac047)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89100bc832bc04ea0055830481aaa003f0749025e80a0c08520055000f81d7c0f760e8c8006c009c000a075d0231800240e9204bd004f8043c01460745006781dfc0f2e008103ad81ff41006080903a181ce4017a075900238313408520de503a7833b4001a0cc1003b801fc157d00bd83ae8118c0e9204bd008781d14019e079b03a681dbc0e6e076b03b981cfc0ace01a3036482fc40ec20671041c8039c0ca20653032a82e1c02020049001e80d6c0ebe0633044881e94017a074f043682c1c0a260b2d03e1402f6097a01b7029081d940eea07730676808f404860ed1056380cd413bd00818013800240e9204bd00878028c05060745006781e6c0efe000503ae81e5c0352010100ce81ce4101207fb040081d0c01ce076100d181d64017a006b003a81d3c01020cc105644068e08c601a280d4c1d7408c6036301bd81d840eb201a382b382dca033b0027000281d7408c6000903a4812f4021e028303a28033c0f36079703a681cdc0ed6073f02148040412b20049002381d640ace0b7303b08039c0e8607f703fe803d40e9e005d043682c1c018207c300cac095c1aca0b2c80b5c1d7c02b307bb0469403d604920cec8013c00240e9204bd005f8028c01420745006781dfc000a075d03f881e5c0e9a073703b581cfc0e8e001b03a181fec0fee07fd039c836a40eb603a703a7801ac0eb20027068d8191c0bc205eb05e081d7c0d86005501b181d84144a0b8d038f8163401c606610072c1aac0d5a005782428246a00ab0759036181d24097a00a101d3815b40eb60283021480124003e091d0746800d60f7a07508013c00240e8a0749025e802fc0036074303a38028c0fee0da903a781ff40eb600a103fd81ce4074e006b03ac800140eba056d004f8033c0fe2079703a681dbc0e6e076b03b981cfc00ba003501b680d8c06fa075f03b0807540ea2076d002a8009c170e0c2300128039400d203b90327819e40c5a00e3008c81aac0d4a0425034181a4c144a091b065382cec0f8500278004812f4017e001b03a181fec0e72074503a38028c0fee0da903a780284074e07fd03ad801ac0eb2036d01b181d8403aa075103b681d7c06fa000503ae801740ada009f006781fc40fea079703b881cdc0ed607730024803d4016200af00348015c0c9e0027033c8038c0232048d024280556109a014f82ea805260d3e0696808cc1d0c122e0deb04414038e0e9a073f0513401560e920009025e802fc0036074303fe81d6c0e8a0747005181fdc1b52074f005081fec0e7203a7003581d64006a036303b0818ac0f36077f03cb80db403aa075103b68272c000a075d01be81d7c028e0755002e815b4013e0283006781fb40e6a073d03bd81dbc0ee60075013a8015c00aa061103d8827a404ca006f05c38009401ca001380098220a00df076103ac81d1c017e075d029081d940ee2073703b581dcc009200f500578193c0cf2062d067f801bc158e02d100a481d5c091a04850426824ca00df011904e8400d6000a075d000481d24097a00a1005f8006c0e8607fb039c80e9c0e8a0747005181fdc1b5207fd03ad801740e9e006b03ac80cac036e014f008780a0c019e079b03bf81fb40f2e052103b281dd40e6a073d03be81dec0ee604290080825640182004900728038c0ec206b903158184404e20241011d800d400de075f00ea81d440eda09cb03d8827ac158e07a7014d8052405aa014b84ef81a140629014983d381d840eea0773035581a940d0a059d04ef80b440ead014783f881fd415f1006f83ac81d840d72056d03a2814840eca077503b781dc419ba0043055180c94123a068503d781d440d5606a7057b82b1c0eda02d502d1816ac0eae014903a9805540351004383ac8080c040e0751001cc141c0b9d00358004812f4017e001b03a1818440ffa075b03a281d1c014607f706d481d3c014207fb039c80e9c00d607590315800140eba06b9002e81dac0e7e073703a6821b40ada01b700a781e6c0efe07ef03f681fcc0f2e0775039a81cf40ef6077103aa807d4147e076d03e18272c0bb608c503d88279c15d204cf00fb812a4028e014b02c28055402b2093300d781d5a0013000503ae81e5c0ede077100048346c0072045b002181fe4100e080503a181d6c0e7202490120808ec0e9e006f039d8000402d6056302b7815740eb2075500be800fc006a022f00ca806d418220c73063a81d7c0d8a067680b5c1cec0eb6075d022d81dbc0ee20c37004e81d7c0ec207bb01ac8096402de075900be800fc04e6027d0149800d41276016a80b7c1d74186e075f03ad8116c013a076101ac81eec0e76052103b281d340eea076f03b881dcc0e7e06cd068582fc40ce20dff03aa818a40c720653032a81e940eae0ac700e380c3413aa09d904ed80d3c04e60035010e80dd200df000900218201c0eb6024903a7820140e7207f903a1800140eba0039022d8346c0f2e074d039b81dac0e7e005d02b6830dc0ebe07bb003781d6406d6009d03b08096404e6027b01488035c17d6013d03aa8126404220670806bc1d3c0e720001001f837841ced009d835d8251a00df000500048346c0086075d040381d6c0492074f02b6830dc0ebe076b039f81cdc0e9a086d040281ce400ba07f903a1800e408b6076f03b9836fc080206cd0037835cc17e20359012c800040c7203c5006080f440506077f03cf8034c01390043801c800241a36000503ae81d240086073b006b81d641c4601ef00ed805ae039a0dec806bc010c0e760749001c800241a36000503ae81e5c0e9a073f006b81d6c101206c9039c80e9c007a0001001d837ec0212056303a782d640ea2050d06c38226c06b6076107008056e0c0208ce8084c1d7408b6019705528068201af0749002181cec01ae000503ae800e408b60009068d81e5c0e9a076f03b881cdc0ed6073f012480edc07ae074f0453814540ac604cb00cb80b740ebe079d008582dcc0ec20c91014380424065e016b0578800dc1c560d1f06128056a02d7075f03a781dac0e7e073703a68229c02d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x74d0439801c4033607f103fa8001c023a094f05028163c0f8605d5034b80e9401030683048d401fe1a420100800fc00340c42000503ae8159c1b7e000903a4812f40146079703a281dfc019e0421068d801c4004e0463014181fc40e9a073f007a81d3c0bc205eb000f80db406c6037d03af81d840c9a062b00ea82894171a067503a8815f40b1a) (ReplayFast.packedGroup 1 0x7825e80a0c021e000d068d81dfc084200a3003a81884003e073901ff836fc1dde07fb03a1801fc06fa036303b0819340cea036d03af8051c0eaa0cff03b581cfc0e6e))))
def a17 : List (Nat × Nat) := [(3,0x3e41c20d806002e016e0b405882640f0071024810407803801a80c0052013), (4,0x5a82c4052013), (6,0x1d00c00588264052013), (9,0x7702f815e0a602780b802200f), (15,0x70830016209903880a4026011), (19,0xc005b02c4052013), (26,0x6601c40da013), (28,0x8003841b80d80668324140060), (33,0x10006c032414007d03001740aa013), (42,0x8003fc1f40f607582f80fc06f), (43,0x7f83841be0bf057827012408a), (55,0x9a84001fa0ee074036016c0af04081f80f006c03501a00cc06002a81340820380120084026011), (63,0x2e0140078030010007103601a008203c01c00c005e027), (64,0x7f83f41f60e106f827012408a), (78,0x7f83e41d00d806082e016e078), (94,0x1e20e8070830016e0b405402640f003001780a4026011), (107,0x15608803a01b00b504c82400e206102400a4032013), (113,0x3fc1fa0f907a83bc15e013), (114,0x4001fe0fa07b03b81c20af04e024811407e), (122,0x5a02a00e204902080a4026011), (132,0x1e20e8070836016e0b504081e0082013), (140,0x7f83b817c0a6017004c02200f), (163,0x4001fa0f9070835416207c), (164,0x10007f83f41d80df06e02fc17807c), (165,0x5e826a0ff07e83c80fc07c03b01d00e606a02d0148074032), (167,0x8003fc1fa0ec07083701b00bf05e02800f8060), (170,0x4001fe0fd07603841b00bf05e02e814009e04902280f8060), (172,0xbe03f010007d03d01c40aa03c), (173,0x7f83e41ea0f1077830816a0a2), (181,0xbe03f010007a0388154078013), (183,0xf007403841b00c906082dc16a09803c01b80cc064018004c022008), (202,0x3a01c20d806482e014009904402140fe0710378120030013), (209,0x3fc1f20e807082dc132078), (212,0x7402dc13208103c01c4082013)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6cd001582c4c0ec20473023b811ec04b201db0060806ec050600710036801a41d6a009a80edc1b3408020dbf02b681cdc0ed6051700bc8213c0ba2075100e6c16240393080f03ee406ee000e07f903a18201c0eb6001f00d7800ac0ec20259000281d7408da06cd020082c4c08f604770239836fc0ed6073f039b81d340006086d02b6820140e7207ff000481d140efe079703b781dcc0182027f0141801c41a2e0c43054d8112c0eaa067501598216c01320067075a406be000a075d0001815b4000e046d040281ce4100e075b03fc81d0c0ffe000903a281dfc0f2e0747002783a1c019e075900be804d41a3600bf035d81d8401da02590628402fe0e8a077f03ae81dbc0ee6066f0338808a4017e0189842d8368c05660754809ac1d6c0e8a077f003a809fc014601218776809c2019f000903a281d1c1d0e000703fc81d0c009e001f000281d7408da080703ad81dfc0fe207f503cb81dbc0ee2073703b581dcc080206cd0589821dc01620c51005f809640136085b03b081e7c199e047d023a821340ebd0073839c81d6c0d560889012f81d4c1592000f0022c09ec157d0003800f800140eba00070236820140e72080703ad81fe40e86000903a281fc40fea073703b581d3c0006017b002281d6400e606cf01b080dac0ec2075f003d811e40c9a0e71059282e3c07da03f703aa8291410b202b3034b8222403fa0753008e8003c03260abe803dc001c100e075b040281ce402f60003012481fe40e8607ff000481d140efe079703b881dcc0e8e004f074382f0404fe007b0051802ec1dda0d1300588222c04e9007383a7801140eb20007040381d6c100a073900bd8000c0492001f000281d7408da07f903a181ffc0012074503bf81fcc0fea079703ba81dbc019e0747009080624035e0761012c82b2405060289014780a441a3a0073033a8209c1b4605f903aa80ca4104601d7067f81d44026a064300c68045c03fa04c7052b401ce000e07f903a1800240e8a077f040381d6c0492079703ff820140e72000300bd809641592027f00398014c008a0759000281d74019e07470148834741a2e03330236806240e9a073703b581cfc0922049903628199c089a0a9903af80eec0eae07bb061c81f0c039208f103aa82b2c04020a9c80d7c1d1c0eb6074f00bd81d7408da076b03b981cfc08f206bb032682c4c0cea082702fc8208c1056082f022982a64086a0757040680724124206af012c8084c159202930586404860e9e004503ac8001c100e075b040281ce402f60003012481fe40e86000503ae81fcc0fea079702b9815840aa20d9b03aa81d5c0ea201af03b08096404260ac9046a80d540512029303af80484026a0ebb03a9806d6022e08b680d7c00140eba056103aa815cc019e0747002281d64000e080703ad820140e72017b000180924003e046d03fc81d0c0ffe000903a281dfc0fe207f503cb811e40d76064d0589839c407ee03c90463811340ebe005301cd801cc0d2e023100cec07f40441018983ad81d140eba009d03b08096415920283014880ccc1a3a067105dd81b141b46075f03aa81eec159d00cf8003820140e720003040381d6c049207ff000481d140efe0797074382f04014b027f0051801fe1dda095a8022c001c100e075b040281ce402f6000301248007c000a075d023681fe40e86000903a281dfc0fe207f503cb81dbc0e6e076b03b9836fc0ace0401036682c4c008a002b0239811dc08f60761012c801c41592027501ac81e240f2607bd03af81d44109a0bcd066781d4c013200a50585401c61b7e073903a181d140ede073703b581dcc05060261000781d4c167e08d9042681d540ebe079f015780262008b00070200820140e720003040381d6c0492001f000281d7408da07f903a181ffc0012074503f881d1c1d0e03dc800fc001c100a0739040381d6c0ffe000903cb81274093604bd007a80a0c0e9e006b021981d64003e0d1b002280d8c0ec2062b0282809d2008b001f068d8001c100e075b0004820140e7207ff007a81d3c00d607590219812f40506049b024e81fe40e86000503ae81e5c0182022d028b805e40f76084f0013c349c0ea1001f80038201c0eb60009040281ce40ffe00f503a7810cc00d607f903a1812f4017e001b0141800140eba01a9002e80302000f000903a281dfc000a075d03f881e5c0e9a077503b781cdc0ed6073f03a4812f4019e00a100518066c000e073b01d38382c0e720759040481fec1002075b03a1800340e9e08a702b18007c0bc20d1b0038801d41c56002701b680d8c06fa075f03b08051c190a0b8d03aa832940e3e058f02c6833fc0ea2018901d88046c15d5002783ad81d241c1604bd008780a0c0e8a00cf03cd810a400fe004507774007e000a075d000481d24000e073b070581d640f2e074503bf8033c097a00a3005080e9c0e720801040481d6c001a074f02b181dac0e7e073703a68229c0a2a07fb03a18009c033607f103fa81dd40ede04cb000f80db406c6037d064481d7c0ec20bf10253812b4190a063303aa8218c0311001f83a781dac0e9204bd005080e9c0e72073f039b81d34114e075d039d8382c0eb20563028a8132c0336010f03a28033c0f36077503b7810a402020c910022803840ec20a23054f82544192a064d035c81d540ea202050256819e419fe01888006c092416a10007800481d24097a010f005180a0c0e8a00cf03bf81e5c001a0d1b0210801d4003e075b000381d6400d6037b062681d3c19da0cc1039c82b240ff60e08800fc10841a360009025e8028c0e8a000503ae820240be20739062381d3a000f000503ae8159c1b7e000903a281dfc001a042103cb81d24097a00a300678346c00ea002702318043c0506079b03f881d340e6e076b039f81884003e073903fd821cc07fe0eef03a18013c00a6007f01b680d8c06fa075f03b08051c0c9a000703a78328c1aba05e1028a831fc171a05d102be8168c195e0753047b81132000f0027000281d7408c6056703a481e5c0012074503cd8033c000d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x75305648003c04f6028300128228400ce0d128036c001c100a0739040381d6c00d2075900be806bc0ed6073f039b81d340006086d000281d740ada000903a281dfc0f2e0499036281d7c18a60ce5006980ccc153609548034c06bc000a075d0001815b4003e00070236820140e72080703ad81fe40e86000903a281dfc0f2e076f03b9836fc0802) (ReplayFast.packedGroup 0 0x1bb83aa80acc10a6085b004c80d141afd00c1839c81d6c0e8606ab00398222404be))))
def a18 : List (Nat × Nat) := [(1,0xc80588264052013), (3,0x6002c4052013), (6,0x12805401c409203801800a4048019), (15,0xb104c8104052013), (19,0xe106e81f0098013), (34,0x5c4120050010004401c008), (52,0x1c20b104c8200052013), (54,0x40416209904001a0052013), (56,0x17108003841b00ba05a02b814009e04801b80a003e0180090026008), (57,0x4001fe0fa07b03c017c09004001f80d00500178080026008), (61,0xb60588124052013), (63,0xb804d01e00b404001c40d004901c00c0026011), (82,0x4a41e00b404001c40d004901c00c0026011), (95,0x4001d00d805c02d816807801c00bc052013), (96,0x10007f83e81ec0f005f02d015c09004001f80d005001800a4040013), (103,0x1c20b60588264052013), (144,0x5c02680f005a02000e206802800e0060013), (154,0x3c01680a804001a00a003801800a404c013), (196,0x2680f907a82d00700350190090028013), (206,0x160070037410006102c01540a0020), (215,0x16c0b104c8200052013), (218,0xec06e033c19a08c02a8130092045), (221,0x58026811007f83d41e00e006a02d015c09004001fc0e206e030814006a03201800bc0520240100050026011), (228,0x37c1ba0ba04f027012408a), (230,0x70837c1ba0cd05d027812408a), (237,0x3e41c20c906082e813c0990388144026011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x797001980024007e074f00208013c0ec2025b00e98044413fd004f800081d040fee0743040181d6c0ffe074901b9820040e720c2f03a981d640aca00e1006481e5c0c56027100c0805e40b4605d9068881d420083000103a0811a40fee074303ff81d240e8e00e100648200c0eb60373040081ce40f2e074d03b881cdc0ed60773039f80a14050e00af007e80b1c0092003d0169400fe0002074103fb81d0c0ffe0749007081d740192080303ad80dcc1002073903fa81e5c02f6000303af82c840eaa01dd0113800ee05e2097f001bc0c1c13fd0033800081d0408d207f703a181ffc0e9207470070803241006075b01b981dac0e7e073703a6823341002073903b881dcc1a360245049781d3c1b820d4306e1802c40092003d0142815940e9e076b039f800040e82073703a6823341002073902668141c1ad207508004c00040e8207f703a181ffc0e920747007081d740192080303ad80dcc1002073903cb814840eca077103b9800240f36010101438044404b600b1005781d8400b202bb0019818fc12b6074e8004c00040e8207ff03a481d740e8e00c9040181d6c06e6000903a7800cc0ec206d5012d80b041b72030506be400ce0002074103fb81d0c0ffe074903a3803840192080303ad80dcc1002073903cb81d340ee2073703b581dcc0e7e062b035a816ec0ebe010301438044404e200af00bc80b1c0596075105a381d5a0013000103a081fdc0e8607ff03a481d1c01c2075d00648200c0eb60373040081ce40f2e000303af836e40d6a075503b080774000f025b0002c0b041b79000383dd81e741aad000183cb81dbc0ee2000903a28001c100e080503ad81ce40006073b00008034c000a075900be800fc00470037000fc00ec01420d1300114001600120745000181cec01a60007040381d6c0ffe077f000281d740f2e0041000681d3c0ac6000903a28001c100a073903ff8000c0e76079700208345c1a36000503ae81b34003e045f006980004100e075b03bf81dbc0ee2004f004e819bc0ce2076100298194c06b200a103ab81d7c006601c700a381d5200830007000281d740d9a001f022f800240e8a0003039d8034c100a0739000081dfc0fe207f503b781dc40e6e076b03b9801f4014603a7001b8216c01360053002081e7c0e3e0b1303af8333c102a080b023b82c52009f0007000281d740d9a001f022f800240e8a0003039d8034c100a073900008201c0eb607f903a181dfc0f2e076f03b88013c1a360249004e819bc0ce2074f03b08194c04b20757002980a0c0142003300e381d5403ea006783de805e404e5005383a281dbc0ee601888027c007c00120745000181cec01a60007040281ce40002080703ad81fe40e8607ff000281d740fe2079703b781dc41a2e027f003e8028c074e003707768010404ee09ef06a44007e00120745000181cec01a60007040281ce4000207f903a181ffc0efe000503ae81fd40f2e074d03b781dc40ee6073f03a3801ec009e074f003b801f4014600bb00198216c01360c4f0114815bc0f3e00ed03af81d840c660bbb05c981784178d00038003820140e72080703ad81fe40e86000903a281dfc000a075d03f881e5c0e9a076f03b981cfc08da000302b68014c0d9e0069000f805f406c2036b03b081d7c11be009d023c819341ce20b8d068d819d40d26063303558222404be075300078019c04ea079303ca80264004b009f00124019e0e72074303a281dbc0ee6027b014182284157e0067042d4007e00d2000503ae8001c00a606cf03b581cfc0e6e074d0001821b40ada001f0236820140e72080703ad81fe40e86000903a281dfc0fe207f503cb81d640802002b058981d8408e60477023d8096406b201db03af82474109a0751059f817540d2e07bd03a982064043e05b903298284c124a0001068d801c404e90069800281d74000e005303678000c0ada046d040381d6c0ff2074303ff800240e8a077f03fa81e5c0e9a076f03b981cfc0e8e00cf002783a1c0eb200bf01b080dac1a3605e102f581d840ebe007505128028c17260633042d4014e000a075d0001815b4000e046d040281ce4100e075b03fc81d0c0012074503bf81e5c0a42076503b781dcc035e006903ac805f400a60d1b0120808ec013a0761012c801b40cde067100608215404e60ac703c981eec053a075f004c818bc036e01828060c0a0c052201ec8036c001c0ff20743040381d6c000a075d00d78000c0ada046d00298346c013a0761012c820140e72006903ac805f40ed6073f039b81d3410da000903a281dfc0f2e076f03b9812640d8a075f03dd81e7c04e6028301998026c187200d306bd4014e000e0805039c8201c0eb6006903ac805f4035e000503ae8000c0ada001f023681fe40e8607ff000481d140efe07f103cb801b401820761012c82b2405060291014980d5c0382048f01f68100c07ee00530061807b40bc201ef03aa8084410a60213010c81d5c14620a87054c407be0eba05e103b081d640ada074503a681dbc0ee6073f06d182f0c0cea075703248195404260a1d01a78089418b20319018b8026203db075d0337819c41b4601828029c001c0382040302478201c0eb60805039c801a40eb2017d03fc81d0c0f2e000500048007c000601af0036803040ec20259056480a4c0506027f03b581cfc0e6e074d043681d7408da07ff03a281dfc0fe207f503b781dcc00ea085b06298013c00a60ccf03af807b415320df706cf81d520383000903a28001c100a073903ff81e5c100e075b003481d6402fa07f903a180014003e000300d7801b401820761012c82b2404fe0d1701ab80a4c0ed6073f039b81d3410da075d02b6811b40fe207f5058980f6415360b190583811cc08ee047b03aa81d5c0f86021300e080e9411aa0349011581f740ebe068b00ddc07f40d2d00c1839c81d6c0eb2017d03ae815b408da074303a281dfc0e9a076f039b81dac0ee6073f046f8027408f2064d073882c940bd6067501f680fdc170200c1012c82b2404f6028301498368c0375) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x47012a809440e9e08f9073580794048a023301838067c0f8602f100a28372a009f000103a081fdc0e8607ff03a481d1c01c200c9040181d6c06e60797029081d940ee2077303a281e6c0202028700888043c016200af068083bb400b202db00a2800fe04a202768004c1d640002074103fb81d0c0ffe074903a3803840eba00c9040181d6c06e6) (ReplayFast.packedGroup 0 0x260a42076503a38032401c2004f00048105c00d6))))
def a19 : List (Nat × Nat) := [(0,0x2c4052013), (1,0x78030010007d03881a009204101f00e0060011), (2,0x13707c02000fe0790340160070037), (3,0x3e016c08003f81e40d005802080e006e013), (4,0x3e01840c005b02c41520a204c824811408804001e40e204101780a0026011), (15,0x2320b40480140070030010004c022008), (17,0xb404c02400a0038018008003201600a004c022008), (18,0x9a82400a0030010004401c00c), (25,0x7082d816a0b104c81e40d2013), (27,0xbc830010006d02080f8070030), (29,0x1f00f006002000f207403881a00b005002080f8070030), (31,0x17007802000e206c03581a006002f), (32,0xb8832416c0b505882640f2013), (39,0xb605a02c40f2013), (41,0x4d01f20f505a00e0048013), (51,0xb803c01000710370134060011), (96,0x5c42000e806c02e016e0b403c0184048013), (221,0x10007e83e81d80bc03e01840ba055), (246,0xab04d02000e806c02e016e0b403c0184048013), (247,0x5f82c013408003f81d20e006a83241780b805b82d013c09c04c82000f006e0280090040013)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75d01b9820040e7207f703a181e5c0e6e076b03a7805ec00fa01570617825e4159203ef01fc81d4c0ebe025f012c82c7c0ec1007d83ac801a40122074f000081d040ffe074903ae803741006075b01b9820040e7207f703a181fcc0fea0775039e81d2c0efa077703b780a1c051e030b003e81d84011a075f059081d5403ba0227008e8062c05ee058f00898045c022a02bd015b81d44041608b704f682b5c0ea5008d83b581cfc00020741039b81d34119a07ff03a483b8c00120461040181d6c0eba0373040081ce40fe207f503cb82124009207e706d7830b40706075503ab832e416d9007d814780a040eb20069004881d3c0002074103ff81d240eba00dd0064800241006075b01b9820040e7207f703a181fcc0fe207f503cb81d340eea073d03b481df40eee076f039f801f40146075f059081d5403ba0227008e8062c0b1e0113008b81a540d2e07510105822dc0c76020f03a98289404ba000f03d18103400bf005f00464028e0616028f014380a04000207410004811841006075b03ff81d240eba037303b581cfc0e6e074d0466820040e7207f703a181fcc0fe207f503cb814840eca077503b781e7401fe004903f3836bc05fe038303aa832e4031602f704c08045c022a02b9016281d44116e0ac703a981e0c1615007d818580a3c0eb20069004881d3c0002074103ff81d240eba00c90004811841006075b01b981fcc0fea074d03ba81dbc0e6e076b039f831bc00fa075f059081d5403ba02270051401f60012000103a081ffc0e920c6f018580a3c0e9e075d00348034401920461040181d6c06e607f303a681dd40ede073703b581cfc00fa0db903aa80774053e00a380c580bdc022e065b05aa81f0c07520b8a803ec00040e82080303ad81eec001207ff03a4831bc0ed6073f039b81d34119a0dc5019980c2c051e07590034802440e9e075d006e8034408c2037303fb81d0c0fe207f503ba81dbc00fa056b01f38156407060755065c825ec031602f703a8832fc0cb6098302df81a940d52025f041b8028616fa0614803ec00040e82080303ad81eec001207ff03a4831bc0ed6073f039b81d34119a0dc5019980c2c051e074f023081d7406e607f703a181fcc0fe207f503ba81dbc1ae60b6b01f780fe412520987003e81d5403ba029f04bd80e0c031602f703a88045c197e065b045b817040d4a025f004fc20ac0c29007d800081d040012046103f781fc40e6e076b053c801f401370431048d4024600020741040181d6c1002073903a7805ec0ffe074903ae80dcc0fee074303cb8024412f20ac903af8096400d90091800081d041006075b040081ce40e9e017b03ff81d240eba00dd006880dcc0ed6073f039b81d34119a07f703a1814840eca0287014480a3c06160357004d81d840daa0ee3012c816541b72075500ee802440142054d02e481d5c197e02bf05b6804e4069a02a5015580a54024a009e8050c1d3c050e028f000081d040ffe074903ae8034401ba009b03b0802441006075b01b981b541b72075500ee816540fee0743012c81dac0e7e073703a6823341dc603570144820040e72017b0004811840a42076503ba81dbc01520d73075b81734197e013900c581eb405be02a5015580a54069a009f838f80c4c158d009183b581cfc00020741039b81d34119a07ff03a483b8c0012075d040081ce40f2e00910054821220137028f014381d3c0012000103a08200c0eb607ff03a481d7406e6076b039f81cdc0e9a08cd040081ce40f2e06b503af81e74012200a9004d803fa0123077503b7815ac0ab205c302e4802440ea9009b835a81d7c0b760333014781d3c000207410004811840eba076b039f81cdc0e9a08cd040181fc40eea076f06b982dac07de03f902e68171c12520987003e81d5403ba0091814f832fc0315007d8004800040e8207ff03a4831bc0ed6073f039b81d34119a0dc503af81e741006075b03dd811840eba037303f781fc40756043b053c8261410560657021880c8c0d460077834681f7200d307590004800040e82080303ad81ffc0e92075d01b9820040e7207f703a181e5c0e9a073703b581cfc00d2074f003b80244050e010d008780cbc185e0753003e81d640002074103fb81d0c1006075b03ff81d240eba0373040081ce4185e0753027e8159400120797039b81dac0c5605a301388074c04ee022d02ec805e404be03ef01fc81d4403ea0b1f00ea8162c123e07548048c1dac0e7e000103a081cdc0e9a08cd03ff81d2410020739000481d640aca00a9040181d6c0eba037303fb81d0c0fda07f103cb82ddc11f2075f06e2831bc0ec201d503a8805e41a720753027e8168c0ba205d901f780fe41246084c803bc1dac0e7e000103a081cdc0e9a08cd03ff81d24100207390004815940152080303ad81d7406e607f703a181e5c00ea028700868043c185e0753003b801f60ec20e03012c8074c0f1207ab00488023c0f86040f003dc004416e9007783b581cfc00020741039b81d34119a075d03ff81d241002073900048159401520075018380a1c1006075b01b981fdc0e860797029081d940c5606b50138809dc0ebe0179012a8094403ea0b1d03aa80bc414fe01e10359401d600020741040181d6c0ffe074901b981e5c16ee08f9003a81d7a00db06b503b0401a60eb2000103a08200c0eb607ff03a481d7406e60801039c81fdc0e8607f503cb805ec00da075f003482c840eaa01dd011380bc412fe030b018381e4c02ae0ea9007d401a600da075f03b581cfc00020741039b81d34119a07ff03a4801a400eb06b5070b401b600020741040181d6c1002073900bd8002408c207ff03a481d7406e6076b039f81cdc0e9a08cd03cb81e7412f20287018582ddc12b209770024836da00d3000103a08200c0eb60801039c805ec001207ff03a481d7406e6076b039f81cdc0e9a08cd03fb81d0c0f2e000303af81ad40ec20259078782b24015203ac8004c00040e82080303ad81ffc0e92075d01b981dac0e7e073703a6823341002073903fb800240e85) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7ff03a4820040e7200a903ae81fc40fea077503b781acc038a008d03af807540d6a085903a881c7c0d2e02ab010280632011b030b014780a1c0eaa000103a08002408c2080303ad81ffc0e92075d01b981e5c0e9a077503b781cdc0ed6073f03ce80a7c01fe018d017b831bc0406065b05aa8183a00fb07590004800040e82080303ad81ffc0e92) (ReplayFast.packedGroup 0 0x11b074d0466815941ae603f901f782fac0eaa))))
def a20 : List (Nat × Nat) := [(4,0xf805b02c4132013), (47,0x25c12605702980dc06601f00d806002f014008801c006), (52,0x7c02d41620990340180070013), (54,0x10107e83840fc013), (58,0x28010107082d416208803c80e0040013), (59,0x7f83ec17409e04e024811407b), (61,0xcf064830816e0a6051026412408a04380bc02200f), (62,0x7c032016a0b104c81a00c0013), (70,0x5c42a80ff07c03841920b805b82d41620a9051026412408a03400d8030013), (77,0xff070837c16e0b5059827012408a), (79,0x3c01de0ea074833815c06e), (80,0x1e00ef07503381700ae05482200dc028)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91019980f5c08de076b039f81cdc0e9a08cd040081ce40fee074303cb80384018e0eab0024830b40eae0eaf04a883b4c040e0aa7006a40106001206b90019800040e82080303ad81ffc0e9200df02b3811bc0ed6073f039b81d34119a0801039c81fbc0fe2079701d5818dc1d6603b5033a82fd40c9a07468019c002400020741040181d6c1002073903fb81d0c0ffe074903f881fd40f2e052103b281dd40ee60373001981d6402fa006b002381d3c03ca024506fa80104159a0c9704ad82b240ebe075103c981edc0f720255012c82b1c0ec207a703588297c141e0bf30342837dc0eaa0221047d80a5405ca09d68020c002400660759000081d041006075b03ff81d2400d6074f00f2837d4100207390023805f406e6046f03b581cfc0e6e074d046681fbc0fe207f503cb81dcc050e028f01498341404420eb30457810fc0eaa0ce106d081f0c03fa0b4f034a823040cd600dc8019c00040e82080303ad81ffc0e9203730004811bc0ed6073f039b81d34119a0801039c81fdc0e8607ef03f981fd40f2e077503b78159c008202ef017680bac048a092f001981d3c0816040d005481f0c147e08bd01d481d540ea20b8b02558046c07a60c668020c002400020741040181d6c07ae07ff03a480dcc1002073903cb801040193095b013881d3c0bea005c8020c00240ace000103a08200c0eb607ff03a480dcc08de076b039f81cdc0e9a08cd040081ce40fee074303f781fc40fea07970143800440eaa00c903b083b8c04b200ed03af8361c0c620b9b036181d4401a6017903a7823fc0082040f005483ada01db076b039f800040e82073703a6823340ffe074907718200c0eb60801039c81e5c1092010300548255a0193000902b3800040e82046f03b581cfc0e6e074d046681ffc0e9207ef03f881fd40ee606b9006481e740f36075f0603818c414a2067f033e810fc0f860ad9046080376081604228069c00040e82080303ad81ffc0e92037303cb80774039d00c9800081d041006075b03ff81d2406e60009023781dac0e7e073703a6823341002073903f781e5c012200c9006e81d1c015200ff06e681f0c01a2000103a08002408de076b039f81cdc0e9a08cd03f882dac125206690457402460ed6073f000081d040e6e074d0466820040e7207f703a181ffc0e920797007d8040401520e348008c0eac1d6603b505fe400260ed6073f000081d040e6e074d04668200c0eb60801039c81fdc0e8607ff03a481e5c0eba03730004811840022074503cd8034401a607590047802441a360245072d81d3c0f860565069d830940eaa0751069481ef402f2010f060082ff412b207530024813f4165900d3800081d040ffe074903ae800440e8a00d103b581cfc0e6e074d04668200c0eb60801039c81e5c02fa006b00238383c0e9e02870067c043c1dda0d6c8048c00040e8207ff03a481d7400220745006881e6c1006075b01b981fdc0e8607970047802440ec200e700e9804040163010f0776402460162075f000081d040ffe074903ae800440e8a00d103cd8002408c2080303ad80dcc1002073903cb81dbc0ee606b500618024410b500c383f881fd4055200bb86b081d520163075d00088023c0002074103ff81d240e8a00d103cd8002408c2080303ad80dcc1002073903fb81d0c0f2e076f03b981eec054201d3042d81d84012303030087829fc17fa0959002480bfa011f000103a081ffc0e920745006881e6c1006075b01b981fdc0e8607f103fa81e5c0ede0773014180a1c1a52085b008081d5405420d610073801b40ebd0011800081d041006075b03ff81d240eba0373040081ce40fee074303cb814840eca001100be801ac008e074f00f280914011e0d8f0566830bc15920be303db81ee40ebe0753012a82b1c01220755014a802bc033e0193065e402be0eaa075103f981fd40eea076f00c580634022e00a386fb822da0123000103a081fdc0e86080303ad81d740ffe07490008801ac0e9e0245040081ce402fa0373004782b2404b2076103cb82f8c0ea20acd03af8363c0f26078f00f281fd41b72059105d8803441b01008f83ae800040e82080303ad81ffc0e920011003581d3c048a01e5040081ce4008e017d06df80dcc0ed6073f039b81d34119a07f303f881fd40f2e0287014780a4c17fa022301108023c0ec206d307718085c1a5e075303af836e41bee0329034a81d441c8608b68047c00040e82080303ad81ffc0e92075d01b9820040e72001100be801ac0e9e01e506df8011c0526022103cb80a1c17fa028f012281fcc0fe207f5004781d7c1b720df703aa80ca4141e075101558390c098e0cba8047c0c2c0526028f014381d7400020741040181d6c0ffe07490008801ac0e9e024500f2820040e72004700be8002408c2037303b581cfc0e6e074d046681fdc0e8607ef03f881e5c0f3a0d2f010682b4c18de03ab06e3826140f860e37017b40046000207410004811841006075b03ff81d240eba037303b581cfc0e6e074d0466820040e7207f703a181fbc0fe6052103b281dd40ede077103ac800441a36023f0122808e41cb6092f03a781f0c081a0565051f822f4075200a903aa81d441716076d00bc834e40956011b03a9826d409fa0a01026681d5c096e01c5060f81d7c14c60935014a80ae400fb018b0034c06fc0355001183ac800040e82000902308200c0eb607ff03a481d7406e6076b039f81cdc0e9a08cd040081ce40fee074303f781fcc0fe207f500348032401a200dd003e8159417d60d7305b581d5407de03f90494817bc0bca00110617830ac0ea60751027e82e44121207c303ee80eec0862043f022780aac10720825032281354011b05870272400460e6e076b039f800240e9a0beb03aa81fc40002074102308159416d608cd03ff81d241002073900548200c0eb6075d01b981fdc0e860797014080a1c0616008d03b08380c04b200ff03c382c2c011e0753000882dd40f8608af05b780aac077e0b6d03ab40236051e000103a08002408c2076b039f81cdc0119) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x74103ff81d240f3a03330143800241006075b03ac80f5c006600df02b3811bc0ed6073f039b81d34119a0801039c81fbc0fe20797035c801040e8e00a903268068c01fe0675020d8371418de0dcd074a82a9c08a6086903e181d440b160431059d8246a008307590143801040eaa0009035c800cc00020741040181d6c0ffe0749006f8159c0f3a) (ReplayFast.packedGroup 0 0x1660e9e005900e182b1c055a011500c5401060002))))
def a21 : List (Nat × Nat) := [(4,0x7c02c4132013), (8,0xa003e41b00d506002f01700b505202641100790388104060011), (25,0xb505882640f2013), (32,0xb883fc16a0b104c81f40c0013), (44,0x1c0c2a80d406401f40e406a02b81540a4037017809c028013), (52,0xaa83580ec05802b814808c016), (62,0x6b03500ec07402c015c0aa052023011002c014), (70,0x7e83b01c20d0066832811804c), (71,0x2e20e105a02c40f2013), (81,0xfd076033c19a0c404601840ba04c), (87,0x5501fa0d406782c40e806102c0130092013), (88,0x14105a01b4070013), (93,0x100076038417807903a815006a013), (97,0x4001c20b103c81d406a013), (100,0xb803e41e00a904c82000e206c03400c0026011), (103,0x5c02820f005a01e40a004902080e0060013)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x8c902c581d4c0baa0c2f02d580b8c03590033800081d040012046f03b581cfc0e6e074d04668200c0eb60801039c81fdc0e8607ff03a481fbc0082017d01bd8011c0156003303b083b8c04b20ac9075b8346c0846040f002d81d1a0067000103a0820040e7207ff03a480104008e080303ad80dec02fa0dbf00198002408de07ef03f881fd40f2e074d03b581dcc0e7e009703af818c414be06b10507819fc0cfa0df7056c819bc0cee05730326808840e8e08c1011982fd4087d00978055800040e82080303ad81ffc0e920041003581d3c10020739002380dec02fa0dbf00198002408de079703dd834cc012e0233045481d540ac206370745839ea012f000103a081ffc0e92080303ad8010400d6074f03cb80024015607bb069981e7410020739002380dec0066046f03f781d340ece077903b481dec0e6e076b039f8362c1a5e0eab06e681d1c0f86064d01d4803240ae6056106fa83744116a0677004b81ac419b500c9800081d041006075b03ff81d240082006b03a7800cc0012046f06f9830741b6900ab800081d041006075b03ff81d240082006b03a7820040e72004701bd805f41b7e0009023781dac0e7e073703a6823340fee074303f781fcc0fe207f503cb80a04050e028f0149802ac0ec20ee3012c834bc169a0eb703af81e1c0f360b0b0759829440ea6075506d881f0c03ae075102088088412520df7067c822da01570293000081d041002073903ff81d2400820047040181d6c06f6017d06df800cc0012046f03f881fd40e9a073f002c81d7c0c620a5f03588283c0cfe067d06fb82b640442009182b9819ba00b30293014580a1c00020741040181d6c0ffe0749003581d3c10020739002380dec02fa0dbf0004811bc0ed6073f039b81d34119a07ef03f981e5c1a5e08a906e681d540f860b23054183462008300330004800040e82080303ad820040e7207f703a181ffc0e92079703ac8037c07ae005900208031c1a36009103b0809641daa005d013940246000207410004811bc0fde076b039f81cdc0e9a08cd00198200c0eb607ff03a481d6401be03d7002c80104018e0d1b02118159c0fee074303b881dcc0d720b73033881d1c0c9e00e1004883704022200aa8063c002400020741040181d6c1002073903cb803220123000103a081fdc0e8607ff03a4803840eb20059002081e740012080303ad80f5c006600df02b3811bc0ed6073f039b81d34119a0801039c81fbc0f2e0eab04a28012414aa022d048381f0c1a3607cf021140166001205670019800040e82046f040181d6c0ffe07f103fa81d340e7e075f031881b0c032e08e50770817b40bc60a248020c0ccc051e02870142800cc00020741040181d6c0ffe074903ac8037c00120567023781dac0e7e073703a6823341002073903fb81d0c0f2e052103b281dd40ede077103b981e74008207610771803fc1dbe09450024802a40d860a5506d7830b4120e074703e181d540eae07cf00b580b5c11fe030d0187801640155) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe700bd8114c1532083f021a820340eae0889035481aac0ea605ab012f8003c16f5003d800081d040012046f03ac8159c0d72064d033a81ffc0e92003303a281e6c0ed6073f039b81d34119a080303ad820040e7207f703a181e5c0eea076f03b980124007a0d5903a782a6c05fe075500e180acc031a018b042d80264023e00f303c281d44161608c903a94011e0002074103ff81d240f3607f703a181e5c01c20e870080401060eb20009035c8159c0002074103ff81d240066074503cd811bc0ed6073f039b81d34119a080303ad820040e7207f703a181e5c0eea076f03b881dcc009e00d100618023c10b6010f00cd806dc01f60959002482a6c05fe03db03aa80714077e018d00c58047c0ea2) (ReplayFast.packedGroup 1 0x7c200c0eb60801039c81fdc0e86079703b581dcc0e7e0281014180a1c051a028f002381d1c0c9a01a3033a8106c007a05f5007f81d3c01d2))))
def a22 : List (Nat × Nat) := [(7,0x5c42000ff07c83841b00c005c02d01620a904c82000f006002080f006a013), (25,0x5a82c4132013), (32,0x3fc16209904001e40c0013), (35,0x2800b104000dc06a013), (44,0x5c41fe0b104c81f40c2013), (72,0x8003e41e80e805c02640f0059), (99,0x5c016209904001b00d0013)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1939 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1939 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1939 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1939 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1939 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1939 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1939 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1939 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1939 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1939 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1939 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1939 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1939 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1939 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1939 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1939 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1939 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1939 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1939 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1939 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1939 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1939 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1939 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1939 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1939 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1939 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1939 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1939 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1939 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1939 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1939 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1939 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1939 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1939 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1939 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1939 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1939 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1939 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1939 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1939 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1939 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1939 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1939 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1939 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1939 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1939 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1939 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1939 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1939 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1939 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1939 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1939 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1939 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1939 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1939 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1939 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1939 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1939 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1939 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1939 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1939 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1939 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1939 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1939 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1939 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1939 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1939 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1939 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1939 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1939 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1939 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1939 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1939 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1939 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1939 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1939 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1939 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1939 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1939 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1939 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1939 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1939 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1939 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1939 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1939 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1939 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1939 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1939 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1939 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1939 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1939 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1939 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1939 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1939 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1939 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1939 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1939 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1939 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1939 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1939 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1939 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1939 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1939 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1939 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1939 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1939 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1939 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1939 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1939 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1939 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1939 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1939 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1939 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1939 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1939 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1939 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1939 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1939 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1939 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1939 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1939 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1939 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1939 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1939 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1939 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1939 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1939 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1939 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1939 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1939 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1939 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1939 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1939 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1939 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1939 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1939 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1939 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1939 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1939 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1939 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1939 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1939 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1939 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1939 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1939 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1939 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1939 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1939 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1939 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1939 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1939 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1939 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1939 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1939 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1939 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1939 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1939 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1939 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1939 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1939 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1939 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1939 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1939 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1939 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1939 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1939 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1939 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1939 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1939 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1939 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1939 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1939 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1939 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1939 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 64, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<1939 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg175 : ∀ i : Fin 64, outRef (11200+i.val)%2≠0 → outRef (11200+i.val)/2<1939 ∧ newAt (outRef (11200+i.val)/2)=(11200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg176 : ∀ i : Fin 64, outRef (11264+i.val)%2≠0 → outRef (11264+i.val)/2<1939 ∧ newAt (outRef (11264+i.val)/2)=(11264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg177 : ∀ i : Fin 64, outRef (11328+i.val)%2≠0 → outRef (11328+i.val)/2<1939 ∧ newAt (outRef (11328+i.val)/2)=(11328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg178 : ∀ i : Fin 64, outRef (11392+i.val)%2≠0 → outRef (11392+i.val)/2<1939 ∧ newAt (outRef (11392+i.val)/2)=(11392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg179 : ∀ i : Fin 64, outRef (11456+i.val)%2≠0 → outRef (11456+i.val)/2<1939 ∧ newAt (outRef (11456+i.val)/2)=(11456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg180 : ∀ i : Fin 64, outRef (11520+i.val)%2≠0 → outRef (11520+i.val)/2<1939 ∧ newAt (outRef (11520+i.val)/2)=(11520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg181 : ∀ i : Fin 64, outRef (11584+i.val)%2≠0 → outRef (11584+i.val)/2<1939 ∧ newAt (outRef (11584+i.val)/2)=(11584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg182 : ∀ i : Fin 64, outRef (11648+i.val)%2≠0 → outRef (11648+i.val)/2<1939 ∧ newAt (outRef (11648+i.val)/2)=(11648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg183 : ∀ i : Fin 64, outRef (11712+i.val)%2≠0 → outRef (11712+i.val)/2<1939 ∧ newAt (outRef (11712+i.val)/2)=(11712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg184 : ∀ i : Fin 64, outRef (11776+i.val)%2≠0 → outRef (11776+i.val)/2<1939 ∧ newAt (outRef (11776+i.val)/2)=(11776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg185 : ∀ i : Fin 64, outRef (11840+i.val)%2≠0 → outRef (11840+i.val)/2<1939 ∧ newAt (outRef (11840+i.val)/2)=(11840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg186 : ∀ i : Fin 64, outRef (11904+i.val)%2≠0 → outRef (11904+i.val)/2<1939 ∧ newAt (outRef (11904+i.val)/2)=(11904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg187 : ∀ i : Fin 64, outRef (11968+i.val)%2≠0 → outRef (11968+i.val)/2<1939 ∧ newAt (outRef (11968+i.val)/2)=(11968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg188 : ∀ i : Fin 64, outRef (12032+i.val)%2≠0 → outRef (12032+i.val)/2<1939 ∧ newAt (outRef (12032+i.val)/2)=(12032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg189 : ∀ i : Fin 64, outRef (12096+i.val)%2≠0 → outRef (12096+i.val)/2<1939 ∧ newAt (outRef (12096+i.val)/2)=(12096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg190 : ∀ i : Fin 64, outRef (12160+i.val)%2≠0 → outRef (12160+i.val)/2<1939 ∧ newAt (outRef (12160+i.val)/2)=(12160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg191 : ∀ i : Fin 64, outRef (12224+i.val)%2≠0 → outRef (12224+i.val)/2<1939 ∧ newAt (outRef (12224+i.val)/2)=(12224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg192 : ∀ i : Fin 64, outRef (12288+i.val)%2≠0 → outRef (12288+i.val)/2<1939 ∧ newAt (outRef (12288+i.val)/2)=(12288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg193 : ∀ i : Fin 64, outRef (12352+i.val)%2≠0 → outRef (12352+i.val)/2<1939 ∧ newAt (outRef (12352+i.val)/2)=(12352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg194 : ∀ i : Fin 64, outRef (12416+i.val)%2≠0 → outRef (12416+i.val)/2<1939 ∧ newAt (outRef (12416+i.val)/2)=(12416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg195 : ∀ i : Fin 64, outRef (12480+i.val)%2≠0 → outRef (12480+i.val)/2<1939 ∧ newAt (outRef (12480+i.val)/2)=(12480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg196 : ∀ i : Fin 64, outRef (12544+i.val)%2≠0 → outRef (12544+i.val)/2<1939 ∧ newAt (outRef (12544+i.val)/2)=(12544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg197 : ∀ i : Fin 64, outRef (12608+i.val)%2≠0 → outRef (12608+i.val)/2<1939 ∧ newAt (outRef (12608+i.val)/2)=(12608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg198 : ∀ i : Fin 64, outRef (12672+i.val)%2≠0 → outRef (12672+i.val)/2<1939 ∧ newAt (outRef (12672+i.val)/2)=(12672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg199 : ∀ i : Fin 64, outRef (12736+i.val)%2≠0 → outRef (12736+i.val)/2<1939 ∧ newAt (outRef (12736+i.val)/2)=(12736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg200 : ∀ i : Fin 64, outRef (12800+i.val)%2≠0 → outRef (12800+i.val)/2<1939 ∧ newAt (outRef (12800+i.val)/2)=(12800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg201 : ∀ i : Fin 64, outRef (12864+i.val)%2≠0 → outRef (12864+i.val)/2<1939 ∧ newAt (outRef (12864+i.val)/2)=(12864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg202 : ∀ i : Fin 64, outRef (12928+i.val)%2≠0 → outRef (12928+i.val)/2<1939 ∧ newAt (outRef (12928+i.val)/2)=(12928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg203 : ∀ i : Fin 64, outRef (12992+i.val)%2≠0 → outRef (12992+i.val)/2<1939 ∧ newAt (outRef (12992+i.val)/2)=(12992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg204 : ∀ i : Fin 26, outRef (13056+i.val)%2≠0 → outRef (13056+i.val)/2<1939 ∧ newAt (outRef (13056+i.val)/2)=(13056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<13082) : outRef i%2≠0 → outRef i/2<1939 ∧ newAt (outRef i/2)=i := by
  by_cases he0_102 : i<6528
  · by_cases he0_51 : i<3264
    · by_cases he0_25 : i<1600
      · by_cases he0_12 : i<768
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
            · by_cases he9_10 : i<640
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
        · by_cases he12_18 : i<1152
          · by_cases he12_15 : i<960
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
          · by_cases he18_21 : i<1344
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
      · by_cases he25_38 : i<2432
        · by_cases he25_31 : i<1984
          · by_cases he25_28 : i<1792
            · by_cases he25_26 : i<1664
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
            · by_cases he28_29 : i<1856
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
        · by_cases he38_44 : i<2816
          · by_cases he38_41 : i<2624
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
    · by_cases he51_76 : i<4864
      · by_cases he51_63 : i<4032
        · by_cases he51_57 : i<3648
          · by_cases he51_54 : i<3456
            · by_cases he51_52 : i<3328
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
            · by_cases he54_55 : i<3520
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
              · by_cases he55_56 : i<3584
                · have h := routePg55 ⟨i-3520,by omega⟩
                  rw [show 3520+(i-3520)=i by omega] at h
                  exact h
                · have h := routePg56 ⟨i-3584,by omega⟩
                  rw [show 3584+(i-3584)=i by omega] at h
                  exact h
          · by_cases he57_60 : i<3840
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
            · by_cases he60_61 : i<3904
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
              · by_cases he61_62 : i<3968
                · have h := routePg61 ⟨i-3904,by omega⟩
                  rw [show 3904+(i-3904)=i by omega] at h
                  exact h
                · have h := routePg62 ⟨i-3968,by omega⟩
                  rw [show 3968+(i-3968)=i by omega] at h
                  exact h
        · by_cases he63_69 : i<4416
          · by_cases he63_66 : i<4224
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · by_cases he64_65 : i<4160
                · have h := routePg64 ⟨i-4096,by omega⟩
                  rw [show 4096+(i-4096)=i by omega] at h
                  exact h
                · have h := routePg65 ⟨i-4160,by omega⟩
                  rw [show 4160+(i-4160)=i by omega] at h
                  exact h
            · by_cases he66_67 : i<4288
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · by_cases he67_68 : i<4352
                · have h := routePg67 ⟨i-4288,by omega⟩
                  rw [show 4288+(i-4288)=i by omega] at h
                  exact h
                · have h := routePg68 ⟨i-4352,by omega⟩
                  rw [show 4352+(i-4352)=i by omega] at h
                  exact h
          · by_cases he69_72 : i<4608
            · by_cases he69_70 : i<4480
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · by_cases he70_71 : i<4544
                · have h := routePg70 ⟨i-4480,by omega⟩
                  rw [show 4480+(i-4480)=i by omega] at h
                  exact h
                · have h := routePg71 ⟨i-4544,by omega⟩
                  rw [show 4544+(i-4544)=i by omega] at h
                  exact h
            · by_cases he72_74 : i<4736
              · by_cases he72_73 : i<4672
                · have h := routePg72 ⟨i-4608,by omega⟩
                  rw [show 4608+(i-4608)=i by omega] at h
                  exact h
                · have h := routePg73 ⟨i-4672,by omega⟩
                  rw [show 4672+(i-4672)=i by omega] at h
                  exact h
              · by_cases he74_75 : i<4800
                · have h := routePg74 ⟨i-4736,by omega⟩
                  rw [show 4736+(i-4736)=i by omega] at h
                  exact h
                · have h := routePg75 ⟨i-4800,by omega⟩
                  rw [show 4800+(i-4800)=i by omega] at h
                  exact h
      · by_cases he76_89 : i<5696
        · by_cases he76_82 : i<5248
          · by_cases he76_79 : i<5056
            · by_cases he76_77 : i<4928
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · by_cases he77_78 : i<4992
                · have h := routePg77 ⟨i-4928,by omega⟩
                  rw [show 4928+(i-4928)=i by omega] at h
                  exact h
                · have h := routePg78 ⟨i-4992,by omega⟩
                  rw [show 4992+(i-4992)=i by omega] at h
                  exact h
            · by_cases he79_80 : i<5120
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
              · by_cases he80_81 : i<5184
                · have h := routePg80 ⟨i-5120,by omega⟩
                  rw [show 5120+(i-5120)=i by omega] at h
                  exact h
                · have h := routePg81 ⟨i-5184,by omega⟩
                  rw [show 5184+(i-5184)=i by omega] at h
                  exact h
          · by_cases he82_85 : i<5440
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
                · have h := routePg88 ⟨i-5632,by omega⟩
                  rw [show 5632+(i-5632)=i by omega] at h
                  exact h
        · by_cases he89_95 : i<6080
          · by_cases he89_92 : i<5888
            · by_cases he89_90 : i<5760
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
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
          · by_cases he95_98 : i<6272
            · by_cases he95_96 : i<6144
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · by_cases he96_97 : i<6208
                · have h := routePg96 ⟨i-6144,by omega⟩
                  rw [show 6144+(i-6144)=i by omega] at h
                  exact h
                · have h := routePg97 ⟨i-6208,by omega⟩
                  rw [show 6208+(i-6208)=i by omega] at h
                  exact h
            · by_cases he98_100 : i<6400
              · by_cases he98_99 : i<6336
                · have h := routePg98 ⟨i-6272,by omega⟩
                  rw [show 6272+(i-6272)=i by omega] at h
                  exact h
                · have h := routePg99 ⟨i-6336,by omega⟩
                  rw [show 6336+(i-6336)=i by omega] at h
                  exact h
              · by_cases he100_101 : i<6464
                · have h := routePg100 ⟨i-6400,by omega⟩
                  rw [show 6400+(i-6400)=i by omega] at h
                  exact h
                · have h := routePg101 ⟨i-6464,by omega⟩
                  rw [show 6464+(i-6464)=i by omega] at h
                  exact h
  · by_cases he102_153 : i<9792
    · by_cases he102_127 : i<8128
      · by_cases he102_114 : i<7296
        · by_cases he102_108 : i<6912
          · by_cases he102_105 : i<6720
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
            · by_cases he105_106 : i<6784
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
              · by_cases he106_107 : i<6848
                · have h := routePg106 ⟨i-6784,by omega⟩
                  rw [show 6784+(i-6784)=i by omega] at h
                  exact h
                · have h := routePg107 ⟨i-6848,by omega⟩
                  rw [show 6848+(i-6848)=i by omega] at h
                  exact h
          · by_cases he108_111 : i<7104
            · by_cases he108_109 : i<6976
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · by_cases he109_110 : i<7040
                · have h := routePg109 ⟨i-6976,by omega⟩
                  rw [show 6976+(i-6976)=i by omega] at h
                  exact h
                · have h := routePg110 ⟨i-7040,by omega⟩
                  rw [show 7040+(i-7040)=i by omega] at h
                  exact h
            · by_cases he111_112 : i<7168
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
              · by_cases he112_113 : i<7232
                · have h := routePg112 ⟨i-7168,by omega⟩
                  rw [show 7168+(i-7168)=i by omega] at h
                  exact h
                · have h := routePg113 ⟨i-7232,by omega⟩
                  rw [show 7232+(i-7232)=i by omega] at h
                  exact h
        · by_cases he114_120 : i<7680
          · by_cases he114_117 : i<7488
            · by_cases he114_115 : i<7360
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
          · by_cases he120_123 : i<7872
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
            · by_cases he123_125 : i<8000
              · by_cases he123_124 : i<7936
                · have h := routePg123 ⟨i-7872,by omega⟩
                  rw [show 7872+(i-7872)=i by omega] at h
                  exact h
                · have h := routePg124 ⟨i-7936,by omega⟩
                  rw [show 7936+(i-7936)=i by omega] at h
                  exact h
              · by_cases he125_126 : i<8064
                · have h := routePg125 ⟨i-8000,by omega⟩
                  rw [show 8000+(i-8000)=i by omega] at h
                  exact h
                · have h := routePg126 ⟨i-8064,by omega⟩
                  rw [show 8064+(i-8064)=i by omega] at h
                  exact h
      · by_cases he127_140 : i<8960
        · by_cases he127_133 : i<8512
          · by_cases he127_130 : i<8320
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
          · by_cases he133_136 : i<8704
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
            · by_cases he136_138 : i<8832
              · by_cases he136_137 : i<8768
                · have h := routePg136 ⟨i-8704,by omega⟩
                  rw [show 8704+(i-8704)=i by omega] at h
                  exact h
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
        · by_cases he140_146 : i<9344
          · by_cases he140_143 : i<9152
            · by_cases he140_141 : i<9024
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
          · by_cases he146_149 : i<9536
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
            · by_cases he149_151 : i<9664
              · by_cases he149_150 : i<9600
                · have h := routePg149 ⟨i-9536,by omega⟩
                  rw [show 9536+(i-9536)=i by omega] at h
                  exact h
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
              · by_cases he151_152 : i<9728
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
                · have h := routePg152 ⟨i-9728,by omega⟩
                  rw [show 9728+(i-9728)=i by omega] at h
                  exact h
    · by_cases he153_179 : i<11456
      · by_cases he153_166 : i<10624
        · by_cases he153_159 : i<10176
          · by_cases he153_156 : i<9984
            · by_cases he153_154 : i<9856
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
          · by_cases he159_162 : i<10368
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
            · by_cases he162_164 : i<10496
              · by_cases he162_163 : i<10432
                · have h := routePg162 ⟨i-10368,by omega⟩
                  rw [show 10368+(i-10368)=i by omega] at h
                  exact h
                · have h := routePg163 ⟨i-10432,by omega⟩
                  rw [show 10432+(i-10432)=i by omega] at h
                  exact h
              · by_cases he164_165 : i<10560
                · have h := routePg164 ⟨i-10496,by omega⟩
                  rw [show 10496+(i-10496)=i by omega] at h
                  exact h
                · have h := routePg165 ⟨i-10560,by omega⟩
                  rw [show 10560+(i-10560)=i by omega] at h
                  exact h
        · by_cases he166_172 : i<11008
          · by_cases he166_169 : i<10816
            · by_cases he166_167 : i<10688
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
          · by_cases he172_175 : i<11200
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
            · by_cases he175_177 : i<11328
              · by_cases he175_176 : i<11264
                · have h := routePg175 ⟨i-11200,by omega⟩
                  rw [show 11200+(i-11200)=i by omega] at h
                  exact h
                · have h := routePg176 ⟨i-11264,by omega⟩
                  rw [show 11264+(i-11264)=i by omega] at h
                  exact h
              · by_cases he177_178 : i<11392
                · have h := routePg177 ⟨i-11328,by omega⟩
                  rw [show 11328+(i-11328)=i by omega] at h
                  exact h
                · have h := routePg178 ⟨i-11392,by omega⟩
                  rw [show 11392+(i-11392)=i by omega] at h
                  exact h
      · by_cases he179_192 : i<12288
        · by_cases he179_185 : i<11840
          · by_cases he179_182 : i<11648
            · by_cases he179_180 : i<11520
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
          · by_cases he185_188 : i<12032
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
            · by_cases he188_190 : i<12160
              · by_cases he188_189 : i<12096
                · have h := routePg188 ⟨i-12032,by omega⟩
                  rw [show 12032+(i-12032)=i by omega] at h
                  exact h
                · have h := routePg189 ⟨i-12096,by omega⟩
                  rw [show 12096+(i-12096)=i by omega] at h
                  exact h
              · by_cases he190_191 : i<12224
                · have h := routePg190 ⟨i-12160,by omega⟩
                  rw [show 12160+(i-12160)=i by omega] at h
                  exact h
                · have h := routePg191 ⟨i-12224,by omega⟩
                  rw [show 12224+(i-12224)=i by omega] at h
                  exact h
        · by_cases he192_198 : i<12672
          · by_cases he192_195 : i<12480
            · by_cases he192_193 : i<12352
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
          · by_cases he198_201 : i<12864
            · by_cases he198_199 : i<12736
              · have h := routePg198 ⟨i-12672,by omega⟩
                rw [show 12672+(i-12672)=i by omega] at h
                exact h
              · by_cases he199_200 : i<12800
                · have h := routePg199 ⟨i-12736,by omega⟩
                  rw [show 12736+(i-12736)=i by omega] at h
                  exact h
                · have h := routePg200 ⟨i-12800,by omega⟩
                  rw [show 12800+(i-12800)=i by omega] at h
                  exact h
            · by_cases he201_203 : i<12992
              · by_cases he201_202 : i<12928
                · have h := routePg201 ⟨i-12864,by omega⟩
                  rw [show 12864+(i-12864)=i by omega] at h
                  exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<13082 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<13082 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<13082 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<13082 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<13082 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<13082 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<13082 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<13082 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<13082 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<13082 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<13082 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<13082 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<13082 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<13082 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<13082 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<13082 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<13082 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<13082 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<13082 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<13082 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<13082 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<13082 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<13082 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<13082 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<13082 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<13082 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<13082 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<13082 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<13082 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<13082 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 19, newAt (1920+i.val)<13082 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1939) : newAt i<13082 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
