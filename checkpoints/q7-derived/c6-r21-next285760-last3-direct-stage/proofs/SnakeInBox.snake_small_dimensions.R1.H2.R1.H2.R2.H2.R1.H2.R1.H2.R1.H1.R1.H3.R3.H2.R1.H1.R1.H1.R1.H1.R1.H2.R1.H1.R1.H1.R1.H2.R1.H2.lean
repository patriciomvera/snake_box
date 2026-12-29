import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x27a05c8a1989fb06c81b31ddc1b4070c1bb2a6826b09947f21fb425d1f808a703400d204cc13022c08ad228412b04a812922647f002940a302887f5027c09e1fb009d027009b0268612056815c057c31705b83951124443048444510fc43e10dc436045c116045425001e807404280ff else 0xa1a478435587851e3c815362521e4889220487e8c1a1a03d60f5cda00f644010fb511f1200ded119c47a40cc4793796899a19cfe43d281de0784d4b07941e707bcd803760dd737a4de3374813d04e413837581363738dcd04d4dcc1840608181c9f927e05cc172c5ca17e09e5171c5fa) else (if page < 3 then 0x60780b602d40b360180b260128f6a3ae8d1a31289da1acbda2f7119b2fd0bef2f9ccc451dd10058f111d4470b9951c546d2e710ff444d45d54d0a1f2878a973d24f472874a613c5ca184d68a5f3c54a1a515ca7f3cc4f114cca8c321b885d2188e0822d48d223448b2233cdf3a30a89b else 0x1be46c665ec6e56a69a99a1b9b581044413107849f12ac4a96845878a4528eda31a89fa1b435a0dfc35c0dae88f0bc9a026806913a31686c66a1989661020b5f6420e084c218089421d0a4d9a96629985603d80861b414d052d886052414861c414661ac14561a180a600c0ba02e00b7)) else (if page < 6 then (if page < 5 then 0x2dadab96ae1de66b4cb666b41c9b6b31c966b2c94c2c54ad82c4cb122b5d9a62c14ad3664cb04723d9922c38ad5667cb0d74bd99e2c09c846645c83a1c1d2c21f88ef23ba916a1bdc8b5f947c51f2982b702dc04147870a1c207071b2998b1b246c81ba1aab1b9daaa1b0596965a1b57 else 0xa60e97b6c350634539b89453514a452d16f453116545a28957c498d83e38fe33e30fe13e2df193f719bf3f64fd866e8fdb66f4fdaa59e94aa4628f1a32a8a3a1c4c773224c8231f0cdd3385d803381bce3365bcd3379d786f2dbcca5b5b04788db722ea1b7074e5d386d89db22d9dca1) else (if page < 7 then 0x56f15c457ca05e77c9f5177c698755ed59d76f5f41a46a8cca1cdd69546d51353f950c54195485535d857639d8b7c793fa5289d52525dd4d52b9d515259d50a612897817dc364eb13d672e13ab4f49cb5815d3d072d1ee24f393cd72be919a32e8a4a1c91d547051d04729bdc6f85bdb else 0x896e2da15dc57815ec5831d1c7461d163d51d047448eb239010b842f10c8431134c4cc132e2bb8ae44cf8eaa3a913262b68ad62b40a962ad5d7d7705d4d7787ab97585da575b5db17747aa5eb65d75eab5dedeb3a60a91ca33a875586d6145835f7c820a981a53691ba33687456ed5d4))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x33e0cf18f58cf433ce48533be3cf8f3a3d28f4647991e23cb93063d48f4e47c91ee3cc921e4838b7c9a827709ab26fc9b22d023042cea41690562fe2cf8b3d91664588c06410221c88b24489118b162c38b08914916e2c18b022bf1f508518986424213884d9068848897625c9052413 else 0x918e5f798124084bd531e4bd92fe4f9a42c4f925ec48412134a5d2964a565f597c529297ba5ed475e5ce42bd0d742cd0bf460e5738eda5918b8ceab3ab4eae3ad100340090003ffcffe3700dc238dce368b34e3c8b30e3b38d62cb38ea5708b28e3995b22c995acd6e3270c9d328cca1) else (if page < 11 then 0x9a2a4d75b256ea5b516cc5e117875e024e15e064e65e0e4e7938d626589d67159d25ca59da5cc988a5cd9312624931a5c9992a5cb9886634548955e556a48f9256590559e492963248c980e491962e494963e48d987e601924258a9802625988141b50d942c507542750854bd91a657b else 0x9c05a9169cda7d69d5a779a75a3a68e670268e26fe9bee6fa8b9d95464bd93064cd93b64dd9d867859dc9a399df67766c19a226869af5861617985f8b598a68b562d462962d362aa2d29b0d8a98b466bf9af97f2610e275610a27461222739a6d841611e272611a2719a4184589c268b)) else (if page < 14 then (if page < 13 then 0x9d9e6e19b8e7649d8e4537485d067461d07744647691ce46e9b3e76c71f5c737191c6d7315cc990ddcc490da43590f243b90d26a290ea6a170a67539d49bc06f0dbe96f99bee6fb63e38f9a7108f866d86fca3e96fb23e29b6a70c9b5db3f6ca5b2a6cd9b316cae6cc9c0e3c06e9a72b else 0x7cb66eb96525999ba1f25965659b9ba9eea7b4de9279e5e7c7af5ec193ba4ec7af1ec793b64f29ed1e169335e3f933de39932e730790a4cc9cce4ce9e1272f9e6a7317745dd67749e0792ee7147829e0392e2717781a76b9c4e76a9c49e089e627159da5da47641d98766e49d925e6e2) else (if page < 15 then 0x823662898aa786824e62e9e2a7d798b2788a022044810603c80f603e8182065982a064983606a983e063819e60c81a660e9db606d984e7719846770984276fa01a02880765e5806df6d7d8df867e29f8e9749f9097527367e325d07e4a5d69ce27359cddf327c15f247c9df2a965df29 else 0xa06a65f87a21e2877e1de87761db87b666487d66679ed666a9ee27fe87c266999ae7ffa002185860217d85fe193865e6589e92645840a11b847664f849279f848664e9fda80a838e0dd835a0da836263b83e26399f7a63a9f7e0fb9f7681781c6072822a08e98a609098ae78798b6089)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x787a7a1777a78c9df5d2b720a7507009bca9ca5b459c2e6f8656e6bc9a157fa99b56ef998563198c152d987144297fd32d486e5c243925843b7a56a37264de32a247791548931f723ca16ba3a88ba0236a6529a787f21fb881a66f9ef27bd88426759efe802883221199da7c099de7c1 else 0x50192d44b010874204e8539fa1c1350dfbe34fc96e25a21b71dc1fb51db455115221b50c45fa80c39b2268c5a19521527049bd13c3e58f3f3cb8ae22aeca9e2914a3628887391c4c6ea1a9466318a45b5a0e6201a0e21eba0ae18c842a0e5a05a079a0328019ff1f709f61f0a9eee7b3) else (if page < 19 then 0x2a4d7f02a0d7b22bc44c1fe5dc15688bb25650ba02db4b600edc08c0e6c398022013204bc12004701180430109040c0aa029008b020407d01e014f02ec04ca836a0ba81e1268279fa27e7df9b7929e45739dce57371c4470edb1b6c55a5869518e7638a1e35f45ffc5f1969c5a5540b else 0x898a260894224b885a22e709d2854a1202e80adae87b81ae77d35ae67ced0427cf8e2e38b5f447be5ee37d01ef57b85a227071a2076b53682d7d5e02d853664d8558b40e923b197c6213c0064643b0ee37d5d5f347e03b657ac3a836503a436351f347890450e9503f360504640d4d95)) else (if page < 22 then (if page < 21 then 0x8f7658897163de97125858e263a2996e39b95a239895925e88e6a5e0957e5bf8e665bb957a5b696e65b596ce26b89a655d89a255b932a4618ec24c293023b1909a4258e524b1908e34a99364d093224bc92ce4ad8e5a2588e4e39189522cf8b1a2c48af22ba8ade2ae8ab22a98a9626a else 0x7e5a9097ee76197f6760a0265fc9d7e807a01671c9c667cd9c6a7f296fa70a96f67099fd257f960a6d596066d49f565809b4e7d29f425679aa67cc9a9e7c99f1e53a9fd67d69f4e7ce9f2a7c69c127999c1679798266569822649981e64797ea5b7992e5b897e66488f825e28f7e589) else (if page < 23 then 0x15d058c4b9e00521543873be60d4951805494661aa874416a86bd1fd940cda58d492d2837022342e858b6d9e0d315b131464b653b31354694c262e90dd21ab8d5990b8bb609c94518902661b886e2e22426681fe1eb2358969d0e906d8c73518c2b64716368365c22c2ef8bf818010ce else 0x85d61a73a6c5fc69fe18a7b523a4074cec266f89bc0e10ebb1808be005d4c1c93508e48a2004a5b3d369223102a7c09c8985a22a08a460cc08686518d958f277115b263ba21b8bb222a4c590a082c816f4855a5c012014e69ea53473be1a994a85fe69da33f8a092d93f812df8bad0a3))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x53706c41b094da5ad49b86429306652a22301250bc7a35b357448e8c650ce95175ea002a51a6a264d5c082941b92fa60c63a5ca4915ba4044c120cb94e20ba7101a7b0d0a17b5f7d194a8061674c8e1823af49c8920a24316997361ace35e857e00311f49d4025e28f3a605888bb98f1 else 0x2ddcd2934a0b572d587531d4803803382f47e5a0298021ee87b9decc7b5d584560d7a15e7ddaa87a6a10a832a0aa822a03a7e69f8a7d69f4a7ce9efa7b69eca79a9e56fdc1ae2f50592812c5ac17ec08e8a5d49c0ae819618905b18e0ca04813c1970262232528daa48dfd7177d58e9e) else (if page < 27 then 0x6b0934988d9faa3d050b494d5d084a4617e7e909875115f3472a92be3bdd18c0f91fa516609ae852232783b5921506215185e593a102d2f86030d1834402b50b9c2e50b402cc36cc3400d183c50cb03330ca033103c80eb038c0e9039405d015805f01680000194058015c0612de8b78 else 0x1064c2430891eb02f807c47a5cf163398bd4b6e16d51c00722f99d056c70c66719e29a8a72292304634f377cde038fd8dd316229994f234663f8c604d6054915cd54e84bdfa739e8b457355b9d94f8e7d14a60a64d1a54094a23518d722bd88bd902238a294448228e7efc99158ae03f)) else (if page < 30 then (if page < 29 then 0x26f80cb88c433a8ca183f270499653ea29688f531d02b079d68d43f33fe835e51bd4ee2625416858a24474760a713a6333649d90f84a0d5264949793a102b0251c96b879d5df16592de04218bc952229b84c4be2321d07c62f9f35479190384f89c339e4dde855e13a88e190e455498b else 0x94182ec89b88478771b2e46e98126ef1ecb646617aa83e80b0620c7e080232671ddd0d81ed5af2edd426138e2a113995ca87914284fed2c2137478ca09db68138557a6005cd62681cab6c519164b7191313a98df27342078cfa3430782245430990d300ce7875f09cc2519f9771a62e5) else (if page < 31 then 0x88e4cea82bc12685a83e686b8572043d6db4eda0e086189923f7c9a205e099c08ec0900e14a08034c1a73281e757df40bc33344a788fd92601981c639dda53698d2bd05601e63b2415408d55b603d5e745e7415005581d533eccfe2dd00c93a453477ac81e80b542eb08dc1f508e4029 else (if page < 32 then 0x2ee4bc311944414d650c5250d5d025505691598d483555ffd63049260dbc4f93494c376475f9e22896373b0c1a95d98eb824a1402248973b70e11e58b5cce7390069165243bc85adf114d5cf8a945e64c5291b052dda0075158e9d02b9e715ad994d5a989dd652e3625b615815ac5105 else 0x2aaf2ef0bbb03d913839d81d9076070963113c653749762ee0e5402bd76209446b463781d434701551b3006706112a40acc23824d215439d1fa37e61c8624f5f9a2efe5aa5e5dda62f00bc2))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x63474b08344052c1e283030cb6f089486315bc611904055802fe26833799bf033a2de07ae0de4e8022e2ab66c20415d909d9e209203c5f10314816781dc3e6dba2880310bbd17b85ef0682243882914e21ac31906381a745142143db839f7fbcf4383f1c3b8cdc0548c9c84a16f829b else 0x1691c3557c0712aadc434aa01a535420e831ad29606580927282bb25e284767285b5907b4db8b1482306da5f1808fec528a2620c838023707c9fda35851c56e6c40b50c99179b0c241091031693cd9af87b94f66a2418c7e20229251c1dcb14ac52083cfc93d30000021021c8a12237) else (if page < 3 then 0x7e8d519b149b676d86c527e922c099c2416b14ac52b14a28208a2c528b3ca350382286012c45221f2c5204745a65574106034a36eb14835279f00d5823ec524064e4c93b43a50e818fd3d55b8f6d964ec7809b6687c0d6229ea28f33ee7704f35f8c255e566936407a88e54e66f589af else 0x8854c7c7ec4a07b149e3b05e6c52780e6ae323a6e56d2c9dd4f805e84de54fd6a453c9b14ac5208b5d9ab149a184d34a8f1f54bf0b14ac528a1db58888013e8a9ec520a12c52b148175502978c9fbd19c07fde5f0a054090c4a2d532d5dfdb14ac52541c127b148285b149a1687bdb5a)) else (if page < 6 then (if page < 5 then 0x7cec5253eac52b1485d8b149dc7495a4f23544cc6b14ac52322ec52354c24333102074e08ca0103012ab14ac5206f6c52b14a221619db956e39e106e3228544a2c52b14a1fa323c23163a53c0582641b90544f3b14ac5231c58661e5ec522a7c2511e55e3cb14ac52b14ac520a80037 else 0x5e609c83d517a049120b31146c5200eac52b14ac52b14880cb148f6242ba0e401cac52b14ac52b14ac52084ec52b148c6701dac5290cac52b14a329b14ac52b14ac52b14ac52b14ac5232b88ac1e622358849e35967c3a2884c194b148eacb14835106f85abb148bbbb149a380c68bbc) else (if page < 7 then 0xb14ac52b14ac5262442406261e206266c52b149797060ac5237c0de87b74c105992c52b14ac526d0ec52069ac5231dec52b14ac52b14a0d80ef53b623e9f87794ec526276c52117c687689ec528ecec528370a23078ec52b148a5eb14ac52b14ac52b14ac52b14ac52b14ac52b14ac52 else 0x2eec52b1493f1b148c91918c26832b6c523d08c99b14ac528af6c528f1db8b06ce33606ca6e4b14ac52b14a465b14ac52b14ac523082c52b14ac52b14ac52b148a4bb14ac52b14ac525e86c52b148a228f22c52b14ac52b14ac52b14ac52918a7f0092ac529192c52b14a2b68e901f6))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x746c52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b149dfeb14ac5278c4c24b14ac52b14ac522812c52b14818190823c9b14a4fbb14ac52b14a3ca690ac522494585b14ac52b14ac52912ac5268cac52b14ac52b14ac52b14ac52b14a1f6b14a226692e2bfb14ac52 else 0xb14ac52b14ac520202c52b14ac5287b406e45b2c52677ac528f4ec52b14ac52814ac52b14ac52b149cc1b14ac52b1481ca42b53c731c2c523e40d6d037ec526d7db91028d500919d4fc8aa0078b14ac52b14807003ce3f4b149ba53b2a3b8b148c8d09dec5231eac52b14ac52b14ac52) else (if page < 11 then 0xb14ac52b14ac52b14ac52b14ac52b14ac52b148aa9b14ac52b14971ab1480c602600c19d4458c8b82c52b14ac5217d6c52b14ac52b14ac52b14ac528bdec52b14ac52b14ac52b14a766b14a2d34fbec52b1485c3b14ac52690e2965f4245ab14ac52b14ac5231dac52b148d37b14815f else 0xb14ac52b14ac523d2ac52990e66a99a6c52054da0ab14ac52b14ac52b14807cb14ac52b14ac52b14ac52b14ac5291a8f6d6de23346de403693041fc32aec5231b6c52b14813fb14ac52697ac52b14ac52b14ac52b14950100f024db14ac52b14ac52b14ac52b14ac52b14ac521610499)) else (if page < 14 then (if page < 13 then 0xb14ac529102c52b14ac52b14ac5202bec52b14ac52b14ac5210b882ab14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b1485c131cac52b14ac52047ec526dfec52b14a21413c6c52b14ac52b14ac52b14ac52b14ac52885ac52b14ac52b148121b14ac52 else 0xb14ac52b14882eb14a31ab14a4b8b1496d49b8ec52b14ac52b14ac52b14ac52b14ac52b14ac52694ec52b14a292b14ac52b14ac528a62c529a7ac52b14ac52868ec52b14ac523e0ac52b14ac52b14ac52b14ac52b14ac52b14ac52b148e961a3c1b60f76c52b14ac52b14ac52170ac52) else (if page < 15 then 0xb14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b148f94b14ac52b148cb0b14ac5270c874eb14ac52b14ac521a36c521a24f92b14ac52b14811b388ec523e46c52b14ac52b14ac52119ac524e7ac52b14926c890ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52 else 0xb14ac52b14ac52b14ac52b14ac527822c528862c52b14ac52b14ac524e72c52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b148e8bb14ac52b1494f0b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b1480a6b14ac52b14ac52b14ac52b14ac52b14ac527b62c52)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0xb14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac5232cac52b14ac52b14ac52 else 0xb14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52937ec5223eec52b14ac527f2919db14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52) else (if page < 19 then 0xb14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b148c6eb14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52 else 0xb14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b148266b14ac52b14ac52b14811cb14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52)) else (if page < 22 then (if page < 21 then 0xb14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac5270fec52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b148b26 else 0xb14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac5232c6c52b14ac52b14ac52b14ac52b14ac52) else (if page < 23 then 0xb14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac528316c52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b149d60b14ac52b14ac52b14ac52b14ac52b148440b14ac52b14ac52b14ac52b14ac52b14ac52b14a6d1b149fc9b14ac52 else 0xb14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b148e1fb14ac52b14ac52b14ac52b14ac52b148073b14ac52b1494b0b1493ddb14ac52b14ac52b14ac52b14ac52b14ac52b1480a9b1480c0b14ac52b14ac52b1480b1b14ac52b14ac52b14ac52))) else (if page < 28 then (if page < 26 then (if page < 25 then 0xb14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac5208d2c52b14ac52b14ac52b14a42eb14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52 else 0xb14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52932ec52b14ac5275d6c52b14ac52b14ac52b14ac52b14ac52) else (if page < 27 then 0xb14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52 else 0xb14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14882bb14ac52b14ac52b14ac52)) else (if page < 30 then (if page < 29 then 0xb14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52 else 0xb14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52) else (if page < 31 then 0xb14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b148aafb14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b1493c8b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52 else (if page < 32 then 0x4532c522416c52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52 else 0x2c52b14ac52b14a4b0b14ac520616c52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14811eb14ac52b14ac52b14ac52b14ac52b14ac52b14ac52b14ac522412c52))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x20808403e0198403e019008c64223840b202100cc60130038010006402c014004460130058010006402c01400446013005801c008003201600a46013005801c006402c01400446013005801c008003201600446013005801c00800320140044c81640720199902c806401364072019004cc8164032015b203900c8056c806402e009b201900b8056c815c0320178b02580ac01e00c005c0240068b02580ac03600f005c0240069702b805c00f5c06e017003cb815c03e017ae03700f805eb80dc0320179700c805c00f5c032017003ee01900b801f700f806402f640aa01900aca815402a0059501a805400b5406a015002d501a807402b5403a015002ea01d00a80165406a01900aca806402a005aa01900a8017500c805400bd00c805400b42091010804620050018008002200e006002220090018008002200e00600222009002800c002200e00600222009002800c004001100700322009002800c004001100600228804401e00d91047804401f4409e011007c7813c01e0078f027804401f1e02f008803e780bc02200f9e01f008803ef00f804401f1e011007801e7804401e007bc02200f003c480a402200992019004801720110048016480a4012007c8044012007,0xe2a0dfc0dcf0db90d8b0d270cc30c5f0bfb0b970b330b040ad50aa70a780a4a0a1c09ee09c0095c08f808c9089b086c083e081007e107b307860759072b06fc06cd069f06710643061605e705b8058a055d05310502049e043a03d60372030e02e002b102830254022501f601c8019a016d013e011000e300b40086005a002c0000) else (0x135088cd016803c01c00d406402400a4d016807401e00e006a0320124d016807401e00d406402400a4d016807401e00e006a02400a5a80e406a015b501c80d404bc80dc06a033b301b80d4067cc06e035019f603701a80ce5e1299784465c06e01f00c005e02a013003a5c0ae01f00c005e02a013003a5c0ae03700f806002f015009a5c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003abc0de03f017ef01f80bc01fbc07e02f013fe02f013803f780bc05600fde03f01780aff01780ac01fbc05e02b013ca423329088f482a40d2029f206901c80a65006801c00c00520260120022500a801c00c00520260120022500a803400e00600290130092500a803400c00520260120022500a803400e00520260120022500a803400e00600290120022a40d2029012d480e4052027d2039014809ff01b80bc04f520a7014809f901b80a404f4e037013801f7017809c00f4e029013801e9c06e029013ee029013801e9c05e029013e701780a404f780a404e007dc05e029013d08184042011a1020808402384082021008d08104042019c2041010806684042019008e1010806402304042019008e101080740230404201d00cc201d00c80470808403e011,0xe6d0e570df30d8f0d2b0cc70c980c690c3c0c0d0bdf0bb20b9c0b860b220abe0a5a09f60992092e08ff08d108a308760848081a07ed07bf07a907930764073606d2066e060a05a6054204de04af04800452042503f603c9039a036d033e030f02e202b302850258022b01fc01cd019f01700142011300e500b70089005b002e0000)) else (if page < 3 then (0x3140aa04d022d5026811400b8a0490228016a812408a005c5026812408b34092045002d5026812408b4109bd0426b41097d042534108cd0422340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00e006140060020008203e01e00c004140060020008203e01c00c004140060020008203c01c00c00410204101f8086fc0fe03f01bff01f80dc05f7e07f02080fefc08203f017ff02080fc05f0407e02f00fdf810407e037fe04101f80de080fc06e01f8203f01b80be080fc07602f8203f01d80de040f204101cdc80e4052019f20390148067c8104072019b902080e4053e4082039014c101c80a40337203901a8066e4072035014f20350148067c81040720358203901a8066080e406a029e406e02900cf902080e406f0407203700cc101c80dc053c80dc06a0298203901b80d66e1299b02d80ec03e01c00dc0640169b02d80ec03801b80c804c0169b02d80ec03e01c00dc04c016b701f80dc04ff80dc04e017b701b80cc02fdc06e03300bee033013805ff01b80cc02ff80dc0660279a84a66a119,0xc960c670c390c0a0bdc0bad0b7f0b510b3b0b250b0f0af90ae30acd0a690a0509a1093d08d908750846081707e907ba078b075d072f070006d206a406760648061a05eb05bc058e05600531050304d504a60477044a041c03ee03c0039303650337030902dc02ae0298023401d0016c013d011000e100b300860059002c00160000) else (0xc205102780468813c092011e205102781268813c09a011e205102781370814409e04da78447881bc0a204fa703380bc050027812808c00ea703380dc050027812808c00ea703380dc05e028013c08c00ede04f023803f3c09e04b007df027812c01fbc0be04f025df027812c08f4d0a0d3426b4d094d342334d088d3019806c028013409404400653019806c02e014009a04a00653019806c02e013409404400653019806c02e014009a04400652c22f4a06501a80b404e02581080159604f026812f5813c09a04ba4850692129a48447c81a40b2049e20690288127081640a2049a401a00b00500248118088008a403200d0058028012408c044a403200b00500248118088008a403200d00500248118088008a403200d00580248118088008a403200d0058028012408c008a403200d00580280124088008c902c81240139206902c8127240d2051024e902c814409392059024811748144092045d2051024811f1c0ae047003e3813c08e007c702b813c08f5c09e047003e3812408e007c702b812408f5c092047003e3813c0920479e049023801eb813c092047b2055024811688134092045c502a811400b8a04d02280172813408a005,0xdc80d9a0d6c0d3e0d100ce20cb40c9e0c700c0c0ba80b440b160ae70ab90a8b0a5d0a470a310a1b0a0509ef098b092708c3085f084907e507b607880772075c0746071806ea06bc065805f40590052c04c80464040003d103a203730345031602e802ba028b025c022d01ff01d001a101730144011600e800ba008c005d002e0000))) else (if page < 6 then (if page < 5 then (0xfa05d02a8077740ba055026fd02e815409bba07d0308177740c205d026e102e813403bf40c205d026fd03081740abf40ba05b026fd02e816c0ab840ba05b026d601b007802c81580a804800c6c81e40b2019f20590248067640c205900cf90308164033840b204900cf90308164093e40b205500cd902a8124033e40b2055024e102c8154033e40c205902ae102c8154093e40b205700cd902b8124033e40b2057024e102c815c033e40c205902be102c815c093640ae05500cf902c815c0ab640ae055024e102c815c0ab57088e102f81640af5606b01d80bc05802b811802ddc0ae04700bdf02b811c02f550a0d54223840ba05902ad501a807402e01600aa0520225501a807402e01540a404400a5501a807402e01600aa04400a7502c815408ba605b02a814ed815c0aa053a803400c00510270130090010d10388144023a20610288047881840a2011d10288124023a2071028812788144092011c205102480478814409a011d1030814409b840a204d008f1030814409b4409a049008f10288134093840a204d024e881840a204f,0xc880c5a0c2b0bfd0bce0b9f0b710b430b150ae70ab90a8b0a2709f809ca099b096d093f091108e308b508870859082b07fd07cf07a107730745071706e906bb068d065f0631061b05ed0589055b052d0517050104d3046f040b03a70379034a031c02b80289025a022c01fd01ce01a001720144011500e700b9008b005d002f0000) else (0x5bc2d36f0afdb81dc07e03801bc0d40660275b81dc07003781a80cc04e0177781bc09e02fef03f81bc09ffc0de04f017ef033813c05fbc0d604f017f781c40de02fe206f02780bf881bc0ce02fe206f03580bed21178103c81c40d36807401e00e00690330190091d206902480a7a40f2069014f90348124053d207103480a7881a4092029e903c81c40d3e40e2069014f903881a4093e40d2065014f10348194053c40d2065024f9034819c053e40d2067024f1034819c053610abd8429b610a0d8426b61094d8423361088d801c006102f01700b00500105801c008003081780b80500105801c008003081780b00500105801c008003081700b00500107081840a2021e10308164043c20810308166040c2059010f081840b2051c20590288086040c2059028e102e81640430206102e8167081740b2051c205f02c8146be159af03780fc06002f81680ac04edf03f81840bfbe06102f813f0817c09e01ffe06102f813f7c0c205f02bff030817c0af840be057027ff030817c0b7f40ba04d00eee81f40ba055,0xc3b0c250c0f0bab0b470b180ae90abb0a8d0a5f0a300a0209d409a60990096108fd08ce089f08710842081407e507b70789075b072d06ff06d106a30675065f06490633061d060705f105db0577051304af044b041c03ed03be038f03600332030302d502a60278024a023401d001a101720144011600e700b9008b005d002f0000)) else (if page < 7 then (0x2f80fc03e81e80e806c02e00f2f80fc04001f40e806c02e00f3f410207d01efe82040fa0758103e81d40bb0207d03a81b7e81ec0ea05dbd85bef40fa03f01ec0e406a02d00ebf81f40f603bfe07d03d816ff81f40f606bbc8506f2129bc8446f00f804001e40ec0740340162f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f803c81d80e806802c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3e40f205901cfc81e40d2039f903c81a40b3f208103c8167e40f207502cc081e40ea069bb03d80fc07703901980ac036f703b819c06fee07f03b815ff81dc0ae037f703b81cc0afee07903b80dfdc0f207702bf903b815c06ffc0f207702bdd42d37508bfe83d40fa075ba03d00f807803a81c80c8054f503a815406bea07d03a80d7d40fa07502afd03a815406bea07903a80d7d40f207502afa81f40f2075fa07903a80d7e81e40ea055fa07903a8197e81d40e6035f207503980d7c81d40e6055b88506e2129b88466e2111b803c010007103701b00d0030b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103601a00a00308103881a40a3020710378147881bc0d2051,0xdd20d6e0d0a0cdb0cac0c7d0c4e0c200c0a0ba60b780b4a0b1c0b060af00ada0a760a1209ae094a08e608820853082407f507c607970768070406d506a606780649061a05eb05bd058f05790563053404d004a104720443041503e603b70388035a032c02fe02d002a20274025e02480232021c01b8015400f0008c005d002e0000) else (0x9d04c825410ba00b0050024411c08c04458028012208e0460220021a00a004882381180880086802c012208e0460220021a00b005002441180880086882c4122011d10508244023620a10488047441620a1048e8824411a011d1048823c023a20a1048823f4412208f046d7027812008f045021801d9c09e048023c1140860076702b813c090047822801d9c0ae04f023c1140860076782bc11e00fcf047821c01f5e08f043803f3c15e08f043e7827c11e087cf048823c01f9e09f048823ebc13e091047c8823c10e00fcf048823c10f5e091047821e7c12208f043e4822410e009c9054822410f0104081840830104081c40830207103081060208103c81060208103c8186040f2061020c081e40e20418103e81840830207d0388106040fa079020c081f40f20618082040fe0618103f81840830207f03c8186040fe07d020c081fc0fa061bf8586fe141bf84a6fe111bf03f810007f03d01d80bc03ebf03f810007f03b01b80bc03ebf03f80fe07a03b01b80bc03eff03f81ec0dffe07f03d81defa161be8536fa141be84a6fa111be02000fa07a03a01b00b803cbe03f010007d03d01d00d803c,0xd4c0d1d0cc70c710c1b0bc50b6f0b400b110ae20ab30a840a550a2609f709a1094b08f5089f08700841081207e307b407850756072706f806c9069a066b063c060d05dd05ad057e054e051e04ef04c0049104620433040403d403a5037603470318030202ec02d602c0025c01f80194016501360120010a00f400de00c800640000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x708304142021e10508244043c20c1050824784142099010e08284132021e1060828413342099048808784142099048e08284132091e10508274123820a104e82478414209d04ce0828413a099a104e8264123c20c1050827f8414209f048e0828413e091e1050827c133820a104f82668413e099048f08364142099c105c8284133b00b8050026412c0940446c028013209604a0220031b00b8050026412c09400c6c02e013209604a0220031b00b8050026412c08800c6c02e014009904a0220031720a104c8066e4142099044d0826412a019d9050826412b720a104c825684132095044dc826412e019a104c825c033b20a104c825ee414209904bd0826412e089a104c825c12b6c09e04c025c12408600b6b02d813c097049021802dae097043805edc12e08700beb82dc12e087d704f825c10f6e09f04b821edc13209700beb82dc132097d704c825c10f6e09904b821e7c132097043da02701300950490210029aa0b504a80575416a095042ea82d413a095d504c825402b6a09904a80575416a09904acc825410a015d504c825410b6a09904a82175413a09904ada8274132095,0xd1f0cf00cc10c920c630c340c050bd60ba70b780b490b1a0aeb0abc0a8d0a5e0a2f0a0009d109a209730944091508bf0869081307bd0767071106e206b306840655062605f705c80599056a053b050c04dd04870431040203d303a403750346031702e802b9028a025b020501d601a701780149011a00eb00bc008d005e002f0000) else (0xb7059829c12fee0bf05b82cfe41ea0b905afa02f01700b50590290129780b805a82c814809401a7a02f01700b50590290069e80bc05a82c814809401a7a02f01700b50520250069ea0b505980d7d416a0b304adc82d4166035b905b82d4167e40b605a02cc1440920197902e816c0b30510248065e60bb05980cfcc16e0b3019dd82dc166033f305d82dc167e60bb05a82cedc16a0b3019f982dc16a0b3bb05b82d4167e00c005882b81500900187f83bc17e0afbe05802bc1540a604700bbb817c0b005782a814c02eee05802bc1540a604700bbb817c0b005782a811c02ebf057829c05fde0af055829ebc1560a7047fc83a41720a9e805c02c01520a60520222e01600a90530290110028e805802a414c0a404400a3a01700a90530290110028e805c02c01520a404400a3a41720a9014f482c4152029e9054829c053720a905380a6c41520a7014f302d81500a7051021804dcc0b6057029c1440860135b829c10e027af053821c04fce0af053821edc15e0a7013db82bc14e087e7054829c04f520a7043809f9c1520a7043db82a414e027e705b82a414f6e0a9053821ebc1520a7013f382bc1520a7af054829c10f6e0af054829f901680a80528288108024c0050827813809804800838014209e04e0260120020e0060028413c09c04c0083801800a104f0270120020,0xf680f390f0a0edb0e850e2f0dd90d830d2d0cfe0ccf0ca00c710c1b0bc50b960b670b380b090ada0aab0a7c0a4d09f709c80972091c08c608700841081207e307b4075e070806b2065c060605d705a80579054a051b04c5046f0440041103e203b303840355032602f702c80299026a023b020c01dd01ae0158010200ac00560000)) else (if page < 11 then (0xd5066832418b0006082f81780b805802830417c0bc05c02c014004080030417c0bc05c02c00810006082f81780b00500102000c105e02e01600a00204041820a1020c041820b1020e082c41420418083041620a1c105c82840830106082f4143820bf0508106020c105f82870417e0b9050e002fc1740b6057027807dfc0bf05d02d815c09e01f7f82fc15e03fff05f82dc07ffe0bf05b82bffc17e0bb01fff82fc1760afff05f82ec16ffe0c105f82bf0417e0af04fff830417e0b7c105f82dc13f820bf05b82bffc1820bf05de082fc1760afc105f82ec16f0107c8304173800b905b02d015009801c7c82e4132039b90548264073f20b90548267e41820b904cfc83041720a9f905c82d4073f20b905a8267e41720b5054dc82d4152099f906082e416b820b905a8267041720b5054fc82e416e099f905c82dc153720b70548267e41820b905bfc82e416e0b5b905b82d4133720b705a82a7041720b705aff83dc17e0b7f907b82e416f7c0b805b82c814c09601b7b02f81700b7059029806dec0be05c02dc16409601b7b02e016e0b2053025806dec0be05c02dc14c09601b7b02f816e0b2053025806dee0b705980dfdc16e0b304bfb82dc1660a7,0xdec0dbd0d660d100cb90c620c0b0bdb0bab0b7c0b4c0b1d0aed0abe0a8e0a5f0a0909b309840955092608f708c80899086a083b080c07dd07ae077f0750072106f1069b066c063d060e05df05b005810552052304f404c5049604670438040903da03ab037c034d031e02ef02c00291023b01e5018f013900e3008d005e002f0000) else (0xef068833c197d80dc06803341940c402676034019a0ca0620230099d80dc068033419408c02676037019a0ca0620230099d80dc068033418808c02676837419a0c5eb067832c097b60cf065812fac1b60cf065f5833419604beb06d8334197d60cf066832f6c19e0cd065f403601a00c90630310111d00d8068032418c0c40246c03401920c60620220091d00d006483181880880247403601920c60620220091d00d8068032418c0880247403601a00c90620220091d20c90448127a41a20c9024f4832418a049e9068832418bd20c90638127441920c7024f483441920c7e9064831c18ba20c906383174419e0c9063f3035819c0c8063830808dcc0d6064031c18408602373035819c0c7061021808dce0d7063821f3c18e087023f3833c18e087d7067831c10f920c7043811f9c1920c7043eb832418e047d7064831c10fce0d7064831f3c1920c7023e7832418e087e7067832418fae0cf064831f901a80cc0628308108044d5062821408bca0d506282173418a085022f2833418a085d5066831408baa0cd0628217941aa0cd062e4831410a045e5064831408bca0c90628217541920c5022ea832418a085e506a832418b9a0c90628117341920c5042f283341920c5,0xe300e010dab0d550cff0ca90c530c240bf50bc60b970b680b390b0a0adb0a850a2f09d90983092d08d708810852082307f407c5079607670738070906da06ab065505ff05a9057a054b051c04ed04be048f04600431040203d303a40375034602f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 14 then (if page < 13 then (0x3e41c20d906af083641aa0c9e106c835c193f20d906b8357841b20d706afb03781b00d7069031812dec0de06c035c1a40c602b6f03601ae0d206302580adec0de06c035c1a409602b7b03601ae0d206302580adec0de06c035c18c09602b7b837c1ae097f706b834c12fae0d3063825fdc1ae0d3063fe83d41ba0d5f406e03601aa0d20620153d01b80d806a8348128054f406c03541a40c404a0153d01b80d806a8310128054f506a82540abea0d50628157d41aa0c504aee835412a055dd06a831412bb20d50628257741b20d504afa83541a6095d5069831412bea0d50698317741aa0d304aee83541a60c5d706a834c0a7e60d706a834f6c1ae0d5069f8034419c0cc06402400a1e00e00688338198090028708344122051d106482440a3e20d10648147841a20c9028f08344192091e10688334123e20e106883374419a0c9048f0834419a0c9e1068833c0a3c20d106782474419e0c9028e8833c192091e1068833c193c20d106783374419e0cd064f703781a00cf065031809dbc0d0067832818c08e02777034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809ddc0de067832818c08e02777837c19e0c7ef06f833c1979e0cb063823fbc1a20cf027f7837c1a20cf,0xe7e0e4f0e200df10dc20d930d3d0ce70c910c3b0be50b8f0b600b310b020ad30aa40a4e09f809a2094c091d08ee08bf089008610832080307d407a507760747071806e906ba068b063505df05b005810552052304f404c5049604670438040903da03ab037c034d031e02ef0299024301ed0197014100eb00bc008d005e002f0000) else (0x1f20f107481a7e41e20e9064f483941920a9f90748394153f20e90728327a41ce0a9034f4839c1920a9f9074839c153f20e90738327d81dc0e8073831814c066f407603a01ca0c40520192000e106f03701b00d00307083781b80d806802800c10007083701b00d00500182020e10508186020e10688186020e10688287841ba0d1050f0837c1420618083841be061e106f8344143c20df06e8286020ff070837ff81c00df06d033813c05eff06f833c13ffe0df06b817ffc1be0d704fef835c19e05fdf06b833c13ffe0df06b833ffc1c20df02ff0837c19e09fff070837c19fc20df06b827ffc1c20df06bf0837c1ae0cfff070837c1b7c20df06d833f801ba0da06a033013805cfc07003741b40cc04e0173f01ba0da06a033013805cfd06e83540bbfa0dd06a8277f41ba0d5066fe83841ba05de106e83340bbc20dd0668277f41c20dd066f083741aa05dfd07083741abc20dd06a8337f41ba0db06aee836c1aa0cde106e836c0bbfa0e106e836f841ba0db066f083741b60d5fa06f03701b60d2065016b6419209902cfc8364192059f906c83540b3f20d906a8267641aa0c904cfc83641aa0c9,0xd4d0d1e0cef0cc00c910c620c330c040bd50ba60b500afa0aa30a4d09f609c6099609660937090808d808a9087a084a07f407c5079607670738070906da06ab067c064d061e05ef05c005910562050c04b604600431040203d303a403750346031702e802b9028a025b022c01fd01ce019f0170011a00eb00bc008d005e002f0000)) else (if page < 15 then (0xf907b835c0eff20f706b82dfe41ee0e705bfc83dc1ce0d7ff07c83dc0effe0f907b82dffc1f20f706bff83e41ee0e7f907b83cc16ff20f7079835ffc1f20f7079fe03e01ea0f207203500e9f80f807a83c81c80b403a7c03d41e40e406a02d00e9f80f507903901a80b403a7e03e01ea0e406a02d00e9ea0d505a81d7d41ca0d503afa83941aa0b5fd07a82d40ebfa0f506a82d7f41ea0e503afe83d41ca0b5f907a82d40ebf20f506a81d7e41ea0d505afc83d41ca075f907a839416bf20f50728357f41f20f503afe83e41ea0b5fd07c83d41abfa0f507982d7f41ea0f306afc83d41e60b5f907a83cc1abfa0f907a83cfe81ec0f407983481640728083c41620718083c41a20b1f107482c40e3fc0f007783a81cc0ce0377803bc1d40e606702b80ddde0cf05781bffc1de0af037ff83bc19e06fff077833c15ffe0ef07381bffc1de0e7057ff83bc1ce0cfef075833c0dfde0eb06782bffc1de0eb037ff83bc1d60afff07783ac19fe20ef073833fc41de0eb067fd03b81d80eb06502a80d5f00f007483981c80c8034748324152069f907482a40d3f20e906481a7e41d20c9054f883a4192069,0xd480d190cea0cbb0c8c0c5d0c2e0bff0bd00ba10b720b430aed0a970a4109eb099509660937090808d908aa087b084c081d07ee07bf079007610732070306d406a506760647061805e905ba05640534050404d5047f042903fa03cb039c036d033e030f02e002b102820253022401f501c60197014100eb00bc008d005e002f0000) else (0x4041fe0fd07cc001fe0fa07b03b81bc0be8003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f7f83bc17e07fff07b837c17ffe0f707781fffc1ee0ef05fff83dc1de0dfff07d83dc17ffe0fb07b837ffc1f60f7077c041fe0bf03fc041fe0ef05fc041fe0f705fc041fe0f7077c041fe0fb077c001fa0fa07a03b017807c8003f41f40ec06e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807cfd07a82f40fbfa0f506e81f7f41ea0dd05efe83d41da0ddfe07e03ec1e40ea06d02ebf81f60f2075036817407afb07982ec0f7fe0fb05d81effc1f60eb05dff83ec1e607bff07d83cc1b7fa0fb07581eff41f60eb05dff83f41f60ebff07e83ec1e70007c83d81e80e806c01e2000f907b03d01b00b803c7c83d81e80e806c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c4041f20e905cfc83d41d2079f907a83a41730107c83d41d3f20f707482e6020f907b83a7e41ee0f503cfc83dc1ea0e98083fc1f20f7f807b83c81cc0d605b01dbf81ee0f2073035816c076ff07b82dc0effe0f706b81dffc1ee0d705bff83dc1ce077ff07b839c16ffe0f7073835ffc1ee0f305bfc83dc16e077,0xee30eb30e5c0e050dae0d570d000ca90c530c240bf50bc60b970b680b390b0a0adb0aab0a7b0a4b0a1b09eb0994093d08e7089008610832080307d4077e072806f906ca069b066c063d060e05df05b00581052a04d3047d042603cf039f03700341031102e202b202830254022401ce01780149011a00eb00bc008d005e002f0000))))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then (0x3be05eee8373ba05cec8363ae0d6eb815baa054e9834ba6052e881439e0cee7813b9a0cce5832b92048e3831b8a0c4e28113820c0e081037e0bedf80fb720b8dc80e36e0b6db80db6a0b4da80d366032d782bb5e02ed482a352028d3829b4e026d0828342020cc82632e096cb805b2a014c8824322010c7823b12088c48022000ff07f03f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407103801be0dc06d83681b20d706a034c1a00cc06583281900c70622020fe07e03c01c00c00404041fc0f807803801800808083e41820818083e41c20c18083e41e20e18083f41e20e18083f41f20818083f41f20c18083f41f20e18083f41f20f18083fc1c20818083fc1f20818083fc1f20c18083fc1f20e18083fc1fa0c18083fc1fa0e1,0xb320b1c0b060af00ada0ac40aae0a980a820a6c0a560a400a2a0a1409fe09e809d209bc09a60990097a0964094e09380922090c08f608e008ca08b4089e08880872085c08460830081a080407ee07d807c207ac07960780076a0754073e0546034e02f702a002700240021001e001b001800150012000f000c00090006000300000) else (0x7802d80e0036fe05a01f8069e00b403800d3f815c07e0177802b80e002efe05401f8051e00a803800a3f814607efe03f008fc0146070f0038008ff813007e00c7802600e0018fe04981fbf80fc013f004981c3c00e0013fe04801f8021e00900380043f811607efe03f002fc0116070f0038002f3811604efd07b832c0fa077025fd834c19607b029812fe41820b703c810406ffa0d305981f40a6033fb06982cc0f6053019ff832415e07f02480bffc1920a903f8124053fe0b705481fc06e029ff05a82a40fe035014fc83241320790248067d418209903a8104033820bf04c810407e019ff05782640fe02f00cff82a413207f01480671415209902280a4033fe0fd04881fc0fa011fd06a82440fa055008e983341220530268047841820910308104023820b30488104066011c10548244082029008e4825412204900a804601080402080ff83fbfe07efe83f3fa07cfd81ebf2078fb83dbee076fa83d3e20f0f783bbde06ef483a3d2068f08383be0de,0xb930b640b350b060ad70aa80a790a4a0a280a0609e409c2099309640942092008fe08dc08ad087e085c083a081807f607d4078b074206f906b00667061e05d5058c054304fa04b10468041f03d6038d034402fb02b20269022001d7018e01770160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000)) else (if page < 19 then (0xd404a005ca029012d2025002ea029012fe01f00bfc02e00fba01d00aed816eec0773e01fb603bec03f6c03bd80763401b3401a0059a011006f402200d8803400b1c02e0079c02e0078e00f003ce00f003dc01e0078e009003ce009003dc0120078a025002c500a80162803400b1401200594012005a802400b0e00785002f002f02377eee36dec4358ff03f00fc07cfe07c01f80f1fc0f003f01c3f01e007c0387c03c00f0070fe07001f80c1e00e00380183f81ac07e02b7c03580f0056f006b01c00adfc0d403f0153c01a807002a7f03380fc04ef006701c009dfc0cc03f0133c01980700267f03200fc048f006401c0091fc0c303f7f01f8087e00c30387801c0087fc0c003f0103c01800700207f02d80fc036,0x8ac088c086b084b082b080b07ec07cb07b607a1078c077807650751073e0729070806e706c806a90688066806470627060805e705c705a80587056605450524050404e504d004bb04ab0493047b04630434040503d603a703780349031a02eb02bc028d025e022f020001d101a201730144011500f300d100af008d005e002f0000) else (0x62825410b4a095042e2822410b2a089042e1028812408a04302121c10bec0e6053ee073019f503980cfd81d40e7dc0ea073fa06d026fd0368197881b409bf40e206dda06b026fd03681af5812c057ec0de06bde067013e9033809fac0d7ce067e5032f3035f3033f3032fb02d812fd816c0a77c0b604bbe05d02dfd01e80d7d01a8077e810407b0407a01d8203d01afa03b01ac101e80efb01980aff01d80ce080c4023880a402304062029c405e01182031017e202f014f681b6f407b62031da00dda03df401bb404b28037d012ed018fa031da02bac01be80aeb012d580af580bc0574a025,0x72f070d06eb06c906a7065e06490628060705e605c505a4058305620541052004ff04de04bd049c047b045a04450430041b040703f303df03be039d037c035b033a031a02f902d802b70297027602560236021501f501d401b401930173015e014901340120010c00f900e500d200bf00ab009800840071005e004b003600150000))) else (if page < 22 then (if page < 21 then (0x1620a9048e082c4153e20b1057d882bc123820b1057d882bc153d80bc05802a814808ced046f682f6f411bda0a5a5046de8297b41636208dbd058d88297b41575608dbd055d58296c4157d60bb055f582bc157760af055f2829410b6a0a5042f282a414b520a5042da82a414bbe0bf04fdf827c12f3e097047ef828413f7e0a104fd0827c11fba09d04ade827412b3a095046ee828413b4209d04aed02e813c09c049022b6c177b609fbb04fed8276ec13b3e09dcd04e82373411a085cd04882367412208d9104682171c14e087c704b821e9c12e087c7047821e9c11e08797047821f1c112087a7044821e5c1120878f044821f1414a085,0x7bd079b077907570735071306f106a80693067e06690654063f062a0615060005eb05d605c105ac05970582056d054b0529050704e504c304a1047f045d043b041903f703d503b30391036f034d032b030902e7029e02890274025f024a0235022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x12805401a00700290130023701a00cd0650310099e60d3059fd83cc1a7ee0f3059fb83cc1a7f60f7079fa83cc167ea0f3069fd83d41e7ee0f5079fe83b419bda0e5066fe83b41cbda0eb066fe83b41d7f60eb055fd83ac197de0eb055f783ac197f60ef075f3831c14fee0e7053fb839c18fde0e7053f7839c18fee0ef073f4839c14fd20e7063fb83a41cfde0e9073fa839414bea0e5062fa83b41cbd20e5062fa83a41cbda0e9072f903a81cc0e4061028bcc1d7e60e7eb073f98397ac1cbce0e5db069832fec1ba0dbdd06d832f7c1ba0dbfd05e82d7f41820bdc105e82d7f417a0bbbd05d82d70417a0bbfb05d82ceec1660abfb05f82eefc1760abbf05d82cfec17a0bbf10588247c41820b1c10588247c41620a9,0x8b5085e081507f307d107af078d076b07490727070506e306c1069f067d065b0639061705f505d305b1058f056d054b0529050704e504c304a1047f045d043b041903f703d503b30391036f0326031102fc02e702d202bd02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000)) else (if page < 23 then (0x1a00cf06102c01440a0049024411408800876828012208e0440043d01700b504a02340690007883b81d00d00386c033c1920c706102e016c0b50510278132092045006002d4c064831410a06c02e01540a004d0065c01e008003881b00a004901800a6000f907b03d41ca0d805c01e3f41f20f507503981840a2d404201d00b805802a8110048014006002000bf20f507503981840b50514001fe0f907903901bc0cf06102f814409e04e024811407e8003fc1f40f606782f80fd9009003401600a004902200c00400110060022000ff075837819e0be04f027012408a03f7a03c81700b605a82bc1560a204900d0065ee0f207503901840a705177039817c0b605802bc1540a805100b804dfa0fb075836813c09c049022a000fd07b83d01e60b805a81f00690007f83e41e80f306c02e00f11106401a00b00500248118011dc0be057829811c02ed0050024411c08800873035819c0c706102180ae04f8003fc1f20f406c035c170078b00578280132091046021c021f20d505e02e016a0a404c80d36019e0cd06483181880880247d83d41d40e607203081456007002000fa06102f014009a0208003041780b8050010007e037f405c02d416409401a61028813209204882281134c07403601920c604401b00b8055028013409000c8003fc1d60de05f02bc13c09c04902280fdfe0fb07582781380920457403601ae0c9062022010e048c906102881320920450226000ff07c83d81bc0d806102f81700b505101f80f1ea0ea07303901840b30517b03781b00d704b021c0ac047d806b82e0140099048821c031fc0c105881f80de04ff007782b80de04fd706102881320970490228109b00d705c029c1400990438062500a803400e006a0300148022680b403a00e006a03200a7f83f41f609e04e0248115f40be05e02ec1640aab803c0100071028013c09a030017c4416809803a00e006e035013809004001900a0022c00e004001840bc0550280082fc0fe04001fc0f406102b80f806fc80d4066032016808403a01100780380120054a41e008003881b00d00500187e83841ba0ba04f02481152805401a007003501800a404d4806401e40d0057028013c092008a0030008203e01a80c0052020a003000fe07d02080f806002088024009e04d0178080023dc0da05f02c015e0a604f027012402e,0x1a951a0b19c21979192f187117f31782171e16c8163115db151c14c5142e13a3131912c3123911d611651101109d1054100b0fa80f440ee10e7e0e1b0dc50d540cf00ca70c510bac0b210acb0a680a12096d091708b40851080807cc0769070606a2064b05f505ac053b0496043203c1032b02c70271020d019c013800d4007d0000) else (0x8003f41f40e106682f00f90007f83d81cc0e406f030817c0af051027813809204501fba01840b805b82c01520a204902281100288802400d205001800a404a020008f603841b60d0067833411804c8003f41f40f406e01f3f41e80e80728310148064de05f028013e0960474a015006801a80c005201900476839c1700a904400a3c016a0b004c82200f207003481276016a0a004c8258110018a603300d806102d814009e04d0067c832416a0a90530220051c00d106002000c205c02c010407803801000478018008003081700b005002080f00700300104401c20d106480c00400110060022800c0040010407c0380107e83e41820be05e02e01600a097045021006e017c6053025811c088043f2835413208c0440214009fa0f906082e01600a00204001820b8058028007a035ff07c83dc13c097049021802dd40b305702ac14408a0157803ac1d20c805401a3c81ac0d4069830812405702ac001fa0fa07c83b01780b503e6f834419e0a604b022010fae0c9053026411c088043c001fe0f907383601920b803c52019006802b81400920440047703781a00cf06502b813c090045013805e011e106e835417409e049022ba01b00d006683241100850245f01f808003e81e80e805cbe03f010007d03d01b00aa03cd806803341920c60440214091840a204f824812208f0450213081520a204c8248114089cf064831c1840a20490228109f20d505c02d416409901a77031c17c0af04380ba000f907503a01cc0d806102e016a0a203c4a4120050018008002200c0047d82d81660a204900cbb019e0cd06503241180850266a8334148094046022010a004c20510248114084003f603701aa0d0066832411804cf907a83c81d40e606a8308145ec0de06c035c18c099043815a000ff07903981c80de067830817c0a204f027012408a03f7903981c80cf066832c1840a2f00570240100071036014009e0300178098040011ec06e033c19a0c404601333c19a0cb05d027813809204566832418a0c20510248114086f405e02e016a09904280d3601a00c906302200e2069014fa03541780b805a8214069920c2051024812208a044f7033c1840be05a82c015e0a5051024811402e,0x192c18d51816178c171b16b8166e161815cf156b152214b2145c13eb139512fe126711f6119f113c110010b71061100b0fb40f510efb0eb20e4f0deb0d950d3f0cdb0c770be00b8a0b270ad00a6c0a0909a6095008ed0897084e07c3075f071606b30650060705a4054104de041f03bc031802c2025f01fc01a6014300ed00970000)))) else (if page < 28 then (if page < 26 then (if page < 25 then (0x5e01f008003e81e40d005502480e2980cc03e81b00aa04d0248046980cc03601700aa04d0248046f00f806482000f20740288124071f20f106082f01400990207c83601ae0b704c8250110018e806b83541920c4044021c091f20f405e02d415209401a7c83a019e0cd06483081440990490228091840b7051026412e09204502135419a0a904a02301100850027703b415e0a604700bbfc1f20e106e03601a00cf0307703841ae0d0067832411c04eff07c83781b00d706302580add00af05482901100870147c83c41aa0cd0648220091d00c205b82bc1520a204c824811408801450018008002080f0070019008eb0344de01f008003c81d80d005701c0067b01be0dc068033c19a08f0460133e41b00b7050026411008700c5341f808003e81d00d805c01e4001f20f4074036016a09903c60026010005802080f00700300100064028008a6830010004101e00e00600208003fc1f20e806c02e016e078f906483081700af054828812408a04400a2800c0040010407c03c0180067401600a0048823010e010d506682f014009d04a7a02f01700b505482500690007c839c1b00d706482e00f1fe0f707503901ae0c20514001f20f406c03241700a903c7c83701aa0c906202500ea054f106e035419a0c904601325206c01e00c00540240067e83e41e80ec070837017807ca603300b80500268128089f00c004001e40ec07402c010407c03c01c00c3621a27fc1fa0fa07c83b01780b503e7e83cc1780b705a82a4069fa0fa07a03b01c20bc03e7402e01520a604400a3601ae0c105c027c13208800c7f83e41820be05e02c0140099d506482ac132088042e482ac1400910470042f80fc03e81e40d805c02a8106980cc036017009a0490220047fc1c20df05d027012408a8003f41ee0f305581f3e41e20ee074038419e070ff06782f815e0a6017003fe41b00d706102d41440a004c824812208a00c52019006802c014009a04900880171816e0a604c8238110087e806102e015e0a9051024811408801468033c15e0910460220021920c2054828812408a044f4036019e0cd064822010a048,0x182317b2174e16ea1679162315c0155d1507147d141a13b7136e130b12a8124511ef1199110f10ab109310220fb20f4f0eeb0e870df00d8c0d280c9e0c3a0be40b9b0b450ae10a8b0a2709c4096e091708b4085d07c607ae074b06f5069f065605f30590054704fe049a043603e00396034002ea025301e2018c010f00b900630000) else (0x1740b4a0a204f008803d748b520a20115d02d382880456a0afe09c00e5a62be82700395f8aaa09200957c2a982480255501140840050012aa022810c00a003552045002ba083c81e007203876a3a083c80e5d0c1e0070e8471707503980d4066e8071507503980d4066e8470307303900cc064e2c6ed07201933018dc17403acbc63505d00eb451984184042d1065f061010b771b141b405aed60fe03f76a3a1f14376eec362eda359eb2345e6031ce5e31be38308e36307e34306e102eae0e2e9e0c2e8da62bfda42beef03681b00d706a031818409604901580a58009004001b40a004101c0080022008a0030008203e01b80d4060020cf06482bc1400910440042000f907403841aa0b803c01d7401840a9051028013a0910084b815c06e02080c005e02a00f80463009802c00e006a02000c804400bae0cf05b829811c088043df81fc08003f81e80dc05e01bee01800ba05a02a013007401e00e00480151804c00e006e01f00c80500220089402a00d004901c00d4052011f006a03300fa0740380160092014008f083541780b505002741193405a02540e803c01c00d4048019bc05c02d414809403e81e40eb80098040016008203c01c006402801100452019006802c01540a004900880175419a0a904a0230110085f0070836018c09603c81dc0e0037e5813c09bfa0d5050027412808cbe03f00fa079036015409a041f006601f40dbd00b80548234110028,0x1081103510030fd10f9f0f6d0f3b0f090eca0e8b0e660e270df50dd00d840d380cec0cba0c880c560c240bf20bc00b9b0b830b6b0b530b3b0b230b0b0af30adb0ac30aab0a930a7b0a630a4b0a3309a9092c08c80872080e07ab073a06c90673060f0585051404b0043303dd036c0309027f020e01b80148012500dc007800490000)) else (if page < 27 then (0xf506a033018a0c2042015409bb301b80d7d41ca094046022010be00ce057025c11e0709a03c013209504281e40e005502080e0053fe0b005782a814c08e0177e83d41d40e606a8308145fe0d806b834818c09602b7f83e81780bb05b82a8067fe0fd07a03b01b80bc03e78035016809c04a82100e1ae0c905002641280880438063e01c008003c81d00c205c02c015c0a004f01c00dfe81dc0ec075836c19e0aa0357802f017009904281e40ea07002afa03c01780b804c82140e0034d380bc053f00c004001e40ec05802a810407c03801a80c25c0ae01f00f406002f013003bc01ac0b604b823c10c070ed06802801220880086c02dc14009904a02200310007e83b01aa0c505e02540f9fa0fb07303901840b305102781380920457f038018008103ceb834019e0c90620264110048f607982dc16a0a604c825806d0007e83bc1d80e607203701840bc05101f2000fd07d03b01aa0bc03e7403541a00c906302200912e05701b807c03d01800bc01de80bc05c82dc16a0a404a00d3701a00cd0588154092045bb81c80d406603201080455103901a80cc064021008aa80d405a01d00b805602200f007002400aba82a80d403a01700ac04400ab482a80d403a01700ac04400abd816807401e00e00480156902d00e803c01c009002a520e603b01b80d0067023009a2206c01e00c00540240065040d803c01800a804800ca082780bc03e010007c02c00ea082700b803c010007402800cbc82700b803c010007402800c9482700b803c010007402800cb082700b803c010007402800cbe821808c02600b0038010007a6821808c02600b003801000788821808c02600b0038010007a0821808c02600b003801000794821808c02600b0038010007a6821008802400a003001000588821008802400a0030010005aa821008802400a00300100059a821008802400a0030010005a0821008802400a0030010005bf821008802400a003001000594821008802400a00300100058c821008802400a0030010005b0821008802400a0030010005ba85a9051027804401eba45a7051027804401e,0x1800179d177a173116e8165d160715b1155b150514af145913f6135212ef127f121c11f9116210fe10a8105f10090fa50f1b0edf0e7c0e190d8e0d370ce10c7d0c1a0bc40b6d0b160a8c0a2809c4096d091608b2085b080407a0073c06d80674061005ac054804e40480041c03b8035402f0028c022801c4016000fc0098004c0000) else (0xa703380dc05e027813408c00eb0833018008002e014009a04402080e00414c0a0033018008002e014009a04402080e00414c06601700a004d02200c6c20f404e01f00ea07203501980c806102d015009a04201d008804001e00900300140069a02d00e803c01c00d4048009002d702a0082031f606f035c192099043815bd81b00d706a83401920c604b02541100560246b83501a00cc0648308132088043815409a048fd07a02e016a09904280d2000fd07d03cc1d80b503e7f02b808203f01bd3019806c02e014009a00c0048016520c0040010407803801800836c1b00d706a833c18c09602b670308114086042013ac00e004001fc0c205c028013c041b80db06c035c1aa0c404a01533c1920a604b0244110087c605b82bc12c091044021f1816e0a904c8238110087a003c01d00c005c02c011008003800f0070020fd06d02f413c09c049022bc014e08703800a404fe00b605381c0052027f007402a412208804381c008203f01b80b8051e00d806a03401980c906302201080700245801e00e00648298132096047022010e08003c81c009a020e9068832414c0a104b0244110087fd07903b41cc0e4061028b5c1aa0d305d027813809204574036019e0c9048822010e048b00380100079030815c0a004f0107c83c01920b805802200e004101c80d7041620700086783241840b005102801240910450220021f00f006002d00e00398003fc1fa0f406a82e813c09c04902280f9fe0f907b83c019c0c704301c3e41e00e805e82641100700145d22be828813c09c0110078039fe0f707801dc0e0056f783c015c04fff07e83ec1cc0e4061028be41e00c905a82c01100700147403601aa0d006483081440a004902441140880240042000ff07c83a01b00b704c81e2e816c0b4059828812403701aff83e41ee0ea0720308145f20f207503a41920c20517d836817e09e04e0248115f60da06082fc15e09c049022b7817c0a004f8264122087c40520250118088042fe83c81d80ea07403601aa0c906203081480a2044021c091e009904b81c006e017c605b82bc13208e044021f041780b805802800fe03f017f3832415e096047022010ff00f007483981c80c905401c3601820b7050026411008700c7f03ec1800bf05b027807df00f50738350168074,0x1a1819b419291891183a172016af1680162a159314fc14a6144f141313a2133e12db1292122111be1168111210bc10240fce0f850f3c0ea50e1b0d5c0cec0c960c330bd00b5f0ae20ab30a2909e0095508f2088f082907e007b0075a06f7064605e2057f052904d3047d041a03c4037b02bd0274021e01bb01650102009f00490000))) else (if page < 30 then (if page < 29 then (0x1b20d505c02801320960440063901a80cc0550268114084022009002800d880a904a0230110085e006602000fa06102f013c09a0440100033c81cc0e4067832c1840ba05102781380920456a829013208c044021408bb00d505a82a41320960440063601aa0b705a826411008700c5e01f008003c81d00d005701c6b832416e0a6047022010faa0c905a8244110085d505e02e016a0b205200d2500a803401140700300148016680b403e81e407803801a80a40299e0cb05d0278138092045012e5c0ae02080dc06002f01500a401dcc0b605702a014e0a2014d3019806c02e013c09a0440067f83b81600af055029808203f01bde01f008003e81e40d006102a80e36016e0b504c825011008700c7a82f81700b705a829812c09501b4001fa0ec06a83341780b503e66832416a0990440217d81bc0d706302e414209902b4001f20f607a036016e09903c6c034016a0a004c824411008700c0043fc1d80eb067833415409e04e0248115d00d506803341920990440123a01b00d706803241100870244001fa0fa0760354192099046022010a07c9402a00d003801b80c005e0290126a834019a0c90630264110048d806a82e01320960440214031fc0e805c029811007e0145041680a804401d00d0055024010807803801a80c005202200c004802000af006c030014009604401c00720188003f41d80d806a83141780a004c825811007c00c4001fe0fa074839c1bc07ef005a01c008203dd005e82801220880087e83e416a09904280d26c0b603b00f8070037013002400fb00d406803301920c2047822010e0550268123e41e40f107503a41840a2d7067829812c091044021e000fd07c83b01aa0bf05e027813809204501f38018008003081780b805002080f00700300105041c008003081780b80500107803b817c0a604701c005dd00e406c035c1a80cc064830811008702a8134091fe0fa07603ac1940af0357c83c01d009904401c0082031fd07903b01d00d806a83241880c205782ac1440880438122000ff07e83d01b809e04e024811407cf906c035416a09904b0220031f20f0074029813208803800a3c01ae0c904c823811008703800a404f0007f83f41e80e607203701840a203e4001fe0fd07d03d01d80d504f027012408a03e6a8324148099046022010bd00d706a834019208804381231e04f017eb832417009904a022010e018,0x1b291ac61a3d19f4196a18d3187d181a17b7175316fd16b4165e15fa1589152614b5145f13fb138b131a12b7124711e3119a113710d310560fd90f760f130e880e170db40d510cfb0c080b980af30a9c0a600a1709ce095d08c60870081a078206eb06870631058d053704d404160398033502d2025501d7013f00e9008600630000) else (0x7c83c81d40e906102a41455501520a704500bc04e00af907403941aa0b1042ea832414808c044021402bfe0fd07b03b81bc0be03f77037819e0cd063023809d7007801f40e20680308140061e00cd06281c0092045b803c010007103701a00a1d08e0606a03301935419a0c906302641220880244001fa0f4076036c17807ce80703e84703079c40120050010004401c008b003800fa06102f01600a00209402a00f204901a80c0052008e806102e01600a90530290144099049022be41b80d506202d4132054dd06d83601ae0c604b015bf81ee07e03c81def80fc07c82e016a0b104a02000fa06c02e01540796c08003b010407c03c01c00dc0640300130083cc17c0b805b829812c0369c0380120030010cf06302dc15e099044021e240900180085f01f20f505a82000fa06c02e00f2000ff07d03d81d60de06781fbfc1f20be05c02dc14c09601b7c83c01b00c605c029813c09c04b01c00ac036fc07c03901a80bc05c02d413208503a00d2700e004801c0060021f80b404001f40e806c02e00f00700350120052000ff07f03f01f60fa07c03dc1e80f007783b81d80eb07503a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c403ebbc1ac0ce063830810c057027f803a01b00d005002440e004800c0042f40ff04f027012408a03f01ec0e406a02d00eba01b00d50648318110048022fb03c01bc0c904c821c0e0056f906c03541840b7051028013209204502200310007c83c01d00d804c81f40ea07002af80344192091038013ba01aa0cf06482881320920488228110048f907a02f016a09904280d3541a00cd06483081480a204c824811e08c0450220091f20d8068030816a0a205002641240910450220030010f006c03501a00cf066022010e0700247c83601aa0b505002641100189402a00d003d01c00a4011fe0da05f82dc13c09c049022b741aa0cd05d02781380920454a016e0a704380e00600290130090011da0d50648264110085ee05f02ec1600af04700bbc41d00d8067832411008702470030010007f03081700a004f02080e006e020f007403041600a404c82200e0028f006b01e40e006102cec03541820b50500264110018f806a83241800a004c824411008501c0063c01aa0bc054829013207d03c81d40e1e80f306c035c1aa0c404a0153a01700b505802a414c088,0x1b171ac11a681a1f19c91973191d18b91870181917da17771720170816e3168c162815c4153a14e4148e145213ad131612c01284122e11ff118e112a10c710300fa60f5d0ec60cce0c6b0bee0b560af30a9009f9097b093208a8085207a106f00673061005b9055604f30475042c03d6037302dc026c022301c0013600b900560000)) else (if page < 31 then (0x35419a0a404c8230110085e005082440c20218003e41d40d806483081700b705a82880f11804c016007002000c805000f0007e83b01c20d505a81f2820cc05701b00b8050026811007c030017809801dfe0fd077038419e0b704f027012408a03f68030815e0a2050024812208a044004220090028012406002f008803000f0006082f81700a00205f01f808003e81e40d805c01aff83f41f20f607403601aa078fd07c83d01d80dc06081f3e41920b7050026411008700c6c03401920c404401c40d2029f906c0304132096048822003110030814009e04101800bc02200c0046a83081700a705102801320960490228110018aa808a02480a40140098802400a00490180080022005a603300fa06c02d814009e04d0064d816c07f02b80f80700370130066f814c07e03300fc074036017009c04401e00378030012008003881a00a004101c00c00400110047003001420980480082000fd07c83841aa0d00500183c41de0ae03f01beaa024011406802800e005e029013008002200a004001b001420910208086bc0de03f017c0ac04e025803f101620940440217841aa0cd064831813208802444410804401a809003200c0040016d815007601f00e006e03001480980480160047802dc1600af052026411007001478032416a09904402140e004ce1068033c19a0bd05a82781380920460228099e00bc05c02c812808503800d2aa04a015008a03400e005e0290050023c00fa07103401840a00380148098048008f9064830817a0b8054828812408a014554088024011405001800bc04001100500232015009804802240117c07e02000fa074036016c0792006802800e005e0290120080022008003c001c20de06a8340140060d10637061010aaa044012008a02780c00400110078028011550220090045014009e0300100044014008a8040010407803701a80bc0520200046602d382e814409e02080fc06e022cc05a705d028813c07f02080fc045980b4e0ba051027807402200f5301fc0cc05a02080fc05c027011007002400a0035c02c01520a4047821c051e40b605a02cc14409201b80d6000fd07d03b01c00cc05d81f00c35c0a803f81b807003701800bc0540290120022aa04a015008a03c81a006002901200640155502500a804e02280f207001c00c0052026012002aaa022805201100500265e0c0054020008203e01c00c005202600455404500a403200a004d54045002800c004,0x1bca1b741b381aad1a4919f2194d18c3184617d5178b172716c4166e160b15a8154514c7143013e41380130f129e12071163111a10b6107a0fc60f8a0f260eea0e870e160d7f0d0f0cac0c150bb20b320aa80a2b099e095508f10867081007de075106c4064705d4056104fb04570401039e032d0296020901620116008b003f0000) else (if page < 32 then (0x5001fe0f0060028413208e04382000fe07001800b8052020a0030010007f02080dc052020aa811007f83c01c20db06c033c19a09004201fc0e0041010003ed383fc1e00de06d033413c09c04381c00b404e01d004401f0007f83e41e00d806482640e004101c80d7b81da0be057823805dc00d806002e013209604402000fe070030817009e04802080e006e018be03f01e00cc04001e80e006101e78034013208804381c00c205102680634019e09d04c824411008700868033c140091046022010e0109402a00b204901c00c00520260124a01920a802c81240700300148093c01b40ce066032c0e1e00e807003601ae0d5066031013209004401c00a0048f6078036010e0780380120050018a603c019807d030814009a0440067403081700a905102801240910450220050010ddc6892e9169c14409d0115001e00b9054826410007f0380104041d00d806a83341920910440122020ff07c83c00f8070f607803781b00c603800dc032017f0054829c0fe07002080ffa01840a90530290144092048822805110048013409203001000440117c07e03c01920c504281e40e0041b705a82c01520a604400a3c01b00b804381f40f207503800a0031ec0f005f02a413208703800da020f807b03c01c20de064030010e08003e81d80e004101f00e006002800c5f01f80f006601e40e0055020f802f01520a404c81f40f20750380153c01a00a00380104063aa0c9061029c1480a204c825c12408c0450223c01820a10380184043e00ee07402f814c08803800b80514006002000c204101f00f0023ae0d006783241880c2051026412408a02450415c090037014007c030017808002200eff07e83d01d80dc05a81f3c01d207903801a7c01aa0cd04281c008203901afc03c00e006902480a7d41d40e606a830816a0a2fa07703b01d60cf06682efc81e00b605a02cc14409203800dfd81dc0de06b835419e0cd043815809d978b4e0a201d008803dc0c1e0070f006482c011007002080e406fd00c205e82dc1520a204902281100289a02d00e805501e00e006a0058003841b80d806782800c10007f83041780af04c8103a01b00d706a83401920c2051026412408a0244001fe0fd06e83541820bc058026412408a0206b83541700b70500264128018e806b834019a0c906102881320920450123f41ba0cd05d027812408a8003fc1820b805b8280081980c1e0ba01d7e83e41820b005002640817e07f02000fe076030813c06e02f,0x1c271b681b041a36197518ea18a117bc174b16ce166b16081597152614dd142c13bc134b12b4125b11dd117a113010c0106a0fed0f890f180ec20e450de20cef0c8b0c0e0bc50b2e0ae50a750a11098708fc08a6086a080707be0768071206a2062505d905b4055104d40470041903c2032b0293023001a6015000f900c700710000) else (0x14109403b81bc0d8067833415e0a804c823810e08402a813808804101800bc05202400c003c018008002d0422010007f83f01f20f006f03681b00d006402b813c09c04c82400fe07002e015408202f01480828211007f83f01f20f006f036815209e04e02400fe07002e015409204101780a40412e08802b812003e01800bc052020008802000ffe0f8078038414209903f81c009202fff078038414209903f81c00515502200f006482dc16a0a904c824011c07001800bc040008aa8110078032416a099048022010c07001800bc040008f007083440e0051008f803a01c20d806302200e00510244001fe0f0070827813807903a81c006b7807c02000f2076034015c092038d805a82a4132096044021403140078030011008003f81c00700300140083e01e00c005782200e003901450416807402a80f0070035002df01e00e106e83340fa07903801b008355025c0f807803341800ae054826410c07d03800f8022009a603c019807d0308134088011fd07803841ba0d806803181100840380122aa04401f20f00708360132090038013406002801000237715fc1840a204f0270084022aa8110057027812008f04500c005e02000880280115502820f005482940e005502480468208402a812406a024006002000b2e08802b812003e01800bc04c0200088038011e80e1068033c19a0b805a8278138099049023011408502600d2aa044012008a0278124060020008802aaa02280920110050027c01b00c205e02e016a0a9053828813209204501c006c03400c4001fa0fa07c83981b80c205e02880f90007d03e41ee0f007082f413c09903e01c00511107f83c01c20a104c81fc0e10007f83e81e00d805c02d40f80780385e01f008003c81d80e806802b8157601840bc05c02dc16a0a9053828813209204500d00310007e83d81e00d805c02d40f0070a0030010004101a80c0052020fa05f02f01760b705a82ab77197c1b40c202d010b771a241b405aa003fc1e00e106c030010007f03800f80600290105001fe0f0070836018009e04e026410207f03800c0052020,0x17d9168b154a143d13a5132812c5120411501107109710190fa80f450eba0e570df30d750cb40c500bc60b120aac0a0509920921088907be073e06f2062705a9051104ad042f03be030d029c023801e20196016400bf0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2091 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10927 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x20000010000000000000040004100a000000081000200409000000000002040120001821001009120
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10928 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10928 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10928 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10928 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10928 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10928 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10928 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10928 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10928 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10928 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10928 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10928 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10928 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10928 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10928 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10928 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10928 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10928 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10928 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10928 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10928 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10928 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10928 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10928 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10928 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10928 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10928 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10928 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10928 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10928 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10928 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10928 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 43, refAt (2048+i.val)<10928 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2091) : refAt i<10928 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_16 : i<1024
  · by_cases he0_8 : i<512
    · by_cases he0_4 : i<256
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
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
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
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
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
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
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
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
      · by_cases he16_18 : i<1152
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
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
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
    · by_cases he24_28 : i<1792
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10928, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2091) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10928, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2091
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90f080f80844122e0c67035f81a440fdf0e9b059841fae1252077504028059c02da08d504698236c11be08e10476823ac120e090907ce824dc20560cf5078383c8420020917035f82cc40ab2055b02a9823dc209e0a2d0796833bc208a00e5048783f3404220373848980ce60d2206e88072c3dec0b4e05ed03094030e11be08e10476823ac120e090907ce824dc08d2045d0815833d408e208db023a8240c135e0457023c8234c11aa1015082583c1c01860b9d00b5805c402de037304628008c00520bdf07908245c0d7e00e503fe80ce4026e011f0093804d411fe08fb0494820140eea0f7b03d481c4c0b8e060c819cc236c11be08e10476823ac120e090907ce824dc20560cf5046a8234c135e0f070790803940ffa0917059980ce411f60979046081fbc0fd60723047b8002c19de05a707d242306122e06bf046a8234c1e0e09af04848238411da060d06328169c0b8e091f04fb833bc1402095104a98002c017e08f7053a8230411fe05210826c122c1db908c184608400e029208bf81a18044a067308db046f8238411da08eb0483824241f3a09370815833d411aa08d304d783c1c1e4200e503fe8245c0d7e1003030680ce40b4e0979045f8411e19de102184a9802fa200708d504698236c1e0e0f21048b8242411c208ed059981fbc0fd60723047b8002c208e0f0102d3825ec1f4b1043016e83ccc0182009907e240ce611aa08d3046f8238411da08eb0483824241f3a09370815833d411b609af07908245c0d7e0b3303078183418ca05a7048f827dc19de104702c6827fc1402095104a983e940a62051b0494823fc06720ffb80a48044a1f4b08d504708242411da05a704fb816941cee08ff05bb83d5602920f54873bc23dc121208e1046a823b40ab208b5027883cd415e204d5073b4326e0bda0a2c845ac296414c204c883fec245c0d7e090904708235411da0b33046983c1c135e05df02eb8169c05ba0cef04a88254c001608f703918183c0ffa00c1057f825e4116a04b1025a823ec181e055905bb41ff6121208ed009b8047c024e0135047f823ec1252077502ac820140ffa0add07bd4039611aa08d3046f8238411da08eb0483824241f3a09370815833d411b609af078383c84122e0b3307e68244c01ca0137008f8049c026a08ff047d824a41ca2080507fd83dec11870a2d01c8c1ef415c601a7838983e9201cb01a704618235411a608db046f8238411da08eb0483824241f3a09370815833d41e0e039107998039411f508c584848238411aa08ed05998234c11b60f0704d78258c132a095f04ad8244c1e020cf10312839440b0608fb009380f840bae08c301c8802fc0c0b0953077140f86121208e1046a823b416660e51047d8049c0b0602dd005b8291c0e060f7f06c9824a41aee091a816ec1c1405ba092881c8c230c034e0c9a81b9c0e24121208e1046a823b4166608d3046d8237c11d6090707ce824dc20560cf50783826bc2002002907718257c12b61045048983c0419e2093d02c180f8c07c2039103028177c118a037281c8c244c0b06096304848238411aa08ed059982e8415fa0ae9074a81a941256091b01d180e42200308db0469823541e42000f000b8245c19de0fff81ea823da173b00c3046a8234c08e208db08258237c11c208ed04758241c12120f9d049b811a408ba102b067a83c1c202a04750481826bc08ae047908008400c029e08f705ce83c0419de095b07ff80f5e07ae002885cec240c11b609af080083ff411fe100b047d8146c2006014f047b8242411c208d5047682ccc11a608df04758241c1f3a09370815833d41e0e0939067883944080a0a4b04898257c0046002905ef807e40416000f048b81afc0e46060f05ce83c66145a0bb5826a82a5c09ed0b9d88018240c1212090707ce824dc126a0ccb06648336411aa08d306768238411be0cf30475823b414560aa3078c8319c19ee092904dd82556026a015a8072c242411c208d5047682ccc11be08eb048383e74126e102b067a8236c135e08d3080f83f3412260e5105ce82552018708d50469811c411b6104b046f8238411da08eb0483824241f3a093702348117420560cf507838405408ea090304d78115c08f2093506658332419b20ced06798243c203e0fcd048b8244c0d7e06190072823dc0e460955049c8030c19e2100107fe828742006100b047f823ec080a0f37028d83cd409aa0a2d078c8179419ee060f04ae80f6e07b6002884aac245c11ee0723035f8237c11c208ed04758241c12120f9d049b840ac19ea08db04d78234c11aa0f010677824ec12b603d5001483bd41ff60ba902dfc1554145900c380b58235411a608db04d78237c11c208ed04758241c12120f9d049b840ac19ea090f080f8245c11ee0723078383f3412260619035f824e4127a0cf101b98003c12aa0953077a8183c0bca0a2d05278155409920c0f0530829d415aa05bf025581e2c01860979047d810140a3607df826a83cd2018700bb005f8030c05be01370494820140f51037380b58236c11aa08d3046f8238411da08eb0483824241f3a09370815833d41e0e09af07e68244c203e0917030c81afc00520ee304ca808440fbe091b058280dcc12550b058400822de0d4206e883efc244c143a08f70391818640d7e08e1034d8165418ce06e905c782bf4125207df053281794026a02db0580802dc071f00ad006040dce0746099904ce80e2406ce0913030c82ed4071e0391014080dcc18ce0929009a8095c06b9039184cc8267412260a1d030c8238411aa0c1901be824a406560329047d814c4204100e5823c811c411b61015046a8234c209608df0470823b411d60907048483e74126e0469022e840ac19ea0f07023a8240c135e090f07e68244c203e0917030c81afc08ae014f079680844209a0805063381a440d3606a103528246c125609bd01d182c1402da038908288414c0e4608b7082a8026c0016002904ce8262c176a039100724415602d609af080f83c1c1e020cef049d8256c12f6017901ea841540051) (ReplayFast.packedGroup 3 0xec707ad02a980cac15720b6703b181f0406fd07ef835f82c14125608d3046a8237c11c208ed04758241c12120f9d049b840ac19ea0cf102028146c118a080503ba8319c0d22103503f742316121208e1046a823b4125203ad016d83b7c18fe0baf06358246a11830913035f82c14125608e1046a823ec080a0a4b028d83cdc1e6a04d50516817940d220bf7063382bf415ce092902ca8324c1d8107fd80b78059c02d608d504698236c11be08e10476823ac120e090907ce824dc20560cf50783826bc026e011f0093804d411fe08fb0494820140eea07a903f5800a41dc6096304ca8257c12b610450489833c407c2))
def a0 : List (Nat × Nat) := [(97,0x3fc1e00e105082640fe070), (114,0x10007c83781b60d8068033c1920c205c02dc16a0a2047021c0f004e), (211,0x3fc1f40ec075833c19a0bb), (366,0x1e00e906481c00d2029), (412,0x8003841bc0db06c034019a060), (441,0x2000f007083781b60d806801c00c004c), (455,0x128054829c0d003801800a4048008), (456,0xff075833c19a0bb), (491,0x2200af048023c10e0300100044018008), (493,0x2200cf057824011e0300100044018008), (496,0x4d02500f0074833419209904602140e004101800a4048008), (735,0x7f836817e0af04f027012408a), (770,0x8802400a00270100044010007), (945,0x17c08003fc1f80f907b03a41b00d406782ec1700b705a01f80fa07803601700aa03c), (1007,0x1e00bc05d82e016e0b504a02140e0034), (1013,0x2820ff07803841b00b805b82d413c09c04801f80f007001800a404000f), (1015,0xbe05e02500ff07803841b00d0067833416e0b504f027013208c03f01c00d8060024810407003501800a4010004), (1022,0x5041fe0f0070836013c09c04c82400fc07002080e4052020), (1114,0x1dc0be05e82bc11c02e), (1115,0x8003f41c20de06c034019a060), (1119,0x13605b01fc0ae03e01c00dc04c016), (1120,0x7f83c01c20d8068033c16e09e04e02641180850380180098034), (1121,0xff075836819e0cd04f027012408a), (1122,0x5e02500f8078033413209404602140fa070024810407003501800a4010004), (1194,0x14006002000f204101e00c0052020), (1410,0x7f83f41c20de06c034019a060), (1498,0x2ec1700b705a8290128034), (1613,0x75833c1960ba04f027012408a), (1851,0x3fc1e00ee073039019e0cb05c02dc16a0a404f027012808e04281c006802e), (1932,0x3681700b705a829013c09c04a0248114034), (1962,0x13605b01fc0ae04101c00dc04c019), (2045,0x13605b01fc0ec04101c00dc04c016), (2047,0x1e00cf047821c0e002e), (2048,0xaa8110078024011e070018008001e008), (2049,0x13605b01fc0ae04101c00dc04c016), (2064,0x12805400e0060029012003c010007), (2083,0x2aa04a015008a04300e0060029012003c014008), (2086,0x7403081700b705802bc1520a4051026412408a)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb6b05b7823ec125609b9019683e5c12360b09839c82e620b7708f704848238411aa08ed016d82c24016e091f05d7829d4083a0bd706ba816ec14ae0edd055c81e8c0e150ca3847b8240c0dd60af3047082354086a0445021f82f5c031e0c6b049480b6c161200b700d7806cc123e0a75012b83bc41aea091b05278324e1bb60a2c8635c240c0a72053101ec802fc11f6010504dc82f5601f60bb983a280cb412550af3847f81564093e041b0579814241f8a052507d4802da15e7077503c5824a4123e09d1816d82c220dd70137008f804d411fe092902cec15640963049f0256c106c1d8900c5846d84114120600a3046a8234c11be08e10476823ac120e090907ce824dc20560cf50783826bc0c32061b04898243c1f9a01d70062804dc023e0127009a823fc11f6092903ba81eb4201a074d04958246c19060c7c8062c075c038200c704878244c11aa08d3046f8238411da08eb0483824241f3a09370815833d41e0e090304d78031411fe0bb904fb833bc12a604ad025882c1c02c608fb04d08264c1712052d005f412c611aa08d3046f8238411da08eb0483824241f3a09370815833d419de000b047b81c8c12a6000f04fb823fc1226014b03fe81fcc16c607f507fa82b4c15e60b1d025582ad412560a47025882744190606eb063e81674123504ad846a8234c11be08e10476823ac120e090907ce824dc20560cf506778002c11ee072304a98003c13ee093b047f8244c1e0e090304d783194029607fd03f982d8c0fea0ad3057582c7409560ab5049582ebc095a0c830264831f414b60bd5048d431961206016301ec8264c12520c57816d80302177301c100638257c121e08d504698237c11c208ed04758241c12120f9d049b840ac19ea0f070481826bc127a09f50780825ec02ea0d13025781ff4160e0163047d82684137a040d049582c7417720e9d05fa80b6c181f03d9049442ee6125608fb0487829140a5a04f103ab8404c12360b9d816d82e3604ae0c8e83fec052c028a06238607823da07b303d90481412be12060dcf005f80304091a04af025880b6c11ee092900a281e9c07b30b0700b1823ec137a0743049540316121e08d5046983c1c0c460cef01ec803120c4709530005823dc0e460559060781fcc0916077507d482bfa018b090f046982354127a0f0104bd805d4018a0dcf074b4031611aa08d3049e83c0412f600c505ce823dc04430559060740316121e090904708235411da0baf02908328c018a019f85df8247a014708d504698236c11be08e10476823ac120e090907ce824dc20560cf50783826bc02ce019f07908245c01460623030c8008c016b095f04894028e11aa08d3046f8238411da08eb0483824241f3a09370815833d402ce08db04d783c1c033e0f21048b81afc200207fd01b3805ac014600b50780833bc12b6097b00118088417720b9d05d78124c19460c49048f8243c1f9a0211048982c1412560b8d02a981f7406730339051642e76121208e104698235411da00bf07998373c05be0c4905ce8243a18930b3302d38302205bf02df016e8243a177308d504698237c11c208ed04758241c12120f9d049b840ac19ea0167046d826bc1e0e019f079084004122e06bf03fe8028c016a0cef011083c0412f6036700b58183c0c1a0f7302da8169c1256091f048783f34122605e505168154c171a0f33016f82e7605b60929040283682171b052100628030401320fc503c781dd4125203ad081f40316018a02db0551c24a40fd70805062440886122e08f70391815641752060c805ac1ff4033e00a3046a8234c11be08e10476823ac120e090907ce824dc20560cf500b38236c135e0f0707908245c0d7e100101c4805ac127209530005833c411ee072302ac8183c0c1a0f730607822d409160ad5005f8260412f208fb02028146c1cee04f1079a81fac0eb604d5048d828b40bca0fc08051c235411a608df0470823b411d60907048483e74126e102b067a8059c11b609af078383c84122e06bf080080e2406ce017100b5823fc0146090f0599806841272093d04a88254c001608c50678823dc1226072304af8183c0c1a0c65001181694123e042d010580884016a04ab06078155402960a2d008982a8c06760c670494402d612f208fb047b81c8c0d7e08e1046a829d4016a103d00d2828b415460c670374824a407720a01819d8315a044308f703918243c0d7e08e1046a802fc01820a7503848175c0b12091b00d2828b415460c670374824a410020fc080d2c15541d2501a184878245c0d7e08d504698236c1e0e0f0106778256c12f605a700118183420860723016e823dc015b009900604028e11fe08d504698237c11c208ed04758241c12120f9d049b840ac19ea0167046d83c1c1e420917035f840040462016b0676833cc1f9a0913046283c0419de093b04ad825ec1eb202110582824ac014600ad006080b7c05b601a500d0824a41a1a0805029c8319c0f520691034d81a940ee60a2d048d8247c12de003b0756833dc0456022107fc402b6122e08e1046a802b4013208f703918303c0c1e055505c64028e11c208d5005b802fc05b600a3004c824a411ee0c67060781a440b7d08c5848b8238411aa08ed049e8254c001608f703918183c0c1a05e5051681554149e04c90607829d40f830ad502554067e0ffa016700b58235411a608db046f8238411da08eb0483824241f3a09370815833d41e0e09af001483b8c12c6099504af8256c208a09130780833c4127a03e103e0823fc014200bf006080b7c05b6019f049483464100a0539002a81ea40fdf0773048f40f8602de016b04848238411aa08ed048782ccc07c20bb883e0c234c11aa08df0470823b411d60907048483e74126e102b067a8236c135e01670783800a412b60cf104af8244c1dc6104504cc8267412c607fd01c4805bc06ce016b080f80844122e06bf0582824ac118207ef03b1824a4118a0409073241d8e0d7e0b0504958238411aa0805029281dd418ce0691034d81a94206a0a2d048d81d8c0f51) (ReplayFast.packedGroup 3 0xb77090907ce824dc08d2045d0815833d408e208db023c8115c08ea00c3036b81b7c0dba00c5048b800341e02097b04ad824ec19de0015047b84114120609af078383c7c038200c7000c8028c0b760b3303128174c0b96091300ba8344c17320d8d047f42e66121208e1046a823b4166609030375825ec095e0bc305eb8247c086a018b057980b6c049601b88579c240c121208e1046a823b412520bc101ec81ea402960aeb059c82ad416d60747047d800fc123505bb8481823dc0dd6097b046a8234c11b609af046f8238411da08eb0483824241f3a09370815833d41e0e0917078f8070401fe00c7031c82bcc095e0ca302dd824a407b2014b059c82d4c0e3e))
def a1 : List (Nat × Nat) := [(81,0x2820ff07803841b009e04e026412007e0380104052020), (86,0x12803400e006e03001780a4048008), (90,0xf006601c002200d), (98,0x4001fe0f007083781b80d8068833c18009e04e026412007e03800a404000f), (207,0x2900f006b03200e00680280124088008), (208,0x2aa04a02200ff07803841b00d00480238110070027012007003701800a4040006), (210,0x3fc1dc0bb05802bc11c02e), (272,0x3fc19e0b7057829805c00f), (367,0xf007481c00d2029), (412,0x8003841bc0d8068033417409e04e0248114060), (492,0x5001f20f507803000e003e01c00c0052020), (496,0x5041e00d8068033413208c04281c009004101800a4048008), (598,0xff07c82f81700b7053026410e036), (599,0x14009404001e00d8060029c10e07002480e006e0300148090040008), (600,0xff07c82f81700b7057826410e036), (718,0x7f83e41700b7057826410e036), (733,0x1fe0f507803841a20a2050826412408a0380124084029011004801e00a), (785,0x7f83c019e0be05301c005c00f), (885,0xff07802bc1320870380104072029), (945,0xbe03fc1f20f007083601a00cf06682dc16809e04e02640fc070036018008203c), (992,0x31c16c0a8053828810c026), (1013,0x7f83e41d00e106c02e016e078), (1015,0x1fe0f907b83c00e0056), (1022,0xff078033c14c07002080fc06e00f), (1122,0x1fe0f006f034019a0b604f027011c070027004401e007), (1256,0x14806401e40ae0500278124052008), (1280,0x17807c02000f206802b80e006e019), (1361,0xff07803a01c20d805c02dc0f0070), (1401,0xa004001fe0f507803a01bc0d806483001700af04f02700fc07803800e006e030014808002a005), (1412,0x3e41ea0ea07303541840a2), (1478,0x14806401e40d00550280124022005), (1486,0x14806401e40aa05002480a4022005), (1500,0x1f20f507801d40e0035), (1514,0x4d01f20f507802d00e003c01c00d4064024), (1543,0x5001ea0f006001e00e003e01c00c0052020), (1572,0x33c1920c205b82981440990490238114087), (1579,0x12803c81240700300148098048008), (1586,0x28012807a83c018007002480f80700300148098040008), (1589,0x14009a04a01f20f5078030017209903800e006e0300148090040008), (1609,0x6e03601ae0d506202e813c09c04a0248114054)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf27005f832ec125202db01a582ebc1a02090f007b8390c19ee003d048d4131e11b6090304d78274c1256009b03ab83b8c01ce00c704848238411aa08ed00a881454160e01630632823fc11f6099304c481bb4121e0f27005f8398414ca0b33016f809be0a5a04c707404050608f20471046d8411411aa08d3046f8238411da08eb0483824241f3a093702348117420560cf50783803141dc601c1007381b740dbe06d7022b811d4120600c30051826bc028208f70137805440a160757028a8058c11fe098907304142e120609af0583823ec11aa08d3046f8238411da08eb0483824241f3a09370815833d4127a0f0103ad8058c026e0133008f804d411fe0929020d82a8c0f5a02df055c81cec0e9a091b005981fec166e0f7b055a8243c191e0ac90563808fc1d8500b3855c80b7c11fe041b047b8242411c208d5047682b0c156a0717006d802cc1b9e0bcb028582ccc09da044c83adc23dc121208e1046a823b4131209bd006e824ac09460b1d039f81bb40ff607210375409be11aa08d3046f8238411da08eb0483824241f3a09370815833d4127a0f0104bd803fc018e090303ad82cdc163a092b04e982cd40eba026f0494804440f5d0b358484823b4026e0127009a823ec15e70b310494409be120609bd006381d7402c6092900a2809bc1f8a07a9016f802da13a7090303ab8274a0eb7097b048181fd40fee075704e9824ac0eb60bf484e9c240c137a075d00b1824a4028a07b983ba823fa0eb70acb04818242411da0aeb02e481bac0dd90757808f804d40ead05c984818058c0b92014503ae81d5e11fe0775049441bb6134209bd03e941716121208ed055a817140ea60e308375c2af41b8505c9857582b2c12060909048383e74126e093506658332419b208d50469833b411c208df0679823ac11da016300a28050c029a08ff03ba824a40b8a0aab057083524153e0a99047d83374064e0cc1007b832ec00720dac82e2c242411da0d73055a8246c0ea6075507cb823ea02830471046d8235411a608df0470823b411d60907048483e74126e0469022e840ac19ea093d07808256c08f210450783803141dc601d7007f81b740dbe06d7022b811d4120600c30051826bc0dd6014100cc824ac163a03d90575817040b8a07f5038f835cc156a091b055e81d4c0eaa07d3047d826841f2d05c585758238411aa092b058e8240c121208ed02aa81574145a0b0700b1825c411f609a104cd81d4c0eae0bff061d8246c1226091f00be82f2403aa068d00e4817bc122d05c1858e82b84167207d302ae816ee1342016281ecc1fdc09a207fa80ccc25ec01fe090304848238411aa08ed04de81d7402c6092902ae82ce4033207f703f982bb40e3e026f05b882ad204df00ff00638149418d608fe80ccc242411da077106ce82dac0e960747047d8051e1f2e091a80a0c25ec08e208db04ad811e4208a08d504698237c11c208ed04758241c12120f9d049b811a408ba102b067a83c1c018a0ee3007f8031c0dba06df036b8115c08ea090300618028c135e04a304de81d7402c6092902ae82ce4022207af03d381dd41b3a043f0298814e411fe08fb005f80504020a014500a38066401fa003f048d819640b0e0593031c4066603ae08df04758234c0c32061b04898320c121e017500e7807541a5a026f014182774130a0d388088c24a4121208ed016f816ec016d00c582388236c208a06dd036f81b5c08f2045702348117408ea090300618028c11aa08d3046f8238411da08eb0483824241f3a09370815833d41e0e09af00628245c1e3e0015000680064018e00ff047b83c0419de097b03758044407b204a304de81d7403320163049480b7c0aba00b7059c816ee096a0b57077f4128e11c208d50709824aa033309030375825ec122e090904de81d7402c6092903d781e9c0eea0773021a81114087e0531029c823fc123e08fb005f81294020a0bd7007e803ec0332003f02e08246c0b8a0c3681ecc23dc120608e1046a81c7c09460c6905a9815540aba0a2d00b182684137a02dd8774824aa022304750481811c411b60479022b811a408ba00c3036b81b7c0dba00c5048b8005411ee08d504698237c11c208ed04758241c12120f9d049b840ac19ea000d067781bac1e02097b04ad824ec208a09af078383c7c01fe00c7000980064014605bb048782ccc0c4a091303ad80444166a02dd01ec8274c15520aaf038f816c4094606ed06ce8176c16a6092900c18052c0eba05a10583824ac0eae08fa81ecc244c121e097b049d8240c121208e1046a823b407b2092b04de81d7402c60929057981ea402960d13057582ce402fa0ab503a38246a07b3090304848238411aa08ed02e480f6416de014b059c40b7611ee090304848238411aa08ed016e82ae4018200b7024d829d40e0606f306ba824a414ba0a590527829440eba0a2d055a824ac0f7207d2859ac242411c208d504768243c166609030375810d418d6092903ae824ac1b1205c9025a82ae41b0d05c9847082354163a092904898243c1206090902e481344029607fb058382bac067e08fb03c981d4c0eae0e1b048d4172611c208d5058e824a41226090f0484823b4167207f706b982bac067e091b06bf82cd40f25011183128244c121208e1046a823b416660903047b81bac12f600c702ac8127c08360b3905a9830240e3e05c906d08146c0a4208fb005f80444160d0da1849d8240c121208ed055181d7412560d73048d805f417830b99068941d76137a03ad00ad41d6e120608f7046a8234c11be08e10476823ac120e090907ce824dc20560cf5067781bac1e02097b007f8031c11fe0559024f8106c16720b53038f8328c1da20bc1055a805f4128e091b03ad81d7411f60d8d84dc803da194708ff0481823ac0a3605210292823ec017e00b70494826e4160e032704eb803ec13620f5285e0c24ec1a2608ff0484823b41da20ab505cc8246c0eb6040f047d83cfc08990b9980198010c089905cb853a812fa0b7708d504698237c11c208ed04758241c0b75) (ReplayFast.packedGroup 3 0x337090f0599818940bb6091306d88066c1bfe092900f6816f4138a075d00e48198c1256068d06e881f4a0eab00a1016d8063412520d1b03b980154123d050b848181d5c121208e1046a823b40f0e077503c781e0c0f160ab504948247c149a075d04958128c163a06eb06b981d54157e07d3048d829b41aee024106c980d6c166604c7816d8243a0697090303ab8236c11aa08d3046f8238411da08eb0483824241f3a09370815833d41e0e0ee3007f8031c135e093506658332419b20ced06798026c13a6092b025182c7415d604c703fa82b2c0dd606ed03e98058c02b60a6d054f82a64028a014300a6823ec19ba08ff04bc833040eea))
def a2 : List (Nat × Nat) := [(89,0x25c0ff07b03d41e40f007783a41b00b805a82b813208703800f807203601800a403000e), (98,0xff07803841a20a104c81c005200f), (136,0x4a02000ff07a03c01d40e906c01e00e003801800a4048008), (160,0xff07803841a20a104c821c0e0029), (163,0x2680f006a02d00e807001e00e006a005), (204,0x28011108003fc1ea0f006f03601800af04f027013207e03e81c00700300148080010005), (205,0x14e0a004001fe0fa07b83c01d80e807303841bc0dc06c034419c0c4061030014409e04e026412408a04301c00dc0500278120082038018008001c007), (311,0xe805f82d41600af054826411002f), (366,0x8003d01e00ec06d82f00f8070), (421,0x14008003fc1ee0f006f037018009e04e026412008503f01c00a002f014808001c007), (492,0x4001fe0fa07b037815e07e), (593,0x10007f83d01e00dc04f02700f8070), (611,0x1e00c803c81c00d2029), (645,0x5e028013408003fc1ee0f007503701800b704f027013208503800c0052020), (733,0xa0030017a04101f00e0060020), (736,0x5002000ff07e83ac1bc0dc06002bc13c09c04902280fc07c02080e0060020), (738,0x4d01fa0f507903c01d40e60380104070005), (740,0x14009a04001fe0fd07b83d41e00ef06e030013c09c03800f00700300178090040005), (741,0x3a01700af0548298148088), (885,0x3f41ea0f207683981840a2), (886,0x4001fa0fa076037008203d), (938,0x2220ff07b83c010c070034813c0920370148038010007), (939,0x3fc1ee0f00380104072029), (941,0x25c10007f83d81e00de06e02d415c09e04e01f80e004101f00f406000e), (942,0xa003000fa07902080e0060020), (988,0x1fe0f907b83c00e0036), (1257,0x5001fe0f707803000fa07001800bc052020), (1401,0x2000ff07b03c01bc0d806102f81700b505101f80f0070), (1434,0x8003fc1ec0f006f036017c07e0380104072029), (1484,0x6c02e0132096044015402a005), (1504,0x11106c02e013209604402100aa0440120030010005), (1617,0x28013409403d41e00c005f02e414c09903f01c007003601800b80520240100078010006), (1734,0x9a02d00e804101c00d4048014)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58102eb407b612520903008f8031c01fe01ed03d681ebc0a620111009ac25e411f500e5846d8240c135e00a3008f8202c11aa08d3046f8238411da08eb0483824241f3a09370815833d41e0e016304d08264c1312099904de824ac163a0bff01ec81fec122608f70072800a401ce0e608072c23dc013208d504698236c1e0e09090470823b4002e000b000a8245c0e4a00e100748039c017e0fcd05d780682016700c5023c811c408ae0469022e811d4120600c300518235411a608db046f8238411da08eb0483824241f3a09370815833d41e0e09af047f802cc086601370093804d411f60929040281eb4201a074d04958246c137a051b0598815640ab60553047b8057c145a001700058005407620cef048b81ba401ca069503488243c12260c8303adc3f340eab01d7063d4146e11fe08e10469823540d7e0c15048b8154c09aa000d02868127e08360cee8219c02cc11fe00c5023c811c408ae0469022e811d4120600c300518235411a608db046f8238411da08eb0483824241f3a09370815833d41e0e09af0405810cc0d7e0c15036a8245c0aa609c5079080054001a00130063803fc11ee0f0106778127c12f6041b0651814220867080b04818238411aa0433047d8146c0eaa055b02a98058c17ba09bd049582c34201a032781da81ba2016708ff023c811c408ae0469022e811d4120600c300518235411a608db046f8238411da08eb0483824241f3a09370815833d41e0e09af005980c9c086608fb028d8202c0eaa055902ad8154c02c6099904de800a4125600e7058681d6a1017090304008202c12560a9384de8056a0eab090304848238411aa08ed03fb82c741256075d0579410ce1206090904708235411da0b0708058156c101607f703f982cdc163a092b03ae824a40a4a07a903d682ae415860b448193c02cc11fe047902388115c08d2045d023a8240c018600a3046a8234c11b608df0470823b411d60907048483e74126e102b067a83c1c135e06d3060a81b540aa609c50219824f41f8a041b07808256c12f600290063803fc017e0dcf02848141c0a4a051b026f824a411f60327039dc26e401f50433823c8115c08d2045d023a811c411b6090304d78030c014606d30059823fc0daa09c5047082354182a0553035f8245c0d76091f00628234c11be08ed04758241c12120f9d049b840ac19ea0f0704fb810cc088a0525028d824a411f6075d0193826e412f2092b058e82a640fa607f9052e83ae41ade0aed007f803ea086708d504708242411da09f7023c8115c08d2045d023a811c411b6090304d78030c014606d30059823fc0daa09c5060a8154c0d7e0917035d8247c018a08d3046f823ac120e0f9d049b840ac19ea0f0703aa823ec137209790197810cc152604df03fc803ec1d7200ff080f82bb41666090e8219c23fc11be08e10476823ac120e090907ce824dc08d2045d0815833d408e208db023a8240c135e0457023c814340a1e0433021081cea065f1041019680cbc1252092b059ac1d0412350aed846d8234c11aa0f1f080f807e4121e0bb3048941cee122e091f046a8234c19de0197046d83c1c121200a5039d41d56122e091f046a8234c11be08e10476823ac120e090907ce824dc08d2045d0815833d419de019704fb823fc08e208db0783811d4120609af022b811e409aa0a970202814340a1e0f35021981084014a0979039dc345c1a3600c1005f83c7c203e02df024a82d3c208500b3847f803140186047504818117408d204570238811e4121208e1046a823b4026e0127047d802cc182a0553026a82a5c0a1a0431020d83cd413ed00b384818049c11f60135049482014026e07ad03a1824ac137a073b047f82a8c1572013300518235411a608db046f8238411da08eb0483824241f3a09370815833d41e0e09af0598815640ab60553047b8057c145a03b1037481a44154a091303fd8257c15860029055a8039c0e2e00b300cdc036c0283009b06774031608f20471022b811a408ba047504818030c014608d504698236c11be08e10476823ac120e090907ce824dc20560cf50783826bc0dae06df036e84114018a0ee300638039c01fe014106778066c0eaa08ff0576804dc024e0135059a82a8c11f6092902ac8156c05be07ad047b81cec013600e3006d8261c01760eff059b82d5e0e2e07fa8576c240c11c208d504e282bb412560b1d01ec81fdc11ee0151004d82c861ab601628576c240c121208e1046a823b4137a075d00b1824a40ab6052503fb82cc415460b370576823ec05be0eff059042716120604a303ae839341251075584818047c0142066300f68128c0eba092903d681ebc0a7202df057f4198e1206011f047b839840a17014501a5c262402c501ed84818047c121208e1046a823b407b20b37058e824ac137a075d00b1824a40aba07f3038f82ff416d60ab9047d81ea412f20c6a80cdc235411a608df0470823b411d60907048483e74126e102b067a833bc13ee08db082283c1c1dc600c704818028c135e075701a5823dc0336051502ae823fc160e01630050823ec132609bd0060802fc125604a302e080b7c175e0a75029683a040ea6073f05af4066e12060757046a8234c11be08e10476823ac120e090907ce824dc20560cf50677827dc01fe0363059c8142c11fe00a100cd8128c0eba092903b98247c00aa0d1b00cb80644122e061b04874066e11aa08d3046f8238411da08eb0483824241f3a09370815833d419de0363007f827dc1672050b047f802841206075700638066c163a092b03ae824a40f2e077306ce81d24123e0abf047d8015412f20d1b005f80644033a0baf02ed8243a03370aeb046a8234c11be08e10476823ac120e090907ce824dc20560cf5067780d8c01fe09f7059c8142c11fe00a1048181d5c03e600c703fa82b2c0e460727055a8245c157a0abf055c8066c031a0755068d8030415fe004906c7825e4175e01c9881e823ea03370917046a8234c11be08e10476823ac120e090907ce824dc20560cf506778066c1205) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8ed078f83c840052101f00fc8256c121e09130780833c41666093d00cb8160c15da05d70563816f201cb08db0481826bc0146011f04058235411a608df0470823b411d60907048483e74126e102b067a83c1c01ca014500a5823dc0fee07f3059c81c8c163a071f048b824ac17fa075d0494807b41e3e101f00fc8243c12260b33028dc1bdc0867) (ReplayFast.packedGroup 1 0x96b0dcf004c812cc096a0b990505835d20b030b4f049e8283c142a0f0104bd80304016e009902acc12cc099d01ed848b8247c11b6090904708234c11aa))))
def a3 : List (Nat × Nat) := [(89,0xff07b03c01c20a104c81c006c029), (98,0x7f83c01c20d105082640e0029), (114,0xff07b03c01c20de06c034018009e04e026412007e03800dc052020), (154,0xf005a01c0052025), (160,0x155011408601780a404e00a), (205,0x2aa04b815c08a04301b807c03001780a401c00a), (228,0x1e00d8054826412c08804281c0068018), (246,0x55408803c01b00d6068033813209003800c0040008), (403,0x10007083781b80d806802040f2041), (407,0x2000ff07a83c01c209e04e01d40e0035), (421,0xa0030008203e01c00c0056020), (537,0x7403941b00d00668324110048), (591,0x155016e09904b8228014006), (602,0xff07803a41b00af05502a413208804381c00aa037014809c02a005), (645,0x140060010407003701800bc056020), (653,0x7c83941b00d00668324110048), (684,0xe905f02bc1540a9053023805c029), (704,0x55409403a41cc0d6067031c1840be05782a811406802b813c07003701800a4014008), (817,0x50025c0f006002b80e003701800a404000e), (925,0x9a02d00e804101c00d4064024), (938,0x8883300d805c02a8134092011), (941,0x33012006c02e015409a0490180080022008), (1029,0x28010107f83c01c20c003800e0060020), (1353,0xa0030010007d02080e0060020), (1424,0xa004b81800ae02080f8070030017809804000e), (1434,0x1fa0f907a83c00e0054), (1451,0x8003fc1f40f607583780fc06f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8eb0483824241f3a09370815833d41e0e01a100728003c0fce06bb036181f8c0d7e06d5048f807b4122e04b3021e8031c01ce01f30780833bc0b7a097b01ea812ac028a00990583802fc11f60baf0246829d4095f0a450296812fa09570a4f048b8240c0eae09af04848238411da0ba90273807f4031604af025a8298414ea0b1b005b82bdc0a0a02db049481dc4095608fb0277c2dac189d03d585278245c1456090303ab826bc13aa03d504e982ea409ce01fd00c5812bc096a0b53000c8299403de04eb8386817ac1fc904e784848238411aa08ed048782ccc0bb104ab80778139c09d604ef03d340f5612560a99057081f4a001f047902388115c08d2045d023a8030c018a00b300d08039411b6090304d78028c0eae080b04848238411aa08ed000782684137a09b90495823ec163a0bff03fa8244c1596019901bb82ad416720b63047b8245c160600e702de40dde15ee0c13058d4066615ca075306124003e08f20471022b811a408ba0475006180314016601a100728236c120609af005181d5c1016090904708235411da016300a2823dc16720a4f0007824ac163a0a9903fa82c6c15960af7028282ad415ca0c2503a983e8a001f047902388115c08d2045d023a8030c018a00b300d080394120600a3046d826bc0eae016300a2823dc149e08e10405823541672015b05158234c11be08ed04758241c12120f9d049b840ac19ea0f0703ae80ec4125206e903ba81dcc0ee2076b06ce8247c0332072303fa82c740f7e0a89000780ddc1e020cef04ad80f5417520445801483c840c19037784948051411ee08d504698236c1e0e09af0476824e4127a00a106788293406ee0979022281d2c157a0747048d80a040d5e0a1d0539829d4017e04ab01c381ff406fe04c984ce800a2088b00a100a2823dc0e4609290476813240f4e0445021f814e416ba0efb07a18246c0b32028103574132600aa00a1049e824a4121208ed06cd804441dfe090f0255806440ffa0d1681bbc242411da04c88007c24a411aa08d307838242411da00c701bb824e40142005506788003c12f204c9847d82dac1d4d000f849e8031c125208f70060802fc05be0a75029c813240f4e000f055f8346c0322019d02f08243a06ef08f70469823541e020cef04bd80f5406eb0b5306e781234017d0199848f8236c120609af00518202c02b603b1037481d741252016300a2823dc11aa08d3046f8238411da08eb0483824241f3a09370815833d41e0e091700f68031c01fe01d7021e83c0412b6097b00cc804440f4e0531029c823ec017e0105007d803f40652037701ba8251c1236069b0347c39741225043d8783824f4001a0aec8072c236c120609af005181d5c101608d504698237c11c208ed04758241c12120f9d049b840ac19ea0f07049a8332c19920cd90676833cc145a0c150072805141e3608f7067b82ce41376095d00ad810f40eba03b1049481ba40ee60d9d055281a540d1e069103fa8246c12260c8303918245c03da01f900eb8073c18f6017f048782ccc0dee05d6821ec238411aa0c150484823b412560b1d058681fd40dd204a3056580ed416de09288072c238411aa0c1504818058c01ca09bd0586824aa034304750481802cc0eae00c5023c811c408ae0469022e8030c014608db04d78238411aa014b03f68058c137a092b007282c3401660457023c811d408e208db0481826bc08d2045d00618028c0eae080b03f28052c160e08fb00b1826f4099a033f0495803140fda00e5034e8246c13420bff048982664132607e9028a8235411a608df0470823b411d60907048483e74126e102b067a83c1c0aaa0a8b047b802640342043d0296802fc018e00e907e68413c160610290487833bc122e0a4b82d381832087b08fb0525813da034308f7023a8240c08f20471022b811a408ba00c300518236c135e00b303ab8052c02c609bd0495803140fda00e5034e8246c101609a103f282ffc1226099904c982c1c11f608d504698237c11c208ed04758241c12120f9d049b840ac19ea0f07021e81014081a09f70678824f402fa0d13068483f341606102900d04292e11aa08d3046d83c1c121208e1047682914149600bf079e833c4018e0bd900be83f341a12090f02acc2ccc173104cd8494814c4202500e584818058c137a0bdd040581ba4094603b50607402ce018a047902388115c08d2045d023a8240c018600a3046a8234c11b608df0470823b411d60907048483e74126e102b067a83c1c135e00b3007281aec0d7e0c15036a8245c03da00e702de8155411b609030051803940d7e091704d78237c11c208ed04758241c12120f9d049b840ac19ea08d5046983c1c0d7601ed0073816f401fe00c7060a81b0c023e080b0259815640eba0929026681ea412f207278298823ea0ab30a4f04848238411aa08ed04958128c163a0a9903e981fe416360abd057081c7c165d04cd84818047c125207af063581ea2096b04cd06ba81c9c003201ea8259c236c122e090304d78237c11c208ed04758241c12120f9d049b840ac19ea08d5046983c1c03da00e702de8293c03e600c7048f8047c05be05590576824f41e02097b0060802dc1b9e00990259813340e3e0727025a8198e03fa058180c5807aa096b090904708235411da090f05998234c11be08eb048383e74126e102b067a8236c1e0e091f048b8240c135e01ed008f8031c01ce05bd05278156415da093d016f8202c096a05810489807e40cc60af3804c83d2215db0cef00508271600aa073d80cb8346a0cc7090f02ef82aec05be08df0470823b411d60907048483e74126e102b067a8240c11a608d5049e827d41e020dc904bd80304016e0dcf025981c0c099a0929038a81d74156a092b039e8128a0ab302df046a8234c1e0e00150006800641e020cef04bd80304016e0dcf02ac416f6120609af047b800540cc504b584848238411aa08ed048782ccc05be00c7048b8247c11a60f070527816040bbe0f4102c28160c123609f706788256c12f600c1005b812d41a25) (ReplayFast.packedGroup 2 0xf0102e2805f405b7003f0687406861236092901928247c04820913046a8234c11b60f0704848238411da091700f680d8c06b602df016d8243c09ce0b3302eb82d3c13ea0d7e8072c238411aa092b058e8242411da04a3037581f4a001f0479023a811c411b6090304d78115c08d2045d00618028c0166075704058031411aa08d3046f8238411da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9370815833d41e0e09af0192806840e460b630392823dc156a0199047d826e412f203d506778002c013600290073803fc01be00fb04c2835ba07ab08d3046a824f413ea) (ReplayFast.packedGroup 0 0x343092904698237c11da08eb0483824241f3a))))
def a4 : List (Nat × Nat) := [(7,0x7f83c01c20a104c81c006e029), (89,0x7f83d81e00e105082640e0029), (114,0x4001fe0f207803981b80bc04f02700f8070), (204,0x3f41f40e507082f016a07c), (208,0x4001fe0fd07d03e01ea0f207803bc1cc0e106f03601ac0d4068033017c0bc05d82dc13c09c04c824812008a03f01f00ec07002a8134082038014808002200c), (365,0x13504201540880350120030010005), (442,0x2500f007702f815e08e04381c007003001700a4048008), (443,0x10007e83e81ee0f305f02f017607c), (546,0x2aa04401dc0de068033c18c09004702280600200088030014008), (599,0x3a016a0b00548298132088), (602,0x29c0ff06702f81600af05502980bc050027811805c011), (612,0x8802400da030010004401c008), (614,0x2000ff07d03c01b00b504c81f00f0070), (627,0x7803a01b00d006302640e0048), (629,0x3e81e00ee07603ac1b40ce05501c00d404b), (631,0x4001f20ea07403981b00c205a8288132078), (684,0x6c03241840b8051026412c092045015402a005), (704,0x14e06701b80bc057028013c09200e), (734,0x50025c0f006002b80e004f01b80a4040011), (817,0x14e06701b80bc057027812402200e), (839,0x14c07803300e006c02e013c08800c), (915,0x1f20f005c82640e0034), (926,0x111043015c09e02600b0038010007), (1250,0x111043015c09e0370130038010007), (1317,0x7703781a00cf064823810e04e), (1401,0xaa809004501a00a003801b80bc0520200088028010006)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x471046d811d408f203270489817040b8a055702fb8245c202e075682e2c244c0f920a6d05378242411c208ed046a823cc175e08df04758241c1f3a093702348117420560cf502388236c08ea090304d7811e411a60ab5055f81d4c0bea0cf10822818940b8a090f03ccc03fc1eb105f784b882aac0bd2076502fb81e0e0c8a068c83abc242411c208ed046a823cc175e090304d780f640fee07fb047b82c9c0a0a001500b18158402da05210395c036c0d2b0497025e4170612e20ab3057582bbc07b207fb034681794122e04d1859381caa064f0469022e824ac100200a3054f823ec065e08e1046a82a64182a07c905368299c13420a6f058e8242411da000f047982ebc018608df04758241c1f3a09370815833d408e208db023a8240c135e0457023c8234c09a207f703fa8405c15d60929034a8245c03f201a10193817040ea6076507bf8390c0c71075385368299c14c20ab906bd81726087e04b682e0c2bac125608df0470823b411d60907048483e74126e102b067a8236c120609af04698235413ee0cf104bf81d4c0b8208f70581803fc0b91075384798236c121208ed055a81714157200ff063081d2e160608f6834ac238411aa0b1d03fb82bac0fea0a9f047d829b414ce0a6104d08242411da08f305d78237c11d6090707ce824dc20560cf504818234c16c6072306b982ad411ee091b055c812dc1f32043f047f835ec028a0cf102aec40dc02c504d182388236c12be0469022e824ac100200a3054f823ec065e08d5047082a64145a0a5904d0829bc163a08df0476823ac120e090907ce824dc20560cf5023a8240c135e047904698141402c6016d00b3805bc0342091702ab835cc12360f9707808134419e1050580a88157411ed04d182348117411c208d5049582c7401460a6f052c82a64145a055705368003c11e600c302388236c08ea090304d7811e4121208ed034a813440e4a0505047b41a5608d20c15040081174163a0baf023a83dcc0ff60561057582ad415720d7b021f8301a0aaf09d50389835920343016f00b38257c03f205eb001183c0401cb094106fa4028e1256080102348117411c208d5058e8242411da000f047982ebc018608df04758241c1f3a09370815833d408e208db023a8240c135e047905ff8244c01460a5d00728068411f609b9019781a540d7e0c15048b81d4c0dd60af1058d8155c0e95075384848238411da08d5047982ebc11b6090304d782fb40e6e0521047f81d140ff2014b03a5c155402c608f703a3c059c160507458535829940e89069585358299411e60695039b81fec0e8b0ac50569812ea0e6f0a6b053282b0c0d5f0acf025d41a56120608fb04dc82b8411b6095f04d78242411a608d5047681bac1ae60aeb048d80f640fee07fb047b8054402c6016d00b3805bc16060f97048b83c040e4a050580058036c129a002880d0c14b40e7e0bed01ea40396125607c704848238411da08d5047982ebc0a760bed080c81bac0e7e0db48051c24ac10020469022e8238411aa0b1d00078030c08ea0903022b811c408f20d4703e981b540dba0b0d00728028c0fee0553047f8048c023604cd047d4028e123609090470823b411aa08f305d780684064a012303cc823fc0f0e00a280d0c24a4099a0775047d8046c11fd00e5846a8238412560801058e81f4c161a08df0476823ac120e090907ce824dc20560cf5046d8240c135e00e50494813340e6e0745047d826e40342016302ab81fdc0eea00c480d0c23ec1372092b04008351c12360bff04898234c11aa016d00b3805bc0a0a0f9703ba81ddc0be20f008072c24ac100208e1046a82c740fa606a705868351c12360bff0484823b411e60baf046f823ac120e0f9d049b840ac19ea090301928039402da016700b7814140f3201a103cc82bac0462016f048d80c94122609090470823b411aa08f305d78234c014608ff019f81e4c0be20f010677805f40b8a041d055581d940a5a0b9901138095c1bda090e82f8c23fc02ce016d00b88236c12be09af02f58245c0a2a07f502ab8155411ee000b0053838ac005105eb84af807e4001a0024828ac26bc0e460725047b805140a2905058495820041a8e091b05ff8244c11b609af04848234c11aa08ed01ec81fdc0ff608f702a98155c160608ff048b81c740e4a07130282823ec13720f97078081456001600a7006d4141603320de9055a4039612560801047082354163a07d3035382c341a8e091b046d82ffc1226095f0484823b411e60baf046f823ac120e0f9d049b840ac19ea090304d78234c01ca03d903fb81fec11ee055302ab82a2c11fe0caf00b1823ec1336019906f4829140a5a04f70202833c402fa04bf055a81c4c122e050185818075c1cb904bf856182b3c184500e584958200411c208d5058e8351c123603250484823b411e60baf03cc8039403430ac50569836040a5a0c228072c2bac12560801047082354163a07d3035381a4c161a0d47048d8236c17fe091304af8242411da08f305d78237c11d6090707ce824dc20560cf50481826bc11a600a3047f803940fd2014b054582a34195e0163047d8266c03320a450296813dc156a040504ea827dc19e2070d00be83f940be20ea100e88407403ae0fcc8072c23fc12560801047082354163a0bff04898236c120609af0484823b40fea00c500cc82ad416720b63038b823dc122e0145000a82c0c02c600e706a14031611fe09030470823b411f60caf00a2823dc149e00b3878882c6a01470aeb028a814840fea00a3055a82b0415720c23028082c6c14aa04b68051c2aac15b6100903b24003e01860471046d811d4120609af022e811a408ae047904848238411aa08ed0051803140166075704058003c11fe078703ba81e3c0f06051503c5824a40eba092b01ea812cc064e00e5036a806841619032784d082a640f92015b060a80c9a096708e1046a824ac163a04a30255c3094087b0a99058640f5615ca0dc280d0c24ac153200e5034e8246c11c208d5058e81fd411b60bff04898257c0341) (ReplayFast.packedGroup 3 0x193c407c208500a384848238411da08d50007823cc175e00c3022e811a412560b1d04008028c14c20a67054c83054064e0e3302fbc12ec0b8b0ad3056781fea0ab709090470823b411aa08f305d783bfc1b5d032782348238411aa092b005182a64182a045d051682a7c11f60a6705308296414de0801058e8242411da000f047982ebc018608df04758241c1f3a09370815833d408e208db023a8240c135e0479046980c9c0a760db5008d836ec097a0b6f080b823fc121e0493024b8155c07b207f703fd8156c19de0917047b82c9c001a101f0197c039c01b5032782348117412560801005182a7c11f6032f04708235415320c15051681f2414da0a6705308296413420a6f058e8003c0186))
def a5 : List (Nat × Nat) := [(7,0x3fc1e00e105082640e0029), (81,0x7f83d41e00e105082640f8070), (89,0x7d03c817c0bc05d82d81680aa051024806e035), (98,0x14007d03c81e00c005f02f01760b605a01c0060020), (114,0x9a02d00e803c01c00d4012005), (208,0x15502820b404802280e804f02680f0070035018008002200a), (403,0x55408803c01d00e106c031812008a04401c00a204f018008002200a), (407,0x8882b80dc03e01800bc04c00e), (490,0x1fa0f207683981840a2), (542,0x3f41c20dd05e827812408a), (597,0x1fa0fa07a03b01c20dd04f024811407c), (601,0x2000ff07a03c01d80e104f02700f8070), (607,0x1de0e705c02a4110028), (616,0x3c01de0ea073033815c04f), (640,0x33012006c02e013c09a044017808002200c), (642,0x1fe0f005f81c008203f), (650,0x25c0ff07803bc19e07002080dc022007), (683,0x3fc1f40ec075836c19e0aa), (685,0x7c83c81e00ea05e82640e0028), (686,0x6002d00e805502080f807803801a80c0040005), (736,0x10007f83e81ea0f307803981bc0dc06d83340fc070), (738,0x4001fe0fa073837814e07e), (740,0xe805802a41480a104c8254110028), (757,0x88024009e04d0180080022007), (760,0x14108003fc1f40f006f02ec16c09003f01d80e004d02080e0040007), (763,0x8003fc1f40e807383781600a905202200fc028), (842,0x5c02dc1600a90520220050027), (855,0x7783a01ce0b00548290110028), (917,0x25c0b805b82c015c0a905202200dc03e01800bc05000e), (923,0x1de0ed07382a4110028), (930,0x1ee0ed07382a4110028), (931,0x50412004f02680bc040011), (933,0x11007802b81200700278134040011), (961,0xfa07a83781b80db06a832818a05a), (972,0x9a82400a00490180080022005)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91b00d9c1c0c031301b300c4806ba067b0797049480eb40646024b07d680686067a0360800cc031408ea09030051826f4121208e1047682354001e08f305d78030c11be08eb048383e74126e0469022e840ac19ea0471046d826bc08ae04790469829d4003206d3035d81b0c0dae06bf060a8247c122e0555052780684121e101d080f8062c03fa016700f980574180e0ab90378816c4096a048d02458124419de08ff002a818be001a0d1a82d8c245c120609af000a807ac05ee00d903fc8058c0f2e103880d0c245c123e090304de8242411c208ed046a823cc175e08db04d78234c0eca0929081c80eb40646075d01b38059c02de0e6f00f68407c0e120c070273814b4169e08fb049e831841e02098106fa40066001e08f3053a8031408ea09030051826f4018608df0470823b411d60907048483e74126e0469022e840ac19ea0471046d826bc08ae04790469823540ea6016702d88243c0342062f030d81894122e0913064183c7c12be05eb0581800941e020cef000c82504091a0d75019fc26141a5501a184768235411c2090904798243c0eca092901918240c075a0baf081c8236c135e075301c48059c06ce09bd046f823ac120e0f9d049b840ac19ea08d3019f80684157207090378839bc07b2091f0400837c413ee0cef052383f2c1a9a091702f58244c0ecf0e51050e83dfc0ec101a184768235411c2090904798243c0eca092901c482ebc11be08eb048383e74126e102b067a8236c135e08d306038139c0bae052d055f823ec0de203d9040083f2c0ec209f707238169c0341076585d7814e4188d033f85758243c121208e104768235411e60baf0481824a4207203ad019180d7c0e120c0702eb814840a5a0abf047f81d94067e0f9103c940d7e12520e6f06d580d7a0ea709090470823b411aa08f305d78240c02ba0c07055c81bc40ea603d903cb824a42072075c83a9c20142072080a82d8c235411a60471046d8237c11c208ed04758241c12120f9d049b811a408ba102b067a84074018a00a30007823cc175e00c3023a8240c135e0457023c8407c1f9a0917048981c8c0b6209290402814e4180e0ab903cb81bd60ff606f1859b82d120b63090304de8242411c208ed046a823cc175e03ad019181bc4207205b100ad8092c06ce035d01ab80cec1f5a0c5d047f41bc6175e053903d18301a0b63091f01918240c075a09170391823cc14ea09bd04848238411da08d505d7840e402b6036702d883eb417d601bf060380d74086a043f03c6819ac0cde05b50577827dc064e0a1d06bd81d920b63091f048b8242411c208ed046a82ebc18fe035f048d81e341f42049d84fb81256080e0327850e83232018b047504818028c137a09090470823b411aa000f047982ebc11be08eb048383e74126e0469022e840ac19ea0471046d826bc08ae04790469803140dea0ac5037882b24158e06f304948243c075a0323080e81254064e0a75081c8056c06ce01670737831fc203e0fcd048f8246c122e091303398393c0d360619032282fb4097a04998534817d2092b08d50469811c411b608df0470823b411d60907048483e74126e0469022e840ac19ea090f080e811d4120609af022b811e40d7606d7035f8247c122e01ed00c58092c03fa0b548193c23dc11aa08d302388236c11be08e10476823ac120e090907ce824dc08d2045d0815833d4001e08f3006281bcc121e101d005181bc412520323023a8240c075a0ac7056482b0c158a06f5055882aa4137a0baf0061826bc08f2032701998059c0382015d00af81d7402a2014506da83bdc11fe050907e2829140ed20fc9020f827dc19de0a63048f839d40322048f8125806c2066708f7046a8234c11b6101d080f840a40ead032780618237c11c208ed04758241c12120f9d049b811a408ba102b067a811c411b604750481826bc08f208d3046a81b7c208a07f3079681414032f016700af4031608ea09030051826f4001e08f300618237c11c208ed04758241c12120f9d049b811a408ba102b067a811c411b60457023c8234c11aa00c501998123c11ee0753056981264159e0ad5024a8127419de08ff00058051407c60197036f80c9c0fe60561854781582032f08db046a8234c19de000b04848238411da08f305d78240c135e04e7080e81d5c032e05b100c68247c1a360d8f033541d5e0c1a091683a9c2ac4155209090470823b411aa08f305d78383c0ea60c228247c2ac4155209090470823b411aa08f305d78123c180e0e0f03a9c14b41252071f819181d9a0667000f04798237c11c208ed04758241c12120f9d049b811a408ba102b067a811d408ae0471023c823540d6e06bb036b81afc182a091f048b8065c11ee0555053a81c7c091e0b0080cbc242411c208ed046a823cc175e08db0481826bc11a6001502d88059c02ba0c23024c82b54092a049d06778139c11fe005500cb840741a35015d8481814ec0a72075d0494403161562047504818028c137a09090470823b411aa000f047982ebc018608df04758241c1f3a093702348117420560cf502388236c135e0457023c82c741002033303e6805740d7606d7035f83054123e091703a981d5c0ff2071f025f823dc0a42052d02d88059c0189075784848238411da08d505d78236c120609af02828154c0aaa08ff047b816c402ce01630657814ec0246100d047d416c611b6090904708234c11aa08ed080f82c0c121e04e704898175c0b620b8a83a9c2abc1552090304de8242411c208ed046a823cc175e0d9d056581e240f0e0ad1056981fb4125208ff027383edc075a012300a281c8604960c2c80aec2abc1552090304de8242411c208ed046a823cc175e08db04d78234c064e0d9d056581e140f120787056882b4c125207f5048f823fc184603ad02828048c0a5a015d0616823ec1b02024b04878139c1e82061b00d0c244c034209168193c242411c208ed046a823cc175e08db0481826bc11a603d903fb81fec11ee0505025f82b340e3a0721029d8245c02c6001500b380c9c1f61) (ReplayFast.packedGroup 2 0x8ed04758241c12120f9d049b840ac19ea0efd00ae8240c137a0baf019e823fc1546075d0095822f4201e08fa819ec23dc1206090904708235411da014506578058c01c608fb07cd826140e920b6b053281bc409d5013f80ae8240c137a090904708235411da0ab9037880cf40ff2050505458154c02be0163047f804fc02360929047d82eac0e0e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x91700c5836bc067a074903a682dac0de2091b0529808fc036a070d069f83f92096b09030245823fc15460491809581d7209170145065740cf611aa08d3047b8237c11c2) (ReplayFast.packedGroup 0 0x33d847b812d411f60a45025b829941846))))
def a6 : List (Nat × Nat) := [(12,0x7f83d41e00e10578284132070), (98,0x7f83d41e00e70708284132070), (159,0x2f01480a004001fe0f507803b81d20e606002ec15209e04e02640fc07d038015c0a004902300c0040008), (174,0x2800f006002e415209903e81c0060020), (196,0xa403200d0055028012408c008), (203,0x88830010004101f00f0060020), (208,0x17807c03dc10007903a01a00b0057), (217,0x2900f907482a40d0055028012408c008), (403,0x1aa0cd0548250110085), (409,0xaa811007803b81bc0d006302b813c0900380124060020), (414,0x1480a004b81fe0f907a83c01dc0e807303841b80da06c034019c0c206002ec1700ae054828813c09c04c824811408803e81c00d4057028012c092030014008001c008), (415,0x50415606c01e00c004800c), (431,0x2f00ff07c03dc1e008003a01c00d0038), (581,0xa0030008203701a80c005e020), (583,0x14806401e40d00570248118088008), (584,0xa003000fa07902080d4060020), (586,0x1aa0cd0548264110085), (588,0x3b01b80d0066831014a04c), (590,0x1aa0cd06102a41440990490228110086), (602,0x2800ff07803a01c20d806002e00fa07001a80c005e020), (688,0x3ec1800bf05b02b813c03e), (791,0x111043013c08c02600b0044010007), (888,0x3fc1f60f507303901840a204f027012408a), (890,0x4001fe0f607a83b81cc0e406f030814409e04e024811407e), (911,0x7e03e01ea0f207202d00fa079), (912,0xf806002000f207603a015c09204101f00f0070030), (939,0x7803b81bc0d006302380e004e), (946,0x1f20c906102bc1520a204c8248114028), (947,0x3f01f00f507203341920a404c822010a074)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36f04fb8291c143a0e510703804fc1b6a091b072c82c1206df092900b380d9c120608db0484823b40b4e05ad050982854122e091f0581839bc15fa0db50091817a411fe0ab500c7c2bac1a95013f852381d9a00770017046982354002a000b048b833bc0bca003982d38184a00230019047b803140146000f00618237c11c208ed04758241c12120f9d049b811a408ba102b067a811c411b604750481826bc08ae0479046982354203a013f00b38407c1e5a0fcd048b8411404220913035f807a400220a2d04b880dcc0bca0691027582ef2002309030479805b402ce016f01c48063c1252032301d68236c11aa08d3046f8238411da08eb0483824241f3a09370815833d4203a09af07e68244c203e0917035f823dc1e5a0211082282c1403d2036704de82ebc12de036f001d8246c1f4e08fb06da800e41ed60f290008803dc132a097f00148170600160f008008c103c12e60327064f833c4002202c784ad800a2007308fb04948235411a608db080f8245c203a0ced04708237c19e609090483823ac11da099704ce8277c13ce00290005800441e020cef007d803dc00720cf707cf8335c18b20933066680b1c049601bf048f80d7c06e305b505cb40b1e199e0929067380d5c06ba02c704f88339419be0ce301a0c2ab419d5003b84818237c11c208ed04758241c12120f9d049b840ac19ea08f7046d8235411a6101d04d78059c1f9a0913080f8245c0d7e0f2d010884114160a0929019180dbc075a08f305d78409c04ae029504d18265c133a003b0014819540cae000b02fa80c9c1e020cef0531805e41a1a0033001f823ec0a5a02fd873980bee142204bc814ac25bc14560903049480eb412260917035f8236c11aa08d304d7823dc11be08e10476823ac120e090907ce824dc20560cf500b383cb4208a0b0501c4805b4137a0ced067983ca40702037d066a81efc04fe0933067b8316419ae0f9f00a6800440052096304c58256c194e00e30780833c40e4a09db04ec8029c12ae02fb047f834a406e202fd02a9823041d6a029503f8804ac06820d5c801dc25bc145608db046a8234c11be08e10476823ac120e090907ce824dc20560cf5080e8059c1f9a0913080f80e2404620ced06798265c133a0029000583c0419de093b00bc8343400760cf707fc809b4176e022b84e3808aa06df096f01d68236c11aa08d3080e826bc02ce0fcd048980e24046208df034d81a94206a091b05db8265c133a09df012b81efc0052000b000883c04127601790686808ac007609c704f9834cc06dd018f846a8236c11ee08d304d78237c11c208ed04758241c12120f9d049b840ac19ea101f048b81afc203a0f2d082283f34122601e90108826f4100a053905b58319c06e608fb034d828b4065a091b00c783e5c1e02000b00148267413160763047f816c6028a01b980538038a031f080504848238411aa08ed00958046c11fe0aa303ba8154c157206f105b3404fe11aa08d302388236c11be08e10476823ac120e090907ce824dc08d2045d0815833d4203a0019047b8031408ea09030051826f4001e08f30061826bc08ae047900ae804fc037208fb0245812d411fe0ab90378813dc100a0703038381e5c0fee07fb02828154c02be0163051680ec406e60f2d00738070403ae018f04898320c18fa091b039c82eec156a06e90389818e2031f097100948201411aa08d3046d84074121208e1047682ebc0d2205c1055a8063c15b2018903468246c0c920fab06368113206e71045010380dca09ef09030494836d40eb901b9809f8006411ee00c5023a8240c014609bd0007823cc01860471046d826bc08ba0469022b811e4121208e1046a823b40372104500fe80844040e09170489807a416d6092901d68057c02a2022f0516825c40bca069105de81ba409d70afd03eb82afc0d1a041f857782ad2045f090303ae8048c11fe012b052280574152e04d500f5813dc0862051080f4c1c4c0bce0bbc80dcc236c120609af04798057411aa08d3046f8238411da08eb0483824241f3a09370815833d4203a08f704de82ebc1e5a00e700dc808bc1252080503a482dac0de2018f047f8051402c6012100f4827dc19de103d00c682564122e0bcf0763407a60e9a091b00eb8070401ce08d504698407411ee09090470823b411e60baf049e827d41e02095b00bc8107c1dfa0a11050a8283417320d1304cb8261c01c200e300f481c5c122e060b02f3831f41225041f84848238411da08d5047982ebc1c1e0be5038381e5c177e091f020e82cb2031f08f704848238411da08d505d78236c135e08d303ba81fdc0ff60505038b81c4c122e001500c78063401b603df06778125c1811022f80ae8240c137a09090470823b411aa0baf01d681d7402be013900918054411fe022f019ec124c1cae041b072a408be121208e1047682354175e08d304fb833bc207a01f380c8807be083e091e80dcc0704045e08f305228240c135e015d046a8234c203a08f704848238411da0baf00f782ae403e6092903ae83eb4027201230385823fc0ba201b9048d839c408160e7304fb833bc1e8604210005812f41dfa0d1a80dcc234c11aa025700dc805e402e602ef879c833c203e70703038381d340312091a80f7c23cc148a090304d78057411aa08d3080e823dc137a09090470823b4175e0c23025a812dc1dfa0a6100f5824a41546074d03a8823fc0952091b00a2824f41422015f078080ec402f20b9904028246c125207a903b9807bc047e091e80f7c246c036a0c99011381894050206e880f5c05741206090904708235411da04ea809fc11e408ea0471046d8240c135e000f04798028c02ba08d504698237c11c208ed04758241c12120f9d049b811a408ba102b067a84074003208f7006282ebc01860457036981adc0d7606c3036b81afc182a06d5048f807b4122e018b01b18039c038201f3000a807f403d601ef059380bbc027e0c23025a823ec067a0a970494813ae0eba013900918406a067b09090470823b411aa08f305d7805740679) (ReplayFast.packedGroup 2 0x8f305d7814e40e0605d082f4c05bc06ce090f0481826f4121208e104768235411e60baf049480eb406de052d02758174618460a150273413ae125209090470823b411aa0baf02e381c241baa08ff009180d7c1cde0eb081b7c23ec1b6a0f96809fc1a4406ce090f03128242411c208ed046a82ebc120605df02eb82ae40e060709049480eb40646))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc1504b881a440076013f055f815fc0b0606f1048d827dc19e2032b02e880dbc0bd20a45029680f7c1e2605e50532829540d1a0e49020f41746121e09090470823b411aa) (ReplayFast.packedGroup 0 0x7708db046982354145a))))
def a7 : List (Nat × Nat) := [(8,0x7f83d41e00e105082640e0049), (28,0x6f034019e0ca064823810e04e), (29,0xaa814109a03fc1ea0f007303841b00d006683241840c005d02b81520a204f027013209204801f40e004801e00bc050020), (199,0x7a83cc16e0b5053026412c036), (220,0x12e05700f806e03001780a801c007), (244,0xff07583781a00cf06682b813c090045013805e011), (245,0x5001e00d806002f016a0a905382640fa07903800d0060020), (247,0x1e00b704c825c0e0056), (249,0x7802dc132097038012408e007), (277,0x15406a01ec0e805c02d81600aa044), (279,0x5001e00d806002f81760b5054828413207d03c81c0060020), (330,0x14107f83e01e00e106c03001760ae04f027013209003f01f40e807003601800b00550270130040008), (355,0x8802400600200088038010005), (375,0x15501e00c905a82641140880380130014004), (381,0x5c02c01520a404b822010e028), (382,0x6c03541700b505802a4148099044021c050018), (414,0x7a836017c0b805b82d4152099044021c06c018), (416,0x74107803940e4070), (439,0x2680f807803001680740380154078005), (440,0x7b03781b00d7067826410e056), (441,0x4001e00e106f036c1b00700300144092011), (629,0xbc03fc1f00f007483781920c5054826411c08704001d00e0041), (635,0x14007c03c01800b403e81c0060020), (728,0x12e057010406e03001780a801c007), (736,0x155011402f008803c014004), (744,0xf907803601a009904381c0090028), (756,0x5041fe0f807803781b00d0062830013208e04381f40e807002a8120050005)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf5049d83c0411e6090300b3808ec09ee013f0402803140f4e07ad048781be40eea077703b98367411fe091f0245832bc00aa0191011f823dc02960237036182ce2007b08d504698237c11c208ed04758241c12120f9d049b840ac19ea093b0780827d411e60baf046d8240c135e003d00bb820140a72035300b380704027e00c503d381eb4121e070703ba81dcc203a0207047f8247c177e005500c8805cc179e01af048d809341c79013f848181d74027e012b0202823ea06a709090470823b411aa08f305d78236c11a6102d02f584074122e090f030d80cae0e0605d680bbc23cc11b6090304d78234c11aa092901a981d7402ce017701418243a02ef08db0481826bc11aa08d3049d83c041252075d00b3817ac122e036701d68257c121208e10476823cc175e0177047b8002c0656002508228081c1a9a05d7048f81c241cdd035384948291c121208e1047682354175e0903029d804ac1b6a0405019ec2dec1b25032b85238242411c208ed046a82ebc063e091b0703829b41d0901778481824a4075a08d50469824ec1e0208f305238242411c208ed05d78236c135e0a75079d840e40eba036700b3817ac122e061b00bb80a0e203a0fcc80bbc23fc125209f504848238411da08d505d7835340bae091f03848015406760e6f021680d640642024f00e4400f613d208db04af823cc11be08e10476823ac120e090907ce824dc20560cf50481826bc11aa09ff00bb816240b0605910062800f40eca091b000c809ec03be0389072e82dd420620c19048b84114163a0801035f81c8c0dd207f50136c15541619017784ff823cc11b6090304d78234c11aa090f080e8081c02ee0fcd00b38070402ba01d100f6c0064125101d184878240c100a005103d381eb40e0e077300cf401460eba035501a9806b2007b08f704ff827a411b6095f046a8234c11be08e10476823ac120e090907ce824dc20560cf5049d83c0411e6090304d7833b419e6058902c88246c04f6032d048b8186c018a003d067b80144063e03ad046d823dc13d2027b01968245c0d7e000b04af826f4135e0f9d049b8242411c2090704758235411da016d00b38077c071200290818807441832038304a682724163a0801037482c340d26096f066a824cc18b20cd707cf8053401b6072505de81fec1ee608cf047f8048c0be100c584948201401470539061c400f611e6090304848238411aa08ed001e8014602ba075d000c804ac1e5e0d60801ec26f407120d27060c800f411f6052d06f54006611e60a4704848238411da08d505d78240c02ba04f703ae804ac0246013905c482cfc11fe103d05308005e09fe04bc8008c003c11e600c3046f8238411da08eb0483824241f3a093702348117420560cf502388236c08ea090304d78115c08f2093506658332419b208d50469833b419e600a304de80314003208f700088243c002e0913064180144127609f507808002c07c601ed049480eb40646026d00ae813dc0eba015f0202804ac0246015100a18053411fe022f066e828b4182a0cc1065d8340419ee0283009f81644065a0917030d80caa065b095f028040cae157e032b040081cfc1729032b82c88162412be0baf01be80e1407160b030760807441f3205ef02e38184a027f090303ae804ac11e6015d05238242411c208ed046a82ebc1b260f430536804fc0979026d849480c8c120603ad046d8002c11e60a4704af8243c121208e1047682354175e09af01b38059c07120b030012800a4122e1045010580004129606bf013683f2c190a05df02eb8353412360709048f8381c1cde0a6d0531814ec02560db5025e8403c16ed026d840081f2c0dd101ed846d823dc11aa08d3049d83c04001608f30523827d41226095f04848238411da0baf0481826bc0a72070307978383c19020efd0703812a412360aa300f58059c07120b03001283f04122e1045010581f2c18cd01eb825a804fe03d608fa8028c244c121e08f704848238411da08d5047982ebc11b6090304d78234c13ee0cf10028814e40e0605d107078186c142a091702ed82c0c157e018300b381684096a005383a6823ea00a308d3046a833c411c209090476827dc1226090f047b8240c137a0baf046d826bc125203ad01918014406ce016700b782c0c122e06bf030d8169c1d4204e702ef813ac1416102904a080014127e0e73047d836d401ed00518481824a4075a09bd04848238411da08d505d78057400a604f6800bc243c11ee090304de8242411c208ed046a823cc175e08db04d781894002e015d0028827dc0ba20929027b80eb400a7075d00af804e402460151019e823fa00a3090f04848238411da08d505d78160c1ca205d70381813da002f090f03128242411c208ed046a823cc175e090301b38005c148e0a1d02c1839441c0e05d7047d8246c15720703038480cb40ec2092906da80eb41cb20e6f0582800ee0d76091e800bc00ec02ce0367048781894121208e104768235411e60baf046f823ac120e0f9d049b840ac19ea08db0481826bc11a609f7067881744125203ad01918005c0bbe05d702d3816b414260a150384807b4123e0e6f0002814ec1b6a01230226823fc09da055302884005e121e0625046a82384121208ed04fb8174412520323048180eb411a608df04758241c1f3a09370815833d419e2003b04b7828ac0462016f00b380d9c11ee09bd047982ebc11b609af0676833cc157e058502bf8246c06de052d000b817a40d7606c3035f8247c122e01ed012080054000a093f0113809fc04da0cf7066a824cc18b20cd707cf805341a52005300288113411fe04ed02a98124c0a210017854b823cc0a5a0a4504768235411c209090378824a411ee0baf046f823ac120e0f9d049b840ac19ea08db04d78234c002e0a0d05078282c205203df07898308c000a06bf0532829540e12044d0724813b4156a0b1b057582bbc0aa60675047f8247c02460e6e801dc05bc121e0625047b8240c137a08f3046f8238411da08eb0483824241f3a09370815833d40075) (ReplayFast.packedGroup 2 0x23f857181864047705e702fd404fe11b6090304d78242411c208ed046a823cc175e0a47001e8244c143a0f7f048d8364c080a0177047d8237c11d6090707ce824dc20560cf50469813dc027e0805006281e9c0f5a090f037c81dd41b3a101f047f8245c195e06bf00a582d8a02ef08fb046a8234c11be08e10476823ac120e090907ce824dc2056))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x41f83128175a070708db046982354203a101f00118245c208a0211063340dbe122608db04848234c11aa08ed049480314100a090f03d381eb4203e06f906ce80d4e122e) (ReplayFast.packedGroup 0 0x4b581c18243c0e06))))
def a8 : List (Nat × Nat) := [(8,0x3fc1ea0f00708284132070), (11,0xb805b82cc1600a9052025c110028), (12,0x5001f00f4078036018009904a02140fa07903800c0050020), (29,0x1fe0f0070837c0e0056), (30,0xff07a03c01c20d8060027813809904802140fc07d0380134050020), (40,0x29014007c832018007d03c814009204402080c0040008), (41,0x1f20f507803540e0034), (81,0x8003e41e80d806482a4132078), (98,0x1fe0f407803841b00c905482640f0070), (159,0x5001fe0f407803841b00c406002e013c09c04c824010a07e03e81c0050020), (187,0x11107f83d01e00e106c03101800b805a027813809904281f80fa07002a80c0050020), (232,0x5202800ff07c83d01e00e106c03201800b805481f40e005002200c0040008), (245,0x2800ff07803a01c20d806002f01700a905382640fa07903800c005e020), (246,0x2800f807a03c01b00c004c825010a07d03800c0050020), (285,0x7603ac1a00cf066831011804c), (287,0x3ac1c20cf066831011804c), (310,0xff07e83841ba0bf057827812408a), (321,0xaa8110048022809a049018008002200a), (405,0x7c83601a00c906202a4110048), (406,0x198090036017009e04d02200bc040011), (414,0xf406202e016a0a404a022010a034), (425,0xf0075838419a0c404601c009c04c), (439,0xaa811007f83d01e00e106c03101700a904c82401180780380130060020), (449,0xaa811007f83e41e00e106e036012007002480c004000c), (527,0x7403841b00cd0648310110048), (602,0x55408803fc1f20f007083701b00cd06202a412008803800c004000c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61b02d3823cc0a5a0a4502388236c12b608df0470823b411d60907048483e74126e0469022e840ac19ea04750481826bc08ae0479046a80c7c1f8e091b0221800141d0a0029054b84004145a0bbb030980746154e065c8095c0eb40642012b00aec0d7c1cde0194801ec05bc06ce08db04698235411be08e10476823ac120e090907ce824dc20560cf506788256c13ee090304de823cc175e09af047d825fc007a092906da80eb406420f97007b8246c127e040f00188008c00521045079084004122e06bf00ae8243c0b4e0d4502758177a02bb0917035f8236c208a091b0481824a4075a08f304d78242411da0fcd0108831e41226069b0374819640cba059300ae8074415ea07d9030781d5c0b6e0b9280e8c24a41f8a0195019d8092c06b9019581b88247a02bb0917035f8240c125203ad0470823540a0a07db03ee83f0c0c1e075702f2816d4145a091f02a9804fe067608fe801ec234c11aa0cf1047d825fc02de08db04ad82384121208ed04fb826bc007a101d07e680e0c1226069b08128246a007b0805047d825fc12b609bd0479826bc121e05d1006283fdc17be032106fa4008611aa08e10484823b4003209f700088003c11e60471046d811d4120609af022b811e402ba003d047d813dc100a0021009f400f608f2047502388236c120609af0007823cc02ba00a904698235411be08e10476823ac120e090907ce824dc08d2045d0815833d400320cf104ad827dc002200c3022b82914032a08050010800f4027e090f080e83f341eb201fd01c18244c122e06d50348828b4152e04f505458136c16d10195847980574120609bd04848238411da08d505d78241c1f3a0937049a8332c19920cd90469833b411be0cf30475824a4075a075d00af840e4024601390282823dc11fe0fc7011783f140286014d0249839c41cae0cdd03c781e2c1846091b020683304123e0fad065d809041a020361067b809fc1a4900a9846a82384121208ed000c827dc08ea090304de8003c11e60baf02388236c135e0457023c80d8c02ce015d0054824a409ee03ad03ae8057c024601390282823fc1f8e0fc50249839c40f1e078b06118246c123e0fad0808402a608f2047502388236c120609af0007823cc02ce015d00e08234c11aa08df0470823b411d60907048483e74126e0469022e840ac19ea00190678827dc00220457040280084007a00a90487804fc203a08fb00e8805e402ea017b048d83b6c02ef069b0489404fe120609090476812440f5a077506ce823fc09160caf047b829d40e2a0a51007dc12341cb500a9823c8115c08ea0471046d8240c135e000f00088059c007a0021047980574038208d3046a8237c11c208ed04758241c12120f9d049b811a408ba102b067a8006419e209f704de841140ba2020700fe8084412260917063381a440d360a2d048d805e4015203ad03ae8057c025605050117823ea007b08f300ae8242411c208ed046a82ebc0eca00c5038183cbc11ee01eb070740086100a08f300ae8242411c208ed046a82ebc15560aad037c8156c0f4e0e0f0603807ac11ed001980088003c11e600c3046f8238411da08eb0483824241f3a093702348117420560cf502388236c08ea090304d78115c08f208d3046a800f41226013f04ff8160c0b3605990487840740042016700e08057403da01d10822807f4122e090304d7823cc02ba08d504698237c11c208ed04758241c12120f9d049b840ac19ea090f080e8244c143a00a9000c81d7403a2012b00918084401f500a9835f8235411a608df0470823b411d60907048483e74126e102b067a8243c203a090304d7824a4100a01d103d6808441b3a037304614008611aa08d302388236c11be08e10476823ac120e090907ce824dc08d2045d0815833d408f20457023a8030c001e0011001e8244c027e05830487840740b32093b0780823cc148e090304d78407c122e06bf030c802a41dc602110010824a4100a0539063381eb406e605f306ce828b402170b3700d34008608e208db023c8115c08d2045d023a8030c001e0011001e8244c027e058304878235411a608df0470823b411d60907048483e74126e102b067a84074120609af04798291c12760f01080f8245c0d7e0619005483b8c0422002904ce8287400420c67081a80e240eba012b0091803ee118208fe8054c242411c208ed046a823cc175e08df04758241c1f3a09370815833d411b6000b0800823dc118a0a75079d40086121208e1047682354001e08f305d78291c08f20471022b811a408ba0475006180044007a0913050e83dfc1236013f02c18243c04ae031f048180eb411a608db04d78237c11d6090707ce824dc20560cf5080f8245c0c3206bf080e816640b3609ff049d83c0413ea09bd000c80d9c02da01c5014a805dc086a053b0290814b406ba08ff047d8322c032a01b50199829d4097600a90010800a4200208c48010c05bc132a0021007d8042c1a310333846d826bc11ee000b00a28029c20450295848180eb411aa08d3046d826bc121e101f048b83eb40e160c7f038e82b1c2072033280bbc095c063e0913046a8234c11b6090304d78237c11c208ed04758241c12120f9d049b840ac19ea101f048b81864203a08f305d78301c096e08f705328002c1e5a0bf7001480844145a099d014a404fe121208e1047682354001e08f305d78291c08f20471022b811a408ba0475006180044007a0913050e83dfc123608d3046f823ac120e0f9d049b840ac19ea093b0780827d4120609bd046d826bc1b26043f020281024086208fb0194805dc027e036700b6805bc0712036f01d6804ac01ee099704ca840d4096a038104878407418fe002907d68002c180e08f681c0c236c120609af046f8238411da08eb0483824241f3a09370815833d411e608d505d78244c206a04b501d6826f40c4a05f5057e8297414ca0a6f057482b8c15ce0bed025b80e04156a070903dd831fc06be0e6f02ef8247c0d7605a303378245c154e0afb0006828b4163600290282815542065) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1eb835f811d4120603ad0007823cc08f20471022b811a408ba0011000c802a40042003d02968291406ce08d3046a8237c11c208ed04758241c12120f9d049b840ac19ea0cf104fb82ebc121e05a7030d8139c0bbe06f307d682aec025601eb02758057414160f130091804e41ce60a6505308295411fe0dc90117c13d41c9201ed826b82ad203d7) (ReplayFast.packedGroup 0 0x497104906118246c0b720fad00bc8095c0361))))
def a9 : List (Nat × Nat) := [(12,0x7f83c01c20a104c82140fa070), (16,0xa003fc1e00e105082640fa070), (30,0x28211007f83d01e00e106c030016809e04e026412008403e81c0050020), (84,0x8883fc1e00e105082640fa070), (125,0x1fe0ee05802bc1540a9043810407e037), (133,0x1fe0ec075833c19a0bb04f027012408a), (149,0x5e01fe0f807803781b00cf04c821c0fa07903801a0082035), (159,0x1e00b603c81dc0e0057), (174,0x5e01fe0f807803781b00cf04c821c10007903a01c00d0038), (187,0x1e00e106e83540e004c), (202,0xf607803781b00cf04c821c0e0056), (232,0x7a03701b60d806a832c128054), (245,0x7f83e01e00e1067828413207d03c81c009c048), (246,0x7503981c80c205b82d41660a2), (279,0x7f83d01d80e6072033c19a0c205e02e016e0b5055029014409e04e0248114034), (293,0xaa814808803c01a80cf06382e016e0b50548298132090047022010e079038012406002f0140080010005)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25900364045e11be08e10476823ac120e090907ce824dc06c20cf504698235411e60f03005f401ce00de093f00394045613aa0e188057c23fc022a01170057823dc094a04eb81e38133a09c70a1705394136e05be0707047941306080a0da7051882d9c097b0a3b0241412ee02f6058b0487412de122604b58574817d2096700050254c26e400620c9080a9c234c11aa08df0470823b411d60907048483e74126e0361067a833c412b6097b04fb804cc0a3a0f0302d3836fc0bbe02df0381802dc02d601db02548244c1d42018303a6840c409e20b3f0495829ac09ae07d103e7835b41b3603bf049682b5c17ba014f00a982e0411ed04a984698235411be08e10476823ac120e090907ce824dc06c20cf50678815fc0b0a091b0250c00cc1a110469814480a4c08bb091f022bc1df40cd50437846d8237c11c208ed04758241c12120f9d049b80d8419ea08d500118092c043601ff01088245c121e05a7059982f5c086e04e68221c12340b95043f846d8234c11aa08df0470823b411d60907048483e74126e0361067a833c412b6097b04fb83c1c1206100b00b380e0400460913010d807fc0422091704878391c0b4e091b02ee800fc0b0a0d0c821ac2ccc1ca1040d8342810260e8207ac8202c40640f6607b105b780f8e07aa07ce81efc2ebc1cf503a385238300c0707058306c940e0612be020b001140d9e132a095b005f8026c1e010361865b80d8420560a2501b3825a412d60d0101bbc33541976093301b9c330406df0c59079140d9e06c2102b0511832dc19f60cb9065f824d419960cc9066c8337419b60cc1066b832ec1fb5036386638330c197a0cfd0681832ec12d20f8481b0c32dc19f60cb9065f824d419960cc9066c828a4144e0a2101ae833e419fa0cbb06608331419ba0cd704b58401206bf0cd5049940d76144e0a2904b28259c06b71007066d40cce18560cd6818fc265417f2001d800e800a2052b04a106e6409fe12be01f900114092e11b610010014409060f4e09288118c3bfc174d022f84de80e8c03d7014900b2407a6156e0ac3055a407260272075c8091c19bc123d00c585ac823ea018707af0494402a61ef2006d0053c00141e0100558494801160f5a04c103d74010e137209ab0583825e4007b016f007e4006600de0045003b40046121208e1046a823b41f9e08f28007c3e74126e090904708237c120e08eb04698235411da047902388115c08d2045d023a8236c120609af0815833d40186000f047982ebc00220019049582c7410020bf5025981b540dba06a1034e81a9c161a09a3052e8299414d60a6f04898246c0042090f0062800f413ee0cef00218245c00aa04e7037980f54037e055302aa823fc11ee000b005380f8c09520757025e814540a5a016d0245823ea00ab08d504708242411da09f704878236c12be0a710537829ac14ca0a5d0495823cc175e090304d7816940b4603d5048f802a4037e055302aa823fc11ee0123019d80154001605f10216800a40916000100e4406fe06ee0b668054c243c0b46091f04848238411da08d5047982ebc120609af00738059c015205c7025b814840a5a08ff047d832bc0a2a014b80a581fd2015300ff01b180904121e09090470823b411aa0baf06c98175c087e0405020481c0c1f5a0d63047d836d4163e035b06b7804fa0087090f046d8257c14e20a6f053582974134609090470823b411aa0baf0481826bc0bd601f900b3803fc03ae0b7506c98177c0bae043f020281024158e070306b1823ec1b6a0b1f01ea826e402c604e3028282c6a007b090f034e8246c0d42091303538236c121208d3046a824f413ea0f0100be840bc1d420e29050a8245c065a002586ba823da0043101d03ad40066002209090470823b411aa000f047982ebc11be08eb048383e74126e0469022e840ac19ea0471046d811d4120609af022b811e411a6001904fb833c412b600a90010800f4148a052d0095823dc004a0929006282014121e07a703d6840741f9a0f5900fe80e0c0df20d9d048984114122e06d500f440096001e08f304848238411da08d505d78006413ee047902388115c08d2045d023a8004401520021001e829140a5a012b047b808c411b608d3046f823ac120e0f9d049b840ac19ea0cf104ad8240c135e0043048b8407c121e00150581800a4004a03df04898250c000a093f082283f1c037e091b00f58177c20860dd507d6823fc024605d1048180eb406ce05e9035d8089e1cde091e80f5c246c122608f302d682854123e0c23025e809040b8e0a6505318089c03cf028102fa406fe1c7e015d8509839ca02570a750246812f20087047902388115c08d2045d023a8003c00220019005480084007a01df046d8234c11aa08df0470823b411d60907048483e74126e102b067a833c412b609f7047982ebc120609af035f8010c037e101f04878169c0c3605df009583d040b1609130641807e403aa01e70012404ae120608d504708242411da09f701b38243c0b4e04e707d6804ac11e606f305d78177c157603ad02968291411a608df04758241c1f3a09370815833d419e2091b06e480c7c0bd2015d07898048c14ca0a61052a808bc11fd0043835f80e2411b608d3046a8237c11c208ed04758241c12120f9d049b840ac19ea0cf104ad827dc11e609af040280714203a0fcd07ac8084407060373048981a6c206a0a2d048d8265c152e017906868010c007e0c7080e2c243c0c3605d080dfc11d4120603ad0007823cc08f20471022b811a408ba0011000c802a40042003d029682914038a036704698235411be08e10476823ac120e090907ce824dc20560cf50678827dc175e08db04d7807ac203a0fcd07ac841140496027f07d6806fc17d60c2305308124c14220a15047f8322c06ba031f07df409fe122606bf01d6814b4148a08e1046a831fc0256015d048d8102c1d0a025785bd83cda049708db0481826bc11aa08d3080e8256c005210010479814b4121208e1047682ebc20720123009c823dc11fe049307388092c1ba9) (ReplayFast.packedGroup 3 0x8e10476823ac120e090907ce824dc06c20cf504698235412f2097b047d8166e1cd60cf08101c3c0c0b350003846f8238411da08eb0483824241f3a093701b0833d411e6069d049281aa4122608d3046a819840d5a06ab01018260412f2097b047d833c41e020a9f05c28104c09e604e9047f8028415fe0f0300018166a040702030785802dc0b370f07075f4080e04ba020307ad80abc0b3302bb005b4164e1332099b015780aec0582055b87338073a0aab0261012e83afa0aa70ae9035481f420a770a9d040181f520a5b0a4f054a82c6a0a430c05046d40f3614e20a6501e68145608c203fc8280c255c12a200da827bc24ec12c200310276c05d41a1102f7839280bdc122d003380198001c04b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x46f02e3827dc19de0a17000683aac07f905c7848f8239c0d06090904708235411da0b3302d6810740b72064306b4416e6123e067106b880a4c125905b788058240a0a53090f047381a0c121208e1046a823b4166608df04758241c1f3a093701b0833d4122608d30205839ac13ee0cf102d6838041ad2052901f88240c0bbe04bb06fd416d611be) (ReplayFast.packedGroup 0 0x1f815d8031c02d601db015780acc0702002b01238007c123e0529047d816dc1506))))
def a10 : List (Nat × Nat) := [(1,0x12807e83c01ba0d505402000f207003400e0060020), (7,0x1fe0f00708284132070), (8,0x3c01d00a605202440e0028), (12,0x8c02600aa038010006402c008), (14,0x110048014409e0300100044018008), (15,0x15502520f007003741aa0cc0648308144099049022811008003c81c00c205c028013409003801800a40400180088030014008), (16,0x554066024011406c02e015409a049018008002200a), (18,0x7f83c01600aa05302380e002e), (25,0x8c02600aa04901c0080032005), (30,0xa082d007803801a80c8048014), (33,0x1800b402080f807003501900a4040014), (34,0x4001f20f607a0360152078), (42,0x8003d81e80f006c02a40f0070), (57,0x8c02600b0038010006402c005), (83,0x15501140190088028012006), (84,0x1550230098045016007002000c805002200a), (87,0x13607802f816c0b0055024410e07603800e0064016), (97,0x8003d81e80f007403600f0070), (98,0x2000fd07b83d01e60f005c01f00e0034), (138,0x1fe0fa07603ac1940af), (139,0x12807802a00e00380180098048019), (145,0x7b03c01bc0d806902580e0056), (149,0x2e015e0a9052022010e028), (165,0x10007f83e81dc0de03f010407e037), (169,0x1f20f006e03601a00cf06483001780b705a82c012809104402100e006102401040680300148080032011), (174,0xd806a831c16a0a904c822010e018), (223,0x4001fe0fd07d03cc19e0be05e02ec0fc07c), (226,0x1f20f0070836019e09904381c0090028), (228,0xa003000fa07902080c0040019), (243,0xec068033418808c03e81740aa04c), (244,0x3c81de0ed07503a41840a2), (245,0x14004001fc08203c01c00dc060020), (257,0x55404e02280e004801c00a4014009), (275,0x2f00f8078035810007903a01c00d0038), (279,0xa001fc0fa04101c00dc060020), (280,0x8003e41e40ea07303601840b805a82a4144078), (288,0x8003d01e00e806c02e00f0070), (293,0xaa8110078024011e0700180080018008), (299,0x3d01c20d0067833417a0b805a82781380940490228098034), (300,0x11804c01540920380100064028008), (319,0x88024009e04d0180080022008), (330,0x1e00af05381c0052027), (379,0x1fe0f007781c00de02f), (399,0x220090034813c0600290128080022008), (409,0x362197c184042), (429,0x37718d41b40c205d016808403a), (430,0xddc635061027c08401d), (431,0x3771ac41b405a), (432,0xddc57f0610288084022), (433,0xcc05a905d028813c022), (435,0x2aa04a015008a01c00c005e0290088034014008), (439,0x35818dc184042), (441,0x358183c184042), (443,0xddc5d306d03080b4042), (448,0x8802400c204d0180080022008), (449,0x3341920a404a0230110085), (465,0x19a0c906102a41440940490230114085), (486,0x3b41c20d0057827c122088), (495,0x1880c205482881320940490230114085), (497,0x2000fd07a03c81cc0dc06102f014407c), (514,0x2000ff07e83e41cc0dc06102f014407c), (516,0x8003f41f20f606c0354170078), (518,0x8003f41f20f606a82e0132078), (538,0xcd064830816a0a204c8248114085), (539,0x2200f00740298142099048021c0e00610180080018008), (543,0x1e00e8060026412008804202000e006101a80c0052020), (545,0x3a01700af0548290110087), (555,0x7c83781b00d706302dc12c056), (558,0xf907803781b00c605b82580e0056), (564,0x1f20f006c031816e09603f81c00c205f), (592,0x129042015408802400c8030010005), (596,0x30013008002c010407003500c8044010005), (601,0x180098040016008203801a8064022005), (602,0x3f41b80d0066831011804c), (603,0x7e83c01b80d006202300e004c), (605,0x1e00d506281c008a005), (606,0x3801800bf0508270130020), (608,0x2000ff07e83e41ec0e6072038019e0c206002f01440a104c01f80f8020), (621,0xf907803a40e0069), (625,0x3b01780b00550290122085), (629,0x5f02c015e0aa053024410e02e), (630,0x129042013409202400a0030010005), (635,0x9481340920350120064010005), (640,0x9702b80dc03e01800bc02e007), (650,0x70834016009f0488238118088), (656,0x78034019e0af04602200e0010), (662,0x1f40c105f02ec1640af), (669,0x3fc1fa0fa07a03b018207c), (681,0x3f41f40f406a833417807c), (682,0x2700f20700308164070010), (685,0x29812806602a00d806802e014009a03801800a4018005), (713,0x70033015008003401840b8058028013407a03801800a4040005), (716,0xb082a00d003801800a4048008), (717,0x55406a832416a0910450220014004), (730,0x78035419209104401c0052025), (731,0x140078030010007001a80c0052020), (732,0xf006c034818c09603801840be056)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f1874e823ca07df09bd01d8809c417c103eb84848238411aa08ed05fd823ca005b090f0341811bc120609af01f780fc4121208e1047682354167a041b0509823fc0bbe0eeb07cd8162c005a091281f4c2f8404720e2081dbc240c07570a8307c140c661cfe044a814bc049c023e0269847d807961ce208fe8016c11bc005a0471048182494137a103101d88312a019b090904708235411da090f030e83eca00070903000181aa4122606ab075f8257c0d3a09250105823cc135a090f047381a0c11aa08d3046f8238411da08eb0483824241f3a093701b0833d4040606ad0066826f4190603b1071082f8402b6023900b38077c123e038100158074c0d9a08af00f2809a4052e08b107a2403360006092903ff80afc0d520913035583afc12be069d04928082c11e609ad04878239c0d06090904708235411da0b3304698237c11d6090707ce824dc06c20cf5010181984019a00c301208176c0bae051303b581dc40a6205c3047f80f5411f60917031b836c412f203e901f982854063200bf004c823dc1c2a0d74818cc240c135a00c70074805ac1ebe0b0702de808de0a0a0d7505a9829640fc207d48066c08dc0006092903ff8240c0d520913035583afc12be069d04928082c11e609ad04878239c0d06090904708235411da0b3304698237c11d6090707ce824dc06c20cf5010181c140dde06f706d38133411f60979005b8031c02d60381001582c1c019a0cf1074a8285c1c8500cd84818141402d60103049481ffc11ce068303778242411da06f706d38133411f609b9047082354166608df04758241c1f3a093701b0833d40d3a092503548244c11a60661035681a640d56093900be80604128e0cef007b803f4136209ef0198803341e1e031905168190c074b04590190c106408a100cd80ed8268c14ba01d3061982774019a0d36818cc23ec0dde0909047681bdc1b4e07ff04818239c0d0608e1046a82ccc0d3a0925033081aa40d3206ab0787828b408b20419075783654089608ff036781e741b3e048b07f281cd411ee011506cd408de0006092903ff80afc0d520913035583afc12be069d04928082c11e609ad04878239c0d06090904708235411da0b3304698237c11d6090707ce824dc06c20cf50101819840d5a0699018c81c140dde06f706d38133411f609790088802dc1a8e0a6705368381c13ee0cf1011b8103c1a1103198481824a41226095f04928082c11e609ad04878239c0d06090904708235411da0b33046f823ac120e0f9d049b80d8419ea08d30061809040bb605d70289814c40b8608ff047d818dc1b62097904dc80fc4127a09f5050983c0408a2040f06848343c1a1a02cf807e802fc05930105065740afe12060003049481aa4122606ab075f8257c0d3a09250105823cc135a090f047381a0c121208e1046a823b4166608d3046f823ac120e0f9d049b80d8419ea0203033081ab40d32058902c5819040b0e064f04fb833c412f6000d01d880efc074e092d0088808dc0186024102898367411fe07b30787828b408320451015f81164147a0a3b02d38008c0fea091700738059c0e2a05bc811bc2ccc0dde023706d3811441e1e02c3820c828b20223092903548244c121208ed033081ab413460ae100e78367403b6011107b440afe125a092904928244c0416090904708235411da090f05998234c11e608df04758241c1f3a093701b0833d4040602370061817641b3a03f103d9818dc09020713015ec28f4147607f4811bc257c041609ad038281bbc016e0da700638076c070201cf022c8268c00270f0f051640036120609250489837f4055e02b3011c808da0007069d049281aa4122606ab075f8082c121e08e70341823cc121208e1046a823b40d5a000307d680e94001a09030009816240b16064104fb837f4055e02b30123808de123e05ad020e816e200270fad04928244c041609ad04878239c0d06090904708235411da0b3302ed8175c0b86063701f880fa4002609f705098285417d20dc7047d80afc0b6d001381f88240c121208e1046a823b411ce0b33049283a1c1cd60351047d826e417c5000d800183eb4074a08f3016480b3c0d520913035583afc12be069d04928082c135a090f047381a0c121208e1046a823b4166608d3046f823ac120e0f9d049b80d8419ea0203033081ab40d320a9d0009827dc19de058902038176c0bae05c3048b818dc001a05b50237800ac1aaa00c7047f802841e110013846a8234c11e608df0470823b411d60907048483e74126e0361067a8080c11ce0ebf04d680eac1226095f04928082c121e06830599824f413ea0f0104bd8004c083a041b050981064123e08ff02ed81764145a0247025d8161c055e02b7015d80b0407020f0900e7811bc013209a30744823dc09120a4f00e3c0fac14e5001384798235411a608df0470823b411d60907048483e74126e0361067a824f41e02097b048983afc12be09250105826b4121e08e7034182ccc040603b502058103c0ca2064f047d831cc0bb605d7048f816cc142a05a705078091c122e063706e380a1c08de0f61015b80aec057a02c101618361400560f09047f8004c1ace033b019080c64046e0109007e8266c136e01d305f38071c1bed03b582268115408a103ab84898257c124a020b048781a0c121208e1046a823b416660a63052f82a0c1c0e002304fb80adc055e02b301238247c1fc605ad020e819040b7103a584878239c0d06090904708235411da0b33034e824940cc206ab01d580ed4074a03b70481824b4153a0f8f05328298c14be053b070381ec40f660b1d04fb8364408b60419071a4000e0d520913035583afc12be069d04928082c11e609ad04738235411a608df0470823b411d60907048483e74126e0361067a8080c000603b501d280edc1206092d054e83e3c1f260a83047b8008c003f00c707994000e0d520913035583afc12be069d04928082c11e609ad04848238411aa08ed04878239c166608d3046f823ac120e0f9d049b80d8419ea020303568007c0005) (ReplayFast.packedGroup 3 0xf868315c1a6c0c5605f48097c23cc025e05370330c02dc0cbb016b02db4195e08160e9f06b483a2c1251065580458024c1d120902831cc2d4416fa06e107bb418de074e0ffc8312c1d340c1f052b03d6417ce08220c4082f8c2a6c0a9a05ef828b815f2044b01a301128177c0b16091a8225c112c11cd004f802780cee067601128179c0bcc02ab0155006d410be147e042e82f4c19ec1c89032383ac80c8c125505dd84cc8264c16d90271813880a041f2905c782fc8170e17ee00a78351828b2000300010053416f61332098904c7807f4002a02f30073c009c01bb00e7006e416ce121208ed03d38403415ee0d9a8294c1d0c1861050581588270c055d04558514828ac1e2d03f3850d818ac07f9))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x21105b240bd605ea0729048b411fe08fe047b077141a0e11b60db902a5c286c1885042382a58108c0d82067b81e982fc20cdf020706054149e15360527061f4145e0a2e) (ReplayFast.packedGroup 0 0x1a961e6608f28349c07fc1b79069184d58229c0126))))
def a11 : List (Nat × Nat) := [(0,0xaa808a00c8044014009), (1,0x7f83f41e00dd06a830015007002400e0040018), (6,0x7803801b00d2066032418009904382000e005c0280110070020), (9,0x10007e83e81d80e006d033013c09c04902280f8061), (15,0xaa811105402280d003801780a4014008), (22,0x3c01aa0a104c825c12208703e81c0090011), (39,0x13605b01e40ae03e01c00dc04c019), (83,0x7083741b40cd05d027812408a), (102,0x78035c19e0c404c82440e0048), (110,0x8882b80dc03e01800bc05400e), (115,0x5702400dc05001f00c005e02a0088038018008), (136,0x4001fe0fd07803b41c80dd06c03540f007002801100700300148090018008), (151,0xf907802e415009904001c00d00350180090040008), (170,0x12e05701fc0dc03701800bc04c00e), (227,0x7603441780b00550290122011), (242,0x1e00d806a82d413208804381c006c018), (274,0x1e00d8068032418c08803a81c00b2045), (283,0x8003fc1fa0f707a03c01d80b0057829811c07c038010407e02e), (308,0x1e00d806a826411008703800d8068018), (312,0x8003841b00cf05001f40ba055), (331,0x3c01b00d504c822010e07002080e4052018), (350,0x4001fe0fa077028413e07e), (351,0x7e83c01ba0d5062830015007002400e0040018), (353,0x6d02e813809904b8248114087), (356,0x140060010406e03501980c004e020), (359,0x14009a04a01800b4054010407803801b80d40600290120080028008), (377,0x12e05701fc09e03701800bc04c00e), (378,0x1e00ef05781fc0e006f), (396,0x3541700a004c8258110018), (400,0x6c028013e09904a022010e018), (401,0x1ea0f005a81e40ea070), (413,0x13605b01e40ae03e01c00dc04c016), (466,0x6c027c132094048822010e018), (469,0x3f41f20c10500264122040), (474,0x36018209904b0250110018), (475,0x7e83e41e00a004c82440e0040), (500,0x70030010006102e015c0a004101e00e0060020), (501,0x7803a01700b705802200e0028), (503,0x38018007d03081600aa05002080e0060020), (504,0x9403c015007003400f4070008), (505,0x38419a0b0050024411c088), (529,0x38419e0c105b828013e087), (535,0x2d8130097049023c10c016), (549,0x7803601700a004b02200e0018), (554,0x1980b4e0db05100e804401e), (575,0x8803841820a1028004401c008), (642,0xb0038010006102d81600a0020), (651,0x4001fe0c105b82d4140040), (659,0x1e80c105a82a4128034), (660,0x7e83e41d80e106e02f016a07c), (677,0x34019a0b0050024410e010), (729,0x10007e83e41e80f007503601920b805a82cc0f0070), (734,0x15c09003f813c09203e01e80bc022008), (737,0x7603841ba0d0067833417409e049023011404c), (739,0x7603841a00cf066832817409e049023011404c), (750,0x35010807402e01600aa04401e8050010005), (756,0x7403841ae0d0064822010e048), (759,0x80030417c0bc05b82d41600a0), (760,0x4001fe0c105b82d41600a0), (761,0x1aa0cd05e02d414009d), (775,0x8003e41ec0f406c030416a078), (786,0x8003e41ec0d806a830416a078), (789,0x7603841aa0cd062024411804c), (795,0xa003000fe06102080dc052020), (796,0x3f41c20d505a828012208e04401f00c2010), (810,0x3c01b00d505a82801320880380184042011), (811,0xf006c03541920b5050026411008703801840b2018), (814,0x129078030010007001a80c0052020), (816,0xf006002a010007003400e006a0300148090040008), (823,0xa403200d00580268124022005), (829,0x37819e0be050027c12c087), (833,0x78034019a0c1050021c0e0010), (840,0xc806082a40d006102c01240880410148044018008), (841,0x16007002000f206102b813c040011), (850,0x15502500f005402280e006801c00bc014008)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8df0470823b411d60907048483e74126e0361067a8234c11aa020d048b807d4040201ff04898236c0afe0fd7050d8177c0e0604db02d6823cc13ee0cef0781816d41cd608fb00968187c07ee03f5051c8006c07ba004905f782bfc07e209ab00508255c014a0903047f811ac0a3e077d02a48143c0a120665001b801dc020200f7007e81d3c09be0e99032f400de006e0ef9032d8299c0f3e05788024c24a412260fd703818136c11aa08d304738237c11c208ed04758241c12120f9d049b80d8419ea08f30781816d40afe05df02d6827dc1cd608fb00968187c02d600490261c240c135605b68024c28e41252091307eb81c0c11e608e7046a82384121208ed02bf8177c0b5a09f70735823ec025a05b504698237c11d6090707ce824dc06c20cf50781833bc0b5e06f7050d811ac0092005f077c8345c14d600a100528026c0bea05fb047f81a5c0a3e077d02a4828b41602050f026e8013615b20d9a8024c040c01920a39047d8235411a608df0470823b411d60907048483e74126e0361067a8244c0afe05df02d6833bc13ee09290473801dc0092004d047f8147c0efa0549028681424098604e106c9829ac0bea06a9034b824ac145a06f984e08198609be00fc8270c24a40efa051f047d815fc13fa04e103d681d041772092b02b4c2704192904e1847d8242411da081102b4824ac14e609c10571803f409c206d2830fc23cc133e0a8303304083600ae08e70130824a40492091f012a8246c04c601bb01518237c11c208ed04758241c12120f9d049b80d8419ea08d3046a8187c0b4605d902ef81c0c09b6057f02c48162c11e6091304fb833c41e06020b04b0825ec11b603c905a8808340bca0d0706848150c134a08f7034581bce024a08ff036ec109c1bad068b846a8234c11ce08df0470823b411d60907048483e74126e0361067a823cc1e060077057f810ac1b9e0e2482f2c236c00620035047d8160e0e9a042c82a1c235411a608df0470823b411d60907048483e74126e0361067a823cc1e0600bb035d8373c024a0e6d047f410b616f603f7053080fe614be04f08106c235411a6005704738237c11c208ed04758241c12120f9d049b80d8419ea0261049481c0c11e60f03037b81bbc09b60263015080a940546013d03ce81e94041a090304d581aec02d605b700ad823ec134209bd028e824ac11fe0ffd0260824b200af01bb01518237c11c208ed04758241c12120f9d049b80d8419ea08d3046a82ccc0d1603f90105807fc04360913048b8015c1236023d01298247c12520f8b06a681c0c09b6058302c2823cc13ee0cf10783826b4083a095b01f0800fc07ff072705cc40f8611e608d3046a8237c11c208ed04758241c12120f9d049b80d8419ea0cf104bd827dc083a0b3306898342401760dcf06ec8092c1785005780dd80fe40436020b0489807fc122e03ff03458242411c208d5047682ccc054202a3046f823ac120e0f9d049b80d8419ea08d30723815fc1c7e040707d98169c123e09f701238287407be0e510703824a411e608fb04c08136c1e0e09ad00978015c120603e102db40ffe121208e1046a823b41666025501248246c123e05a3071f4015e1226068b04848238411aa08ed05998015c0892044b02038246c0daa023d01ff82c94123d04078599838fc080e0bac802bc235411da08e104898242418de068b05998237c11d6090707ce824dc06c20cf504698119c08b606d502bf838fc1f6605a7048f827dc19de023d050e8101c1c0e0c1d074a8113414ce0ba1002b8179c0bca042d06cd828b40a860739026e82c6c15f2065a836ac242411c208d5047682ccc1236023d048f835340b0609f706b58380207f3068b04848238411aa08ed0599806ec054202a3046f823ac120e0f9d049b80d8419ea08d3046d818cc0dba06d507678119414320eb70654832b41b6e03f90479823dc133e0a5f054180f2405be090304fb833bc1c0e03ff004d8246c08920d5502288094c026e08ff06ac824a4028a0c0d05ee823ec02d60b0a836ac1b7411b6063300348098400d606d5049441b7611b6063304848238411aa08ed0599806ec0546091700fa8244c143606dd012a801a40492026100358246c123e0929072383bac0afe04db0381816b411e609f702da839ac080e0e9507a1823ec0bea03f50354811bc125609c1036741b7611b6091700fa8244c1436063303458242411c208d5047682ccc037602a101518237c120e08eb046983b3c08ca0e2f075b832a41aae03f501fc83dc411e6099f052f82a0c1af202df07528240c1c6e044b05f481144123608fb051b8094c137205b70494838e40f4207a5019481f3c125506d5846d8242411c208d5047682ccc037602a1015181a240daa091306378286c09b607030290823cc11ee09a50352805ac0dba0ebf0232836dc1d460a8302db823ea0dbb090904708235411da0b33012a809241236091f02d183baa0dab08db04848238411aa08ed0599806ec054202a303448237c11d6090707ce824dc06c20cf5046981b5404aa024900328246c123e0ea906a68136c0e06058902c5823cc13ee0cf104bd80f2417860961036bc373c1a120afe836ac236c121208e1046a823b416660ebf07f78119413ee0eb70654836dc1d4603ff026d823cc133e08fb0224825e4025d020d8470823b411aa090901058236c170601f5048b806ec041a02a3046f823ac120e0f9d049b80d8419ea08d306dc82dfc08d6046f0767809540492091b048f818940b4608fb02ec8177c09b6070302c48162c11e609f70678816d412c2003106848341c15fe007706e7810ac1bb106d386cd82ad40b5705ab02f041b3e11e6090304d580ec41bc606ba8366c1d0c178e06c38774836620a330ae9058e8151c036f0f8903e9406b6035a094f00db41106088203de824bc2a7c0a320c27024b83a040d7f06fb055a41aee016e08f2835bc1d7c1f5d04c58539813cc130a0a9105e6828b4098a042505eb41a9611be08e10476823ac120e090907ce824dc06c20cf50469823540d49) (ReplayFast.packedGroup 3 0x26ec23ec11e6052b07618362c1cd20125078682a2c0d76098902bd80fd602d6016481b5c245c11e608db04d68247c11ce08df0470823b411d60907048483e74126e0361067a8234c11aa0ced0679804b417de00c90063805ac073605b70125800a40062007704ba8184c0c2206c7036281c6c145a092d04b7827041a460cf707cf8335c18b20933066a80dac194208ff028f83b0a014b05a302bf81784014a09f70502808341b3603dd8571808ea041b076d00fac18f40cd900a582d1815fc0bc206f704fc800dc0da60049839c83a0a006f0ae302f382e820037005704738098412520249048f809541236026300dd80a840546))
def a12 : List (Nat × Nat) := [(13,0x3c019208803801840b2051), (27,0x3ac19e0cd064823010a04c), (36,0x7c83cc1b00d706a8310128054), (38,0x7c83c81de0e906583241840a2), (43,0x3c019209903801840b2051), (82,0x1f20d806b83541a00cf06683241840a2049023011408902b0150098048), (214,0xa403200d00580280124088007), (219,0x4001fa0fa07603341780ba04f024811407c), (250,0x7b03cc1b00d706a831812c056), (262,0x7c83cc1b00d706a831812c056), (437,0x3e41e00eb06d03601a00ca06302a014c09c04c025812008003e81c00d005e02e015809c0350100030010005), (494,0x3ac1a00cf066831011804c), (496,0x3c01ae0cf06482a013208403801a00880300100050018008), (506,0x94820008203e01e00e0060020), (508,0x3d01780b805a82c4128034), (511,0x3e41e00d804c825811007002a80d002a005), (515,0x6a834019e0cd064830814409904a8248114048), (534,0x1e80d005c02d41280910470220068010), (544,0x3641880c205482881420990490230114085), (587,0xfd07503981920c205b82d41600a90510220068027), (609,0xa003c018008003800d4052020), (610,0xf407783b01d40da06b83181780b5058029014409c04a024811c08c045022010e034), (622,0x1f20f006c035418c0c105e02ec1600ae05402981480a004f027012c08003f81c00dc06802b00d006002f0120080032008), (652,0x8003fc1fa0cd06082fc17809e04e024811407c), (673,0x128078035c1920a8047022010e07003400c0048019), (692,0x13405a02540fa07401c00d4048019), (705,0x3e41aa0d005c02d41280910470220068010), (725,0x74039c1b00d70680324188048), (754,0x7c83c01aa0d005c023811007000c8054020005), (783,0x7802c415009104001c00d003801a8090040008), (816,0x2680bb05b82d016603c01c00d4048014), (837,0x4a02300f006b833c150098048822010e07003400e0040014), (850,0x9403c015007003400e005e008), (859,0x7f83f41d80dc06a82d40f8075), (861,0x12807802a00e006801c00c0048008), (863,0x7903a81d20e606483081520a2), (865,0x8003f41f60f407602fc17809e04e024811407c), (870,0x8003f41f20ec05f82f016a09e04e024811407c), (871,0x78030015007d03801a00c203c01c0090040008), (873,0x7c83c81d40e406c035c1a00c90620308144048), (874,0x3c01a80d006783341920b805a02701320700308164090018), (875,0x3c01500a704382100e006802200e005202400a0030010005), (878,0x35c18c0b70578244110087), (889,0x3c01ae0c6057824411008703800e4052019), (892,0x2680bb05b82d016607d01c00d4048014)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25f048d8247c053208fb03a681a2400360079012f8095412360249048f80a6411f605a701428244c04c208df0470823b411d60907048483e74126e0361067a8234c11aa002f0479836940a5e070305f28267c14fe0a75053e81e9c092608db047b8240c077e08ff00008051402420381002fc059c17b9002f846a8234c11be08e10476823ac120e090907ce824dc06c20cf5049e83c040d1205a7000d8097c04aa091b01428244c12c20249048f8098400f209f5000483c0c12f6002f009e8018c024a0133047f8240c0efa042703d6819ac102206d9040d81b2412560273015980adc01fe0d048017c235411a608df0470823b411d60907048483e74126e0361067a824f41e02097b078181a240b4e001b012f809541236028504898258400f2000900178177c0bb6061d03818136c11b609ad00118031c0d75002f846a8234c11be08e10476823ac120e090907ce824dc06c20cf5049e83c0412f60f0303448006c00f2025f012a8246c0492091f014c823ec0b4e028504898258413ea000902c58017c11b609ad00118031c03ae0d1307ef800d412560a9f063881aec017e0dcf00174017e04aa091b02c38162c11aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f0104bd83c0c0d12001b003c8097c0492091f014c823ec0b4e028504898258404c20009030e836fc07920703026d81bbc0212005f001a8019405f2054300b58076c1fbe092b054f80bfc015e0903040882a0c0a56057902ba813c41476046b053581b32015f091f014c823ec0b4e0285046a8234c11be08e10476823ac120e090907ce824dc06c20cf5049e83c041226096102c5836fc0e0604db01e4825ec0c3a0f03008480be40a8601db07ef824ac153e016b008c800d413ea0153040882a0c0a56062505bd82cfc09e2077d03bf80ff411520a5702b3802ba02a708fb049582a7c0dde061d02c38162c050a09130484823b406d204f105358297c070a092d031b80e9c11fe0dfb013b8054a070b0a9f06d3830a206d3092b054f8247c121208ed03ce81e940a3a08ff031b824b40d8a0405019bc19040ce502ff849582a7c121208ed05a8817940f3a07a5029581474120608ff031b824b40982069d020240be6135a09ab02f2814ac1205010981e48235411a608df0470823b411d60907048483e74126e0361067a824f41e02097b02d380a141226096104fa804241a120aff070681a2a053302f9009680a6205f308d504698237c11c208ed04758241c12120f9d049b80d8419ea093d0780800c412fe05a701428244c12c209f5047981c0c1b7e05db046d8162c00020d1301c0826bc13520903047b80b860a6a0c06814cc235411a608df0470823b411d60907048483e74126e0361067a824f41e02003104bf8169c050a091304b0827d41e0601090170818741b7e05df014c81c0c09b6058b036b40b8611aa08d3046f8238411da08eb0483824241f3a093701b0833d41e06093d0780825fc12c209f5046d826b4070200c7079f8162c0bb60703026d82fba053308d504698237c11c208ed04758241c12120f9d049b80d8419ea0f03049e83c040062097f02d380a141226096104fa8177c1c0a058b03818136c1a120bef0352826b411ee08db07b881a2c08720dd88142c15fc168d0109803d8169c11aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f0104fa825841a0e00ff82c58177c0c3a08db002bc26b40701001b82d3821840d1208d504698237c11c208ed04758241c12120f9d049b80d8419ea093d07808002410da0c03059982e0c07860a0505038280c108208f3041a8239c105a08db0412820cc12f60079012a8092404be026104d68256c106e0873048d821d4123e0de104318008c041a02b7003d8031c07320167007f8075c0036086704898015c09b6002f02c58251c0302085f02f0820bc0c3608830150824b405320859048180dac0efa077f047f82244024a0c9d04288045c00ee09d7004c80424021e02e1047b82154066e02ff026e8138406d200fd058b8266c138209b704df80cc41a6209cf04f680a1417ce0393017a80be206d3038504758234c0a5601ff03d3824ac103609c1064183fc41a5a036901b6826141a6904e18447823dc14ee084704218213c113e0887044a820a4107a08790470823b4111a0849047d814ac03fe07a705b08226c1256081b02658133c04e608a1038c81ca40c02060302ff8151410f607c504448220410d20865075d413760e9e074d058f823ea06d702a3047d80a940e820bb904958270405cb012d007b40a960f56054103d740a8e0e9a052b03d540a6609b608d504698237c11c208ed04758241c12120f9d049b80d8419ea0f010479825ec11ce0133008b801dc13ae0299017280b82054306c5063140a6611be03a7014c82f7402ca09b904de823ec1256029b83a6807fa0533097700a480162005f04db04898075c02ce00c701248247c04aa091b0130801e411aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f010479825ec13ea0d13079f83f7c00c6002f047d824ac022e074d04eb807fc12060299040981ffc1bf60bdd0496809ac029e0f14814cc240c048207af028e81dcc04c708ff010dc18dc125901ff8295806ee102207a6802bc247c11e60bef035d823ec024a0133047f8240c0efa066b031281ae40d920811040d82d0c1255001b848f823cc0afe061702f08136c17de06bb047d804f4024a0133047f8240c0efa0a9b0335814240c4a06c702b2817cc1d850009846f8238411da08eb0483824241f3a093701b0833d411a608d5015180a94054201bb014c80a6c00ae08e7012a8092404c20263048d8247c1252001b060182e0c11e608db00048082c03fe021b04d68244c122e057f02d18178409b600a50538829b412c60a63053482874143e09f7067882814140e0de101068366c0bce05fd0354824ac06d60a0304bd8184c0c2206c7036281c640e3604850516824b409ba090300998137e137a06ce826ec137411ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcf5049e83c0413ea000903a681d2409f6075103a18246c1256022d0128808f4123e041d070082e6408020ecf04ad8018c12f60f0704d6802bc12260c6f030b81c0c09b605df02c280f82015f095b00be827a41a220d13068a808a407020b3b07ef822b40f2e066c8031c246c121208f302e881c0c0c2e0e1b0489400be00360689003c809540492) (ReplayFast.packedGroup 1 0x1ff090904708235411da0c6f030b81e840daa0e0105178112a015f002f04738006c0b4e0689046a8234c11be08e10476823ac120e090907ce824dc06c2))))
def a13 : List (Nat × Nat) := [(4,0x1e00c903801840b2051), (13,0xf9078033c19208904381c00c2059), (23,0xf9078033c19208703801840b2019), (43,0x8802400c204d0148080022008), (47,0x44418008002080f8070020), (49,0x1f20f007203601ae0d4067832413208804381c0090028), (87,0x3e41ea0f0067832416a08703801840b2020), (127,0x3e41ea0f006c035c1a80cf066832416809904b022010e0700308164090018), (221,0x7e83e41e80e806c0304170078), (255,0x7e83e41e80e806c030416a078), (269,0x2800fe07803000e006102080dc052020), (305,0x2800fe078030016c0700308104052020), (322,0x6c035419e0cd0648318110048), (333,0x7e83e41d00d806a830416a078), (336,0x7f83e41b00d7067831812c056), (337,0x7c83d81d00d806a830416a078), (338,0x3e41ec0f40740360182078), (368,0x3e41d00c206082bc1520a20490228110028), (370,0x13405a01d00780350148090032014), (411,0xf606f03741b00d706a831818a056), (437,0x2680f907b03c01d00d806a83040f00700148090032014), (450,0x1fe0fd07c83b01cc0e406102d414407c), (623,0x78030015007d03801a00c204101c0090040008)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d007f8000c048e034f0139826f4135e0009015f823ec0cae0e7102988003c11fe024101f481c0c023e08f281a7c24ac0ffe02bf047d814c4175604cd03d9816ca057f09af046a8234c11be08e10476823ac120e090907ce824dc06c20cf5049e83c0413ea097f07fb826e402b6016b014c836fc0f4e043f029c823ca053308df0470823b411d60907048483e74126e0361067a8234c11aa0703026d823cc1e0e06ba801fc247c083a02a08001c02bc01fe002d00178239c003605a7034480024121208ed01a780a64125a080901be80ec41256000302ed81e9c0f5e0537029c814f40ee60771048f808f4123602bf02c38382a0007000903448006c005e08e70016803fc069e029904968202406fa03b10495826bc015e08d504698237c11c208ed04758241c12120f9d049b80d8419ea093d07808256c0b4e09f503818136c0dde06f704798369c12f60f07026682fd411f60ff7035d8031c0046061d01e48177c07320003048d808f4007e018500848247a0733053b01c9c2a0c08de038b853880ff206fb08d504698237c11c208ed04758241c12120f9d049b80d8419ea093d07808256c12060537012081eb40e0604db03ba823cc11fe097b0783826b4015600c7001180da60c3a03c90541811bc05ff03fd017cc29b40ae9029981a78235411a608df0470823b411d60907048483e74126e0361067a824f41e0200ff04ad800b4005e08e7000d81a24001203a901d380e8412060537012081eb40e0604db0479825ec1e0e09ad00af8247c047a091b00a9811340892041b0237823fc0046025d8063802ae017600ab005b4054e11aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f010381823cc12f60903049582a7411ce053704ad8102c080608fb00a9810c40832022985e9806a61eda0a6507114054e0e0608f304d68235411a608df0470823b411d60907048483e74126e0361067a83c1c0dde04db049582a7411ce053707b08112c0046045b0063802dc023a08ff03b78054a02bf06ef049582a7411ce053704848238411aa08ed020e830841c02076d0225828bc02a70d9b008cc0f540faa0ee905ad402be11aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f01007f8256c005a002f04738006c0b4e068904fa800240346025d00d4806ac048a0251048f8246c083a02a10496802bc075203a70481814dc076a0241020781c0c021100af846a8234c11be08e10476823ac120e090907ce824dc06c20cf5049e83c0411ce041d0708823ec12fe095b04fa802bc0232090301da8103c1a2601090011826b41352012f83b2823da023308d504698237c11c208ed04758241c12120f9d049b80d8419ea093d0780825fc12b608e704fa826bc1eb201670689801041c020fd90097402be11aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f0104bf8239c083a095b04fa83d841c4a09030057826bc1372053907e88057c1c0208a50686403fe005e08e7000d8169c0d1208d504698237c11c208ed04758241c12120f9d049b80d8419ea093d07808236c0232061d01e4806a403560245012882d44123e091b02378107417860903070880a8411f6092d04bf826e4074e00af0381814e414fe049b07e88385c07ee0dbb00af832040183016b0060402be11aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f0104bf8240c11e60dcf04d5819740175002d80178239c003605a703448235411a608df0470823b411d60907048483e74126e0361067a824f41e0200090057823ec1772002d00d1806a40356024501288247c1236041d03a080a841256092d04e080e8401fe08db030e80f241ec2090300a98244c12c200f880a9c236c11aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f0104bf8239c0afe0a1b02f180fdc0e06061f014b823ca01ff0741049582704177208e702d38235411a608df0470823b411d60907048483e74126e0361067a824f41e0209f504ad803e40afe061702f181c0c0f42010900208380201f3092b04898320c1fbe02730628400b611aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f010057823ec12fe002f04738006c0b4e06890004803fc050a07410489824ac04e60119007c8247c0472002d009e8186c02a605db03818136c0f420797047983c1c135a0381015b8031c056600bb005b80ec407420dcf008e8240c125a08ff00eec106c02fb054d02844054e122607410495809cc11aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f0104b08239c0b1605cf0329840c4058201d7015980ec41206053701da8112414220e0f0783826b4086d013d84898237c11c208ed04758241c12120f9d049b80d8419ea08d3046a8177c0ba2058b0783826b4206201d701c0400b60232074104958239c0b4e061d06df8177c0f4206530226800b40891011984738236c1d9e061d07f6403e6005e08e7020e81a240b4e001b007f80a140e82092b0641802bc11f609c10489809cc177208d504698237c11c208ed04758241c12120f9d049b80d8419ea093d0780825fc01f21031007880e2c0082037d01da80ec4120500f98473810740b4e028504898235411a608df0470823b411d60907048483e74126e0361067a824f41e02094302c58177c0bb600cd03818136c0f420797047983804135a064901c0819d4018e0bc506e7802ea01e308fb04e08235411a608df0470823b411d60907048483e74126e0361067a824f41e02091304b0825fc13ea103100ee8345401ee00f9078380d5401e20fe103be823fa01ff00af047d800bc11ce001b02d381a2411aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f0104fa8246c047a003f048f803fc12260ea106bf8258402fa061d02ed8236c0e0604db0084c23cc11be08e10476823ac120e090907ce824dc06c20cf50469823541e0e09ad01f0403fe005e08e7048d808f4123e041d000d81a2401fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b7031b809a2073308d504698237c11c208ed04758241c12120f9d049b80d8419ea093d07808256c02d60167014c80d3e1b7e0022815fc03fc135e00030057800b4005e08e7000d8169c0d120009001f808f4048e091b01428244c069e09bd013980afc100a079501f480a5c1fc102bf83448169c003600af00178239c007e023d048d80a141226) (ReplayFast.packedGroup 1 0xeb8075833dc07870cd5019983e7a04d309af04738235411a608df0470823b411d60907048483e74126e0361067a824f41e02097b078380a5c0732))))
def a14 : List (Nat × Nat) := [(1,0x1f20f0067832410e08103801840b2020), (22,0x1f20f5078033c19208703801840b2020), (31,0x1fe0f9078036019e0c604c821c0e0056), (85,0x9402a00d003701800a4048008), (87,0x1f20f0067832410e0700308164092020), (96,0xa081a00700300148098048008), (117,0xddc57d06d030814409c02d010806e035019808803c01c), (120,0xf907803601ae0cc05a021c0fa07403801840b20480220060028011), (124,0x3f01e00cc04001d00e0061028011007800c), (127,0x1f20f0067832410e0700308164040010), (132,0x1e00d7067832415009904201c00d0044010005002200c), (140,0x2000fd07a03c81d60e606102f014409e04e024811407c), (151,0x7c83c01920c2054828813209204501c005c028), (158,0x1f20f006c03541a00cc0648318132090044021c0fa0700308120040011), (169,0x4001f20f707a03c01d20d806a832412a08804381f00e00500200080030011), (175,0x4001f20f707a03c01d20d806b832418208804381f00e0018), (190,0x7f83d81820b805b829812c036), (212,0x4001fa0f906a83041780b8058828013c09c04902280f8040), (238,0xff07b03041700b7053026410e036), (276,0x2000fd07c83541820bc05c028013c09c04902280f8040), (302,0x8882a00d003701800a4048008), (308,0x7c83c01b00d5067832418008804382000fe07003081400900410148080030011), (332,0x2500f907803a419207001c00c0048011), (351,0x7f83e41e00cf064830010e0700308164082020), (380,0x4001820b8058028011a040), (383,0x2000d006082e01600a00488238110040), (423,0x2200e806c033c19208804381400900300100044018008), (436,0x2000cf0648304170099048822010e040), (446,0x10007f83e41e80f006c033c192099044021c0f00700280100040011), (453,0x3b41a00b0050024411c088), (457,0x3b41a00c104c824411c088), (460,0x14107c83c01b00cf064822010e07002801200700300120080022008), (481,0xddc5a706d030814405a02100e804401e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d504698237c11c208ed04758241c12120f9d049b80d8419ea093d07808256c13ea05db03298162c0f4e0d150408840c41255000380178239c003605a703448235411a608df0470823b411d60907048483e74126e0361067a824f41e0209f50004803fc12b600af00018003412060537001f824b4025e002d040882064125600eb00848246c045a023d048f810741c020f61022582e640046046702b680adc1ad602b306d280a4c12f60195068981e6c027b018502ed40426103208110495803ac11ce012f046a8234c11be08e10476823ac120e090907ce824dc06c20cf5049e83c0412b605a701428244c04e6010904bd803c40f36013d02ef81874004602b7015980a4c05120194809ec244c11ce0537046a8234c11be08e10476823ac120e090907ce824dc06c20cf5049e83c0412b609f502e78162c027a0fdf02378345402a7040f0224403c60b4e028506df803c2021305a701428244c025e08d504698237c11c208ed04758241c12120f9d049b80d8419ea093d07808256c11e605d103818187401e305db00118162c03ae0fde8075c235411a608df0470823b411d60907048483e74126e0361067a824f41e02095b04738169c13ea0f0704a1823cc0ba20703053e8185c0bb60e0f07468244c1fbe0a110524809cc058203b502d080acc0c8e028902dc400b6005e08e7007f804bc007e092d00068240c0a6e00030057800b4003605a703448235411a608df0470823b411d60907048483e74126e0361067a824f41e02000901b4803ac06aa025301a68091c1236091f01428107418420e0106f0838440806040f0516823ec152a097f008483c1c128608f3007881c0c14fa092b02ed83a3414d60d528097c242411c208d50476826b41352012f04794042611aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f0104ad827d4004600c7068980a641d6500eb84738240c0a6e0369046a8234c11be08e10476823ac120e090907ce824dc06c20cf5049e83c0412b605a7012081eb40e0604db0479825ec1e0e09ad001180adc018e00ab047f8106c18a6046901da811d4162a02b3048d80a1402a600cd81398244a007f000d0481803fc005a002f04738006c0b4e06890004800fc100e024701be40036000600af046a8234c11be08e10476823ac120e090907ce824dc06c20cf5049e83c0401fe095b0016800bc11ce001b02d381a24001209af0006814dc01d600cd001f8201c047a0247011c8246c0482028503818244c11e6097b078380a5c053202bb00638008c0c3a03c9045583d841506046f02ef80ff40566041902248193c143202730251403ae005e08e70006814dc01fe002d000d8169c0d12093d00048237c11c208ed04758241c12120f9d049b80d8419ea08d3046a8106c18a60ecd07b0815bc08b6046702b9823dc01d6010901aa80d44048e0ec302498129c11e60f0707a440426001a068900178239c00360c5302b98106c1ec20537007f826bc11aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f0104ad800b40012011f01208247c0e06023d04798246c12f60f07014b82e94053100eb846f8238411da08eb0483824241f3a093701b0833d411a608d5046583e6c04820703026d823cc1e0e0af28066c24b4005e08e70006814dc01fe09af0001802bc005a001b02d381a24001208ff00668247c047a0247011c8246c050a091300758204410320571049583e6c04e60e1f0117403ae125a08ff048f80d0c029209af04738235411a608df0470823b411d60907048483e74126e0361067a824f41e02024103d681c0c0dde08f303c8825ec1e0e029701cc808bc02ca092b04dc80312019b014900178239c001a0537007f826bc0006002d000d81a2411aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f01020e838040896056f02b983e6c019a091b07088103c11f6097f04dc8059402d6016f014c803dc069a07a68066c006c001a002f0473814dc0d12041d0225815bc1f360573007f826bc11aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f0104ad800b413ea025305cc809040f5a0703026d8057c11e6010901178016e02d60e668006c000c015e00ff0016800bc11ce001b034480024057e092d00068247c01d6091b01168094c00b6011f047f80334014608f280c1c14e40f4d011f83be83932019b08d504698237c11c208ed04758241c12120f9d049b80d8419ea0f07049e83c0412f609af008f80e640c6d005b8496803ac123608e7048f81074135e08d504698237c11c208ed04758241c12120f9d049b80d8419ea093d07808256c13ea005b07838060c0e0604db03d281e6c1c02044b05cc80654145e06e301f081b1c030a00cd02404060e11aa08d3046f8238411da08eb0483824241f3a093701b0833d41e0e093d0780825ec12b605a704fa831bc1b7e05db021f8244c00460183047d8344c00c7053105cc4016e125a00eb048d8239c123e041d02d3827d4127a090904708235411da08f300e2817440eca006307f081c0c0a72081f030b8187411ee0aab055682b941492077f03be8176c1c1e0daf059183804029e08ff02c78126c145e0d6b0240828a4144e096d051e81acc0ce20cb3002d8046c09ea04e5046481f44039708c703e14016e044608ff0489824b4135e08d504698237c11c208ed04758241c12120f9d049b80d8419ea0f0104ad8239c20760ff300b88077c02260b3b0818830bc00b609e103e8807340f8608cd00e5403ae11ce091f020e8169c04d208f300e2817440e060539030e8176c1c1e0b230700828bc0c8e0481051e819c2001b02bf0496803fc135e00030057800bc11ce001b02d381a2400120f9d049b8234c11aa0ced04708237c19e609090483823ac11da023d01238246c050a09130134823cc1fc201c502e881d940e06053901a28187411ee05db07078053c0b160a11024d8124c1c220f5d0226823fc11f60a2f03238046c13720481000683b4c1452096d013a809ac01d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd84848241c198a0cd7062c824cc11aa08d3046f8238411da08eb07ce824dc06c20cf5049e83c0411f6097f04898240c12b6093506658332419b2000d03818136c11e600ab008e8040c03b6038701cd8074c186600fd04d98337408aa0a95066a827241fe2081107b682d040a8e0b130496400b6120608e1046a824ac10220a9d0114400361226) (ReplayFast.packedGroup 0 0x1b002d064182704001a0f07047981c0c1c1d))))
def a15 : List (Nat × Nat) := [(1,0xf9078033c19208703801840b2020), (6,0x6372d395501f20f006c03541980c906302e01680a6050027813809904a822811008704001e00e006102e015c0a004802000dc06a03000f005002200a), (45,0xa082a00d004501c00c0052005), (49,0xf906c02d4132096044015402a005), (102,0x1e00cc03e81c00c205d), (120,0x1e00e806c035419e0c9044021c0fa06102801340900300100044018008), (143,0x8003e41e80d806b82dc132078), (151,0x3e41e00c904c81c0062011), (158,0xe806c032418c08802a812008a005), (169,0x6c03541700a004c8220030015), (193,0x8003e41e80e806c02a4132078), (229,0x1fc0fb07903a81b40d305d02cc0a6033)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd070687834541fbe092b03a0800fc00ca053500dd4019611ce09030094826e400ee0dd305ee814bc0a4600fd0083823fa007f08e7012a8246c11aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f010489825840062097f04fa834541fbe092b03a08343c1a0e0d0d013080a741026010906fc809040f5e099b00988144c0a5e0535007e801dc11fe090300838058a0037000d0470823b411aa0909046d82e0c0006091703448234c11be08eb048383e74126e0361067a824f41e0209f50004800fc0036025501248097c04c200690032801ac1236091f02d6810741dd6045304898102c12c208fb04bf8036c11ee00e304818269c0102070302ed83f7411660653068681e9c077e05b68040c240c134e091f04798020411fe077d0336819240f5607ad026d80efc0d4a00eb80b58402a01c7000903448000c122e000d001f8238411da08d504848236c1706001b012a8092404c2006500358097c1236091f02d683bac01b608f7020e8114c081608fb0106801a41b7200eb049581d0410220a9d05e98090417a20c3d008f81c0c07aa08ff04798038c1e3900eb846a8234c11be08e10476823ac120e090907ce824dc06c20cf5049e83c0404aa091b0205823ec12fe0b83012f80924123e05ad07758244c00d60065003480984000609170344827d400120c8304e0809cc0212058b02ef8176c0c5a0703026d803ac0d4a08ff015d8040c0efa0c9506f882ee40522011f040d80aca02130961007fc3454039d00eb8470823b411aa090905c18097c04aa091b01248247c0b5a0eeb0489809cc081608fb04e08320c11a608df04758241c1f3a093701b0833d4127a0f0104bf825840806006b0032801a404c20003048b81a2413ea0009047980264134a0117015d8040c03b60d0906198348c192a00fd00e982f9c0b16018104d98260c17720225018d8176c0c5a04db0377803ac056600bd840d80e84017900ed83b9824b201d7028f01488078403c60b1106f880d1c1a5d00db846a8234c11be08e10476823ac120e090907ce824dc06c20cf5049e83c04123608db05c18247c083a04530205823ec12fe091304b08100c0b5a0a7907b88375c078e00410316823fc16fa0bc3053681234094a08f3006d803ac131e099104d580edc0af605750495815440a8a054f040d809cc125a0a2d075e80a340c760ed905dc839e40b16065e8075c29e4022e02bb0081805ac01d603b702bd815d412560551040d809cc1bba092c8075c102c11f609b9064a822ec01c60165045c80524183e092c8071c0e9c077e03b1049681eb40afa092b03f28351a01b708f3047d8240c137209ab008b8040c02d60c9502db818dc177203bf005ec2d341259003f80068238411da08d504848236c1706068904698237c11d6090707ce824dc06c20cf5049e83c0413ea0537029c814940a7a05310481823cc11fe08fb04bd826ac007e025501248097c00d20065021d8246c123e05ad07758244c12c20081047b80f1c00820b7d05e18362414da0dcf008b805ac1a1205b7031b8162c077e03b104968176c12560d470057c1bdc1b4d00818481823cc135600990245805ac022d003f829b8240c0a7208f304d58235411a608df0470823b411d60907048483e74126e0361067a824f41e02097b0298823ec0a4a08ff029e8003411b60b8304fa800fc034601ab0122809441fce091f048d805ac1ad2040f02458342411ee007984b18010614f20b4a801fc14dc12060531047d826e40a7208f304d5814f4001a08e1047682354121208db05c181a2400120ecf050c800fc1ad20451048f8282c047a0b51048d818b40c4e0c870489824ac04e603b101f4400fe11b60a19029b8240c0a6208fb04dc814e411e609ab0292823fc0a7a000d00018245c0d1208d504698237c11c208ed04758241c12120f9d049b80d8419ea093d07808002400820403051b828d41236022d011e8247c007e03c701e5823dc028a009902458010c02da016f00768398401b602f307cb82634130602f1049682ee406520079049582ba40ffe07ce803cc23dc11be090704758234c12260e7d07ba400fe1236053904798149411c208ed046a8242411b60b8305a880fec17860627053c8397c007e09128006c238411da08d504848236c17060689003c8239c0036053700064006e11ce08db022482cac123e023d01228246c08060ece8006c240c00120689046d8238411da08d5048482e0c053e007901538239c1eca08ff00068189c003608d3046f823ac120e0f9d049b80d8419ea093d07808244c12c20539029e814c411e608fb04bd826ac1372008106b48247c047a0245048d83b3c143203fb0643829e4125608f700a28026402c2016b00ef802fc010f094307ef4020611aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f010479825ec11b6068905c1801e4054e08e707b2823fc001a062704898258413ea004100408068c03560d0907f34020611e6000903448236c11c208ed046a824241706029f003c80a9c11ce0f65047f800340c4e001b048983b3c08060a33048d80fec047a0a79048f82f0c1cbe003f855481bbc1c35001b846a8234c11be08e10476823ac120e090907ce824dc06c20cf5049e83c0412260961047380f1c141603cb047b83d8408960be90481838dc0a7208fb00a2837cc137208f304bf805840132016b00b68077c01c600bf04c683792001b08e7046d8235411a608df0470823b411d60907048483e74126e0361067a824f41e020e4b07b882d4411f608f70505825fc1ec2044b0481838dc0a720fbd00a2826e411e60161004c805ac1fd200bd026d83ada0007001b000180aac001a08db07be800be0c3a002d81e482d42001b0003015380a7c005e08e7000d8169c0d120009046f8238411da08eb0483824241f3a093701b0833d411a608d50676833cc0102012f00438024c012e090307b2814dc11fe044902258107408320a11048f808f4048e0245048d81954050a04030207823ec19ee0d01065d800341981) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x29103684020610aa084f041882144110e0861044a821d410f20a11024d820ec0226077f0449819b40cd60f69031f819040522089f0437821f410fe08228035c29fc078e0c610034c29a407f5006580a28372a007f08d504698237c11c208ed04758241c12120f9d049b80d8419ea093d07808239c0062097f04898258404aa091b0130827d41a1a) (ReplayFast.packedGroup 1 0x8187ef82ee41132092b04478020400220a6901fd80f141416010703b981dfc1f02092c8083c19b40cd60f690071c18ec01b7))))
def a16 : List (Nat × Nat) := [(1,0x7c83c019e0c904381c00c2059), (6,0x1f20f0064828010e0700308164042010), (13,0x1f20f0064828013208703801840b2010), (22,0x34019e0a0048822010e010), (23,0x33c1920a0048822010e010), (31,0x1f20f007403601980b0054826011008703801840b205002200d4040008), (32,0x2bc140099048823010e010), (50,0x3c01d00a9048822010e07002080fc06e028), (52,0x2c014a0a00488238110010), (53,0xe805782a4140091044021c050010), (60,0x2bc140099048821c02000d), (64,0x4001f00f707803a81d00e707303941c80e207003681b20d706a03401980ca064031c1880bf053026c0f907803a01c00d806b835419c0cc063031416c0b0054828012208804382000f007503801840ac050027813408803e01c00dc06a02f014005802000c), (67,0x2980f006601f40c20500268030012005), (87,0xff07e83ec1f20e907303241840a2), (94,0x7c83d01e00d806b830417008103e81e00e0061), (109,0x7f03801be0da06702780c204f), (113,0x1fc0e006f835c1aa0d306702780c204f), (117,0x94830010004101a80c0052020), (118,0x1f20f7078035c0fc070), (127,0x6602100d805c028013408802400a0030010005), (132,0x33010806c02e014009a0440120050010005)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf5049e83c040d1208db05c18006c11ce025f012a8246c0492091f02d6807341226096100048000c122e000d0130800fc00ca06f703778136c11e60f0304bd827d419da0cf3065a8045c0552029d00f18240c10360625047d800c4025a022d04958320c074209c10084824b40b16016f035d830cc0192010300ed8261400ee00fd007b83d5c085609b305dc808340cda066b03d68366c0c7606cb028f8335411fe09330023803bc18b20cff066b832e4197e0cdb054a8151c0f7a0b1a8116c23cc11ce08fb00968235411a608df0470823b411d60907048483e74126e0361067a824f41e02003104818206c1b72091303778136c1e06097b048f816b4123608db05c1827d4153a0bd300ef815dc0a3e0229064180de406f60109007b8162c0206016f0733408a6153a074107b383ba41a8e06ab06cb8388c1cbe022585208088e078a0bd680f1c247c11b6090904708235411da03bf01d380ec4125a092b06d381d0417ea06ab00ef8351c1e1e0a610536836cc03c303c501fd4045e122e08e7048d8247c00ca06f703778136c11aa08d3046f8238411da08eb0483824241f3a093701b0833d411e60f03049e83c0412f605ad046d82e0c022e09030099826ac0d76016b00ad816dc17ba09bd047d824ac029e092d01c28077e16fa03d5050580832029f0903031b8053c11fe06dd047b407360afe018583138177a022f08db008b8189c0d050117848b8239c1236091f003281bbc09b608d504698237c11c208ed04758241c12120f9d049b80d8419ea08f30781824f41e02097b02d68236c17060913008b8162c128e05df0316806140c4a052b054d8201c1022092d049580a3404e602b3015d80734015600bb02a18373c078a0a0b0761819ac144a06d080e6c0e34057209130495809cc11aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f0104b0836e411ce0f03046d824d419960cc9066c833b419e6098f04d5826941fe2057b047b80db40a92054f02a280f1c11fe03fb00928286400ee0d2105168011c038b0455067b4061611aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f0104a38136c11ce08f30781825ec123e091b046d823ec025a0185073381a940172016f047b8373c100e081101e3824b412560bd70146809cc085602b300d1c0ae400ed0185848f8239c121208ed015d8032400ee042b0106819ac052202b30139809dc1256017183a080f541ecd016f86dc8246c11b609f5047082354135609a5047b80f1c07f60a6d050c815d40aee041703d08153c0a8a0dc1032d4045e11aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f0104898258409b608e7047983c0c12f6091f02d68236c170609f5008b8177c0c5a015f0312823ec0062012d007c8341c1a1209a5003b802e411ee042b06e7805b6078e0bd680afc244c100e08110496824ac0263028d073c4045e1b7204db046a8234c11be08e10476823ac120e090907ce824dc06c20cf5047983c0c123e05ad046d82e0c127a0f0104fa8173c1ee20b510621823dc141609a50336837bc0c8a00f9047d8044e0a560b7a807cc25ec00620d0905f74019611e605ad0470823b411aa0909046d82e0c11a608df04758241c1f3a093701b0833d4127a0f0107eb8176c0bb2091302c58161c0c5a096100328044c022e02a5015181d040e9e08fb04958270401f1011784798044c11aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f010489825841206013304d5804bc1256013103a08045c11f501318481826ac11aa08d3046f8238411da08eb0483824241f3a093701b0833d41e06093d0780825ec13ea00310686816da025f09bd062583f7a022f07ab028e823fc11e6090304d5804cc022608d504698237c11c208ed04758241c12120f9d049b80d8419ea093d07808244c12c2097b02d68236c17060f69054f824b4051a0e8f07fe805241cf2027700b58045c1b9e0099047b829e4078e0b7d060d82f5c0fa204cf02128360a022708d504698237c11c208ed04758241c12120f9d049b80d8419ea093d07808044c006208fb03a680a8c0f5e03bf04814044e11aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f010489825841e06097b04fa8343c1a2a036b07ef8240c125603bf0083c1d040f5d0065846a8234c11be08e10476823ac120e090907ce824dc06c20cf5049e83c0411e6097b046d827d40ee6077903be81db40efe092d055a823fc00ca03a101d380ea41256090303a080f54153a01ff06a38122415be0db903a083d9c0d560a9d06a383ba40aee0d9705398388c1cbe03e50033c290417ad00658092824b4051a08d504698237c11c208ed04758241c12120f9d049b80d8419ea093d07808244c12c20f0304bd827d41cf2092b03a080f5400ca08fb0018834341a0a02b3013b83d9c0c6e09028032c24ac125a028d00ff82a7c12060637074780524073a027701cb801860f6e07d0801fc006c11ce0249048f816b404aa091b01308097c11c208ed046a8242411b60b8300018245c0d1208d3046f823ac120e0f9d049b80d8419ea093d0780827d40e060a7f07eb8176c1226058b04b0800fc11f6074d06d2814bc1d02097b078181eac0f4e0a0d0249812340ee6077f01fd823fc11ee092d05bd80ea4006a0d0b07c0400fe11b60689000d8239c0492091f02d68097c11c208ed046a824241706070302ec818b404aa091b02ed8162c1fae0a7f0431821cc04c2083500068000c11a608df04758241c1f3a093701b0833d4127a0f010004800c4007e00670781801841b4a0fdd029a8240c00ca03b101d3824ac125a008183b983da200cb0917046d801ac11ee0e0306d48211411da08d50470824241fba053504818148c11fe006506be826e410b6084b041f820bc11a608df04758241c1f3a093701b0833d4127a0f0104bf8220c10ba091306448258410ce0a7f048f820e4104e082b0435821b4111a08a105ee80e7402e2016f00ef8020401ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8f304bd83c0c00ca04db03778011c0f36079d03b981df4125a08ff0092803bc135603a700a48045c0d76092b00b58077c17ba022906dc805be153a0bda8077c23fc125a08db0481836e401dd01178479826ac045e016b035d403be1eda057500ab829b4152a03fb01e380f140abd0047846a8234c11be08e10476823ac120e090907ce824dc06c2) (ReplayFast.packedGroup 1 0xd848383e74126e0361067a824f41e02000900068006c11ce025501248097c04c2091b048f816b4007e))))
def a17 : List (Nat × Nat) := [(6,0x7c83c01b00c90610288140092048822811008703801840b204f011004802000a), (48,0x7e83d01d80eb06e02f00f807b), (51,0x31817e0a604f8238110087), (64,0x7f83f41f20e806c035c1aa078), (124,0x2a010806802200d406002900c8030010005), (131,0x8003f41f20f607403601aa078), (137,0x3e41e80c105a825011a034), (151,0x1e00cc06002000fa061028013408804101c00c004000c), (152,0x38019808003f81f40c204f026811004000c), (167,0x2800f006b8318180091044021c0fe07003080fc052020), (175,0x10107c83c01c00cc06082000e0061027811004000c), (182,0x31815e0a604b0244110087), (183,0x3f41f20c105f02e01600a0), (184,0x1fa0f907903981b80d5061030414407c), (194,0x6c03341920c60620244110048), (209,0xb0826007002000c8058028008), (226,0x6602be836c14409c01d008803c01c), (230,0x6c035419a0c90630244110048), (240,0x58028013e091046022010e010), (273,0x31814c09f04b0244110087), (274,0x31817e0a604f8244110087), (276,0x4001fa0f907603981aa0c606082fc16c0a8051024812208a044021c0f8029)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91500e7805cc02fe091102ef801bc011201498005800aa021b0a7f047a82a1c125a02d300864044614fe08f505418241402660a79047c82a1c125a099f046c8235c017e0f3304bc80b4c11fa010d8086824ba00df00c90482818840b4605a904918090c0096006e8086c2a0c120a0133053c823e4150e092d053f8267c0c420cd30668823c411ca08d904778238c11ae090d048580b6405ae02cd0162824441ec60b8706df8168c0b5205a504fb8248c1cd60c0102c681644123a091506708090c13ca093701b0833d419de009b00258040c021a01cf04ca8257c017e00c90037c345c07a2006e8086c188403b20d1d01e88002c00df0b5107a3811c400dd010385308299404f6027d0294824c201fb0b190496402e605d603088018c092404c20920800dc132c1aea072c8006c23441bbd00098683801da0007000d007e8247c0b5a08e1047682354121208db05c18000c122e068904698237c11d6090707ce824dc06c20cf5049e83c0400120703026d823cc12f6001b037183df40062046f040d8201c102208e70496824ac04aa025f01468246c039a091304b0809cc02be02b302c58251c057202bb02ef80f9c0a8609a5047b81bcc11aa08d304798237c11c208ed04758241c12120f9d049b80d8419ea08e70781824f41e02097b005c8052400ed0101821582f5a01fb08db01248091411ce0065823283b3a0063070304798240c1356001b03d28235411a608df0470823b411d60907048483e74126e0361067a824f41e02097b026d8003411b6006500b5803dc11ce00310232823ec1d9e012707f3403de11e609ab046f8238411da08eb0483824241f3a093701b0833d411a608d50781804cc0d75006582d68006c120603bf0381823cc1356000d046d81b8c1efa07a50470823b411aa090905c1816dc11f60031009982f7402b6014f04de83f54125900318470823b411aa0909046d82e0c11ce0e0102328102c1d9e0251048d4006e11aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f010381823cc12f606ef026d8003411b60b8303448006c12060f4704d5800c411ce0459023283b3c03560245012881734123e091b020e80a5c1c22020d035d823ec1b36016b02db80e9c0762092d049582cdc0e8203d507044016615320d468018c1c0c11e6001b0481826ac11b6000d07a38235411a608df0470823b411d60907048483e74126e0361067a824f41e02097b026d82e0c0d120009012a8092404be02610781804cc1236091f035d816b402d601cd0018801640f5a0741026f824aa00b3090303b981df404c50031846a8234c11be08e10476823ac120e090907ce824dc06c20cf5049e83c04122609610381823cc120609ab026d83c0c12f60133035d8076c02d6091f02d68246c0dee06ef022381e840f3a0031028e823fc0c6e092d002c8251c1fbe092b01c28369c02220bf4802cc0324123608d504698237c11c208ed04758241c12120f9d049b80d8419ea093d0780827d41a12007702c583f4c0db60a3d024181044146206588018c235411a608df0470823b411d60907048483e74126e0361067a824f41e02096104798240c13560f0304bd804cc0d76016b008180324123e09f5047d814fc006205b704dc803e4160e0427003b80ec401fa00f700c0825dc021a09ef019880cd400b1001b846a8234c11be08e10476823ac120e090907ce824dc06c20cf5049e83c040e0608f304bd81bbc001a08db05c18000c122e068904fa800241b720fb902378117c08d6047b0473809540492025f013083c0c1236091f02d6807341226096100808006c0a56051f03d08158c11f608ff00188105c02ae00c90684801dc0b16042b02ef808341b8a0d9b00328397a02af091b046a8234c11be08e10476823ac120e090907ce824dc06c20cf5049e83c040e0608f304bd8136c11b60b830352802e411ee0dcf01e383874099e0a5b056d80fdc1b3605cf074140406025a0125047d823fc018b077d03124006e11aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f0103818136c0dde047b02378239c1236091f05c1816b4039a0913000d823cc1e060fb904bd827d4018a062503d6823ec0e82074f0018824ac1906027304e08042401ee058b00808040c0bbe0077005c80f9c0293042b06e782f5a018b08e104768235412120b83048d8247c0b5a01cd04898234c0e0608f3046f823ac120e0f9d049b80d8419ea046f047383c0c08f6046b022f83ee4127a0f0104bd8136c0ee6077d03b681dfc125a08ff06cd80a34018a06a5005c823dc1b9e03c705288132c17ae04cf017a82b5c15b2066703348055c0a8a0a2d04b881a3404ee0699049580e84022f03950077c0e7c056500c5847682424123e076d06cd81df411fe0797046a8234c11be08e104758241c1f3a093701b0833d4127a0f0105c18246c0b5a01cd0489825840e0608f302378239c1e06047b02358117c1f72097b03778136c13ea00c9008b800c401de0d09003b80314134a058b0215815e411ee0a9b00324045e03b6091f03be81e5c11aa08d3046f8238411da08eb0483824241f3a093701b0833d4127a0f0105c18246c0b5a01cd0489825840e0608f302378239c1e060fb90377823ec153605790062800d4128e04f107ef829ac0452092a8062c03240b5a046b022f811bc12f609f50684801dc0b16042b02ef83714018a0e5e8077c25840b5a01cd023d811ac08be046f04fa800c401f2007702c5810ac0bbe0dc5072f80194153605790062c1514145a063b076c8197a00cb0f11020b8196404ee0ed9051681ac40f6a004782a2814b2003708d50469823cc11be08e10476823ac120e090907ce824dc06c20cf5078183ee412f6013304d5815ac0d7602bb0081805ac008e077303be824b4003608fe8023c18940f5a08fb03a7800fe00620d8c800dc242411da028d01d380524045e02b300b2824ac04ee09b903a083d9c0f5a00c501ea4003611c208ed046a8242411b60b8300018245c0d1208d3046f823ac0019) (ReplayFast.packedGroup 3 0x3c702ad023e8379c122a0b51048082fdc079e051d00b280604050206a300efc3b2403b30a2d00d5c135409e9018185318299418aa06e680bfc203c02e706a107ca4059614c20a6504988057e0d4205288037c23f415060905053c8267c14fe08f50099805ac02c20de7048081474070e09f50543824b40c420a5f05308040c040a020f0488801bc0bbe09ff027883b2402b3074304984055e11fa08f901d780c0c126200e1006f838b402b2014f84a880062021b01db006380c4c14fe08f505418241402660a79047c82a1c125a0621053082994133e010d018380ecc075e03bd0497824c40a520f77035081a9c123a))
def a18 : List (Nat × Nat) := [(1,0xf907803a419208703801840b2010), (4,0x4c0210088038012008003201600a0030010005), (6,0xce061021810804e), (13,0x3c01d40e606702c015e0aa05302380dc02e), (24,0xf806b01840b2019), (31,0x13405a01d008203801a8090032005), (35,0xfa06082ec1640af), (44,0x4001fa0fa076035417607c), (50,0x2841320910380120030010), (55,0x2520fe07c83841b00cf058824411008504001f80d805502881340780340130064010007), (92,0x17007802000e206c028013c06002f), (98,0x10007c83601ae0d506082dc16a078), (119,0xbf838010006102f01700a0020), (123,0x9403c01500700340104048019), (126,0x2e00fe07802000fc050027813406002f), (128,0x35c18c0a6047022010e017), (129,0xfe07c838416a0b103f01740aa04d), (134,0x2520fe070836019e0b5058824411008603f01b00a002600c8030010007), (136,0xaa812807f03841b00cf058824411007e0280098032008), (139,0x7f038010007f03b01b80c205e02e014007c020), (164,0x11002800c005e0200088030010007), (167,0x11804c015407002000c803c010007), (171,0x9704601fc0f9057021410207e03881540a204101c00d006002a0130064010007), (172,0x1fc0f907a82d40fc07c), (175,0x7e83e41d80e106682f016a07c), (178,0x7f03e41c20cd05a82c40fc07c), (185,0x8003f41c20d80678334140060), (191,0x7e83e41c20d80678334140060), (192,0x3841b80d8068033c19a0b1050023c0c004c), (213,0x7a02f01760b805b82d4148034), (236,0x7a03681780b805b82d414809e04e0248114034), (239,0x2f80f906d02f01700b705a829013c09c049022810007d0360170078034), (241,0x2f80fe07c83b01c20d8068033c1780b505882b8148092048823011408804001f80d8055028813008203f01e00d0042010)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfd704fb824541b7e00fd048c4035600fa074d052f8298414ca099f04718239411e208ef04858243419a600e1049b80d8419ea08d9046b80344150e0a7f053c82a0c048a08f5047c824141e660219016c80b5c05a6100b00ad82f741222099b04c98379c0d0200bf0480803540a3a030905a4813c40f560311020a81df400da0077004bc01741245007d83a68297c14c20a6504cf8243412160cd30070824dc126a0ccb06648336411c608e50478823bc06c20cf5046c8235c19da0cf3018980324018e016b004b801f4043a0a87053f829e4150608f5047c824141e06021908058056c17ba099b04da826ec1bce015100a6824040a3a022d05a4813c4170a0cdd020a8104413ee0cc10036801dc19ee0cbb03438017408520d01049180f140efa05090503828540cd60a3d036381af41232092700e980804017101d385418241414f208f905438267c16a201d3006b408660776023d04934035e02b60bdd04cd826640612002b806b800aa03a7021900e94087611c608e50478823bc1216090d066980384126e0361067a8236411ae08dd000080344041f0219010e8074e041e09268068c237414c20a6504cf8097c0046090504cc8257c02b603af048a80ef401070e530498401f6012e031303a68298c14c2099f04718239411e208ef04858243419a600e1049b80d8419ea08d9046b833b419e602130493819fc048e0281046e802240002007d004180234120a0c970295829dc10320a85053e833dc11f20f6d047a80344043a01d3048c82ca4061601db816c80b4c0f4d01d3846e8249c03b600c704718239411e208ef04858243419a600e1049b80d8419ea08d9046b83e540c360619034f82444122a0c1700ba8257c1ede0f008068c2374124e0247033f80e1c03b600c7018981d3414be0a6104cf8334c01c2093704788239411b208ef04868242c041e01fb079281b9412620aa1052181a6c0d3e0bbb048a825bc1516095f07cf813d4004e01d3066b825e413820c590619824cc01a20cd5018480c2c139202e3016c832ac06fd0281804b8084c124e0247033f805ac0626074d05328267c11b208d706768239411c60cf30543829fc14f20a83023e8043411ea0905011e801fc01120085067b809f403f6093104de805841bce01430135c1474120101fb840783d320287099f049382a1c14fe08f5053282a0c120a023d013e829e411f2010d05318243412160cd30070824dc126a0ccb06648336411e208e5046c823bc1bce015100a18240408aa026b05c18244405ae030700fd8081412320915034d818ac022205950516827dc09aa0a0505038144204d7090104cf82a1c14fe08f5053282a0c120a023d013e8043414be0a6104788239411b2090d013582d44145a04d5027c809ec082609f6813ec18b40c6a0b730488409ee14160a0d0288409ae11e208e5046c8243404d609110316839ac04eb0bb105a8409ae05ae0307031a807ec16a203cf048c4091e13c609e500b2824520427008b00478237415060904804bc05ac0e9a0a5f05308238c11ca08f104778242c121a0cd30070824dc06c20cf5046c8235c11d202450342814c4081608dd05a48084c124e0269004b8112416660baf0488823d41eb602468134c23740432016b00638267c04be09050131c26e404a9025f846e8267c11c608e50478823bc1216090d066980384126e0361067a8236411ae0a77053e823e411ea0f0707964096e133e09b902b7809560776015a8109c23a402d60a6504cf8084c08ea04790482826e4047a015a8109c237411d2040b00e18031c06260a6504cf8238c11ca08f104778242c121a0cd30070824dc06c20cf5046c8235c0892044f059982ebc140a0911047a827dc19de02d707ad8084c13f6025104f28257c1ede08f9053d829dc060e023d04824094612220a630532824540d360b8f032c82464031b018d00c44091e02d60245046e8084c11d20a61052f814c416920979020581a14018e0313016b81d3414ca099f04718239411e208ef04858243419a600e1049b80d8419ea08d9046b8091c04a20093004b8241418ee044f053b83bcc140a08f90498833bc1ece0f6f03548094e12be09148128c2374042602d7053182994133e08e30472823c411de090b04868334c01c2093701b0833d411b208d7077183f341eb20f1f07968245419e20f01048c823e40b2a0953053d82e3c1e6206a904984091e11ba08e903428297c14c6099f04718239411e208ef04858243419a600e1049b80d8419ea08d9046b83a7c012e0fcd07ac824541efe0cf08070c33441dce0ee506748273c139a00e08122c23a414c20a5f029882d240d0a099f04788239411b2090d054182cf4120a0e9f04dc83d1c08e2015b0121c0eec124d009d866883ccc016e0aff067a825f4013a0361049b83b9c1dca0eed04e7833a2026f0a5f0530804dc024e04f08107c298c14ca0213010782444122a0241834d82e6a047b03af01de808e61eee09308116c297c14c2051d00cec13541cd101118360811840dcd010d85318298408da0c968070c33441dce0ee507768272c19d1006f853f823d4150609050099829e411f20a8704968188414be0a6104cf8236411ae099704c38264c132a097b04bc825f419e20f01047e827d400de0f33008880c1405b202d7018080b4c02ae09110497824741ec60b870600827fc0b4605a9048a8248c0206020f0025803841bce0901028e813c40e860931076a80e241a3e015b01e8811f416a100e187828038200df09f5047e829fc11ea0a830482804cc14f208f90543824b40c420a5f05308267c11de090b0189805ac06ca010d00ab8247400de092f01d98096c05a6016101ab80c3406b20de7018b80c9405d202e7006b83b5c12020d3d01a48012c1a2e019d00c8824440bbe022984ff8078e1a8204f080abc2a1c125a0a5f0531839ac0826091105cf808141229006f81c3805ac01d200c9047e829fc11ea0a830482804cc150e092d0310829e414be0a63053082994133e08e5046c8055c18b6015b00b0801bc03c5) (ReplayFast.packedGroup 3 0xd985ee83d44196209b900a280c24120200d9028e8134c169204f10383823a4082a006d003b81a1c06a2005d011ec1eac0efa092280a6c2994150e0a83011e8053201ab007d05328267c045a08f900e982a1c150600d5011ec0864120901d384718239411e208ef04858243419a600e1049b80d8419ea08d9046b8074a045b099f04718239411e208ef04858243419a600e1049b80d8419ea08d9046b829e414ea08dd001183b8c11ea099504ad802fc0403095307804035601aa031504cf8238c11ca08f104778242c121a0cd30070824dc06c20cf5046c8235c029a01d3879682372029b007d04cf823c419a608e5046c823bc11c608d704868242c14fe08f5004e80b6405ae091105c1839ac0d02))
def a19 : List (Nat × Nat) := [(21,0x22006f02800fc06002f0100044018008), (55,0x55407f03841b00cf058824411007e0130094032008), (62,0x12907f03e41aa0b505881f80e2038), (65,0x10007f03b01aa0cd05e02d40fc07c), (75,0x1fc0d603f0164032017), (78,0x76a09403081500a204902280d004201c00c005e0290110048014008), (104,0x14008803f81aa0b505882400fc07102800e0040008), (106,0x8803f81f20d505a82c40fc07102800e0040008), (107,0x5c0280110078030010007102801040700300178080022008), (108,0x2e014008c03f81f20f407803541800bc05a82c414809004001f80e205002080f40700300178080022008), (112,0xed4703), (134,0x1c20d505a82c413a091), (136,0x7083701b00d0067827c122060), (155,0x3d016a0b104a0104072029), (161,0xb4e17007f03d01b00d505c02d41620a004881f80e206c03000fc03c010), (166,0x17007f03e41aa0b505882440fc07102800e005e008), (171,0x1fc0d505a82c412208804281f80a2004), (198,0x14806401a00aa0500278124010007), (206,0x6a82f01760b805b82d4148034), (233,0x11007f02400fc05001800bc040008), (237,0x8003e41e80d805c01c40d2029), (241,0x3d01780b705a8290128034), (253,0x3f41f20e106a8340140060), (256,0xaa808a013803c014004), (263,0x3f81aa0b103f01c40a2011), (265,0x1fc0b103f0184042019), (268,0x7f03b01aa0b504081f80e2041), (270,0xa004401fc0d505a82c412007e03880e0040019), (276,0x7a03141780b705a829010a034), (278,0x25011007f02c415e07e02800e0040008), (284,0x8003f81d80e106a82d40fc07c), (286,0x1fc0f907a03a01b00b805b81f80f0056), (288,0x7603841aa0d0066832411804c), (289,0x1fc0e004081f80e2041), (291,0x7f03e41c20b505881f80e206d), (296,0xa403f81e80e106c03541900c405882500fc0680280130010007), (297,0xfe06601f802200d), (298,0x14006001c40c204101e00e0060020), (301,0x14005882840e206102080e006a020), (303,0x8803f81820b104801f80a0020), (305,0x14006001c40c204101c00d4060020), (308,0x2520fe05882400fc07103080e006a020), (309,0x1fc0f905c82d40fc036), (314,0x3401840a2050027c1240910450220108010), (317,0x2f81700b7059023c10e036), (318,0xb803f81e00e1068824410007e03881b0060029)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93701b0833d41e0e099f07b78262c12be00df048a809441e960629037f82de2028b08d9046b8238c11ca08f104778242c121a0cd30070824dc06c20cf5001a824b4150e08dd0540823d41e0e0a850482829ec11f2074d052f82984133e01450796801ec018e0167004c824040a3a0291005f8026c1e02020b034381a1411d200a9065280aa6082a04f08105c267c006a092d053d82a14150208f90482823d411b208d704718239411e208ef04858243419a600e1049b80d8419ea0a87046e83c1c028a0f2d00638059c01320901028e802740e9a020b049380aa4055709bd01d88056a05530927037f8236411ae099f053d823e411c608e50478823bc1216090d066980384126e0361067a82a1c11ba0a81047a83c1c1e5a02b705428298414ca0931040681f3c0d5a07a706a7809ae06a202ae804cc379c0132016380b180846132600be8105c00d4125a090b04868235c11c608ef046c8239419a608f104cf82a0411ea00e1049b80d8419ea0a87046e83c1c14f608f900a283cb4018e009d037f8059c150a074d05328205c047201fd848281d7404d601f983d3814c411d10145846c8235c11c608e50478823bc1216090d066980384126e0361067a800d4125a0a87046e82a0411ea0f0705428241414f608f903a68297c14c60a6105328267c054e021700fc805ac0416021100fe8081c03b60927048c824540d36016505c7817e4137a059502cb8179c02c60cf107138051412f6095b0480834240a3a04d7020a813e204170035049682a1c11ba02a7010b807e402d60a8504828298c133e0911037e801f405520927010582454053a0c3504cc81aa402b603b1049840aa6121a08e5046c823c412220035049682a1c11ba0217015381bf400fa0b330474807e402d60a7b047c82a140e9a0a6504cf8205c0472026b8482826f40392016303d38051404d50217810b818c4122102a7833f81a04124e02110488407e6006a092d04858243411ae08e304778236411ca0cd304788267c150208f50070824dc06c20cf50543823741e0e0a7b047c802740dfe036700ed8244400fa0b33047480a74041601f90493824641822070f038880aa4054e05e10504816a40b460cef04918026c0097000b00258346c005102a7846c8235c11c608e50478823bc1216090d066980384126e0361067a800d4125a0a87046e82a0411ea0f07053d823e40e9a0a5f05308267c0b0e09fb032780a9a0553003504968242c121a08d70471823bc11b208e50669823c4133e0a81047a80384126e0361067a82a1c11ba0f07053d823e4013a06ff0493830440e22070f040b8244416660a8503a68297c14c20f950374828f40c12048702f0810440b0e09fb0153c2ad419e2097b005f802641202051d014fc135c09f1029d84868239411b208f1048882ccc11d208d70471823bc12160cd30070824dc06c20cf5054382374150208f5078382a14120a0a7b047c8298c133e091502bf830d40bc2069b035482824124e0931067780ec4137a000b062d80a6602ce002880edc24b4150e08dd053182994042201fd01038249c12320915040b83044037b069b006cc1ba4016f060702fc401f611e208e5046c82434122205d7062f81624122a09f700fc801761d220918801ac267c00fa005d005b800d4041e08dd053c823e414fe08f106698239411b208ef04718235c121a090b047a80274037a02d90488818cc17060e6b06a2827dc0b4e091900fb81a041fae0914805bc017400fa074d05308267c11c608e50478823bc1216090d066980384126e0361067a8236411ae0077047a8036404260927033f80a5c01120905029582064052201db005b40a5e11ea099f04788334c11ca08d904778238c11ae090d04858237414f2047d047c8027405b202d7048880a361706014d83168368a01b30077047a8017400fa074d05308267c11c608e50478823bc1216090d066980384126e0361067a8236411ae08e90342814c4052200b7016b8244416660e9f006ac11e408e6047704938237401260904803bc23c411ca08d90486829f414fe0905046e8024c012a00890493823a40cfe0baf074f4017614be0a6304718239411e208ef04858243419a600e1049b80d8419ea08d9046b8017414fe052f046e800041e0e101d0474824440d0a040b059982f941f76044c802ec01f40e9a0a5f053182984133e08e30472823c411de090b04868334c01c2093701b0833d411b208d7047a83c0c1e0e0f5b047483b2c11ba09110342814c41c220e07053c83a7c052209f7047c80fb41ce20a13048082e1c1c810035803e81d3414be0a6105328267c01aa007b00b38075c01b208f9053c829ec14ea0a77046e823d4120a021900ad82f741ea2100b04c980b6405ae02d3005f824440d02003505a4813c40f5608e9020a801b400ee005d0087c043c020b09230050c1df41201003584828267c02b609bd04988402c17ba074d052f8298414ca08e30472823c411de090b04868334c01c2093701b0833d411b208d702988147411d20901008780414014200770780800d4128e04f305d181f440aa606ad06fd8245201b300d500b3801f40e9a0a6504cf823c419a608e5046c823bc11c608d704868242c01b20a85039981cbc15020905047a80274043202d7016982f74122201450340824040a3a07a6806cc0354061e014d046e801ec00fa074d052f82984133e08e30472823c411de090b04868334c01c2093701b0833d411b208d7006c824140a560a7d047a8027406ce02d9016b80b4c12220681015181e9c03fe081b040c824c4124e09e3018480a44051e09c1014680a4e169208e88148c25e412f60b85067840a3e1a5a00cb8065802fa051b08f503a68297c14c2099f04c982704017e0b49027880264082a0901003680a260efa028181248248a01b3007d03a68267c11e20cd304728236411de08e3046b82434121600d90295815c414fa08f5004e80b6405ae02d30488809160d0207a6806cc2994043200d501878053411ba0167003d81d3414be0a6104cf8036402b5) (ReplayFast.packedGroup 2 0x35049682a1c14f60a8505408237411f20905047a83c1c028a0093004a80224124e08e9033f8205c0a62040b074f8113c05220b3305028244413ee0cef04fd8026c017e00c700748070c01be0217010381b940d360914806fc24b4150e08dd053d823e400160a81047a8026c12220817033f8236411ae08e30472823c411de090b04868334c01c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x90500998049c05250093801a81d34150a0a810482823d4026e01330205823a2006b074d05308267c11c608e50478823bc1216090d066980384126e0361067a8236411ae) (ReplayFast.packedGroup 0 0x4ac2a0c11ea))))
def a20 : List (Nat × Nat) := [(26,0x3f81f20d505a82c40fc038), (37,0x90043015c08c03001780980400190088030010007), (46,0x1fc0f1074036019208804381f809c048), (59,0x7f03e41aa0b505882a40fc021), (62,0x7f03e41e20e806c03541a008803f0144090011), (73,0x3f81f20f106a82d416207e), (74,0x7f03e41aa0bc05c02d41620a805202440fc039), (76,0x28012807f030015c0a802080e006e03001780a4040008), (80,0x1fc0f907b835c0fc036), (91,0xef076037c1b80d0067833411804c), (101,0x2500a803780e006002f01580a4048008), (106,0xfe05082640fc021), (108,0x8003bc1d80e106e03601a00cf06682300c004c), (130,0x1fc0f907b81f80ac036), (135,0x7f03e41ee07e02b00fc04e017), (166,0x1d00e106c03541920c205102801240910450220090010), (177,0xa004a01800a802080f80700300148098040008), (222,0x8003bc1d80e106c03541a00cf06682300c004c), (237,0x3f81f20e806c03541a00b103f01c00a2049), (252,0x2000fe07c83d01d00d805a81f80f0018), (254,0x5002000fe07c83d01d00d806002d40fc07d01c00c005e020), (264,0x9402a007a03801800a404c008), (267,0x1fc0f106881f80a2011), (290,0x8003e41e80e806a8324170078), (309,0x2c00f907002000f206903081700a0020), (320,0x1fc0d603f01840b2019), (324,0x7f03e41ee0b703f01840b2019), (326,0xe807083601aa0c906102881400920488228090010), (327,0x12808882a00de06c01e00e006002f0148090018008), (328,0xaa80f406a82f01700b504500a404a00a), (331,0x12807f03841b00d505882a00fc07101c0084020008), (332,0xa082400600200088038018008), (334,0x1fc0f107403601aa0d005882240fc04c02400e004000c), (335,0x7a03cc1780b805b82d4148094), (339,0x3f81f20d906a81f80a2011), (340,0x7a03541780b805a8290068015), (341,0xa003000fa06102080e0060020)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7f047a825ec1e1600c900e180d9400e20359011a806bc040a02150090c17d412290095846b8236411c608e50478823bc1216090d066980384126e0361067a8104c19e2040b04748001c0016092f01688241407660139020a8267c00da007b0064805a4043a015b053f83a7411e9009384978241411d2013904cf8238c11ca08f104778242c121a0cd30070824dc06c20cf5046c8235c124e081d0047801d40eba01690054801b411ba0f030045c29fc11e90075853082994006b07cf04984002e14be0a63053082994133e08e30472823c411de090b04868334c01c2093701b0833d411b208d703a6800d40a66009304968025411ba020f0005819fc0d0e06810342819e4124e091104748248c0116101d003b813c4170a041503268192c19e20f59018780adc00f601c1003a8027c120a0219015880a1c0466091900da805d4024d009f849682994133e0a7d0063823d4011b02d70779401de025a0129047a829f41209000b8049824b4012a08dd0107800d40a66074d052f8298414ca099f04718239411e208ef04858243419a600e1049b80d8419ea08d9046b8002c11d200010046823d414fa0a75003b8241411f20f2d010c804a40242013901878075c170a090104fb833c40926095b004f804ec060e070703d3812e40782091100a28245402ea01cf034f809dc124d0145834d81aa4103d013b84f182794126200cf835482452013f0095046e8235c11b208e30472823c411de090b04868334c01c2093701b0833d40e9a0a61001a814cc001608e90046823d414fa0905009482e1419e2095b04fb8297c09e20411020a8048412020e6904cf8024c125a020f053a823e400020077079680c3c02720a65010c8298c013e030707778265c13ca02eb068982454123200b182cb82e3a013f08dd04ad823d4092604d5046c8235c133e0a75047c8238c11ca08f104778242c121a0cd30070824dc06c20cf50474800041e5a01d700b3801ec061e0a7d0482824b414be070703d381eac0972077d03bd8140c09fa03c105048280c12460911012680b2c00ea009f04938091c101e0309049880bac05da09bd048c83114019e0d2d04a4802c4026706b50092c1b04145900b1848c8239411b2060d030583bd40dbe091505f88398c03a9009f8488823a4049a08d9046b8267c11c608e50478823bc1216090d066980384126e0361067a8237400020f2d00e080adc14be0a6105328027c126207d1040783d3c0562028b011982fc4036a0d5100bd82fca013f091104ad8070402ce02b7018782414125a09e304de80c241f6a02eb01768033c12320d2d04a4806d404660ee1037081b640c19008d846c8235c11c608e50478823bc1216090d066980384126e0361067a8025411ba000b0474800040126092d0107800d40a66074d052f8298c14c20a6504cf804cc0522012d0092804ec120a04f1073482e1412020a77020a8104413ee0cf1026a823e412b60015015b8344c013e091102c58023405b200b1015181e9c03fe077d040c8206c1262092304938278c0116024905c880abc12320273013c8049e171e09148046c1d34006a0533004980254001608e900998235c11b208e30472823c411de090b04868334c01c2093701b0833d414c20291009d8297c025a0e6900928240409e2041105c2827dc19e204d5046e8000412b6041504968083c120a001506898027c1222030f053b823e414ca099f007983dec01be008d006383bcc13c6092701858118c05d602ed0516824640bda06b5030d803d60b4e06148063c3d9c1261008d804a82374001608e903a6800d40a660133009d8241414c20a5f0096839a4024a090104cf8024c125a020f04788243411ca08d905c2827dc09aa08d70471823bc12160cd30070824dc06c20cf506788256c002a030f00798037c011a083703d6813f410ae0503041981e041122077d0491821dc052204f1020880004082a0d13004f824441ef608a304428162c10be0863015b829dc11f20d5f026c8211c105e0a7d042082114112a084d042482164104a0835043c821b4105a088d04298223c14ca089d03288190c10e60871005d8118c147a0a3904418249c110208290779809241132093105e38394c0d5a0add03db82b5c10ce087b015a82194112e088b0143821a4104100bb85dd81212013f092d046e8083c11d2090504ad80054038200c70187829dc11f20a7d046c8235c11c608e50478823bc1216090d066980384126e0361067a8000414c60a6504cf80b5c0176017b00ba8027c122a00f303d381eb401be077d028180234124600f502ea8174c0b9a05f505eb81a6c023b0a390242403d611d2024d048a8236411ae08e30472823c411de090b04868334c01c2093701b0833d411ba00010531829941e5601af00c58064c12320bd705c780f4c1d3100f3849682064102209270074c3bcc126100df87b68009e09fa07ac800ac29dc11f208d9046b8238c11ca08f104778242c121a0cd30070824dc06c20cf5046e80004133e0f2d00138084c011a001504938246410320423004dc2eec1f29000b8049824b4012a08dd0107800d40a66074d052f82984133e08e30472823c411de090b04868334c01c2093701b0833d411b208d7020582d2409f200f3007a8037c120a0a77053e823e411ea0f07009680474120204d5008d8244405ae00e90796811dc0892044f07c682814084209230677806440136000b068b802ea0237040b052f8298c16660e07072b827da01d300c7046c8235c11c608e50478823bc1216090d066980384126e0361067a823d41e0e02d7005d8026c19de0f0104fa8106c12b6044f06898116c08ce017b00bc805d4145a0659034b8245201bf0035029981d3414c20a5f0205813e41692009304968025411ba020f05318267c11c608e50478823bc1216090d066980384126e0361067a8236411ae0137008d804a411ea0901003b82ebc18ea0e73072b8248c09fe09f705f2838ec1efe0e75048881c1c122a101d05df802fe03820fcc804ac00d40a660a5f0530829fc0129) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8e30472823c411de090b04868334c01c2093701b0833d408260cf1020a80ecc000e0093054381ccc11ba0075000280256137a0c908003c24140016092f01d98192c0c9a040b04748099c027208d7046c8238c11ca08f104778242c121a0cd30070824dc06c20cf50209833c4082a0a6305328267c0cfa067704888248c05a20007004a8022411ba) (ReplayFast.packedGroup 0 0x938069801d407720bdc8003c192c081608e90005824bc04ce0905009c8235c11b2))))
def a21 : List (Nat × Nat) := [(3,0x1fc0f406c83541800b505882540fc071), (5,0x1fc0f906a82d416207e), (10,0x4401fc0f906c03541820ba05b82c412008703f014003200c), (19,0x10007c83d01b00bf05c02dc166078), (26,0x8003f81e80ec06e02f00fc07c), (58,0x4001fc0f406e02c40fc07c), (59,0x1fc0b103f00e406a019), (69,0xfe05882440fc028), (70,0x17007801f40e20610280124060029), (73,0x5001fc0f406e030016207e03e01e4082038017809c04000f), (74,0x30013008003e816008203800c8050022008), (77,0x4001c20d806a833c1740a004f0248114060), (79,0xb803f81f20f407803701820b103f01840a0049), (88,0x7603701aa0cf0668230098045), (93,0x3741aa0ba05082781380980490240114020), (95,0xa4824009a0490180080022008), (99,0x7f03e41e80ec06e03040fc07c), (103,0x1fc0fd06e83540fc04c), (111,0x4001f20f406c03041700b705982800f0040), (116,0x2e00fe07e03c00fc07103401840a0030), (121,0x2e010107f03e41e00c103f01a00a0030), (122,0x7703781a00cf065032410e04e), (141,0x6c03541920c205b82d41620a204c8248114018), (142,0x38014209c04c024011e020), (144,0x7f03b01b80d006202300fc04c), (146,0x70837c1b40cf05d027012408a), (147,0x7f03b01b80cf06202300fc04c), (153,0x3841be0cf05d027012408a), (157,0x1fc0dd06a81f80e206d), (162,0x8083f81e00dd06a8334180080)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x91102d68024c11ba002305ef82a040bc208f503808399a0127099f04788239411b2090d0543829fc1706062d0496823d41ec60e668047c04e4011e02610626401c6120a09bd0497823a4027208d7046c8238c11ca08f104778242c121a0cd30070824dc06c20cf506788267c000a0a87053f801c4125a08f50493825ec05a6008f06f183c2a000b09050474804e411ae08d904718239411e208ef04858243419a600e1049b80d8419ea0cf1046e8008c000a095b062d82a041a1a097b047a401c6120a09bd0497823a4027208d7046c8238c11ca08f104778242c121a0cd30070824dc06c20cf506788267c150e0a7f053c824b411ea08f904f1825ec1e0602d3078580c4c0192016b00e180d9400f60d09018380c3404fa075d062d8058400e2035901ab82584055a01f1017480b9c1bce09eb076b80c74122a0179069d834f40afe021f01a480216046a01b0803fc001c0016092f04828102c11d20139046b8236411c608e50478823bc1216090d066980384126e0361067a8104c19e209f702088105414ca002904cf833b419e6093100698024c102a092d0011829fc14f208f5047c825ec1e0602d3078580c4c0192016b01b2801ec00da007101ac8024401120213003f802141dae0cf700ba83424133a0999018380c3404fa016100f88379c02a20143048c8240409d203c902148141c140e0b5080bac29fc11ea092d046b8236411c608e50478823bc1216090d066980384126e0361067a833c413ee0a6304cf8056c02f209e500ba80c1c04fa091100fb82e0c1fd6091880bcc298c14ca062b048a4056e0b16017b0488401ee11ae08d904718239411e208ef04858243419a600e1049b80d8419ea0cf104fb8093c04ca09230488816b41706062d00e68177c122a058b04b0834220047092d0482823a4027208d7046c8238c11ca08f104778242c121a0cd30070824dc06c20cf50678827dc133e08dd01078001412b60089001183d4400f60167016980b4405aa00a900ad823d41222024f04c98300c12460d130096c162c18e5009384978241411d20139046b8236411c608e50478823bc1216090d066980384126e0361067a833c414c60a6504cf8249c103a008f013082a1c15020731046e8024c11ea000504ad802a4122a097b06838165c025306a902fa4034e1262000b049782414081608e9009c8235c11b208e30472823c411de090b04868334c01c2093701b0833d408260cf1020a8299400520a6104cf83ddc0f9e0e53049381ab4122a008f01308024c150e0a7f0496823d4041202d302c982f82012708e904718239411e208ef04858243419a600e1049b80d8419ea08d9046b82374000a00a9003d80e020053090506a780ee4075a02388003c002c125e09050205823a4027208d7046c8238c11ca08f104778242c121a0cd30070824dc06c20cf50209833c40822041504cf8099c0c960007049682a1c14f60a81046e823e411ea000504ad802240152097b003d8032402d20029078481d740125) (ReplayFast.packedGroup 3 0x9bd03ae8316c012208dd0543829fc14f2092d047a823e413c60f03016983ccc062601750183824ec0b3e015700bc82e0c030e09108003c29940016092f001482414133e08e30472823c411de090b04868334c01c2093701b0833d411b208d702098102c082a0cf10474804e4000e007f04de801c41286008f0493801b40eba0c5b004882374150e0a7f0496823d4052e02d30189805d200db08d7046c8238c11ca08f104778242c121a0cd30070824dc06c20cf506788250c120a08e9009c805ac00da0089046e82a1c14fe02970496401b602ce016b00b48235c11b208e30472823c411de090b04868334c01c2093701b0833d419e2015b04a28250c120a08e9009c827dc133e006d0127809941246))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x17905c1823d411f209e5048880b4c040a007f858783cca00e3000b04978241402720a6500148267c11c608e50478823bc1216090d066980384126e0361067a8236411ae) (ReplayFast.packedGroup 0 0x89846b829fc14f2))))
def a22 : List (Nat × Nat) := [(2,0xfe06a8300162098048021010007e03c8110078014), (3,0x7f03d01aa0c005a82c412a07e), (17,0x7f03c01aa0c0058826012008404001f80f2014), (20,0x7f03b01aa0c005a82040fc079), (54,0x2820fe07083601aa0c0058826010808003f01e408a014), (56,0x5001fc0e106a830016a0b103f01f408a019), (61,0x2520fe07083601aa09104201f80f20590120064028008), (63,0x15501e00a804502000e206c034014007003001780a4014008), (66,0x2900c803b81a00b0057024811002e008), (68,0x2aa03f81e00e106a83101840b1051024812208a04482000fc07903880e0060008), (71,0x30013008003c818408203c0180064028008), (148,0x7e83b01aa0d0066831011804c), (150,0x74035c1aa0c9044021c090045), (173,0x1fc0d506281f808a005), (188,0x7f03841aa0c405882440fc04c)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2091 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2091 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2091 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2091 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2091 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2091 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2091 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2091 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2091 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2091 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2091 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2091 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2091 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2091 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2091 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2091 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2091 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2091 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2091 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2091 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2091 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2091 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2091 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2091 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2091 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2091 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2091 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2091 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2091 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2091 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2091 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2091 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2091 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2091 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2091 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2091 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2091 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2091 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2091 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2091 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2091 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2091 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2091 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2091 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2091 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2091 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2091 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2091 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2091 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2091 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2091 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2091 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2091 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2091 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2091 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2091 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2091 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2091 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2091 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2091 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2091 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2091 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2091 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2091 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2091 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2091 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2091 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2091 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2091 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2091 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2091 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2091 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2091 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2091 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2091 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2091 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2091 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2091 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2091 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2091 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2091 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2091 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2091 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2091 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2091 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2091 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2091 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2091 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2091 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2091 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2091 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2091 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2091 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2091 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2091 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2091 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2091 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2091 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2091 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2091 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2091 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2091 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2091 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2091 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2091 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2091 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2091 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2091 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2091 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2091 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2091 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2091 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2091 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2091 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2091 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2091 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2091 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2091 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2091 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2091 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2091 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2091 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2091 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2091 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2091 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2091 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2091 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2091 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2091 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2091 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2091 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2091 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2091 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2091 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2091 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2091 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2091 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2091 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2091 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2091 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2091 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2091 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2091 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2091 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2091 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2091 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2091 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2091 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2091 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<2091 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<2091 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<2091 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<2091 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<2091 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<2091 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<2091 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<2091 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<2091 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<2091 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<2091 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<2091 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<2091 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<2091 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<2091 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<2091 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<2091 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<2091 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<2091 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<2091 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<2091 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<2091 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<2091 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<2091 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<2091 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 64, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<2091 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg175 : ∀ i : Fin 64, outRef (11200+i.val)%2≠0 → outRef (11200+i.val)/2<2091 ∧ newAt (outRef (11200+i.val)/2)=(11200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg176 : ∀ i : Fin 64, outRef (11264+i.val)%2≠0 → outRef (11264+i.val)/2<2091 ∧ newAt (outRef (11264+i.val)/2)=(11264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg177 : ∀ i : Fin 18, outRef (11328+i.val)%2≠0 → outRef (11328+i.val)/2<2091 ∧ newAt (outRef (11328+i.val)/2)=(11328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11346) : outRef i%2≠0 → outRef i/2<2091 ∧ newAt (outRef i/2)=i := by
  by_cases he0_89 : i<5696
  · by_cases he0_44 : i<2816
    · by_cases he0_22 : i<1408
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
        · by_cases he11_16 : i<1024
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
              · by_cases he14_15 : i<960
                · have h := routePg14 ⟨i-896,by omega⟩
                  rw [show 896+(i-896)=i by omega] at h
                  exact h
                · have h := routePg15 ⟨i-960,by omega⟩
                  rw [show 960+(i-960)=i by omega] at h
                  exact h
          · by_cases he16_19 : i<1216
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
      · by_cases he22_33 : i<2112
        · by_cases he22_27 : i<1728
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
              · by_cases he25_26 : i<1664
                · have h := routePg25 ⟨i-1600,by omega⟩
                  rw [show 1600+(i-1600)=i by omega] at h
                  exact h
                · have h := routePg26 ⟨i-1664,by omega⟩
                  rw [show 1664+(i-1664)=i by omega] at h
                  exact h
          · by_cases he27_30 : i<1920
            · by_cases he27_28 : i<1792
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
        · by_cases he33_38 : i<2432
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
              · by_cases he36_37 : i<2368
                · have h := routePg36 ⟨i-2304,by omega⟩
                  rw [show 2304+(i-2304)=i by omega] at h
                  exact h
                · have h := routePg37 ⟨i-2368,by omega⟩
                  rw [show 2368+(i-2368)=i by omega] at h
                  exact h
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
    · by_cases he44_66 : i<4224
      · by_cases he44_55 : i<3520
        · by_cases he44_49 : i<3136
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
              · by_cases he47_48 : i<3072
                · have h := routePg47 ⟨i-3008,by omega⟩
                  rw [show 3008+(i-3008)=i by omega] at h
                  exact h
                · have h := routePg48 ⟨i-3072,by omega⟩
                  rw [show 3072+(i-3072)=i by omega] at h
                  exact h
          · by_cases he49_52 : i<3328
            · by_cases he49_50 : i<3200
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
        · by_cases he55_60 : i<3840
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
              · by_cases he58_59 : i<3776
                · have h := routePg58 ⟨i-3712,by omega⟩
                  rw [show 3712+(i-3712)=i by omega] at h
                  exact h
                · have h := routePg59 ⟨i-3776,by omega⟩
                  rw [show 3776+(i-3776)=i by omega] at h
                  exact h
          · by_cases he60_63 : i<4032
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
      · by_cases he66_77 : i<4928
        · by_cases he66_71 : i<4544
          · by_cases he66_68 : i<4352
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
            · by_cases he74_75 : i<4800
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · by_cases he75_76 : i<4864
                · have h := routePg75 ⟨i-4800,by omega⟩
                  rw [show 4800+(i-4800)=i by omega] at h
                  exact h
                · have h := routePg76 ⟨i-4864,by omega⟩
                  rw [show 4864+(i-4864)=i by omega] at h
                  exact h
        · by_cases he77_83 : i<5312
          · by_cases he77_80 : i<5120
            · by_cases he77_78 : i<4992
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · by_cases he78_79 : i<5056
                · have h := routePg78 ⟨i-4992,by omega⟩
                  rw [show 4992+(i-4992)=i by omega] at h
                  exact h
                · have h := routePg79 ⟨i-5056,by omega⟩
                  rw [show 5056+(i-5056)=i by omega] at h
                  exact h
            · by_cases he80_81 : i<5184
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · by_cases he81_82 : i<5248
                · have h := routePg81 ⟨i-5184,by omega⟩
                  rw [show 5184+(i-5184)=i by omega] at h
                  exact h
                · have h := routePg82 ⟨i-5248,by omega⟩
                  rw [show 5248+(i-5248)=i by omega] at h
                  exact h
          · by_cases he83_86 : i<5504
            · by_cases he83_84 : i<5376
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
              · by_cases he84_85 : i<5440
                · have h := routePg84 ⟨i-5376,by omega⟩
                  rw [show 5376+(i-5376)=i by omega] at h
                  exact h
                · have h := routePg85 ⟨i-5440,by omega⟩
                  rw [show 5440+(i-5440)=i by omega] at h
                  exact h
            · by_cases he86_87 : i<5568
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
  · by_cases he89_133 : i<8512
    · by_cases he89_111 : i<7104
      · by_cases he89_100 : i<6400
        · by_cases he89_94 : i<6016
          · by_cases he89_91 : i<5824
            · by_cases he89_90 : i<5760
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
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
          · by_cases he94_97 : i<6208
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
        · by_cases he100_105 : i<6720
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
              · by_cases he103_104 : i<6656
                · have h := routePg103 ⟨i-6592,by omega⟩
                  rw [show 6592+(i-6592)=i by omega] at h
                  exact h
                · have h := routePg104 ⟨i-6656,by omega⟩
                  rw [show 6656+(i-6656)=i by omega] at h
                  exact h
          · by_cases he105_108 : i<6912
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
      · by_cases he111_122 : i<7808
        · by_cases he111_116 : i<7424
          · by_cases he111_113 : i<7232
            · by_cases he111_112 : i<7168
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
            · by_cases he113_114 : i<7296
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
              · by_cases he114_115 : i<7360
                · have h := routePg114 ⟨i-7296,by omega⟩
                  rw [show 7296+(i-7296)=i by omega] at h
                  exact h
                · have h := routePg115 ⟨i-7360,by omega⟩
                  rw [show 7360+(i-7360)=i by omega] at h
                  exact h
          · by_cases he116_119 : i<7616
            · by_cases he116_117 : i<7488
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
              · by_cases he117_118 : i<7552
                · have h := routePg117 ⟨i-7488,by omega⟩
                  rw [show 7488+(i-7488)=i by omega] at h
                  exact h
                · have h := routePg118 ⟨i-7552,by omega⟩
                  rw [show 7552+(i-7552)=i by omega] at h
                  exact h
            · by_cases he119_120 : i<7680
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
              · by_cases he120_121 : i<7744
                · have h := routePg120 ⟨i-7680,by omega⟩
                  rw [show 7680+(i-7680)=i by omega] at h
                  exact h
                · have h := routePg121 ⟨i-7744,by omega⟩
                  rw [show 7744+(i-7744)=i by omega] at h
                  exact h
        · by_cases he122_127 : i<8128
          · by_cases he122_124 : i<7936
            · by_cases he122_123 : i<7872
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
            · by_cases he124_125 : i<8000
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
    · by_cases he133_155 : i<9920
      · by_cases he133_144 : i<9216
        · by_cases he133_138 : i<8832
          · by_cases he133_135 : i<8640
            · by_cases he133_134 : i<8576
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
            · by_cases he135_136 : i<8704
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
              · by_cases he136_137 : i<8768
                · have h := routePg136 ⟨i-8704,by omega⟩
                  rw [show 8704+(i-8704)=i by omega] at h
                  exact h
                · have h := routePg137 ⟨i-8768,by omega⟩
                  rw [show 8768+(i-8768)=i by omega] at h
                  exact h
          · by_cases he138_141 : i<9024
            · by_cases he138_139 : i<8896
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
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
              · by_cases he142_143 : i<9152
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h
                · have h := routePg143 ⟨i-9152,by omega⟩
                  rw [show 9152+(i-9152)=i by omega] at h
                  exact h
        · by_cases he144_149 : i<9536
          · by_cases he144_146 : i<9344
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
            · by_cases he152_153 : i<9792
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
              · by_cases he153_154 : i<9856
                · have h := routePg153 ⟨i-9792,by omega⟩
                  rw [show 9792+(i-9792)=i by omega] at h
                  exact h
                · have h := routePg154 ⟨i-9856,by omega⟩
                  rw [show 9856+(i-9856)=i by omega] at h
                  exact h
      · by_cases he155_166 : i<10624
        · by_cases he155_160 : i<10240
          · by_cases he155_157 : i<10048
            · by_cases he155_156 : i<9984
              · have h := routePg155 ⟨i-9920,by omega⟩
                rw [show 9920+(i-9920)=i by omega] at h
                exact h
              · have h := routePg156 ⟨i-9984,by omega⟩
                rw [show 9984+(i-9984)=i by omega] at h
                exact h
            · by_cases he157_158 : i<10112
              · have h := routePg157 ⟨i-10048,by omega⟩
                rw [show 10048+(i-10048)=i by omega] at h
                exact h
              · by_cases he158_159 : i<10176
                · have h := routePg158 ⟨i-10112,by omega⟩
                  rw [show 10112+(i-10112)=i by omega] at h
                  exact h
                · have h := routePg159 ⟨i-10176,by omega⟩
                  rw [show 10176+(i-10176)=i by omega] at h
                  exact h
          · by_cases he160_163 : i<10432
            · by_cases he160_161 : i<10304
              · have h := routePg160 ⟨i-10240,by omega⟩
                rw [show 10240+(i-10240)=i by omega] at h
                exact h
              · by_cases he161_162 : i<10368
                · have h := routePg161 ⟨i-10304,by omega⟩
                  rw [show 10304+(i-10304)=i by omega] at h
                  exact h
                · have h := routePg162 ⟨i-10368,by omega⟩
                  rw [show 10368+(i-10368)=i by omega] at h
                  exact h
            · by_cases he163_164 : i<10496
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11346 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11346 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11346 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11346 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11346 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11346 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11346 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11346 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11346 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11346 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11346 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11346 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11346 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11346 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11346 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11346 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11346 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11346 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11346 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11346 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11346 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11346 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11346 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11346 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<11346 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<11346 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<11346 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<11346 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<11346 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<11346 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<11346 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<11346 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 43, newAt (2048+i.val)<11346 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2091) : newAt i<11346 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_16 : i<1024
  · by_cases he0_8 : i<512
    · by_cases he0_4 : i<256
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
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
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
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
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
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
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
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
      · by_cases he16_18 : i<1152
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
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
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
    · by_cases he24_28 : i<1792
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
