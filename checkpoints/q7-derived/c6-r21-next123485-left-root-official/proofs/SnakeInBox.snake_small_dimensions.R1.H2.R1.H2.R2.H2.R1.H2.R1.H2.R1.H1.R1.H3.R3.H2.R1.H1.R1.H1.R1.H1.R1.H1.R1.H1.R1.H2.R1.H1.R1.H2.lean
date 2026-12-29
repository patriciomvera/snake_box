import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0xca83290ca034a0d2c1e1685463703944a103b00ea05581521350145133814316a457316a857415c056f02644fd13544fe13584d213440c403201d703600cd04b1a1209600650a34255094024f09282490229a100594154050413e00141660554151054013f04f413c04d413404cc031 else (if page < 2 then 0x304c68d255097725d46523300cbf1aa497430049513000cbc223054e152c5a7160059b32f8cbd1690b5e6cb9acd6a2c4a6129c86112bc4aa2d84b5122142350a2827422b42736cb1ae36865a8803e885e03f0102058c15a056489c22b089e225dae069c82db179080d0d6c3560d5463a else 0x3f0810c3b4810d043c11004601130600fe13efcf373cc4f4b02d0f3202c8f2b3ba40583ba0ee3015db806d89b526cc5ad06a387ae2c487bd1ec87b11ec080e1ff4dba33547942aa0cc51e5cab4333ccce1e4caa735a4ab13310d2f34b46bc1aec9852610654305c68f1a389551940c14)) else (if page < 5 then (if page < 4 then 0x455c4360ffcfc40ff8fc10ff4fc0107108a106c41a4218fa60fe4fa53e9042d10b10fb0fecfb53ed107e106107d41f0fa16ff9bc06b4cf2108dc23808f02390af82a70a99be56efdb546ccda900794ed307981e707e81e807b9085687c1b006c90304089bbe6e05b536cc9ad16a3cfe0 else 0x3f7c6f33f78721472c7203f306ef3f2d1c81c7d1c73f292231ca46f13f5c728487cfd61c751c03f251bf7081c0a7001be86f09b856cd9a9369492214870f22154c55f15685553d39c096ffdbe76f05b846d59b356b51a92474d1c412d0ed412d44b712e04ba3c00eff45f917c10e0437) else (if page < 6 then 0x6a01a2570adc227031c026fa9bc46d61b386bf9ad76a547d545007e51f887dd1f6481e454925c20a125a4b612d41e9111548b1108441d28b44352254b587a2444879c444479f48a11064a2110c42a51d51dd50944a9877842991d1424d0a44739284428d1cd40645fe3f886f41cb872d else 0x33b0cfc48f4c8047a0c5e4774c5d50dcc7e47991e4717dc5070f1c2c7095c0e7015bee6f21b976e25b6c6d6db3c6a65a542c74b2d2c84b2b2c9cb264dd915b4f153c14494afa448cadc4f0caf844893614e7d3772720ff9271ca193fe09c64df0a163fd89c42715c4e2235bf76c5daee))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x374d2da37692df4f18de171d9c6e714dc3e70bdc28701dbf06f2db8c6cfda9c35f92973614d84360cd7f36052b852d54b335d92944e9942935d4d6e52d0d744a493a4509dc6d7149c2e709dc066fbdbca6e65b8b6cf9a9b4944d1e3470d18346cd19499cd39499145548fcced33f523e else 0x56102d50b51623587c2cf55fd57e08115d256ec12606615b9063554d063154b552818b5521547551819255e819055e1577063d57555d0076008ce8c3a054083a513273a2140b3a5d32a3a7d332501133a5030e994cb0ea64cdd4095255c6f71512c93738dd54b70dca3748de04b94dcc) else (if page < 10 then 0x590d6425b256c858fd6455b2d6ca00047881d8c61c187462b187c62418855bf59d16aa5a94561158c5e217705e1178158a177d6ab176558956216a7561d67514f853d14f167b14d955a556453a59d9558555c53959c967155595a00bec2fc0bf83060c0164658cd62509082450b602d1 else 0x5b458025e3d7e75b5178c5f99807600cca932b577e5f756b75fa966b2f9cbf52fa0bea5a0d7d42d2d7d85f58a7d2a2ca7e2a04a7f5e9177628f55a6244091d2448913245491428c0a2e28b5772225089156508f856448f5564176e21957221fac8355b3882f590564020dc8365bc8830)) else (if page < 13 then (if page < 12 then 0x61b4f233c98f6d628959a5665598625586b3b5ced855a4f1755a156755995653c6956461a18675c54e123880e173854e133abceb23aaceb53ab0eb03ae0eae36c0dea5c297b737a57ba37b18063585816348cd4f352d6d335656d95e456d25b5978e5b417e95b5578d3560d4d5b61790 else 0x59458b54599170595516f59518e6593d8b062bd172595d65663f18b262c5653638d8e262b990463e90f243910e543a90e8439963d44d9636628d6396365634627563b628189f63598e4581506d41d106e41c186f633d01e415d8d163418b3569cf963e18f873e20f8b3e295dc40455d5) else (if page < 14 then 0x5be98ec4b0d6fc64e58e863a9937657925349d56de49fd6e449e16dd62f127249f16e149d96db62e56e064d58b85b8d6dc62ed6e2653d8ba5b7d93262dd931655194d485520c483d6c65afd93a46c91b346d11b65a2568e647917645e11494511145451d16945a11735961165594916c else 0x4e357954e4d79b63097934e4179862fd38f5e5d8be66518c1667534b5c5931c4c393164c4d3104c3d3404d113474cf93494d0990b4cfd72c644190e66012cb4b312ef4bb19004bd57144bb99034bc5711654d8ff65a190165459714a7d2bd4ae92c15bed2bb5bf56f94af12c75bfd2c0)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x655d9d550c543050bd42d51014445fb97f151257f364f144251197f051217f264ed7f664fd99b5fd57f464f57c64fed3f74fe93f94fe1416504d7cc506541550714184ef93d34f6d7bf5ef17c164197bd5f0d3d64f697be4f817c464257c05f0990766f939866a13694db53884e39796 else (if page < 17 then 0x613d852662985466319ce615598d673d9e6542950854195055411514610951754698445465834536d4d953614d753554d667bd4aa52ad4c3531583265b54bd53014c2524948f523948a523148b607549c657d9aa65819ab66a59e3514544e602d9566561466602995551b181065659a3 else 0xe0837605c016f05b816b54919fe67c19ee52c949451519d867313714c7997f4b4995a653193064290f441ed0203e618933b6ce2360fd8125ffcbfd2d3ca925e1c8965c607ef18bc567131163e58795a87225521549984c54ad84d54b9850662152c613952f614598954c5853662d9cd)) else (if page < 20 then (if page < 19 then 0x44650b642d10b142bd09a3facfcd3ef0fba3ee4fb13eb0faa3ea0e983a58e953a4ce8d3a24e873a18e843a08e7f39f8e7c39ece7539b8e54393ce4a38d8d2b308cb732844a10270c6f81b646d6174c5b9148850b1420505119c460114444c1090407101840510103fa0fe03eb0f903e3 else 0x37c4ca13278c973258bcf2f14bc42f0ca6c2984a902968a59242c90724014cf4fa121346e97583b4085c2128e1a2124cb12fcca89246860a181c60218b45fd17f062c4f9d1af3e48ecf123ce0d12382ec0c282e70b982e24f951ae3e44ece0714e0c07115fa12701d306e53384cbd11b) else (if page < 21 then 0x7305e0077fdcbf1e25cbd77f5dfc72eddfa1d91df977e1df672c1caf72c5df31205cad77c5df00c2dca472981b57289ded01d5ca000891a9469d0663e00f7c3de8ecd5240ecb4ff0ec94c60ec54850ec446ecec343c0ec141dcec03af8e0b3828e073814e0237f0df937d8df337c8e21 else 0x78e9e3946f5d2978e1e37749de3678d50f37499e3478cdd2478c9e3141e9d1e78c1e2f78b9e2d7449e2c7445d1078a9e293aede287899e257401e2373f9e2173f5e203589cf673d1e1d7871e1b32ddcf07861e177858bfb784de127845e0e7835e0c7825e08781dccb7329cc92101cc2))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x690d6d070c48d1e84796089420e082c03d024ced102f006000340b101594dc794d493759941e7591e5179413ff7561e4f755d39a7545e4c7541e4b753d35b7539d4d7925d4c7921e474d35d4b7919e457911d42790dd417909d404a09d387901e3f74d9e3e78f521a74d5e3c78edd33 else 0x4d913603b193574d5134e4a292833b08ebf3af4ebc1db8c1c3628c1a35a0c183598a482da8d6b2918b680e80b340e789410db093f4ed8d982d001e40890d91086087e08548792cf02172ccc87029382162924a4f28fc87f21b486a1e6427109c057c15e878b1da476608492961e9477a) else (if page < 25 then 0x558155f5d7d7565d557545d4d6b15899705589d6f7583967d59f160b5bcd6f1583167a579d70b5bf96f557ed6635bc16625835554554960a5821596563958c561558055ed57955d9572557555b553954c552554554d558f558d55e550d0bd4d590bc4eb542a4ea083f3b28ec84e8cec7 else 0x63818df5e0978462ad9a15e0d99e667187e61f587c66559935d2d861670185f668999f6669996664985d617185b61696f85fb56f460d96f65fb17eb5e9d64e5f2d64d5e2d64b5e297b459317b35e21604586583a584976c583d7685f456115f257635ebd6105ead7625e997a55e8d562)) else (if page < 28 then (if page < 27 then 0x56b4dfa189861954f86183334007245c62018d810912c15f04270a8343b40f736853ec178c1da4c141a075c1d6d759dd5975485ac383c92321e01292470e11047822b1e9c3524fd13f30420cb2302d0785f9192f5f8d92e67597e264b59d467498f063b599963bd9c3665d8ee66f57ac else 0x2c90e010c940d3221cbd84ff8b41019c1e217bd5aa066454512b01de53e97525d0d4ff2d14a6a0d785f317b4318222488b5d0147b22281f622381d9046c5f12f70e08066901a2c68dfb189c5eb52185f22a001db29401f802540430c049380d742f9066cbf006bd4d32fb15a953c4f76) else (if page < 29 then 0x1ea4b4d5684a722c6402564700bb06a035120ec00f46e51b7030888141cc19d1ecc8824fc028755100160d3434f06acf951f4801200440c10358888503559f55b8be006881ad067c1ac06a80c003800d428600661f08be156ac1a91edca7a54f173c47b896f4fd82fa2f90df40b74375 else 0x7e785fa0c5c0ed51e854025c40ef54dc0ee221897225c088356785420b94df50b705ee24889934d3019e17d95ac01a032417b05fb14fd30817c093c1798a511ea854118115401e987ab2fc40c329e55e208a147e0d38973157861b02f80bf1f6c1dd07707b6)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x83380e51a156e329ecab53d6c72b1b6469e286d7bb082504b38688741a8d04d27cc6db41bd206181428e005505e4189060664c72d156c27a0e0420d0004edb050d887341d8852fa828d0ff0ee30e0801429a515a2228fa2419c3940009259417cec7062087e3e804454b7cfa11118049 else (if page < 2 then 0x88ca232149d2e003c40cf88c840949749f9426973f459623225845d5175c62d41b10815fe92705fe4f961480e5c37a49d588c86ef209623247f5078257c21d229c0e6592109e084d53c17cc0eb223093631980ec4da83b517243470c8d6df0b901d63dbc1cf433011c5b903c4592440a else 0x50877088ca23288ca232038c6c588ca23288c915c5a216415ec9209456c89f5ba55a55bc10bb012a23243cce5d88ca23288c945688c888788c872c88c86fb3b38e513c7d3d90f7053d09c49dc88ca23288c8a0b27d46834c5069f54a00e788c876f39d623233a96e5412412a5f82232)) else (if page < 5 then (if page < 4 then 0x5478f9e88ca23288c882688c907a3b9590817d5069147432988c8d12411553b88c906588ca232310104e4f38408399452310f6232420879d88c82757db014088c8d0d038623288c905b88c853b5275097426223208d0391117c32b3de589a1c08a7a08ce232481d264006d524641e232 else 0x88ca23288c8a151a2d05a5b9d26a88ca23288ca23288c9063480413288ca2320d4e23241ece6443de2324960a8b04e0edc88c86a83d6812f0cdc68188c916100a8349394a232397d51d0e48d1027d06a703f509b5f7cc1b14e4c351a9a23288c89d9306853f4bd4b6f668cf6430d9087) else (if page < 6 then 0x243590d5896232157223288ca23252c909d2cd963643c412d622c35288ca23288ca23288c86865c8a23217b01d21b010420089546831e2321de172030786d43b98114539cc2288c906604b92fb496d89d57c223288c8e5b88ca232085623258a62325fc4f5e085c682420223249b6232 else 0x88ca23288ca23288ca2323e2010c88ca23288c8d5414a06dc31096d888ca23288ca23288c894788c8c4a0d7838962000da117a23204c6232174e232081c5d81a2106e54ae23288ca232209c2163fa40d903d162f04fa23288c96211b1a23288ca23288c85ee5b848793bc0b9a2439717))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x3b241033b2a232118034f286223240fa2321b5a23288c8a0d88ca23288c878888c835588ca23288ca23288c83f43b3d0553b19fee59acfad0e20ebc353e23288c8ed03e1e23242590f688c908b88ca232427c9f188c80f588ca23288c91ff88ca23230ae2321b690831b5623238e9048 else 0x2ddd0530b1cc2a3b506b6086107c3e311750d7025205ac3653b7d83c88c92670e617b653b09f04150a3530bc1135b64b82496a2320d1863c88c85f488c90951b8573688c811288c811588ca2324130be925a57645fdd047308092f47f8e593ddc5253dc174053040290cb974441dc6ba) else (if page < 10 then 0x88c90616264c2d3df586c3df06c2041d8b588ca23288ca2324b8e23288c845d66ea2323e0d54788c86dd04aca06281d80730fa23288ca23288c86c15a7c6be54b223288ca2324eda23230b81354b886b0092623288ca23288c879b41622320d5a23288c905049810720d6989f88c90a4 else 0x88c8c2c58a223288c8d2b5b6d772084509114e0210031c68a345190c344cd2855fe232097957e5b8822d349e2322e3a23288c952d1b810516231832281010288c81d12820c4e4ca0c5266ee23236e13c23decce95ef413b88c83505b40f9849dc99e1aed1a73e38f91352038d3b74d1a)) else (if page < 13 then (if page < 12 then 0xe650fc88c93be4f0565888ca23288c905c88ca2324f213c067d223241aa232062e2321b9e2320e5cf7888c90560d3905234643300d7c39641f4e68508d06488ca23227ecb852d4c13a49bd7704978f8a88ca23288ca2320d746ac41cd04088c903f88c89d1274a23288ca23288ca232 else 0x88ca23266f43b9428223288ca23288ca23288c8c3264240ff88c962a88c982988c887688c953e1a1c87388c88a803500ca03496cb88ca23288ca2322d490f288c968157e00d35354f6588c93eb88c8ee288ca23204dd64549c452d49ac13f5fee23288c879e88ca23288c90f4411832c) else (if page < 14 then 0x88c95321fba23203c024e49a183388ca23228056cd88ca23288ca23288c853788ca23288ca23288ca23288ca232421036b88ca23241b623288c8a024ebe2324f2623254fd04388c99f588c8f7e88c90994f2a23245e14173b5d3bf88c925c1e69057417515d88ca23288c876d66e6232 else 0x88ca23288ca23288c8c1f0ca868988c9255222cf9f88c8877044623288c92d888ca23288ca23288c8a0922a46d747640fe88c8208147c9da1dde23288c89d788c820688ca23288c83d488ca23288c8dda88ca23262112e42db174c2538e5314c09f788c853388ca23288c8c2988c8c30)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x27911595d1623288ca23288ca2325b5cd093ae0ecd88c93b588ca2325b822321b6190a28315805cf974227da23288ca23288ca23288ca2320cb43f688c9530549414b27953b21e7223227e153788c8b9724d623288ca23288ca23288c893388c90715d46232560a232308e23288ca232 else (if page < 17 then 0x88ca23288ca23288ca23288c9771590d63a88ca23288ca23288c812688c95455ef22322db413003b9fe539dd72f322e232424e23288ca23288c8e7628289e660e566e88ca23288ca23288ca23288ca2325fb56323d757c445c52f2457c9e788ca23288ca23288ca23288ca23288c89fa else 0x65b59bc88ca23288c83315f140260d917803f9ced238ad52e1af1f67424108f4239f6188ca23203b40ef03240ce5cf174e5d3573b68d182b59283600d09623589163069c42c92e017f821acb3e257895a27ca23288ca23288ca2327f6a23288c811f7f7010488ca23221aa23288ca232)) else (if page < 20 then (if page < 19 then 0x88ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca2327fbe232309623288ca23288ca23288ca23288ca232309916e88c916788c96cf88c952988ca2320e7223288ca232 else 0x88c8526148a23288ca232280e23288ca23288c974788c8f7588ca23288ca232043a232086a23288c8d4988c810031a40283e40939283cee839e4b862d6e232285223221e887c3070e6288c8d1f3446232833e2327e6dfa57eddfc356c478b88c876e7f2dfce88c97182075f62424a232) else (if page < 21 then 0x88ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288c934588ca23288ca23288ca23288ca23288ca232 else 0x88ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca232))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x88ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca232 else 0x88ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca232) else (if page < 25 then 0x88ca23288ca23288ca23288c8b6e88ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca232467a23288ca23288ca232 else 0x88ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca232)) else (if page < 28 then (if page < 27 then 0x88ca23288ca23288c85d988ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca232 else 0x88ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288c853a88ca23288ca23288ca23288ca23288ca23288ca23288ca23288c9ae188ca23288ca232) else (if page < 29 then 0x88ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca232 else 0x88ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca23288ca232)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0xa1010806402384042019008c101080640238404201d008c1010807c0231c04e017007802000e80500191b081c101c80840331804c00e004001900b00500111804c016007002000c80580291804c016007002000c80580111804c016007002000c80500113205900c8026c80e40320099901c806402b64032015004d9010806402b0806402a009ee05701b805ec815c0320179702b80dc02f2e05700c805e5c06e01900bd701b806402fb806402e007ea05501a8056c81540320159502a80d402b2a05500c80565406a01900ad501a806402b1002800c0040011007003001110048014006001100700300111004801400600200088038019100480140060020008803801110048014006002000880300114402200d004c3c2072208f008803e1c08e02700b803c00f005001a3c09e02f007c7813c02200f8f017804401f3c05e011007cf00f804401f7807c02200f9e011007801e12103d20490148026c812403200991044804401344092011004c2011004801400600120060024481240520098902480640131202900c8026480a4032009890248044013120290088026480a40220098900c804401324032011004d2019008802648044012005,0xdd00da10d730d450d170ce90c850c6f0c410bdd0b790b150ab10a820a540a2509f709c9099c096e0940091108e208b308850858082a07fc07cd079e076f074106dd0679061505b1054d051f050904da04760447041803e903bb038d03600332031c02ee02c00291026301ff01d001a101720144011500e600b80089005b002e0000) else (if page < 2 then (0x7902080e406b0407203500cc101c80d40537203901b80a7c80e406e029e406e02900cdc8104072037f204101c80de080e406e0198203901b80a7c80e406e035e406e035014c101c80dc06b0407e03901bcd816c07601f00e006e0320134d816c07601f00e006e03200b4d816c07601f00e006e02600b7701f80dc02ff80dc04e017ee037019805edc07e03901bf701f80e406ff80e406e017fc072037019cd42533508ccd42233403a00f007003501900900293405a00f007003501900900293405a01d007803801a80c80493405a01d007803801a80c80293405a01d007803801a80900296603b01b80cfb01b80d40672e05701b807c03001780a804d2e05701b807c03001780a801dbc07e02f007ef017809c01fbc07e02f013fe02f013803e5a12995846e56103948446500a801c00c00520260120022500a803400e00600290130092500a803400c00520260120022500a803400e00600290120023480e4052009d2029012802790148094013c80dc052027a701b80bc04f4e037014809f701780a404f2108dc8421f20050018004201e00e006002120050018008002100f0070031420610208086840c2021008d08104042011c2041010804708104042019,0xe070dd90dab0d7d0d4e0d200cf30cc40c960c680c3a0c0c0bdf0bb10b830b1f0abb0a570a2909fc09ce099f097109440917090108eb08d50871080d07a9074506e106b20685062105bd058f05610533050604f004da04c404ae044a03e60382031e02f002c2029502680239020a01dd01c701b1014d00e900ba008b005c002e0000) else (0xe206902881269006802c01400920460220022900c803401600a00490230112900c802c01400920460220022900c803401400920460220022900c803401600920460220022900c803401600a00490230022900c803401600a00490220023240d2049004e481a40b2049c902c814409392069024811ec815c092047c7033813c08f9c092047003e702b812408f3c092047003d7027812408f8a0550248116a812408a005ca05502481171409a049022cd024811400b4109ad0425f41096d042534108cd0422340040010407c03c01c00c004140060020008203e01e00e006140060020008203e01e00e004140060020008203e01e00c004140060020008203e01c00c004140060020008203c01c00c004182081020808704082031010e082fc08203fbf03f80fc06ffc07e03700fff01f80dc05ffc07e03b01bff02080fc03ffc08203f017df810407e037fe04101f80de080fc06e01f8203f01b80bff810407e03b8203f01d80be080fc076037c105c81040737207902080e6e408203900cf902080e40337204101c80a7c8104072029820390148066e40f203901adc80e406a019f203901a8067c80e406a029e406a02900cdc8104072035,0xdc00d920d2e0cca0c660c020b9e0b3a0ad60aa70a780a490a1a09ec09bd098f09610933090508d608a8087a084b081d080707f107db07c507af0799073506d1066d060905a50541051204e304b404850457042903fb03cd039f03700342031402e602b8028a025c022d01fe01cf01a101720144011600e700b8008a005c002f0000))) else (if page < 5 then (if page < 4 then (0x3440e2061028f10308144023a20510248047440e2051024f10288124023a2061028812708144092011e20610288127440a204d008e881c40a204de205102680470814409a011e20610288137440a204d024d10268124023c40a204d024e10288134093c40a204f008e1028813c023c40c2051027d10278124023c40a204f024e1028813c093a205102781368813c09a011e205102781370814409e04da204f02681269e14da785069e119a703380dc05e028013c094046a703380bc050027812808c00ea703380dc050027812808c00ea703380dc05e028013c08c00ea703380dc05e027812808c00ede05f027803f3c09e047007ef027811c01f4d0a4d342834d096d342534d088d300d805c028013409404400653019806c02e014009a04a02253019805c028013409404400653019806c028013409404400653019806c02e014009a04a00653019806c02e013409404400653019806c02e014009a0440066681740a204da5840e9406a02d013809804b021002a940ca035016809804b021002b5816c09e04bb604f026812e92141a484d69212da484a692119a48447c81a40b2049,0xd160ce70cb90c8a0c5b0c2d0bfe0bd00ba20b730b440b160ae80aba0a8b0a5d0a2f0a0109d309a509770949091b08ed08be089008620834080607f007da07c4076006fc0698063405d005a205730545052f0519050304ed04d70473040f03ab034702e3027f021b01ec01d60172010e00e000b2009c00860070005a0044002e0000) else (0x6c81840b2049c20590248067c81840b2049d902c8154033b207902c8157c81640aa019d902c8154093640aa04900cf902c8154093b206102c8157081640aa019f206102c8157081640aa049d903c81640afe40b205700cd902b8124033e40b2057024e102c815c033e40c205902be102c815c093640ae05500cf902c815c0ab640ae055024e102c815c0ab570aad5c29f570a6d5c293570a0d5c26b57094d5c22357083f903b81640af840be05902bd581ac07602f01600ae0520235581ac05e02c015c0a404600b5581ac07602f01600ae05200b5581ac07602f01600ae04600b5581ac07602f015c0a404600b5f02b814c08f550a7d5429b550a4d542835509ad5425b55094d5423355088fd03a81740ab840ba05902ad500e805c02c01540a404400a5501a807402e01600aa0520225501a805c02c01540a404400a5501a807402c01540a404400a5501a807402e01540a404400a5501a807402e01600aa04400a7502a814c08b740aa053022e9815c0aa053b605702a814f440e2051008e881840a2011,0xc2b0bfc0bce0ba00b710b420b140ae50ab70a890a5a0a2c09fe09d009a109730945091708e908bb088d085f0831080307d507bf07a90793077d07670751073b0725070f06e106b3064f05eb0587052304bf0491047b0465044f04390423040d03f703e103cb039d036f030b02a7024301df017b011700e900bb008c005e002f0000)) else (if page < 6 then (0x2c610fb1840ec2157b08556c214fb08536c2149b08506c212db084a6c211db08466c2111b002000c205e02e01600a0020b0038010006102f01700b0050b0038010006102f01700b0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020e10308144043c206102e8147840c205d02cf081840be021c205f02e8167841be06102fc081fc0c205fdf03f817c03fbe07f02f813f7c0fe05f02bef817c0ae04ffe05f02b813f7c0fe05f02dff02f816c09ffc0be05b02bef81fc0c205ffe06102f807f7c0c205f027e102f813c03ffc0c205f027e102f815c03ffc0c205f02be102f815c09ffc0c205f02de102f816c09fba07d02e8137740fa05d02afd02e815403bf40ba055026ee81f40c205dfa06102e8077e81840ba04dfa06102e8157081740aa04dfa05d02d8137e81740b6055fa06102e816f081740b604dc205d02d8156b40da03d01780b805b029012ab00d803001640ac0540240063640f2059024f902c8124033b206102c8067c81840b2019,0xc0a0bf40bde0bc80bb20b9c0b860b700b5a0b440b2e0b180b020aec0a880a2409c0095c08f8089408650836080707d807aa077b074c071d06ee06bf069006620633060505d705a8057a054b051d04ef04c1049304650437040903da03ab037d034f032002f202c402960268023a020c01de01b00182011e00ba008b005d002e0000) else (0x3c81dc0ae037fe07903b80dff81e40ee057f503e81d406bea07d03a8157e81d40aa035fa0750328157c81d40aa035f503e81e40ebf40f207501afd03c81d40abf40ea07302adc42cf710b0dc42b7710abdc42ab710a7dc429b710a4dc42837109bdc426b71097dc425b71094dc422371083dc010007103701b00d00500185c01e008003881b80d80680185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b80d00500185c01e008003881b00d00500187881c40de069e206f0348147c41de071037c081fc0e206fef03f81bc09fde07103780bfbc0e206f027f1037813c05fde07f03881bff81c40de02ffe071037813ff81c40de067fe07103781ae040f2071034f481a4092029e903c81a4093e40d2049014f481c40d2029e903881a4093c40d2049014f481e40e2069f207103480a7c81c40d2049d206502480a74819c092029b38586cc0e603b01b80d0067023009ac614bb18486c611b,0xb2a0afc0ace0aa00a710a420a1409e609b80989095b092d08ff08e908d308bd08a70891087b0865084f08390823080d07f707e107cb07b5079f073b06d70673060f05ab0547051804ea04bb048c045d042e03ff03d103a203740346031802ea02bb028c025d022f020001d101a301740146011800ea00bc00a60042002c00160000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x1fc0f606f01fff03d81bc0bffc0f607701fff03d81dc0bffc0f6077037ff82040fe03fbe85e6fa171be8586fa15bbe855efa155be8536fa149be8506fa135be84a6fa111be02000fa07a03a01b00b803cbe03f010007d03d01d00d805cbe03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f00fa07a03a01b00b803cbe03f010007d03a01b00b803cfd04081f40bbfa0fb03e81ee040fe07d03dfd81fc0f603bfb03f81ec0b7f607f03d81afec0fe07b039fd81f40f603bfa07b03580efec0fe07d03dff03e81ec077fc0fa07b02dff03e81ec0d7fc0fa07b039de42e3790b0de42af790aade429b790a4de42837909bde426b79094de42237807c02000f207603a01a00b17807c02000f207603a01a00717807c02000f207603a01600717807c01e40ec07403401600717807c02000f207603401600717807c02000f20740340160071f20790348167c81a40b2039f20750348166040fe07903bfb81fc0ee057fe07702b80dfdc0f207701bfb81e40ee057,0xc250bf70bc90b9b0b6d0b3f0b100afa0ae40ace0ab80aa20a8c0a760a600a4a0a340a1e0a0809a4094008dc0878081407b0074c071d06ee06bf069006610632060305d405a605770549051b04ed04bf04a90493047d04670451043b0425040f03f903e303cd0369030502a1023d01d901750146011800ea00bb008c005e002f0000) else (0x19e0af047821f3c12208f007d7824411e00fcf057824411f5e09f048823e4411e087007e7824411e087af048823c10f9809c0480234114084006748324152089d10648244113900a804c02401120860046482a4112009c9054824411352089042802724152089042cc822410a009c904c822410b52099044821644112085004e48244112085a9048822410b32091044821724112087004e482a411208799044821c01392099044821ea4132089043c8822410e009c9048822410f52091044821f1814c096047022010e006c405202501180880428012020810308106040e2061020c04102079038c081e40e20418103c81c40c30207d03081060208103e81c6040fa071020c081f40e20618103e81e40830207d03c8186040fa079038c0410207f030c0410207f038c081fc0e20418103f81c40c30207f03e8106040fe07d030c081fc0fa0718103f81f40f37f0b8dfc2c37e07f02000fe07a03b01b80bdfe07f02f80fffc0fe06f01fff81fc0de05ffe06f02f80fff81dc0de03fff03f81ec07ffe07f03d817ff81ec0be03f,0xc610c320c030bd40ba50b760b470b180ae90a930a640a3509df09b009810952092308f408c5089608670838080907da07ab077c074d071e06ef06c006910662060c05b605860557052704f804c9049a046a043b040c03dd03ae037f034f031f02f002c1029202630234020501ef01d901750146011700e800ba008c005d002e0000)) else (if page < 10 then (0x38414209d048e0828413a091e10508274133820a104e82668413a099048f0828413e091e1050827c133820a104f82668413e099048ef02f814009f04b023803db80bc050027412808c00e5c028013209604a0220031b00a004c825812808800c6c02e014009904b0250031b00b804c825812808800c6c02e014009904b0220031b00b8050026412808800c6c826412a089d9050826412b720b704c825e8413e09904beb0278130097049021802dac0b604f025c12408600b6b82dc12e017d704b821c02fae09f04b805edc13e09700bdb827c12e087d704c825c02fae0b704c825e6412e08700beb826412e087b704c825c10fae09f04c825e7c132097043dc82d4132095d505a825402baa09d04a8056d413a09500aea82d413a0959d04a821402baa09d04a8216d413a095042da826412a015d505a826412baa09904a8216d4132095042ce826412a015d504e826412b6a09d04c825674132095042e802c01400910470230111600a0048823811808800868028012208e0460220021a00b004882381180880086802c01400910470230021a00b005002441180880086882c4142091ef06782bc11fa20cf048823eb813c090047822810c00ece057027811e08a043003b3c15e08f007d7823c10e00f,0xe7e0e4f0e200df10dc20d930d640d350d060cd70c810c2b0bd50b7f0b290ad30a7d0a2709f809c9099a096b091508bf089008610832080307d407a507760747071806e906ba068b065c062d05fe05cf05a005710542051304e404b504860457042803f903ca039b034502ef0299024301ed019701680139010a00b4005e002f0000) else (0xb905b82a4133f20c105c82df041720b7054fc82e416e0b5b905b82d4133720b705a82a7041720b705aff83dc17e0b7f907b82e416f7c0b805b82c814c09601b7b02f81700b7053025806dee0b7059829fdc17e0b7059df82dc166097f907a82e416be80bc05c02d41640a404a5e02e016a0b20520250069e80bc05c02d41640a401a7a02f016a0b20520250069e80bc05c02d414809401a7a82d4166095b905b82d4167e40ba05b02cc1440920197982ec16a0b3f305b82d41677c0b005782a814c08e0177702f81600af055029805ddc0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e0177782fc15e0abef05782ac14fd40ba05702ac14408a0157402e01600a90530290111700b005482981480880147402e01600a90530290051d00b005482981480880147402e01520a60520220051d00b805802a414c0880147402e01600a90520220051d20a904480a6c4152089014d4829c112029b905b82a414fcc0b605702a014e0a20137302d81500a7051021804dce0af053821edc15e0a7013db82a414e087af054829c04f5e0a9053821edc15e0a9053f202d01500a50510210049010708304143c00c00508278138090010708284132021e1060828413342099048808784142099048e08284132091e10508274043820a104e8087841820a104ed08274122021,0xf900f610f320f030ed40ea50e760e470e180de90d930d3d0d0e0cdf0cb00c810c2b0bd50b7f0b290ad30aa40a750a1f09f009c1096b091508bf0869081307e407b5075f070906b3065d060705b1055b050504d604a70478044903f3039d036e033f031002e102b20283022d01fd01a701780149011a00eb00bc008d005e002f0000))) else (if page < 13 then (if page < 12 then (0x1d20d906483175819c0c8063830810c046e606b033818e0c2043011b5c19e0c7023f3835c19e0c7e7064831c10fae0c9063821f3c1920c7043eb833c1920c7d906a832418bc80d406403141840840227203501980c50610210089ca0d506282173418a085022f2833418a085d5066831410bca0c90628217541920c5042e6832418a045cd064831410bca0cd06483175419a0c9062c001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700b00204001820be05e02c014004080030417c0b805802800810006082f01700b00500102020c10508106020c10588107041620a1020c041820b9020e082e4142041c105c82c40830106082fc083820bf0508107f81800bf05d02d813c03eff05f82bc07ffe0bf05b827ffc17e0b7057e082fc15e03fff06082fc15f820bf05b80fffc1820bf05bfd02f81780bb05902a80750107c8304173f00c005c82d816809801c7c82e4132039b90548264073f20b90548267e41820b901cfc8304172099f906082e4153820b90548267e41720b504cfc82e416a0a9b905a82a4133f20c105c82d7041720b504ce082e416a0a9f905c82dc073720b704c80e7e41720b704cfc82e416e0a9,0xdc50d960d400cea0cbb0c8c0c5d0c2e0bff0bd00ba10b4b0af50ac60a970a680a390a0a09db09ac097d094e091f08c80872081b07c4076d071606e606b606870657062805f905c9059a0544051504e604b704880459042a03fb03a50375031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1c20d10648247c41c20d1064e88334122051f106883340a3e20d10668247841a20cd028f0834419a091f1070834419ba20cd0648247c41a20cd064f0834419a0c9f1068833c0a3e20d10678247841a20cf048f883841a20cff1068833c193c20d106783274419e0cd048f8834419e0cde1068833c19ba20cf0668327fc1de0df067f0837c1a20cfee06f034019e0ca063013b781a00cf065031811c04eee068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013bb81bc0cf065031811c04eef06f833c11fbe0cf063813f7c19e0c7047f7837c19e0c7df067832c11fde0df067832f3c1960c7047ef833c1960c7df068833c11fde0d1067831f7c1a20cf063ef834419e0cbe106e834419bd80dc06803341940c404676034019a0ca0620230099d80dc068033419408c02676037019a0ca0620230099d80dc068033418808c0266e83341960c5d10678334197d40da067032c18408a02567833419604beb0678334197b60cf066832f841b20d1064f403601a00c90630310111d00d8068032418c0c40246c03401920c60620220091d00d006483181880880247403601920c60620220091d00d8068032418c0880247403601a00c90620220091d20d90648227641920c5024ec832418a089,0xea50e760e470e180de90dba0d8b0d5c0d2d0cfe0ccf0ca00c710c420c130be40bb50b860b570b280af90aca0a9b0a6c0a1609c0096a091408be08680839080a07db07ac077d074e071f06f006c1069206630634060505af0559050304ad0457042803f903a303740345031602e70291023b01e5018f013900e3008d005e002f0000)) else (if page < 14 then (0x70837419a09dfd070837419bc20dd06a8177841ba0d504efe83841ba0d5e106e835419bc20dd06d8337841ba0db06ac041f20e106cfc03641ac0d406402600b1f20d904c8167e41b20c904cfc83841b2059f90708364133c20d90648167841b20c904cfc83841b20c9d906a82640b3f20d906a8167e41b20d504cec8354192059d906a8324133f20d906a8327841b20d504cfc83841b20d5e106c8354193f20d906b8267641ae0c904cfc83641ae0c9e106c835c133f20e106c835f841b20d7064ec835c1aa099f906c835c1abb20d706a8327841b20d706aff83dc1be0d7e106f83641afec0de06c035c1a40c602b7b03601ae0d206302580adec0de06c035c18c09602b7b837c1ae097df06b831c12ffa0f506e8357701b00d50690310128054f406c03541a40c404a0153d01b80d50690310128054f406e03601aa0c404a0153641aa0c504afa83541a6095d906b83541a7e40d606a034c1840920297903681ac0d306102480a5e00e006883381980c802870034419c0cc06402400a1e00d106703301900900287803801a20ce06402400a1e20d10488147841a2091028f883841a2051f10708344123a20c90488147c41a20c9048f08344192051,0xde30db40d850d560d270cf80cc90c9a0c6b0c3b0be50bb60b870b580b290afa0acb0a9c0a6d0a3e0a0f09e009b109820953092408f508c6089708680839080a07db07ac077d074e071f06f006c1066b061505bf05900561053204dc0486043003da03ab037c034d02f702a1024b01f5019f0149011a00eb00bc008d005e002f0000) else (0x7883a4192069f10748324153f20f107481a7e41e20e9054fc83c41d20c9e90728324153f20e907281a7e41d20e5054fc83a41ca0c9f107483940d3e20e907282a7c41d20e5064fc83c41d20e5f9074839c193f20f1074839fd01d80e807283101480648003841bc0dc06c03401410007083781b80d80680183841bc0dc06c03401400608003841bc0dc06c02800c10007083781b80d00500182000e106f03601a00a00304001c20dc06c03401400608083841420618083841a20618083841b2061e106e82840c30107083740c3c20dd0688187841ba0d9068f0837c1420618083841be0a18083841be0d1e106f83741a30107f83841bfc00df06d035819c09e02f7f037c1b40d606702780bdfe0df067817f7c1ae0cf02fff837c1ae0cfff070837c0bffe0e106f827f841be0cf02fff83841be0cfe106f835c0bfc20df06b827ffc1c20df06bf0837c1ae0cfff070837c1b7c20df06d833f841be0db06bc041fa0e106efe03801ba0da06a03300b9fa0dd04e81777419a09d02efe837419a05dfd06e833413bba0d504e8177f41ba0d504eee835419a09de106e82740bbfa0e106e8177f41c20dd04ef0837419a05d,0xd7b0d4c0d1d0cee0cbf0c900c610c320c030bd40ba50b760b470b180ae90aba0a640a0d09b60960090908b2085b080407d407a407740745071506e606b706880658062805f905c90573051d04ee04bf049004610432040303d403a503760347031802e902ba028b025b020501d601a701780149011a00eb00bc008d005e002f0000))))) else (if page < 22 then (if page < 18 then (if page < 16 then (0x7c83dc1e60d7ff07c83dc1e7f80f807a83c81c80d403a7e03e01ea0f207202d00e9f80f807a83c81a80b403a7e03d41e40e406a02d00e9ea0e505a81d7d41ca0d503afa83941aa0b5fd07a835416bfa0f507281d7f41ea0e505afe83d41ca0d5f907a82d40ebf20f506a81d7e41ea0d505afc83d41ca075f907a839416bf20f50728357f41f20f505afe83e41ea0d5fd07c83d41cbfa0f507982d7e41ea0f305afc83d41e60d58003c41dc0ec07403401610007883b81d80e805801c3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b81d00d005801c2000f107603a01a00b00384041e20d1038f883a41a2071f107483441630107883a40e3e20ef06881c6020f107781c7c41de0e9038ff03c01de0ea07303380ddde0cf05781bffc1de0cf037ff83bc19e0afef073833c15ffe0ef07382bffc1de0e7067f783ac19e0afff07783ac15fe20ef05781bfc41de0cf037f883bc19e0afff07883bc0dffe0f107782bffc1e20ef067f883bc1ce0aff107783ac15fe20ef075833ffc1e20ef075fd03b81d80eb06502a80d50107c83c41d3e00e907303901900a80347c03c01d20e606402a00d1d20c905481a7e41d20c9034fc83a41920a9,0xdeb0dbc0d8d0d370ce10c8b0c350c060bd70ba80b790b4a0b1b0aec0abd0a8e0a5f0a300a0109d209a309740945091608e708b80861080a07b4075d070606af067f0650062105f105c205920563050d04de04af04800451042203f303c4039503660337030802d902aa027b024c021d01ee01bf0169013900e3008d005e002f0000) else (if page < 17 then (0x4041fe0e1060c041fe0f1060c041fe0f1070c041fe0f9060c041fe0f9070c041fe0f9078c041fe0fd060c041fe0fd070c041fe0fd078c041fe0fd07cc001fe0fa07b03b81bc07e8003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07eff07b837c0fffe0f706f82fffc1ee0ef03fff83ec1ee07f8083fc1be0bf8083fc1de07f8003f41f40f407603701790007e83e81e80ec06e01f2000fd07d03d01d80bc03e4001fa0fa07a037017807c8003f41f40ec06e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807c8083fc1fa0fbfc07d83c81d40da05d01ebf81f60f2075036817407aff07d83ac0f7fe0fb07981effc1f60f305dff83ec1e60dbfd07d82ec0f7fa0fb06d81eff41f60eb03dc001f20f607a03a01b00788003e41ec0f407402e00f10007c83d81e80d805c01e3e41ec0f407403601700788003e41ec0e806c02e00f10007c83d01d00d805c01e2020f907482e7e41ea0b903cfc83d41d20d98083e41ea0e9f907b83a41b30107c83dc1d3f20f707a83a6020ff07c83dff81f00f7079039816c076fe07b83c81cc0d605b01dbfc1ee0d705bff83dc1ce0d7ff07b83cc1aff20f706b81dfe41ee0d705bfc83dc1ce0d7ff07c83dc0effe0f907b82dffc1f20f706bff83e41ee0e7,0xf3b0f0b0edb0eab0e7b0e4b0e1b0deb0dbb0d8b0d5b0d040cad0c560bff0ba80b790b4a0b1b0aec0abc0a8c0a3509de0987093008d90883082c07fc07a60750072106f206c3069406650636060705b00559050204ac045503fe03ce039f03700340031102e102b20282022c01d601a701780149011a00eb00bc008d005e002f0000) else (0x3c415209103880a4023920a90488124052011f106082240e2041004f083041120610208027341820890268104013820b5044810406a009804101ff07f7f41f9fb07d7ec0f5f903c7dc0edf507a7c41e1e90347840c1df06f77c0bdd906c75c1add506a7441a1cf027734099cb025724091c7063714089c10206fc17db905c6dc16db501a6cc065af0176a4151a7013684141a10106640319700b6540299104863c11d890444001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44041fc0fc07c03c01800808083c41820818083c41c20c18083e41c20818083e41c20c18083e41e20818083e41e20c18083e41e20e18083f41c20818083f41c20c18083f41e20818083f41e20c18083f41e20e18083f41f20818083f41f20c18083f41f20e18083f41f20f1,0xa760a2d09e4099b0952090908c008a90893087d08670851083b0825080f07f907e307cd07b707a1078b0775075f07490733071d070706f106db06c506af06990683066d06570641062b061505ff05e905d305bd05a70591057b0565054f0357030002d002a002700240021001e001b001800150012000f000c00090006000300000))) else (if page < 20 then (if page < 19 then (0xf1070833c0e2061027fe838419a07d0308137e41c20cd03c818409be20e106681c40c204de907083340d2061026fe835419a07d02a8137c41c20c90388184093be0d5064817c0aa049fd06783240fa04f024f8833c19207102781278419e0c9030813c093fa0cd06481f409a049f106683240e204d024f0833419206102681275419a0c902a8134093fa0f106081f40e2041fb07883040f6071020fc83c41820790388107dc1e20c103b81c4083fa0e906081f40d2041fd07083040fa061020fd838418207b0308107e41c20c103c8184083ee0e106081dc0c2041f107083040e2061020f483841820690308107f41be0c103e817c083e20df06081c40be041e106f83040c205f020f8836418207102c8107f41aa0c103e8154083fa0cd06081f409a041f106683040e204d020ea83341820550268107841920c10308124083e20c105c81c4082039cd06082d409a04101af8830416607102080cffc1c20a903f8184053fa0e105481f40c2029e106482a40c2049014f083241320610248067c41820990388104033c20c104c8184082019f1070825c0e206100be6832412e04d024805ff419a09503e813402bfa0c104a81f4082015e106082540c204100ae6830412a04d0208057fc1fa09103f81f4023fa0f104881f40e2011f107082440e2061008f8837c12207102f8047c419a0910388134023e20c904881c4092011ef06482440de049008f0832412206102480477c19209102f81240239a0c90488134092011cb0648244096049008fe830412207d0208047a41820910348104023c20c10488184082011,0x124011f711ae1165111c10d3108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x1800430207802d80e0036d605b015806d900b602400dad8086036d405a0150069900b402400d2d0086034c005a0100069e00ae03800bb5015c0540176182b805d5c0430176002b808002ef005401c0051a80a802a00a2a0086028fc05181f3c0146070d6051815b50146054c3051d1810f0c0470c047800a30206001000476c0a301b5a028c0695c0a301754028c051ac09802b00635013005400c640260090018c304c006260086018c004c01000314609800c78024c0e1a809302a64024c0912604386013c0049810300080013c804801200218609000848010c021800900200042b812002e00878022c0e1a808b02a64022c091160438600bc004581030008000b93045c5804e4c0173005ff83f41c207f03e8187fc1ea0e103f81d40c3fa0e106781f40c204f,0x93d091b08ec08bd088e086c083d080e07ec07bd078e075f073d071b06ec06bd068e066c064a0628060605e405cf05ba05a50591056f054d052b050904e704c5049604670438041603f403c503a30381035f033d0328031402f202d002a1027f025d022e01ff01dd01bb019901840170014e012c0117010200ed00db009200490000)) else (if page < 21 then (0x2de169c43f6f0b536e8b4f6e0b4621f87813c01eb5059310eda82cada62c9da42c78876d1163e1c04e0072ca1606c915fec715eec015ac4275f8ad2213af4213af4567848124012ad4555108d682aad662a9c2009000855429f882ea9082e0a045002a9f081e9f14ae06043001a950816040420013c01a807002a7003500c0054f806601e0099f80c803e0123801900600246b03200ac048fe03f010fe0186078f803c010fc0186070f0038010f80186060e0030010f58186056d602b010f50186054d402a010f3818604ece027010f3018604ccc026010f20090043fe06001f8081f80c003e0103e01800780207803000e0040e00600180081ac0c002b01035018005402067030009c040cc0600130081900c002401030c180040,0x8d608b108990881085c0838081307fb07e307be07a60782076a0752073a071506f006d806c0069c0677065f0647062305fe05e605c205aa0592056e05560532050304d404a504760447041803f603d403b20390036e034c032a030802e602c402a20280025e023c021a01f801c9019a016b013c010d00de00af0080005100220000) else (0x3621ac7611abe5406a01535a1a7c49fad0d43ac8d3fac0d3624fd6069dd5c69b93819c04ed4068b126ea0346e9e345e9c34389374e1a274d1a1e4c06601334619dc493a30cf3a28cefa20ceba18ce79e0cc6243cf0665cec661121e7432f890f3a198739197e42061010b3219473019372f192f2818ec477940c7b930c6e23bc98639c9463511de4a31bc740ba01d63c31388df1c188c46f8e0c4b8d8c478d0c431b02d806d890c1e235c48611c4460fc4060d8d0168034c205fdc1c5fbc185f9bf85e9bf45e7bf05e5bd05d5bcc5d3bc85d1ba85bf111dd22de888ee816ec4471102880456f8b5221f,0x74a0732071a06f606d106b906a1067c0664064c0628060305eb05d305ae0596057e055a0535051d050504ed04d504b004980473044e0436041e03fa03e203ca03b2038d037503500338031302fb02d702b2028d0275025d0245022101fc01e401cc01b4019001780160014801300118010000e800d000b80093006e004900250000)))) else (if page < 26 then (if page < 24 then (if page < 23 then (0x11a02d00e803c01c009002ad80efb005f6013b601fec03f1a00d9a011006f402200d8803400b1c01e007c3021c3801e1400b02021008802400a00300121801e180167c07e01f3bf1dae7807c01e3b51d544e73903c80e5d58e82271eac743ea87419c01e0070e8472d135f42397f4039589ae6a07501ab971c644cfcb8e37cb0e2e267e58719e54715133ccc0e603371a38289978c1c0c4cbc60e0bc58e02265e2c703e287019901c8064e086ef130f04378f02377f00376ef036d896f781b77771b644b7bb8db7bb0dae25b9681b405adb86c712bedc364eda363ed8361895f6c1b176b1b0e5606b015b641acc4abb20d6bb18d67b10d5e255,0x7c90772075e074b07380724071106fc06db06bc069d067c06670652063d05e605d205be059a0582055e0539051504f004d804c0049c0477045f043a041603f103d903b4039c03770353032e030902f102cc02b4029c02780253023b0223020b01e601ce01a90191016c01480123010b00f300ce00b6009e007a0055003d00250000) else (0xe6067d6067ca043e6065d6065ce065f605f02ddf02e816e9810e5810e3810e2810fe80f403bf407a035fa04101ec101e80d7e80f4077e80ec06b0407a03bf603b015fb01d80cfd80fc077f80ec057f80ec067c4062011e2041018c10188047880c4053880a402304062029ed036de80f6c40632c03600f006002a012003368037680f7d006ed012ca00df404bb406388037d018e2025da02bac01be80aeac057d80bc0574a025ca029012ea029012df01f807ef807c01ff807c01f7c03e017fc03e017fc04201fba02100efa02100ec201d006ed816e7c03f3a01d,0x6d806c406b0069c068806740660063f061e060a05f605e205ce05ad058c056b054a0529050904e804c704a60485046504450424040303e203c103a10380036b0356034102ea02d602c202af029b028802750261024e023b02280214020101ee01d901b901a40183016301420121010100e000c000a0007f005f003f002a00150000)) else (if page < 25 then (0x2d414a085a90528216d41520a5b3051d5828e9c1474a0a3df04f825e7c12e08fdf050827e8413e08fdd05e82777413a08ddd04e8256f413a0959d04a82377414209dbd05082768413a08da104e82576817409e04e02481157609fdb04edd8276741173a0939f04ecb824f3413a08dcd04682167411a085cd04882367412208dc7053821f1c12e087a704b821f1c11e08797047821f1c112087a7044821e5c1120878f044821f1412a085a504a821714112085a50448216541120858d044821708144092045021810946087c3042d182161c10bf40da04dfa06d032f10368137e81c40dbe6073eb035d880e406a0330190084022e6043d6043e606bce043,0x7ea07c807a60784076f075a07450730070e06ec06ca06a8068606640642062005fe05dc05ba05980576052d0518050304ee04d904c404af049a047804560434041203f003ce03ac038a036803460324030202e002be029c027a02580236021401f201a90194017f016a01550134011300f200d100bc00a70050003c002800140000) else (0x7d83ac197de0eb065f3831c14fde0e7053f7839c18fee0ef073f4839c14fee0e9073f783a41cfea0e5062f6839418bd20e5062fa83a41cbda0e9072f903a81cc0e4061028bcc187e60ebe7061f9839fac1cfe60e5eb072f383974c187960c3c7061e2830ff417a09dfd05e82d6f416a09dfd06082f70417a09dc105e82d6f41760b5bb05982afc4162091f106082c704162091f105882a6c4152091c105882a7c41620afb10578247041620afb105782a7b01780b00550290119da08ded05ede8237b414b4a08dbd052f682c6c411b7a0b1b1052f682aeac11b7a0abab052d882afac15e0abbb05782af9414a085,0x76f074d072b070906e706c506a30681065f063d061b05f905d705b50593054a05350520050b04f604e104cc04b704a2048d04780463044e042c040a03e803c603a403820360033e031c02fa02d802b6029402720250022e020c01ea01a1018c01770162014d01380123010e00f900e400cf00ba00a50090007b0066004400220000))) else (if page < 28 then (if page < 27 then (0x3241840a204c8248114089f606f03601800b5050826412a06102c8158081b00d706102e016a0a205002641240910450063601ae0c205c02d41440a004c824811408800c6b830814409904b8248114084d806b82e014e0a004c821c031fe0c005f810007e037b404201d00dc04401c00c805c02400a0030012e01600a905302901320910147c83241700a004c8250110018b0038010006102e01540a002000cca015006801c00d40600290044d016807401c00d4064014ff07e83ec13c09c049022b901a80cc0628308108055026df02c015e0aa053028c13c0900177782bc14608f0274a015006801a80c005202400c8022e20fe04001fc0ec06e02f00fa000f1076038419e0b005781c2360a0030010004201e00e00622009002800c005202000c80440190007c83841b80d006082640c1c80d4066032016808403a011007803801200577f13ef6b13cf57139f2f135f1b133d1826412e03700bc001fe0c105e02c015e0a00204a015006801c00dc06a03001780a6a0146035012c08084029011004802200a004fc83c41700b005180a2000c105c02d41600a0020520190079034015c0a004f02480235819c07603701780b0057028013c08c01600750018004101f00d406002901044012004f02680bc0400118003c41d00e106682c00e10007883a01a00cd05801c2500a803400e00520260046b82f81700b705180daf00f804001fc0f207403400dc06bb80d0066832818804cfb07982cfec1e60d3f707982cfdc1e60d3fb07b83cfd41e60b3f5079834fec1ea0f3f707a83cff41da0cded0728337f41da0e5f10768337f41e20edf10768397b41d60cdfd07683afac1960ab,0x130a12b4121d118610ef108c10290fe00f4a0ee70e840e130daf0d580d020c9f0c2f0bf30b820b1e0aba0a5609e5098108eb08d308bb08a3088b0873083707d30762073306cf0686062f05be052704c3046c041503be0367031e02ad02640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x14d07802000e206c03401400610007f836019e0c004c82440c0040fe07c83a01c00d806a83081800be05c02d816a0af051026412409004501e00ec06101a00c805c018008c4019e0af048023c0a003000880300110007c83c41dc0e906c030817c0b805b02d415e0a203c00d005c0268003e41e80f306c02f01700b505201e00690007883b81d00d00384001fe0d806002e016c07c03c010006803294043c15006802100c0052026011004802200a0037c83c01c20c005c02d816a0a104802000d8050027010005c02900f006002c00cbf04001f20e106783241840be05c02d816a0af051028013209204501fc0fa07803b01c40c003a0170063081520a2049024411408988033c15e090028013808402e014808804001e009004401800ad8067832418e0c205c02d816a0a204f026412408a00c005bc01a808003881b00d005c02c01540a405002200c0029e009004001c40d805002480a40400110064001fe0e706f035c19e0be03f7e83e41ea0ea0730308145f20f507503981840b50514001fe0fa07b033c17c07ef407902e016c0b505782ac14409201a00cbdc1e40f107403901a00c205f02c015e0a203800ba000f907883601840be05c02d816a0af051028412207803880d005c0290130047e41e20e106102f81700b50578288132092048822805c018fe07b83d01b00c205f02e016c0b5057828814009904a024811407601a00c805c0188003601800be05c02d816a07803b01c00c205e028013c08002e014809802c0118003e41ea0f106c030817c0b805b02d415e0a203c01c005c026f207883981c80c205f02d815e0a805100b804de40f107783901840af0514001fe0f907503981c80d806102e016a0a203c77039817c0b605802bc1540a805100b804d4c06601b00b8055028013409200cb303980ec06e034019c09e0490135f82cc12c09404181fc0f907483601920c005c02d414009903f81f40ec07203881b00d405e027810007402e014809803c01800b00440194806401a00c20550280134092008fe07b83c81b00c205f02e016c0b5057828814009904902281100760170062000fd07b83d01e60b805a81f00690007a03bc1d60c005a81f00817e09604a82340fe03f81f40ec07103701b00bc03a01800b804802200f004801800aad03680f405e02e016c0ae05502578038010007103701b00c205e02e01600a00308003fc1f20f406c030017007802b0103601920c205c028814009904a02481140188003fc1b00c005f02e016a0a004c81e00e206902000b80520188003fc1f20e806c035c170078ee06c030817c0b805a82bc1440a004c82481140880170063b817c0af053023805d10048014007e03000f80440190007f83e41dc0d806a830817c0b805b02d415e0a204f027013209204501e006803201753018a07d03601540a004d02500320c05702780a404c016008801e500a803400c005202600880174014009104702200217008003c01b00c005c02d40f007103701b00c205002000c00532807c83c41d20c003401000600290130090023600af050026412208c04380425812a08d01fc0fa07b03600e806002e012008803c012006002be41aa0bc05c02d414809901a4a80d403a01700ac04400a8003f41e80ec070833417807cf405c02d416409401a61028813209204882281130007f83ac1bc0be057827813809204501fbc01d00e006c03381920c604802200a0048,0x26a9264525d424872409233022a5225b21d0212b202c1ede1e881dbc1cfe1c4d1bc31b5f1b091ab31a5c19d2192e182e1770166415641498140113ab13131289121811a70ff10f800e8e0e1d0db90cac0c3b0ba40b260a9c09d0096c08ae0865080106e70676061205ae056504990401039e02d2026f021801b4016b0115008a0000)) else (if page < 29 then (0xf007002000fa07103081540a004901800a4041f60b60598288124032cf06682c015e0a004882301117c0b005782a812e09104380bbc01c008003f81c40d806102e01600a004f0186a8334148094046022010a0048003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d40e807383981ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c806383100d2c20510248114084003c0c0fe06102f80e803c01c009002bc01c009004001fc0e206102e013c0720290100046cc16207301d80e406e03501a00c804602100980455e05a02700e805c01e00e004801e0060027c83701b00d5066832416a09902a7a03701b00d50668324128054fc07002400fe07d03601840b804f02100e806002201000780240110050022000f907883b019e0cd05f02d81600af055028805c0290137883b01b80d5066832411804cb083f81f809004001fc0fa076038814009e04201d00e405202201000780240110057e03c01c007f03e81c40c205c02800fc0780300107703a41cc0be05b02c015e0aa05100b80520268003e41e20ec0668324160070be05802bc1540a604380b801f9a0c905a829013208c0440216d010807402f0110078038012008803c014004f0054024010007103601400920300148098040011b882a0120071028012405202601000463406102e815407401e009002ba01b00cf066832418c0c40245801c008003e81840ae0550280082900cf06683201840b505782a414409904902301140680280138092042017008803c0120078028010004a403341900c205a82a41440990490230114068028012401e0080038012fc17c08803f81f809004001fc0fa076038814009e04201d00c004402000f004802200a0044a02200a804801a0052026010004401c008ee073034019e0cd06302f816c0b005782a014409e04e024811c08a02700b804def03f81c7e41b00d0066832418c0c205c02d41600af054828812408a04466832418a0c20510248114086f405e02e016a09904280d20607f02f813c07401e00e00480157c08d03f010007d03d01b00b805a01d007802400a96046815e0ab04f027012408a03e81b007403001200780240110054680fa05d02a80e803c0120055c425411a07e02000fe07d03a01b00b803a01800b804802200f00480157c08803f012008003f81f40e806c028013c08403a018008804001e0090044014008b882a012006802800a404c0200088022500a803400c00520260068023601a00c906302200e2069014df02c011007e038011c08003f81f40d8061028013809204201f80e806002e014808804001e0090044014006b0038010007d03081540a00490107a03541780b805a8214069920c2051024812208a044fe03e41e00e005f02e016c0b505802bc14409e04e024811c08a04001fc0fa07103601840bc05c028010807e03a01a00c805c029011008003c01200578038010007f03881b00c205c02780c0041dc0cf06102f816a0b0057829414409204500bb3c1840af051024811e08a0427c83d41de0cf06102d415e0a2ee81f40ab3407e03901b80a7e41e20ee07603641a00b003868033c1840b005102801240910450220021e80b805a825011a034f607303901b00d006303001660af04701fc0c205f0270103601a00cf06102e016a0a205002641240910450060021980c803881840b80550268124052011,0x264025a9256024fd249a240323a021a8215f20ee204a1fa51f1b1eab1e481d561c971c341b271a8319ec1988192518c2182c1788170a16a6164315d21484139e127711ec10ed10ca0fff0f9c0f460ed50e300d570cf30c0d0b000a820a1e09bb086007ef07990743056704dd044603e30380035d032202bf023501ec012e007d0000) else (0x2000ff07c83c41dc0ec07483981c80e006c03341840c005f02e016a0a20508264124091046022810007e03c01d80c20580280130092040010005b6019a0c005c02d411006102c8124080018f106c03341800be05c02d812207e03c01d80e205802801000680320148098030016008fe03801ac0c805402000fa07603601a00c205e02c015c0aa05002480c005202600b0023fc1f20f107603a01b00d006102e016a0b005101e3c41c20cd06002f81700b604881f80f0076038814008003401900a404c01800b4801f807e03901b80a7581900c003b01a00c2058028013c08001600461028812e0920450224109ac0c806001d80d005e02c014009e04000b0023fc1e20d8068030017c0b805b01e0080034017009bc00fc03f01c80dc053e00e006b032012207d02c015407e03901b80a6000cd064030017c0b805b026412207e03e01e00d005802b814008003401900c0052026cd064830816a0af051026412409104782301140888083e41b00cd06002e016c09103881840a204001a0098030016d006002c015e09104602200e20610288100021800af048823c09c040d806102e016a0af051028013209204882301140180084001fe0f906c03541840be05c02d816a0b0057828813209204502200f003401900b80310007f83e41b00d006683241840be05c02d415e0a2049022811007803881a409002e014ec034018c0c004401c40d2040014fa03b01d00e506202d40c9e00e006401f40e206102c015c0aa04902100e805202200f004802200af906c03341800b805b02800a804001a00c8031840a9051026412408a044c080aa0490228108044012005001a5010207c836019e0cd06002e016a0a003401200800300148098030011d806783341800b805a82800e206902000a4031b00c005c02d414006102c8154080018ff07803841ac0c005f02e016a0a004801e00ec06c030015409804001c80a404c02100f006002d0007083781b00cd0500183fc1f20e106683241840be05c02d415e0a2050026412408a03c018005c018b803c01d208003881b00a0030014ff83d81e00e006c03341800be05c02d814209004001f40f004e02000d006402e0148098031f20ee067830817c0b805b02d415e0a2050827413209204500d006402eb003d81e00e006f036019e0c004b02000fa0550280100052020b003e41e00e006c033c19a0c005c02d814209e04802000fa04001a00a404c01800b7703781b00cf06683241840b805a8288132096049023811404e00c67832418e0c20510248114084f907803701b00cd06002f017009904802000d805402801000680290130083c01c007d03881840aa05002480a4041f20d505c02d416409901a440204090028013c08403001100800240110050023b818e0be057821c05d0007f83f41f20e106682d413c09c049022bc012007103701b00a0049014808002200e8003e41ec0ea07303601840b805a82880f1e00a804801c40dc06c028012405202601000470407e03901b80a6c20d603b01780b0057027812402db00d706a83341840b805a8288132092045022003160088038012008003f81f40c20500278108074030011008003c0120088028011fc0fc04802000fe07d03b01c40d00500278108074030011008003c01200880280111107002000c205e02c0140041e00e004802000fe071030815409203f014808002200cf0070024010007f03881840b004f01c80a404001100678038010007f03881b00c2058028013c060020,0x278225b22528240f22f622522153210a2073201d1f861ee21e991e021ce81c441b781ae11a9819e718cd17b3174316ed16081571151b14aa13c4132d12b0117d112610340fc30e9d0db80cec0bdf0b070aa409b2093508df083a07f1076606dc065105ba057e050d04690369025d01f9014800970000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1914 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8094 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x18202525101002005412000060206140141400002010112010000000100400000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8095 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8095 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8095 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8095 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8095 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8095 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8095 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8095 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8095 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8095 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8095 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8095 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8095 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8095 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8095 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8095 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8095 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8095 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8095 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8095 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8095 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8095 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8095 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8095 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8095 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8095 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8095 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8095 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8095 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 58, refAt (1856+i.val)<8095 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1914) : refAt i<8095 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he15_22 : i<1408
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
      · by_cases he18_20 : i<1280
        · by_cases he18_19 : i<1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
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
    · by_cases he22_26 : i<1664
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases he28_29 : i<1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h

theorem seedOk (f : Nat → Bool) (h : ∀ j<8095, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1914) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8095, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1914
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x315019e81054133e09e504c882804139a09b704d4835fc0cd60985028881d540ea60deb0270835e40de60c71048d81cda130b0d7f05e4837841c9e0b73063d8329c0f02053d07298216e0a360c1e838ec267c141e0a1105068103c181e041905e482794139609a704c78264413fe0a0104e6826dc13520a0306bf819ac0dea085b019380cac081203ff05038369409e6051106f68379416de0ec903048183c067a078102ec80d8c1c4e0c1f069e811fc00e606490326838b416fe0721038e8186c1b620a0a842dc28341406066b050782844081e0c0f020c82f240682034b01a78105410b60401048d82614198e07d9068881bf410aa0829041781d741a360765039382052130b09b705068144407e20a11037a819ac133e0a0f02078303c083209cb04d38263c13fe098503f28086c105203d3018c81e04176e0be70713837b41c660d3c84c2c283c141a040f06078106407b203d7038082edc0eba02c906f641bd6141206f507334246e141a09e5050882644140209cd04db826a40eaa0deb01648281a10b70a0d0501819ac136e09cd0500826a413220d7f04cf82844081e0c0f020c82f2413ca09cb04d38263c13fe041101db81e8c1036075503a9837ac09c20d7903798215e18e20736840dc280c0cd609b704e6828041352099106bf8267c139609a704c7827fc09e60511001c82db416de0b7f003983a7416c60a0705b383794183e07fd82ec8183a0f4703b7004d834f400e600ab05bf82dbc1b1d040f850981036198e07d90202c34441b1103f58748803b4141e0bc9026d804b4025e0131009983834140a00f70508803a413de00f504db8035401a600d1006b8026401f2040f020280fd4081a07fd03d181b2c0dd206d9037581b9414060a09076d8283403e20315040d41e8e136e09a904e68280413220d85020680fd4081e0a0f05e482794142209ef042d828340f46086d042b83b5414260da506078143406820365016e80b7c1de20299014f82454140507a384d4826dc139a0a0104f782644142209e5042d8283419560c4106c280fd4081e0a0f05e48272c134e098f04ff837c40f460ecd0607836941412050d0277813dc05320e1705038197408f2049300fe8246c1c31085b86c28142c10ee07a306d241ff6141e0bc9050282844139609a704c7827fc13de09b704cf81ff40d9606e9036c81bac0dca0a0b050182824141a01f7018a8260c1037033f050980d94198e07d904368344410920711017141ff6133e0a0f04f2828141422099104f782804139a09b704d481ff4040601f700fe8077414060a0d0503835fc1d660877039481eb409e6075d06f28183c10330621032841ff6133e0a0f05e482814142209cb04d38263c13fe09ef040d81ff410ee081904368215c14260c0f01a080d2c06ca093305018002418160ec3004383a2c1d5d07fd84cf8283c179209e50508827bc140209cd04d4837c40f460c0f06ca80d3406ca03f1042d824cc140609850605828241d8607e10043820bc1d260ca703fe4302e04ce0a15814c80b8a130b0a03050782844139609a704c7827fc10560829040181f8414160a0904c1c094c1d89093384f282644140209cd04db826a41afe0da5004380b7c12330299014f824561cce0a08842dc37c4181e09cd0500827bc142209e503d182f24132209b704d4824cc130a085b0761836a41b4a0299000580f4c10c30bb100514216e1be2098504e68280413de0a1104f281e8c132209a9027d813cc0a220d9f050480a6405ca03d901288260c1b59081b84cf8283c179209e5050282844139609a704c7827fc13de0a0104e6826dc13520a0d043b837c4181e034101a580fc40f46081b0316819640cd60a0705018002410b6086103fe820bc0fc207e503ec8282407b20e290151838b40a220d568430c2844141a087704cf8283c179209ef04db8324419260ca706c68393c14120511075b821760e460758842dc21dc10560829043081f940fb207590288838a2103709cd0500827bc142209e50506821dc0f4603f10507837c4181e099f0502826dc1352085b042e824540ffa082f03f281f6407b203d7038082edc0ea6051106f041ff6100207fd040d8375c1cb1091585088283410ee099f050782f2413de09b706488324c194e0d8d0727828240a220eb703d4c1c8c0ea907a383d481e8a10bb08770415820a410c207e503ec81d740e0203d8842dc0d3c14220a0d043b837c4181e099f05e482794139609a704c78264413fe09ef050082734136e09a90501835fc1d660ecb027d813cc0a220e99048a81d940f02076f07138026c1a7a00730055838bc0f460d9f06e18282419220c9507168394c1c560c1f03f283a6c105e060f04308216c0ffa075d06718188418160c9703c641e8e10ba07a3074a42456105606090303821740f1f0e9b071b4136e1c1a00ed07488281401ee0a110074827bc01ea09b7006a8034c01a200d7004c803e4142a0d73076e8342c10ea0ee7065c819dc09b6078f037481b9414060a0d00f88074c0f8e081f83cb8281a0f1f0cb90508821d4140209cd077581ddc0ec60767050181e3c03e201d506fe8281a09b70a05033b832e4188209b704d4827341402099106c282844142a08750685837140d9606e9037581b9414160a0305068136c0f8e07c303cc81e5c0f36077b04f28281c02ba0ee50156834d40012002f02494136e142206e5050681b64141206e9050181b2c141606eb033b832e4188209a904e68280413220d85050a821d41a1609ef05e480c541db20c0f021682454091e050d026d8387c06ca034703cd81f341046081f06c3839f410d109158506810b4181e0a03018a82f2414160cb9050a821d4123208ff000483b941dda0a07048a81e5c10c6081f03e643716140a0677065c82844142a08750685827bc140209cd077581d8c0ece0ee903c7c1f1c0f1e0dc48774c2844139a0a0104f782854140a0d0b065c819dc1dd60777050181d9c0ec6087506f883104136e09a904c8836141dd20a0d021681ed41de20eef0247814341de5) (ReplayFast.packedGroup 3 0x18e30c31042bc30b41b45072580458024601220b7e82abc155c19de072504178215c0f120c7b0297813841b720c71068f8315c197a055c842bc335419ae07b30390820520e4b0cef03ee838440f12052f0270835e410ad05578415820a419ea07d103f28376c102a03cf064281ab40e4a0bc102728315c0aae05a685f8c303c17920419018a80cf406b20009074b837841c9e0e8905b982db416de0e43073442e16181e0bc9020c80c54067a041501f880d64069e0009027d813cc0a220e9706f08393c16e60bb305db82db416de0c7b06538390c16c60073071782dfc170a03b7062b81044197a0bf106528344407a5091b850782844141a040f060782f240832))
def a0 : List (Nat × Nat) := [(72,0x4840b403a00f007002400a), (506,0x1fe0f001f80e406e029), (514,0x4001fa0f4070833417807c), (518,0x4001fa0f9070833416a07c), (519,0x8003e41c20cd06002d40f8040), (621,0x7e01f80e406e029), (683,0x5f02000fe07e03e81f20f007783841be0da06c03201840be05c02d816a0af0510280138099049022810007d03c01d80dc06c03401780b803a01a00b8052018), (890,0x1f20e106c03341920c005a82640a8040), (910,0x4001fc0f006c03341800be05c02d816a09003f81e00ec060028012008003f01d00e405c0290130078030016), (914,0x2800c005a02000e804201e00e006002400a), (967,0x7703341920c7062830817c0af051024811402e), (977,0x12c03f81f40f606c02100e807203001700a404401e0090044014009), (980,0x8003fc1c20d806b8340140060), (1022,0x6c034019a0c9063022010a048), (1036,0xee06f03741a00cf066831818a04e), (1037,0x8803841b00cd06002e016c0b505082400b4050024010007403000f006002c008), (1039,0x1fe0f1077830009c040), (1067,0x3b817c0af053022410e02e), (1069,0x6102bc1520a70510248114084), (1070,0x8003fc1c20dc06c035c140060), (1072,0x9402a00d003d01800a404c008), (1162,0x1f20dc06c03341920c005a82640a8040), (1164,0x3e41b00cd064830016a09903e81840ba040), (1165,0x8003f81e00d806683241800be05c02d816a09003f81e00ec060028012408003a01700a404c018), (1177,0xb003e41dc0e006c03341920c005f02e016a08003e81840bc05002000b8030011), (1217,0xf007003200fa071030815c0aa04902100e805202200f004802200a), (1218,0x1f20f006683241840b805a82bc144099049024011408003881b00a00490148098040011), (1290,0x16007002000fa06102f01600aa050), (1474,0x1fc0f007083341900c205a82bc1440a104c824812008a03f81f40ec071037014009204201d00a404c02200f004802200a), (1528,0x7f03f01e00cd064030816a0af051026412409004501fc0fa07603881b80b4050024810807402e014809804402000f004802200a), (1541,0x16007002000fa06102f01540a0049), (1592,0x1dc0be057822410e02e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b704d48233c11ce08ad045d822fc11d208b50460822bc118a08bd046f82834013608a904cf800dc0846088304778284c181e008b0101807dc03ba08d304658280c140e0d7f037a822941c1e008f045983aec1b4a04df0270835e411c2032b024583844095204a702518235c14160345045382394115608d5060f80d3407e20415061d83af4119206090307801cc032e078102ed838b4116e08c7015e8234411e608f104678239c11b6041101dd80edc076a08ed00ca80586119a08a28047c220c142609b704f78280c0dea0e0f04e6828041352099106bf82294140e08d104658234c11de042304798026c115208d9071d8230c115a08bf0460822bc118a08bd027d813cc0a22074106f2822c411ba08c90764818240c1e08e1041081d940f02076f02ea8176c0bb208e5045b82354118e0c1f023f8229c0c92064f03d28185c0c360ce3062b82334197a0c8302a88361c0b4e04a901dd83484115608eb07394022e141e0a110506826a4136e09cd0500827bc132209e5004d800dc11060a1306078108c133e0bc904e58269c131e09ff00b08280c062a0009019e80fc4045e0ec30047806d4064e032b01ff80c9406460a0706d280d9c011602a3014981c92011703d301ec82f9c06d20373004580c0e06060c0881b3c0d2c1c4e003b0653814ac090605448047c283c14260c0f05e480c54067a041501f880d340696099f00048283413ca09cb04d38263c132209ff04f782804139a09b704d4810040c5a03670503819640eb6070101e980f6417620bb705e082f9c0fca00a306f0800fc01160c7b02418023c0ab200310251839c206cf0c0f015f839040e4a0b8b05c480f4a036b0a1104f782834135209b704e682804132209e5004d808bc1d860a0f05098303c17920a03018a80cf4082a03f101b380d8406b2034d01a58267c001209cb04d38263c13fe041101d980edc076a0bf1039282e1c17160b89001f80f3c0fca037300da8281c09060d7306bc81c84089207ab02fb819640c910d738501835cc14150d758105808d208930449060f831fc0946045b02ac8149419160c9302a64112616ce044906f7800c2036b0a0300048283c062a0bc904f282844139609a704c78264413fe09ef050082734136e09a90016833d41af201b506d1835d40a5605250404833cc10590cf585018282c04a60ee080dac008c19ea082d0297833bc0f120d99066a82d8c0f6602fd00da839aa19eb0dcf067a8128c183e044906cc82e1616c602fd06df83022045f099f050180024141e031505098303c179209cb04d38263c13fe09b7028883a241709016185078283411060a1306078108c135209b704e682804132209e5004d8267c179209cb04d38263c13fe0d7f033581bd412360da5026f813841af2032b02548129c09460a0b01a08307c0696035901af8105416ce0c35061d83b241b1e0609030980024130a025302eb8176c02fa015d00b08281c0f5607a50671830341b3e04110316808bc0eb60da983808084a1b3f03b701da81c94170e0b8b001f8083400620373017fc0bfc18110d8f84c88273413520a0104db835fc09be04a3060f82d9c07e2034d06bc8282c14260c0f04cf82f24139609a704c7827fc0f020d9905b1801cc1c5a0349015ec1004057a0e3081a4c2644139a09a90500826dc1afe04df02518307c16ce098f04d3827fc13960bc901a68267c0f020d9905b1801cc006a04e1061a8105406ce034f01a580d24181e041101d980edc076a07a305bf8389c170e003f06de800c2123709b7037a819ac139a0a0104d4826441afe0a0f04418284c181e042304f28026c133e04f3028881d04130a0419040dc0c9c06560a0706f28183c0c9205d9070941066136e051105078284c181e09a904e682804132209e5004d8267c179209cb04d38263c13fe034101a580fc4082a00ab0208810641bda055785db811de07ae021b01e941066181e0bc9015f839041a7a00730716838c20157034f01a5826a4136e09cd05008264413ca009b04cf8272c134e098f04ff80edc0f46081a804dc361418820cab0285819cc09320d7b0270811dc08e204d2801bc2834141e09e505088264413de0a0104e6826dc1352099f02ab8080c03ee01dd05018281c1afe003701958369409f604f306f2818240c1e076503c081dbc0bb20c1f023f838f40c9a0c910649818641bb60df50671400de133e0a0f00ee8281c03ee0a03050882834081e0c0f020c82f2413ca0991050082734136e09a9001b837ac1d76041501a2400de136e09cd0500826a41322099f0507807dc14060d7f00ee8281c04060a0d02078303c08320bc904f28272c134e098f04ff813cc0a220de50764818240c1e034503c0817640696034d01a7810541b320c1f05b3811fc16c600350039802ac00620e3f001b8026c1b66062d03aec1d740e3b062103274155e133e0a0f04f782844141a040f0607810641792071d018a80024067a035901b080fc41236055701938102407fe0a07032c82e141d86075503a981c840dfa0701050580f641ae70253011a8082c02e10b8585038283c17920315019e80d640696099f000482794139609a704c78264413fe0a0104e6826dc1352051106f68393c00760b7305b6839120aaf09ef048d8267c14220a0d02078283c13ca09cb04d38263c132209ff050082734136e09a905c28155c1d6a062d839380b1c1415055784f78246c141e0a1105068103c181e0bc9020c80c54067a041504cf82794139609a704c78264413fe0a0104e6826dc1352041101dd835cc0c5a065905038155c198e07d906c4c344410a9055785c2835cc0c5a0759032c8303c17920419018a80cf4082a041101db80eec07e2034b000482fc40e4a0b8105c382e2c1712003f01e7800b40fca082904178373c19e204a3060f8155c1b4a071b86188368a0aaf055703d981c6c19be081486b9c303c17920419018a80cf4082a041101db80eec170a03f103aa81d4c0dfe06f3037e81c0417e2055706d281c94171203cf03f2820bc1aaf0dcf0251831c4183d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f3028881d0c1236040f06078261410360a0f04f782844081e0c0f03a5826dc0dea041f05e48279413220a0104e6826a41b2a0419020a802ac198e07d9068882154082208290417839f41a3602b303b281dbc0aba0a070671832440f4a0e14801bc236411e20a0f071d82f2411c609e5045c8230c140a0a1104d38263c132209ff04f782804139a) (ReplayFast.packedGroup 1 0x157066b02708137c09460c1f061d83b240dea034906c78023e1106040e8045c19ac136e09cd0500826a413220d7f05078267c03fa041f04f28284413de))))
def a1 : List (Nat × Nat) := [(27,0x7f03c01b00c005f02e016c07f03c01d80c004c02000fc07403901a00c805c0290130078030016), (69,0x3f81e00e106c03341920c005f02e016c0a104801fc0f0076030810007403901a00c805c0290130078030016), (71,0x7e83e41c20cd06002d40f8040), (77,0x3841b00cd06102e016c0b505782881320920488228030016), (85,0xb883f81f20e9070836019a0c906103001700b50510280132092048022811008003f81d80e206e02f014008003f01d00e405c0290130078030016), (176,0x8003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea074039c1cc0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c8063831004a), (279,0xfe07e03e41e00e106683201800b805b02d414209004001fc0ec05002000e805c0290130078030016), (383,0x43c0e406a0330190084022), (385,0x4840e406a0330190084022), (571,0xbe03f010007d03d01b00aa03c), (683,0xbe03f010007d03d01b00aa00d), (790,0x1c20df06001fc0be040), (909,0x3b817c0af047022410e02e), (910,0xde06e834019e0cd063031411c04e), (942,0x8003841bc0d8068033c19a0c606282380c004e), (1474,0x16607301d80e406e03501a00c804f024810804c022009002800c004), (1658,0x6b032018007603401780aa050027810002c008), (1707,0x1fc0f707a03b81b00c205f02e016c0b50578288140099049022811207601a00c805c018), (1721,0x2ac14806b032018007603a81a00bc055028010002c008), (1722,0x2ac0d603b01d40bc05802b815408a016), (1732,0x4001fa0fa07a037019a0bc), (1748,0x2a80e106e835019a05802a8148088014)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa03018a83bc404320a07032e8124c0012022f019580cfc06b203650191805c405b602af03888282c0c460e8d00ad82822045f0e9b02a28146c06c50219820f80acc064e0323019f402ae13ca099104e6826a4140209b704f782844141e0d8501468058c142607d90663838d4183e047105b3813dc09de050d004d832ac1882041f05e48272c134e098f04ff819bc092600ab05da80864140e0de5071c83b2406c6032b019f80d3406ca0d990051808bc16c60009003980aaa06c705450291838f204330a11050981f64198e0a0f020f82f2413ca0991050082734136e09a9015980c9c06c6033f01b280c8c043202de81b1c0c641c46082d06f2817cc1d3605f50151c205419be07b28055c2644139a09a90500826dc13de0a11050981f64198e0e35060f82d9c141e041f05e482794139609a704c7827fc0156034b01a680d9405460a070117837941c720ec906cc82d8c006a0073001880aac00120349805180c96176600408155c269c131e0609030781d940ede081d02ea828241c9609ef016f80b6c055e02bb0702835f41b0d02a385078107c1c2e0e81010cc1c44043209148146c32ac1882067b00fe83b4a02c70a0f0607826dc09de050d04d48273414020991004d83614083e0bc901468280c0cde091900b18385c1da1028d85078303c083e0bc904c882804139a09b704d480c541de20e7f019e8282406ca0e8d016e80816055e0a0a80b1c283c181e041f05e482644140209cd04db826a401560365048c8385c05be02db050380abc05760ef106f28282c0c9e064903048183c1d1a061903d581dbc0bb20a0906718307c0ffe04c10755402ae141e0bc904c882804139a09b704d480cf406820e23019383794140d008b8507800dc083e0bc9050282844139609a704c78264413fe09ef050082734136e09a904cf807f4011600ab050180c5400120325076183ae405560a13066381f641c6a0c1f05b380a34067e035901b281054040a017100b9801e402b2015705b1839bc02c5028d84f282644140209cd04db826a4064e032b05038369408fe071a80b1c344405c60411038880a3410960b7f01e080f0c02c50205850980814054502ab875c8267c14060009050780c5403fa041f05e48272c134e098f04c8827fc140209cd04db826a4181e0e7f04c180cf400f20a0b01a580d3406b2036506bc805c402e60c0b00ac80aac16fe007305b182d9c16d60c1f001f8116c1c49032584cf8280c00120a0f018a807f4083e0bc904f282844132209ef050082734136e09a9004380c9414260205050380a8c067e033d019582ed417760ead0742800e40a260a0900548135c094e0dfb0051814bc09c502a385038267c14060009050780c5403fa041f05e482794139609a704c78264413fe09ef0500827341352034b01ac80d941c9a0de7001d82dcc17760b6d05b78390c1cd202ab015140c96133e0a0300048283c062a01fd020f82f2413ca09cb04d38263c132209ff04f782804139a09a90607839fc067a0de10727828240696035901b280fc416e60b6d063d83a2c00760d8d05038120c1c860cc70710402ae141e099f00fe8107c179209e504c8827bc140209cd04db826a41afe00ab076183ae41b4a04df0270835e40656049d02518282c183e02af025d830ec04060a13066381f640646033f018a80c641d760d808191c344406ca04150171810440e220301842580b4e106e02bd841c8315a04070c0f014c836ba015709b704e6828041352099106bf8283c133e01fd020f82f2413ca09cb04d38263c13fe09ef00438080c01560a1301028281c057a031504c280cfc1776034b06f340af6140e065704e6828041352099106bf8283c133e01fd020f82f2413ca09cb04d38263c13fe02bd05dd8379c0696033f018c8388c0c0e05f1071b40af6140e065704e6828041352099106bf8283c133e01fd020f82f2413ca09cb04d38263c13fe034101a580d941bce0b6f015180aac055e0b7f0505801cc0bde0d3d0764818240f020e268151c27bc198e0a0f04cf807f405be02dd0388808641d45022f85038195c14260d1104f7828440fb20cc70500827341052082f0424821440eca076f06db81c44102a0ce3016f817bc0e660db50105c33fc0ca1020585098344413de07d906638283c133e01fd020f82f24139a09a9073681c4410960e7d074f8282404320e8305dd83a02040709e504c8827bc140209cd04db826a4064e032b00cac281c1d5a051306358135c18da0ea68055c283c181e099f0043807f4083e0bc904f28272c134e098f04c8827fc13de0a0104e6826dc1352034101a580d3c06ca0415005583a2c0072003b050382db416de0ea9026b8138c094e04a305048307c05320b67016f80aac1cd100ab84cf82794139609a704c7827fc1a7a07a3003981044056602ab05038379c16de0b7e8045c00dc140a0a1104f78022c032a00ab0047c023c142500ab84f782844140a0ec3075c8267c14060009050780c5403fa041f05e482794139609a704c78264413fe0a0104e6826dc13520c0f014c80cf40696034d01ac80d8c06ca03f100b9805c402b6015900ab802ac064e032b020480ffc140e0da501728196400f20203044181d2407a603d9069282edc04160617030d800fc05160b6b07344080e032e0cc703ec834440dfa08550311839f4036b0c9b02ae4065e07a603d905d881f940146052f0414402ae062a000900fe82f24083e0c0f019e80d6402e6041501b28065c055602d3005582fc2032f02e50208801e4076603b701da82dfc02c70073018082d8c02c60c0880cac280c141e099f00fe8107c179209b703a581444045e0751066381f641a2208490607802ae12620e4e8045c283c133e01fd020f82f2413ca0a1104d38264413de0a0104e6826dc13520d7f033581bd401160eb906d28137c09c20d7901958128c14160c1f015782d9c18760ec9019f80d2c069a03610119808d4040a00ab030480024125e015d07138028c1b32007905d9839a4007d00ab84db82734140209a904c8835fc0155) (ReplayFast.packedGroup 3 0x46b09a900048260c1dca0a1305038331c0fb20e35060f811fc02c6023501ac80d8406ca00aa811ac2f24067a033f05da80cac01460209828d8368a02c70187012180bb401570171011a8022e041202e2801bc283c179209e5050282844132209ef050082734136e09a9001b8107c01160d850620832ac0136028d0055835ec1d860eb9073d8369409be04e1050580cac094602af060f8080c1cf20a1306448322c19060c8503ec815740aa60cdb03d9402ae140a09e50507826dc135209cd0500826441b0a028d04f78026c19560c41020f82f241422050d0277813dc02c60a13066381f641a220e35060f811c40156))
def a2 : List (Nat × Nat) := [(27,0x3f81e00d806002f81700b603f81e00ec04c02000fc07403901a00c805c0290130078030016), (69,0x2c00e004001840bc05802a814c0a0045), (71,0x3e41c20cd06002d40f8040), (85,0x2c01560a403801ac0c804001d80d006102f01600ae055028012402c008), (177,0x9483801ac0c804001d80d006102f01600ae055028012402c008), (202,0x1f20ee070036019a0c9061030017c0b805b02d415e0a20508264124090045013808003401900b8040018), (203,0xbe04a02000fc07c83601700b504482000fa07a03c01b00d005c01800a404c008), (218,0x3d01780b805a82c811a034), (257,0x78038010007d03881b80c205e02c01540a0030), (258,0x1ac0c003f81840be040), (260,0x3b817c0af054823810e02e), (261,0x7d83b81d60de068033c18c04e), (268,0xfe07e83d01e00e006682f013c09c04902280fe07c03b01c40d006102c014009e030), (279,0x1dc0d0067833417c0b605802bc14409e04e024811c08a043813805c026), (282,0x3e41e00e006b03201840c005f02e016a0af051026411408003f81d80e206803081780b005702a814009204202000e806802e014809804401e00b004802200a), (326,0xcd06002bc12208803881840a2040), (337,0x1fc0f707803bc1cc0d606702d80ec06e), (350,0x7e83ec1b409e04e024811407b), (361,0x3f41f609e04e024811407b), (384,0x3f41e80ec06e02f013c09c04902280f807b), (402,0x880140060025010004401c008), (420,0x94044015006802800c0052026010004401c008)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe8f016e400d61406031505e4819dc188209a904e68280413220d85050682794195a0d0b0004823fc1dca0079050381e7408f20e7b03e68368c09de04f703b1808bc0a490031850881b64141206e5037581ba40d9609e506568342c13de007305038196c0f3a0e0b04f28281c0f3a065b03748280c133e000903728283403e60bc703658282c055e06d9050481bac195a0d0b04e58269c131e099104ff827bc140209cd04d48107c062a0163003c81f341cc2077904118364c19160d9905d9838d4183e0b67023f82d8c006a0031001f8060c048202e70055401e6141a041f050580abc1406088100438284c05e602fb01b280fbc05320c0f06b980d1c07fe02ee8039c280c133e00090506807cc178e0a0b0157832b41a160a1104e58269c131e09ff05008273419ea015d03bd80c540616030d0119808fc04820249012680bec1b36017900ac82d8c00e602fd004381f0c0f96065b03cc81e4c0f2a07a100e08376c1062081506068302403220b7f05b7801e40071008785068109411020c0b05094008e13ca0cad050282844132209ef050082734136e09a90043836141882067706e8828340146002300ed8074c09260a03023881ddc02d30c1f00afc17640c0d00a3833b83104135209cd0500826441b0a09e506568342c142209ef050381e7408f20e7b00cb8124c1b4605470277813dc0f160c83011781f2418ae08ff030b8149419f6064c8011c26dc135209cd0500827bc13220a1104f283744141a0a05033b83b7c18820d8506568342c01460a03001183b3c0926050d0277811c4183e0b65063f8128c087e04e302f08178c09a60a0900198284c08360e1f01b2801d402be019700b2c1e2c0f91015f83c981e541b8e0ddb00adc1ffc02af082f03c5820b200eb0bc9019380c5402bd0033866381f641c69002384f7826dc135209cd0500826441b0a0a1104f283744141a0a03077880acc0cee0edf06568342c139609a704c7827fc02ca000900b4837340f16088103e48284c0f3a079303ca81e841bb6082d001981434004602dd077280bcc1d1a07ff00b8828241b8e015b00ab83b1a00670a0d0620826dc135209cd0500826441b0a09ef06bd83b0c09320a0b0605800cc02ba0041817b806ea0047030d018580024178e02b306c28143409ee02dd017380bac0826041101d980ed406ce0c0905b780a7417ce0075017e801040952002306c38138c16c60d1f05b28375c1cf20c1e80b4c280c001209b704d482734140209ef04c88284413ca0dd1050680594178e02b3019380c541dca0d7b02868374c05ba088101b28284c02bf0c0f01a34028e140a06770620826dc135209cd0500826441b0a09e50656827bc01460ed702494028e136e09ef050882814135209cd05008264413ca0dd105068342c0cee0777011a8220414260919021280acc18820d8506568272c134e098f04ff82f1c02be07c903ce81e4c0f2a07a106ed820b4032a08fd000483bc405c602ed017b80c240826041101d980edc076a0169005183664173a0b9b07298307c16ce0b8480b4c05a40616030d00e083024120e030500c9406560cee0cad03048181c0bae05d906ea8307c1a3e0471061e8153419120c8b02ae4057e0cee091103db818240f1e06068043c2794195a0d0b0508826dc133e02ab05068021c0cf201fd00f98076c14060a0703bb8027e0f3a07c88043c26dc133e02ab050682794195a0d0b05088264413de0a0104e6826a4013e016500af8281c0cb6079d004383b0c032e078b044081f24032a0a1280cbc37dc0469019586078280c062a0a0d014c826dc135209cd0500827bc132209e5050381e7414220cad04cf8021c1b4a0eb9076f80024178e0195020481004055e02bb01a38282c0696035901f8805cc07a605f905db837e40c910195860780c5405320c0b017680d9407de041301a380ffc060e078b00cb4021e010e0ead0289831ac18da0da302a381924187a0c8b0642833ec183e0ddb071a4057e133e09b701558283402ca0a03000482f1c13ca0a1104e58269c131e099104ff827bc140209cd04d480acc032a0dcd043a81e2c11020dfb05098282405320267060580b9c05e603ef020980d8c010e0079018380edc16fe007301b3805cc02e2015f075f40d9e0616030d016640c1e082207a106d280bbc0fca0d57041640bbe07b20bb901ea40b36076603b701da83542032b099f000482f1c13ca0a1104f782804139a031500ca8284c0fb20881041481ed41bed01958193828340566099f04e58269c131e09ff060780d1c06960365060583a2c010e0ec280b2c2794142209ef050082734112e041f01668372c1b9a0829050381e741bed009f84db8267c05560a0d04f2832b41a160a1104e58269c131e099104ff827bc140209cd04d481ddc0cda0d7f0775808d41bf604250440828241426029900ca81f240f3a079503d08281c0566009f004383ae41af204df027080b8c141604a3017d8307c04660c3b00ae81822013f02b305e380b7c05ce02ef01848104c082203b301da80d8c013e0009069e81e8c0c1202fd06098302402ca030681b1c398c06470bbb001c4065611020a0d0212826dc139a0a0104d4826441afe099f04f2827bc0f6e0da5004380654133e0a0d04db826a4139a0a0104c8835fc13ca0da500438284c139609a704c7827fc05660e5d049940aae1a1609e50508827bc140209cd0449819c4046a077b03bb81de40ec6076706fb8280c1b92079d000481f44140e082f00eb81ffc1a3e0a0b074f80b0c19ea0a08811ac32b4105207cd03e881f741b8d0037807683a4409b6012f04f2804b40262013307068281401ee0a1104c8803a413de0a0104e6803d4136e09a9006a8034c01a200d7004c803e4141e0bc901fa800dc0d9606e9036c81bac0dca0a0305048283403e20315011a8267c1b0a0c41065583b6c14260cc703ec838d4183e0d910238813bc09ee0493010c8090e0cba0a06811ac283c141a041f050180c5403e20a0b015782794139609a704c78264413fe09ef0500827340469) (ReplayFast.packedGroup 2 0x6770620826a4139a0a0104c8836140dca0a0d03658282c055e06d9050481ba4140606eb04f2832b41a160035070581e740f420a0700ae801cc1a6a0009023d8124a00e70a0d050580abc14060cf500ae81dec046607c3017d8021a006b06770620826a4139a0a0104c883614141a0a0b01578280c13ca0cad020f800d40926048f023c81434140e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9a904db827341402099105088281409b601330098804bc025a09e5001b8342c195a0023037481b9414060a0d0018836140cee003501468074c1c16007383ce8281a006b) (ReplayFast.packedGroup 0 0x11c035c01a200d3006a838341d22))))
def a3 : List (Nat × Nat) := [(17,0x17007802000fc07203701a00a404c018), (25,0x3f41f20b805a826410a034), (32,0xb083380dc05e028013c08c00e), (57,0x1e20ef06002bc09c040), (58,0x17004001fc0fa071028013c092029), (79,0x7883b01d00d006782c015e070), (171,0x3e41ec0f40788360170078), (173,0x7c83d01e60f106c035c170078), (175,0x7403601a00cd064822010a048), (178,0x8083e41e20ee0760340160070), (180,0x7403601a00cd0648308144092045022010c048), (289,0x1a20cd060024409c040), (358,0x3f81f40f6066032010807402200f007002400a), (375,0x5f01f808003e81e80e805c), (401,0x8802400da0500180080022008)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d984c482634149908d784e982754158d08d584e882754150508d380fb82f2411a20de1019e82edc0ec908d185dc82eec119f013b0466c051c007108cb86478322c11930d130463c346c10a108c586478322c1a460d1904284230e0efa067d03e6423060d0e0498845fc224c0cc60df2806fc329c074603a5006f8050c0a3a0bc5029b422f6194e0c9b063e822ee1b220c1e845cc1e74116f066703e4419860f3a066103e4422d61a1207990437c21bc0f9508b3833881f32116304830457c1eb41b4501b38142810dc061e017381a3806cc02e5017182c9835ea02a701530000c000402e108ad825f8107a0f67053704f0418ce19ee063303d941c46194e07108455c229c027e014f01ab802ee017608a985d380d02114f0ba30452c2ee40176035181a880d02114705310618814e209270cab023c8124a112f088f06a482d1417ee0bfd059582ce41a8e0b368447c2ccc16820b43059b82ce417ea0b2a8429c00a405660e87001d4213e01fe010f04fa831ec13c1083d85118275c133209b100898043c137e09e1041dc3b040a61083985118275c133209b104f0814c40a72083786188208e18460c1e8410c3424111607c2840ec31141ca5081b8374835fc102f0609001083a920f63079f03d882904066209ea8230c113c08c20c1e840ac288c13ae099904d882784195e0ec10400c16540a6107e583f280de413e9002182ec8195c0c0d001785b180084002d07ff84f08113c0a6107fb837e81f461a22084c8210c360c10ce0ce301a5c20ec107a0c568054c07740052032d001d802a4069600a101aac2ed40685033f821080c9c070a0125019f8038606aa00e083dbc2f3403aa0315005081ed6030e017282fec30cc0bf907ab8298814cc18fa051f828f8307a013b0bb3004e800e20f4b0d4104f0414560ba2051502e74185e0c2e06f383798189a004b002507284013e009e0d7083d1c0ca40126034503cac0d340149078f842983284109d078b868681d820f1301d9004080cfc0ecb0357009d413b6170604ec83b1c2e641ab90751864e8325c0a77053b0679814c209f70b81027d813aa0e97031b018e8278c0b670c7b02c7814c2097304e1025c8139a09930b8302d98132409d90749803481d0e019a00c0827ac13d409fe0d6483a0c278c145e099b04ed826cc0a6605310388831f413da0c1f009081c960a3e09fc8388c14cc0a62051b0147c31f4183d019f81478063e031e019e8382c10dc0e03030f019e41bee050a0263051b40e761796039d01d281bde007206f585db804ea0de30cb3063d816440a7b0779029e4133618f60caf02c4814ea09970c7b03c0816440a69005380298132c00aa04cd04fd41bae0f0206bd82c8814c20d770a3f0359c1d6c0e3207548236c183c08da06108354c2804195e050a834cc334419960a2302fc81aec0d5206a681c1c0dfc070606b28341c331c195e0589033dc21cc0ba5067985e5808040ca3013b0326c0bc405b5064b860782f3c0c9303cf0323c0f7400710635835d81b1c0ff50631833f81a04007104678233800140c1505238500832bc0a45062f814f81bec1455062986678332c054202a5030dc34941435046584d181194090d05f9851181aec0bef0cd1066581a94144505f582178109c085a0a33027b828aa0bcb0cd106658288c0d7206a482edc00140026048682ebc01ec010209a30343828aa0b97049704d14050602820bab009e416ae191e0c8d02d3c333c19960629050d41546143606f70382837041445052f819780cb40a8e09e88295c22140ba5052781ba8288c19a20ccb01b680de414660525835e81a920a470a0102c4832fc09ad03bd85ef80ef407a50513814780aa6055202e28288c025c0a3a09e88286c19e403ca0a1a803ec09f400fa006a8284c2804196e088b02844142e1402088f0284c330c08dd04f78500832bc0b2e089902e5413ce19660597044a8172a09df027d0040801aa09c70ccf06668191c143d04db844e8174a09af05d105004133e0126032d06958131e069a0342825dc338419ba087b04498205a096f07550515412a60d060893048681d52094f0ccf06668193c143d04a386678332c16e60b71050d8122e1a1606288243c365c1345046f82e6828020893054504f441106189200530220802ac136a09bb060f4110600ae0c4906a28130c098e0a27060f410f6146e04c704de4109618de002f80178121208470cf902934107e16ce0440820dc0e640762033c820cc0294082b039f01ca4104e0b160d388208c2f94053200c10106c08940419040986408179c094a043e81fac142c07b30cb903438123a0783043d044d828e207770a3b01ba80ed6182a03ce81d9c221406e70cc302e440da617820be102e440d9e01f60be105e482e6406e20311006080d8e06a6033c8186c2014100604d28185c201410ea08308184c304403ce02db017880bd40276030785db8066a060b02af0194836ba05fb0cbf02b040bde008a04b704f940bae1976053e8099c04cc0b5609f8815dc050c140502ab808280904053b039f01c840906020a0d68811fc32dc135e099704d2836140a1202358333838220467017b0117c0e9c072502078538829ec150a0a8b054882a5c153e0aa9055a82adc15560ab305508314415320a6b0549829d4151a01bb8543829f202ab015502f2828f2032f05cd04e64059e06da016706628271a032b0c7706398342419920ca480c9c0a140323031b01c84059e18f20c7301b580db406de09d704e3812c40ab5016385b9811ba02bb042d07234056619aa0cd903c4404c6040e06988097c0a5c1c0100f98619830b40c8d00f780f982dc41b7600f580c1800e201d307d904284035e16ce0631031a8110201ab0c97064a818940c5e06228069c2d9c0be604c1022040346195205ad02e7402ae099e005704e04028e0ab2055f03e88154a01330503039481bfc0ebd00878400801e60eca082a801bc05c402ce01768015c192c0ca2002b061b8121a006b06f10018c1be418ad0023807b8026401f200f50076803a40045) (ReplayFast.packedGroup 5 0x5a582d28174213af0c1104eac2dc4177909c7844a832dc0b91056384e3831e418e6055f02b18156a13a300fb0080826da138709c3063a831cc19620d6e8022c03f4008a0d6684e5c16340b2e09c7069f82716018a09c684e0c0f5c13b909bf807f8044c135209b482d7c27140b5e09bc82afc31e418e6055f04e3426f6138a0c77063a8358213770d5f02a6416c618ee0c7504e2816c41ac109b784e1832cc1a7509b381eb826c607c6013e84d7c050c135b03a501cb4134609a200550584426a6138e0cc5063c831cc093a09a782bb8157a040f0b8106298081c16ea0b7d049882c5c150e0b1d054682c3415260aff054c82bc415420ae3055582b5c156a0acd05604081e16360b11058182bd415ce0ad9056782b0c17020c5304c38081c16ee0ac1058b82b34163a09a5856b82c3413470ae3057f82bc2133f099f05584266613320adc84c7c263c15d5098d84c682be2112f089705834223e111e0b1481e2c0f141651099b84cd82b4a11b30a6f046c4238614f208e08428c21441641099d84ce82afa133f0abd04cec2b1415a2099b856d8266615d2098f857b82636160a089785898223e163e0851859380f16111e03c5060182fe417fe0b4506a482142078b088f04c680f1417ee0b448447c225c19b20cd504478263c16920b2b05a882fe4106b0d4b05aa40f16112e098d05aa82d141a960bfd05a882d2410a103c3841a80f1407860b1705a282c84131a0b2684cbc0c4406260532809ec02040226013c8438c21c40e5205718432815c410d5084d84388213410ce0703038f4265602260991813a80e5a0fa7086d0074415d60aea0c7b02aec1f4c0a9f054f02ae41fb60fda0e1c84c7c223c166e0b4906a382d4416720d4b05ff82d52131b0b33044b82cf416aa098b85a58352c16a10097804b81474133909898681820d40e310987849882a1c151a0a93054c82a8415560ab9055d82ab415660aa306288315415360a6b053b82a5414ea0a8f04c2c2a241501085185a082ccc166e0b4305958334c16710719842581c6410a10983866c8335416720b2b0499c2d0c166909318538829f414fe0a75053b8312c14d5053581e280f0c1aa105338299832440a69092f80ec80c9c12370d5b01a0424660baa091583368181a094b04df0270812941aed04f18278812f6097a04e08488c16640dd306e90415424360d8a085c8483c075c000a0d36847fc166411fb087902e9423ce16ca0c8906468129411e305dd021f423be190e0c8d024b811ae08d604908476c33bc19e208688475c2f8c085608e981b580f3a03370b7100f18066a11cf005706378134a11cb066b037ec1bf40ea5072d85e3800240636025f015540a260722023d81cc808f40511071f838f81cb418ad08e382cc8143e0a1e04de829fc2e840a7d08d5846f82354158d08e185368236614ca0a5f052e82954149e08d904708296a112f0cdb066f8335c112d08e184c38262c149908df84e78274c150508dd84d5826b414b508db84c9826541499))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x59104ef4262e0faa0d0d064082fec17d60bed05f4828b41102076703e581f0c116a078b045c81e840d0e06770346828d40bce0aed051482bec0566029700d2c0704038e01a380d282eec0345098384da8301c18020bfb060282cbc13060b4504e482cd416560cd3066b82ce416aa098b059f42726136a0c07060082cf416860b3905a58336c106b083505a8426d6180e0c0506a482d24168a0b51066f820d20adb0b5f05b08292414960a4505238305c148504d5836182172019709b5063c831d4183a0c4d0625827241a52056d04ec8015409a900b581a98033c019603410053802d4007509db80218273604d6006880cac32dc032907d9863c831cc0ac307d902b04272e0b3609ca82e8c2734032e) (ReplayFast.packedGroup 2 0x26d617d201a30115806c4136a09dd83b081dc40ede077304ef8285c02ee000f000a82766137209c9824d810fa136b07d5066483204188605df06158179c142e0afb0026809c404ce09b9051481c0c09f5004d850b82fbc17d60be9010a805ec0426004d018a827c40ab2))))
def a4 : List (Nat × Nat) := [(0,0x14806401a00b00500248110022005), (11,0x2200900420140088030012005002400c004), (16,0x74036019e0cd064822010a048), (17,0x1f80e406e029), (18,0x16808403a0178088038012008803c014004), (21,0x7703781a00cf06502b813c090045013805e011), (23,0x6702b813c08f045021809e02f), (24,0x7083741b40d505d027812408a), (26,0x3841ba0d505d027812408a), (27,0xa403200d00570280124088008), (34,0x9a02d012a07402080d4064019), (38,0x5502900f907a03501900bc05202500e205c02c01540a0043), (39,0x16808403a01b808803801900b8048014004), (41,0x4f825c032017), (60,0x8003e41ec0e706c0324170078), (62,0x11804c018409203800c8058022008), (67,0x8003fc1f20e706c0324170078), (75,0x1520a704800dc04e010), (76,0x10007f83841b00d0067833418209d), (78,0x11004801a40a00300148094040011), (81,0x7c82f01740b805b02d41480a204a0248068032), (84,0xf005402400e206802780e006002f0148080022008), (85,0x13009704380dc030017), (90,0x9a83c015009004001c40d805001c00c005e0290120080022008), (93,0xb804b81e00ae04001c40dc05001f00c005e026), (101,0x17c0b80518274130036), (104,0x4001fe0c105e02e015e040), (105,0x35c1920a604c8238110087), (106,0x37c1b80cf066831016204c), (107,0x37c1a20cf0530258110087), (111,0xbc83a01800b605782a414808804001d808203e01e00e006e016), (112,0xb882d80ec03e01c00dc064016), (116,0x8003f41f40f907602f016a07c), (122,0xa482400a00300100044018008), (123,0x320120068030815409a0490180080022008), (124,0x3b81bc0cf065022410e04e), (151,0xcc06401c40c20550268124052011), (152,0x7903581a80d306102480ae055), (153,0x1900c105f81fc09003f), (158,0x14006002000f206102080f8060019), (160,0x50018008002080f8070020), (169,0x14806401a00b00500268124022005), (170,0x1f00c504281e0092045), (172,0x1e00eb0748320150068), (174,0x16007001f40e206102b81540a0020), (177,0x19809c0480234114084), (179,0xa304e81f40f2075), (184,0x7c83601ae0c205a82881400990490244114018), (185,0x2e014806402000e206c03401600a004f02480c001e008), (199,0x14c06601b00b805b028013c09a00c), (200,0x17807c02000f207402c0124070029), (201,0x17807c02000f207402480e0052019), (202,0x1fa0f1060828c13a08c), (203,0x40017c0bc058028c140040), (205,0xa603300d805c0268124088011), (207,0x14c06601b00c205b028013c09a00c), (209,0x53019805c0280134094044), (210,0x33819806e02f01700a004f026812808c044), (217,0x2e014806401e40e206c028013c092041018006401e008), (221,0x1748b52223), (259,0x6ee2c9890c44609d), (262,0x9a83500e805c02c0154088014), (279,0xa483e010007903b01a00b0038), (281,0x7c032010007903b01a00b00500248118088038), (282,0x3c419e0c205802881400920488228110010), (286,0x2f015807c036010007903a01a00c005902a0120070018), (287,0xf106783201840c10510264090010), (288,0x9402a00f206801a80c0052008), (324,0x1780ac03e01b008003c81d00d006002a0120070018), (327,0x3081520a50510248114086), (334,0x9483e010007903a01a00b0038), (340,0x16007002000c205c02d81600a004f), (341,0x3e015008003c81d00d005801a80c0052008), (349,0x140064030010004801f00f0070030), (373,0x3a81660ae055828811402a), (379,0x1aa0c804a8120032015), (382,0x3d01820b805a82c8148094), (386,0xf007002000fe07103601840b805802b814006002f), (387,0xa603300d805c028013408803d), (388,0x1c00cc06002000e206102e016009a04402080e0060020), (389,0x7f83e41e80f107402e016e078), (390,0x7f83e41ee09e04b824810c016), (415,0x1e00b603f81c40d0057028013c08203801b80c8060016), (421,0x3fc1f60f304f027012408a), (424,0x9783c010007103701b00a0030), (426,0xb803c00e206e0340140060025), (433,0x9a83c010007103601a00a0030), (435,0x7802d010007903881b00aa05002080d4052014), (436,0x4001820b8058028007a035), (441,0x4001fa0c105c02c0140040), (449,0x6f03601ae0d206301e40ee037), (462,0x2f20c004802000a004101c0080022008), (473,0x3f41f20c105c02c0140040), (474,0xbe03f010007d03a017009a03c), (477,0x2f80fc06402000b80550268120078035), (478,0xbe03f010007d03601ac0b803b), (480,0x2020f90640204090041), (481,0x1b6c1fa0fb06d01fc0f6072), (482,0xdde261), (492,0x3c41c20a00488230110010), (506,0x3c41c20990488230110010), (516,0x3941aa099046022010a004), (520,0x6a02d00fa07403081600aa04401c00d4048014), (521,0x4001820b50580280132040), (522,0x9483e00f207603a01a00b0038), (524,0x7c02a00f207603a01a00b003801800a404c024), (525,0x7c03c010007903b01d00e206c0340140070030), (527,0x18c0a604b0238110087), (528,0x4001fe0f607303901bc0c205f02bc14409e04e024811407e), (529,0x3bc16c0ae054029c144026), (530,0x6702b812e08f045021809e02f), (542,0x19009702b0120030017), (544,0x97045021006e017), (548,0x3b81860be058029811c02e), (560,0x3241840a90510248114089), (562,0x3401920c3054828011c010), (563,0xe806c032418c0c40548064022009), (565,0x6482c01400910470230112010), (566,0x3601a00c90630310152048), (567,0x4001860be05e02c0140040), (579,0x1a00c30500238110010), (581,0x3c41a00cd065031011804c), (585,0x34019e0af0488230110010), (593,0xf1068030c02200d), (594,0x6c035c1aa0c205c02881400990490228110018), (595,0xde068030c11c04e), (596,0x1f20f107083781b00c90500244092011), (603,0x4001bc0d8068030c140060), (604,0x36016a0a004c8258110018), (605,0x4041ee0f1070830c16c076), (606,0x6c035c1700a004f8264110018), (611,0x9483c00e206e03601a00a0030), (612,0x3fc1bc0b7050027c11c087), (613,0x3e41920b50548298110028), (614,0x1820b50548298110028), (615,0xf005401c40d8068028013c07003701800bc052008), (616,0x25605b825c032017), (618,0x8003fc1f20e106e035c140060), (619,0x30c17c0bc05c02c0140040), (621,0x7883841820be05e02e01600a0), (625,0xee06f030c11c04e), (630,0x1bc0be050027c12c08e), (631,0x11804c018409204101c006402c008), (632,0x6c035c1820b804f8264110018), (633,0x3e41e20c105f02a4140040), (634,0x7f83f41f60e1050824812208a), (635,0x3e41c20c305f02a4140040), (637,0x3841b80bc04e826412808c), (644,0x1fa0f106182f8140040), (645,0x3f41c20c305f02c0140040), (646,0xf1068830c0a2049), (647,0x7083601820b804c8250110018), (648,0xc3054829c06e027), (649,0x16007002000c205b02c014009e04d), (650,0x3841820be05e02e0160040), (655,0x6102dc1520a70510248114084), (657,0x1860be05a82a4140040), (658,0x7c83d01ae0d50690310128054), (659,0x1ae0c304a01f40ea035), (661,0x7e83e41820be05e02e01600a0), (663,0x6182f81600aa04701c40de04f), (665,0x1d00b80548298110028), (666,0xfb03f81ec0e4066032010807402200f007002400a), (669,0x39c1700b00548290110028), (670,0x7c83c41700b00548298148088), (671,0x1d40ba05702ac14408a), (679,0x7a03cc1780b805b82d4148034), (680,0x2980fd07083741980c3036014009200c), (686,0x7e83cc1780b805b82d4148034), (687,0xbc05c028c128034), (688,0x7e83e41780b805a82c8148094), (689,0xf905e028c128034), (694,0xa7c043), (696,0x4001fe0fa077037816e07e), (698,0x3f41e60bc05b82d4152034), (722,0x8083e41820be05e02c0140040), (723,0xec068030c11804c), (725,0x68030c15604c), (727,0x3041600a304f024007e02e), (728,0x3fc16e0b0051827812002e), (729,0x3a016a0b00548264110028), (741,0x30c1600a00470230110010), (744,0x3e417c0bc058028c140040), (747,0x1e20d10618104042019), (749,0x3401860a00470124032009), (754,0x1e80e106b830c128054), (762,0x30c17c0a905002040fa071), (763,0xf406c030c128054), (764,0x1e80d7064830c128054), (766,0x35819c0c80638308112046), (779,0x7603841b60d0067833411804c), (781,0x1b80d0065031018604c), (788,0xd006181f40ba055), (791,0xdd06a830c0fa05d), (792,0x11007083441920300100044018008), (793,0x3f81e00ef075034418e06e), (794,0x7e03d41e40e406c835c192074), (803,0xbe82400a00300100044018008), (804,0x1f809004001f40e806c02e01400780300100044018008), (805,0xfc04802000fa07403881700a003c0100044018008), (806,0xa0838010006102e01600a0020), (808,0x70030010006102e01600a004101e00e0060020), (816,0x7883b01d00cf06482c015e070), (828,0x70034418008003081700b004101e00e0040011), (829,0x7f83f41820be05e02e01600a0), (833,0x3fc1fa0c105f02d41520a0), (844,0x1fa0d7064830c128054), (852,0x3f41c20c305f02a4140040), (857,0x3f41c20de06c0340140060), (861,0x7e83781b00d406802800c0054), (862,0x7c83a016a0b00548290110028), (884,0x8003e41ec0e806482e0132078), (885,0x7c832416a0b00548290110028), (888,0x1f20f105a82a414c088), (889,0x7603841b60d0066832811804c), (890,0xa0030010004101c00c004000d), (891,0xa0044018009004001400820380180080022008), (893,0xd606401e40b2019), (894,0x8003f41c20d80680334140060), (896,0x17007802000f20710360140092030), (898,0x17007801e40e206c0280124082030), (904,0x1d00c205c02bc1520a20490228110028), (908,0x3f41f40f4076038417807c), (911,0x3fc1c20df05d027012408a), (914,0x1e00a9053821c0e0036), (918,0x1f00a804001e40e805702480d4052011), (928,0xf007402e0160088038010407e028), (929,0x8c82d00e803c01c00d4048014), (932,0x5a02600e805801e00e006a0240100064028008), (933,0xf005a82c013208803c81c00d2049), (936,0x1da0e705c02a4110028), (945,0x9402a00d003501800a4032008), (946,0xb8830010004101e00e0060020), (964,0xf006002000e206e034018409e04101e00e0060019), (965,0x3f41e80e80728310148064), (967,0x2000fd07d03d01b807c), (970,0xb882a00d003801800a404c024), (977,0xf005402000fe07103601a007003701800bc052024), (978,0x2500d405401a00a803801b80d406002f), (981,0x3a01840b805b82c01520a20490228110028), (984,0xef06a033c0de054), (985,0x7403501600a605202200a8028), (986,0x9483200d0058028012408c008), (987,0x6402a00e2058027812408c04101c00a4048008), (1000,0x4001fa0fa06e033417807c), (1001,0x7f83f41f40f907602f016a07c), (1004,0x3f41f20bc05c02d4146094), (1010,0x1f20f506a01f40ea054), (1014,0x3f41aa0bc05c02d410a034), (1021,0x4001fa0fa070833417807c), (1023,0xe806a03241700b0052021c0a8028), (1024,0x7403041600a90520264110028), (1034,0x3a01a80c105202640a8028), (1035,0x7403601a00cf06683241840a20490228110048), (1037,0x7c83a01a00cf06683241840a204c8248114048), (1038,0x3341920b50520264110085), (1040,0x3f41e20e80680304160070), (1041,0x3081440950490228112086), (1050,0x1d0c1e4072), (1051,0x30814e0a204a8248114089), (1052,0x7403501700b005202540a8028), (1053,0x3a01840b805802a41480a204c8248114028), (1054,0xe806a02e01600a403c8150082039), (1062,0xff07e83e81ec0ec07082f81780ba04902280fc07c), (1063,0x1a80a503c8150082039), (1064,0xdb625b), (1065,0xe004802000fe06102c014009e0300178080022008), (1079,0x7f83f41e20ee07603a0160070), (1080,0x7f83f41f40ee070833c16e07e), (1095,0xd8e257), (1099,0xd66255), (1105,0x3a01700b0054829010e028), (1106,0x7802b8100071037014007c03d01800bc054026), (1107,0x3c015c08003881b80a003e01e80c005e026), (1108,0xb803c0100071037014006002b), (1109,0xf006002b8100071037014008203e01800bc04c020), (1110,0x31816e0a604c8238110087), (1111,0x3fc19e0be057829811c02e), (1112,0x3fc19e0be057829805c00f), (1113,0x8003c41dc0ec074038419a0b0), (1114,0x3fc1fa0f107402c015e070), (1115,0x7883b81d80e806782c0122070), (1116,0x7883b01d00cf05802bc122070), (1117,0x6102c015e0a205002641240910460228108010), (1118,0x30815e0a905282881400990490244114010), (1119,0x3e41e20ee074038419e070), (1120,0x7883841600a00488238118088), (1121,0x8003c41dc0ec07083241600a9), (1122,0x2000fd07982cc15607c), (1123,0x8003f41ee0f407983b017807c), (1124,0x4001fa0f707983b017807c), (1125,0x2000fd07b83cc15607c), (1126,0xa082400a00300100044018008), (1127,0x60024010005002080f00700300100044018008), (1128,0x30012008003681400820380180080022008), (1129,0xf0060024010007103401240820380148080022008), (1130,0x484222), (1131,0x4840a3), (1132,0xb4821d), (1133,0x414043), (1134,0x424043), (1135,0x444043), (1136,0xb7021f), (1137,0x7c83841b00c104c8250110018), (1138,0x8003f41c20d80668324140060), (1139,0x6b02d812e09204782180ae037), (1140,0x17c07e02000fa07903601700aa03c), (1141,0xbe03f00fa07903601700aa041), (1142,0x4001fe0fa074839c17c07e), (1143,0x1920ab050024411c010), (1144,0x6a8324148094046022010a004), (1145,0x1aa0c90558264110085), (1150,0x7f83e41820be05e02e01600a0), (1151,0x7f83e41820be05e02c0140099), (1155,0x14806401e40d00570278124032011), (1158,0x8003fc1c20dc06b8280132060), (1160,0x8003e41ec0e80648304132078), (1162,0x7883a01b00cd0648310110048), (1164,0x7883a01b00d50668324110048), (1165,0x7f03c010007f03b01c40dc06c02f014007c030), (1175,0x7f03c010007f03b01c40d806102f013c07c030), (1176,0x2de164c03c01c), (1177,0x3971c0c4ce265), (1217,0xe06043), (1218,0x2ea16a444621f), (1219,0xc9859311180e803c01c), (1220,0x3f41e80eb07082f00f807b), (1221,0x12a09381fa0f907282c015e09104281c009a043), (1222,0xd3e24f), (1223,0xd1624d), (1224,0x17807c02000f207603a0154070019), (1226,0x17807c02000f207603a0154082019), (1227,0x2e01520a604401e40e2069), (1228,0xcee249), (1229,0xcc6243), (1230,0xc7623b), (1231,0xc4e237), (1233,0xd88689), (1234,0xdb0675), (1235,0x5e02dc16a0b20520264128034), (1236,0xb70518274132034), (1238,0xa083e010007903b01d00b0038), (1239,0x7c030010007903b01d00b004101f00f0070030), (1240,0xbe830010004101f00f0060020), (1241,0x7e030010007d03d01d00d804101f00f0060020), (1242,0x12a03f41f20f407603941980a404e823010a07103201700a004d0250118086004), (1243,0xf907882e0146028), (1245,0xef05f02c015e0aa053028c09c02e), (1246,0x17c0b0051827812002e), (1247,0x16e0a304e81e4082039), (1248,0xbe03f014608003d01d00d803c), (1249,0xb80518264122028), (1250,0x9a02d014607401e00e0064024), (1251,0x3e41e20c105e02e0140040), (1252,0x62029013a099046022010a004), (1253,0x9a03e41820b905181d0078032), (1254,0x11804c01840aa0380100064028008), (1256,0x1f20f10518104072035), (1258,0x9601b009a03c01800a8048011), (1259,0x9601c409a03c01800a8048011), (1260,0xc40520274118088042810c030004), (1261,0x11804c01840aa03801a8080032008), (1262,0xa403e41e80ec072831014809d04602140c80500230110086004)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3b05a382d3c16ae0d4d058082bfc15e60af1057182b5c15960ac3055c82ab4154a0c4b053b82a8c15360a95054782a2415020a7305348298c14b20b5f00f782d6400fe0787051681dd40fd207e7067381fac19da0a9d04fa810fc013e0aed00e780724017d009f83348027a0f0f01eb00e6807b408a609a10249828720eeb0d0d05fd8156c142e01e100e48077c143a0a2904448356208a701eb00f0802fe13420457050b401fe158e0c0705aa83014168a0c5305be82c5c11aa0b7505c08313416f20a5b062782dec149a056d05288295c14c20a67049882a1c151a0a93054c82a8415560ab5056082b2415aa0ae1057782bf416160b19059182cb416760b4705a782d5c1a9a0c4b053b82bfc15e20ae3056b82b2c15860ab9055682a8c15360a95054782a2415020a7305348298c14b20af3058082fec1a960b5105a582cfc16620b2b046b8314419920d0d06408310c194a053f00f782d6407460cd305a982abc154a0b5f003f8114c072a00bf05ee82d340eea04ad02f3810fc0ec20457022a80c4c0f0d077581b883434158e077502ef8178c142e088d013781502111b0cc9044641dd606e20c8106218334c158e0bfb05af81d84062609ed022b81dd4087e09df0257812ac1316010504fec2e6413f702250060427b618860ac705af8235c189e0c4d03c38212c1bd2022904c5810fa08a70c81062182b1c17de0beb05af82fa40fd207e7067381fac19da0a9d04fa810fc08a60457022c826e4142e0043013a808440a3b022900bc402fe19920c8105fd8156c142e026f005f80e5406e2051d03c58178c0a82088d838a827820a830bef05f682fa40346022b010a4147606e20a1701378343419920bef05f481dac0eda09df042580e9c0452051d038a808520a3b0bef05f480dc4020a021501c880a84111a0848805fc2fec0ab60d0d06648320418860b5f05c0812b40e1605e7005f813ac0ec2043f027e81dac0eda045904ff8277c178a021c803fc2b1c189a0b79052d8312c16ea0a77046a82bfc15e20ae3056b82b2c15860ab9055682a8c15360a95054782a2415020a7305348298c189e0b7b0526815b414a20a5905c08295c14c20a67049882a1c151a0a93054c82a8415560ab5056082b2415aa0ae1057982bbc160208d70628833241a1a0c810621832940a7e01ef01d1827b400fd03a3851081f9c0e16012d82f380cd200ff0c4d05bc8296c18960b75053b82354155a0aa3054d82a54151e0a890540829cc14d20a63062782dec149a0ac702b68294414b20a5305c08295c14c20a67049882a1c151a0a93054c82a84155e0aa5046b804b40fce007e8096c33241a1a0c81062183294025a039584f8812ac017d012d85fd828b40ab60a170137834341902037101ca8277c0ed608b503c5828d4184e05370298814640a3a0541008582a9c0f9600bd01be82234025a03970071c0e8c01c5039581b88285c04de0a2d05e3804140012031b042580874074e076b01c880e54116a038981c4828d210ab018701204156e1902076902aac177c0f1500bf86268314413e2055b02ac815540aa600bf0553401fe19020c43056382fbc16be0be903f48339c0fd60ced054e82f7413ea043f003f827e413720043042a427e608ba045b022f8285c13be031b05e380876048201870425401fe18860229003f826e408ba045b050b8212c020f031b04ef401fe0456021d011282dc419920bed05f482e040086010700038030417520bb5001c8069c00fe07150275427d617ba0ac7046b8313c189a049b02578308c131609b901128041c1ace09f50060427b6189a0b79052d8312c16ea0a77046a82bfc15e20ae3056b82b2c15860ab9055682a8c15360a95054782a2415020a7305348298c189e0b7b052682b1c0ada0a51052c8294c16e208d70628833241a1a0c810621832940a7e0ba105c08295c14c20a67049882a1c151a0a93054c82a8415560ab5056082b2415aa0ae1057782c04154a0bfb05f682fa418220bcf01e58210c0ec207e903f381fac153a0afb05ee827b4034e0715014b828a413de049b02578308c131609b901128088c020e0d6704eb827d6017a0b9904fb8277c0e2209f38294814da13df0c4305f782d7c17d20b81021f813ac09f6050704dc8010c04ea0007010880874007109ed85e78310c158e0b5f046b8313c189a022b00d8806b413ae0b9904ef8262c087e0461050b80c3c1095098b85f782fa4093604af04dc8215604ea02108425c2fac17d20a170423c09bc02f50843860882fac17da0be902ef8178c0bce0a1700d082bec061e026f021cc06c402f503cb85e78304416e20d0d066482fb417d20c510629833a419ce0313042a80cd4079607bb021c80cf406b601a701508212c108e0a3501e3c0f1c10850855818982f3c18220b7105f682fa40e06070f0385828a403420afb021a80d6c067a076b03b48277c025e0a1681e5c304419920bed05f48212410aa0bdf021380f2c066a02a101b58069c0d3703e701ed40cd617de0c4d062982884095a06a3035081a6c0d2d01ef86868332419020bfb05f682fa40faa0335052982dc403de098b060882f3c13d6076104ee81d9c0ee6035900d880cf4034e088701e681c54109109eb83ea83434199205e302f3826d415f60715014b80a84145209e9844182122131707d506868332419020bfb06288314c145a088103b381f2c116a078b03e181e74146a05df02f181a4c0e060849042a80ee4108501ef8686807ac03de0a2d044081d9c0f85033586218262c066a01eb00e6807b403c20a1d050b8115c09250335860881f541a1a0cc9064082fec13c609b503878178c0ec209dd03b881d9c0ee6035904ef82f240686033d044380cd410920a350217827fc0b5a09e5827e8173213c70c1103ea8343419920c8105fd81c5413c2076104ee81dc40ece077301ac8277c1792033d044380f34109109e1862182e04185605e7027582bec09fe029705144277619020c4305fd82fac16be0be904ee426d60faa0d0d06408310c17f60beb05af82fb41369) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x761018b80f2c1462088304248277418220bed05f480d640362033d01e68069a0eeb0ac7050b807bc16e20cc906408334c11ae0ddd03f481f9c0fd60b59054e827bc061e098b01148212a0cd30bbf05f582fa4196e0cb90659819c40cda09ff05298277c14520a17004182dc400120267001c8187e0306017880f7c343418860bed06278314c1432070f02f1802fe0c4a0623030f8187200ff08d706278314419920ac705fd8314c16fa0b17046a82dd417020c4d05bc8296c16f60a4d02b68294414ae0a610533824c4150e0a8d054982a6415420aab055a82b0415920ad5057082bbc15fa0b0b058c82c8c180a0b45060382d541a960b5105a582cfc16620b2b06868320418860ca5029f80e8c165a) (ReplayFast.packedGroup 0 0x1e6c1a3c0eea))))
def a5 : List (Nat × Nat) := [(63,0x362099c4840fd07903a81840b004e821409a03b), (79,0x7883b01d00cf05802bc0e0051), (95,0x3b01d40dc06d03341880c2046022809804a), (113,0xbc82d80ec03e01c00dc064026), (131,0xa803c81a4092043), (150,0x1e80f207283701aa0c204e82140a8043), (247,0x7e83a81ca0c204e8214098043), (270,0x32015007903401540a004301a80c0052008), (410,0xf407903701880c204e82140a8043), (452,0xfe04081e40ee043), (458,0x8d81e80f205e029014409d042810c076034), (465,0x7e83c81ca0c204e82140a8043), (483,0x7f03ec1e40ea06d02e80fe03b), (485,0x12a03f41e40ea074839418409d04281e40e2050026810c076011), (486,0x13c095048423407e83c81e00ec07503941b80d106703201880c205e029013a09004281c40c8055028013409204301d80c002200c), (540,0xa683200d0058028012408c044), (553,0x112085038814409a043), (654,0xaa83200b00500248118088008), (672,0xd406601d00b805802a814009a043), (682,0x7e83d01d00e5064829010a064), (685,0x3f41e80f1072832410a064), (783,0x8883200b00500248118088008), (820,0x210078834419a0b102a814009a043), (845,0xa682000fa07a03a01b00b803c), (963,0x2bc118085038814409a043), (1057,0x4a80e506282140f2071028013408600c), (1059,0x14806401e40d0055028012408c044), (1061,0x52019007903401540a0043), (1066,0xa482a00f206801a80c0052008), (1221,0x15406a027412a08503c81d00aa043), (1242,0x12a03f41f20e5066027410a07102e014009a043), (1262,0x2900f907a03b01ca0c404e82140a0043), (1264,0x9501ca0dc06282f013a091042817409a043), (1265,0x12a03f41f20e504e824410a07102e814009a043), (1266,0x80030417c0bc0580274122040), (1268,0x7e83e41e80ec070837017807c), (1269,0x9501fa0f9072831413a085038814009a043), (1271,0x3841b80d406202f014809d04a024010a07903a01540a004301a80c002200c), (1273,0x7402e416e0b00548290110028), (1276,0x9904482140f2055028010c06a011), (1277,0xaa82d00e803c01c00d4048014), (1278,0xaa82d00e803c01c00d4052014)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ff05ed8277c19920c4305c080c8416b2043504da81fa40fce07eb054e82e64177a014d0111834cc131600850275426d613be0d0d06648320417f6039502ad81d84142e076d010ec00240439043585b88277c19020bed05f48177c0bc60ced050b80684072a031b000480d0e035602408190c343419920c8105fd82fb40faa088103b380e541092078b05cc83674052f01ad05de40746158e0bfb062982df4162e08d505ba82e04189a0b79052d8313c16f60a4d02b68294414ae0a610533824c4150e0a8d054982a6415420aab055a82b0415920ad5057082bbc15fa0b0b058c82c8c180a0b45060382d541a960b5105a582cfc16620b2b00f7801fc07460d0d066482cb416760b4705a782d5c1a9a0b53058082bfc15e60c4b053b82bc415c60ad7056582b0c15720aad055182a6c152a0a8f054482a0414e60a6905318296415da04350246807440bc60ced01a1827840542029705298212414520b7104418222416b2084305a640746158e0bfb062982df4162e08d505ba82e04189a0b79052d8313c16f60a4d02b68294414ae0a610533824c4150e0a8d054982a6415420aab055a82b0415920ad5057082bbc15fa0b0b058c82c8c180a0b45060382d541a960b5105a582cfc16620b2b00f7801fc15fe0af305768123418960a77057882b8c15ae0acb056182ae4155a0aa3054d82a54151e0a890540829cc14d20a63052c82c04165a0b3b05a382d4c169e0b5706a6810d417da061d01d18343419920c43055282fa403a2062b01a180a84052e0a2904da82d341822032100d082dc413420cb50658813fc13c609ff04ef813ac16b204370257812ac06ce0a9c8190c2efc064109b585df82b1c03de0d0d06648320419a608d505ba82e04189a0b79052d8313c16f60a4d02b68294414ae0a610533824c4150e0a8d054982a64154a0c4b053b82a8c15360a95054782a2415020a7305348298c14b208d7065b832e41966088904ff8294c13be084905ed82dc41bba07e903f381fac16b20a9d0087827bc173207758257827ec1315048d80e68073c145a0cb904d040d0e086a0cc9062182fb417d20b8100d180d0c03520cb70656832e413fe09e70529834c400f6008504dc8126c09d5043585f682fa40e06070f038a828a4039601a301a1806a4196e0cad065c827fc13ce0a5301e6c020c1a6101d1857f8235416ea0b81062682de414b60c4f05bd82934158e056d05288295c14c20a67049882a1c151a0a93054c82a8415560ab5056082b2415aa0ae1057982bb417f60c5305be82c5c15de0afd058582c6416460c0505a28301c16aa0d4b05a882d2c167e0b310595807bc00fe03a3059682cec168e0b4f05ab8353416a60b010625829dc15e20ae3056b82b2c15860ab9055682a8c15360a95054782a2415020a7305348298c14b201d1038781c54086901d1857f8235416ea0b81062682de414b60c4f05bd82934158e056d05288295c14c20a67049882a1c151a0a93054c82a8415560ab5056082b2415aa0ae1057982bb417f60c5305be82c5c15de0afd058582c6416460c0505a28301c16aa0d4b05a882d2c167e0b310595807bc03a2007f05df80e8c19020b2d059d82d1c169e0b5706a682d4c16020af1057182b5c15960ac3055c82ab4154a0c4b053b82a8c15360a95054782a2415020a7305348298c14b20bed05f480f34086a0297051481dd4169a0c1102468294c16e201a10190c0d6c036203210446c34340faa09dc8246c304419920c4305c0832d4091a09e304ff813ac16b204af0255832c4086e0a9d01b38277a0f7b0beb05f682fa416e2002900d08071c0379077580e882efc19a60ac705fd8235c195a0cb9065981ef40cfa09e705298277c0f160a17001482dc400120ddd001f82d640306031b0425410d6158e01ef00e882efc17da0be900d180d6c045601b100d4810d4145203430656832e41966067d04f38294c13be0a17001482dc40012003e81a1c2fb417d201a301ad82efc169a0c1104da80c8616b20343018880c8413be0341065381a3e065a09e681a1c2efc067a0343021b80cb413fe0ca904f3410d6177e0ac700f78343419020bfb034781d8413ba07bd05ac82d34086a03130334c3044067903cd857f8235416ea0b81062682de414b60c4f05bd82934158e056d05288295c14c20a67049882a1c151a0a93054c82a8415560ab5056082b2415aa0ae1057982bb417f60c5305be82c5c15de0afd058582c6416460c0505a28301c16aa0d4b05a882d2c167e0b310595807bc03a2007f05df80e8c19920c43059682cec168e0b530625829dc15e20ae3056b82b2c15860ab9055682a8c15360a95054782a2415020a7305348298c14b20bef05f4819a4169a0c1101e6832d41962048d0337819cc13fe09df02758285c1452043b018a812bc095a0267014b8378a079b0ac705fd8314c16fa0b17046a82dd417020c4d05bc8296c189e0b7b0526815b414a20a5705308299c12620a87054682a4c15320aa1055582ad415820ac9056a82b8415de0afd058582c6416460c0505a28301c16aa0d4b05a882d2c167e0b310595807bc165a0b3b05a382d4c18960a77057f82bc415c60ad7056582b0c15720aad055182a6c152a0a8f054482a0414e60a690531829640746007f057982bb403a2066905a6830441a1a0c8105a782d5c1a9a0b0105f682fa414a60b7101e6819ac1452029700d3808ac0362068f03b08277407960b588347c334c158e0bef05f48235c1bba07e703f582d6404d2021481e6c2b1c17f60c5305be82c5c11aa0b7505c08313416f20a5b062782dec149a056d05288295c14c20a67049882a1c151a0a93054c82a8415560ab5056082b2415aa0ae1057782bf416160b19059183014168a0c0705aa8352c16a20b4b059f82cc4165601ef0625829dc15fe0af1057182b5c15960ac3055c82ab415460a9b054a82a3c15120a810539829a414c60a59052982dc4165a0b3b05a382d4c169a0af305768074400fe0bbf01d18343419920c8105a782d5c1a9a0b01055280f34142d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10f010e81fa40fce07eb067682a741732032103ba810fc13f209b90021809d400f607488190c310c16be0003000582762043b09df06648320417f6039502ad8285c0636021c8111c277c13fe0cc9064082fec17da0be903ea81d9c072a078b02f18088c0e06071505148068c010601af06994088e110207d506868332404460c1504244088e16e2) (ReplayFast.packedGroup 0 0x21d85cf8088c16b2))))
def a6 : List (Nat × Nat) := [(232,0x1b104ce24207e83c81d40ce061027410a03b), (270,0x9e046c23407e83c81e20e506002a01480a204e823010a055028013408604101f00f007603001780a4022004), (331,0x5340d803c01800a804800c), (400,0x62029013a08502180a4022009), (417,0xa682a00f206801a80c0052008), (486,0x8802400c204f026810405e011), (538,0x236079039418a0bc054028813a08503c81b00a004d02180ec060011), (582,0xb1028813c09a043), (820,0xb803c0100071034014009a030), (839,0xae03881bc09e043), (954,0xd405a027412a08503c81d00aa04301e00e006a024), (990,0x19c0cc03701b00a004f026810c05e011), (1094,0x14807e83e41ca0c404e82140a0043)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8105d682ecc16e20143009d8268417a205010062812ac09d507738215828b41a0e0bdf062182fb417d20c5f03b882b7c182a02a701e780f7c07c603e700ce8068c175a0bb305b880874028609a1051a804741972068d04f38123c0f320455022c81f2413be076d005041dc61a0e0c8105fd82fbc17d20709037f81c4c0bc60afb051481d8404d2076d038ac0854029b03ab01c84022608560bdf06408310c11aa0b7505c08313416f20a5b062782dec149a0ac702b68294414ae0a610533824c4150e0a8d054982a6415420aab055a82b0415920ad5057082bbc16020bef05af82fa419da036f004483194087e014d05d78305414320709037f81c4c15f60a29013480854044e03e9017782f540286013d0087826e408b609de80a6c0dbc08560bdf056382fbc17d2014d050c81c240dfe0713057d828a4079e026901d14053618860c81056382d7c19da0c65021f80dbc08560bdf05f782fa411ae0c4f062680a9c079e03e301f080fa407ce014d04f881fbc15f602150137809d4142e0d7f04dc4053618860c8105af833b418ca043f05f782fa401fe014d03f782bec041e02150021810de04de09b9022e8285a029b0bed05f481fdc0e12019d05d682ecc02860bd100624022606de0ced021582b1c145a0d0705ef8310c11aa0b7505c08313416f20a5b062782dec149a056d05288295c14c20a67049882a1c151a0a93054c82a8415560ab5056082b2415aa0ae1057782c0415fe0af1057182b5c15960ac3055c82ab4154a014d0514810dc153a07f7007f812b409d60089021d83054053603cf01f180f840282013b05e8814b6175200c4821dc2fb4189e0c53050c818940c46065b030e410de06de042b05ef8310c17de0be905c0812ac0fde04eb057d8022405320269010a8089c07d203cf017782ebc17aa013e80a6c0dbc19da0ce7021582b1c145a0d0705ef83204188608d505ba82e04189a0b79052d8313c16f60a4d02b68294414ae0a610533824c4150e0a8d054982a6415420aab055a82b0415920ad5057082bbc16020c4b053b82bfc15e20ae3056b82b2c15860ab9055682a8c15360a95054782a2415020a7305348298c14b20bef05f480744182a014d04f8812ac0fde04fb057d826e40542027501e5c0f3c074703e9010a40536158e0c43051680744182a042b046b8313c189a0c51007f80534194a053f0190828d4043a0bcb05e28268413be0687027f80d3e1bd2048e8190c1e6410f607ca810ec2f7c023e03b900a1807be07c603d680e8c28640313067103114053601fe042b05ef8310c177e0cad065c832cc13ce0a5304ef82e7c023a032105cc8050c0296014d005080c6c142e067d00428188c14310085860a8275200ff0ac705fd8314c16fa0b17046a82dd417020c4d05bc8296c189e0b7b0526815b414a20a5705308299c12620a87054682a4c15320aa1055582ad415820ac9056a82b8415de0afd058582c6416460c0505a28301c16aa0d4b05a882d2c167e0b3105958320418860b2d059d82d1c169e0b5706a68334c15fe0af1057182b5c15960ac3055c82abc18960a77055682a8c15360a95054782a2415020a7305348298c14b208d7066480e8c03de007f00e880d3c17ba0189010e828b4196e0cb90659827fc14a609df007d807a403c60b9905148285c0e0605df02ad80c841bba07e903f381fac16b207750275813ec010a09b901b8c010c0447027503a44087617ba0bbf06868332419020c4305af807ac03da01e100f38114c0f0e09a1050b828a413ce0cb50658813fc092a05df038182e7c13fe09df023e810fc01f6011d05cc812bc0956021d00a18053c02a200b9006080ca40fd6037501b8828d41092086d0518408761a1a04370448810bc146207d504244062611ae0ac7057f82bc415c60ad7056582b0c157208d505ba82e04189a0b79052d8313c16f60a4d02b68294414ae0a610533824c4150e0a8d054982a6415420aaf05fd8314c16fa0b17055582ad415820ac9056a82b8415de0afd058582c6416460c0505a28301c16aa0d4b05a882d2c167e0b31059580d3c17ba01ef003f82efc07460d0d066483204165a0b3b05a382d3c16ae0d4d05a982c04155a0aa50625829dc15460a9b054a82a3c15120a810539829a414c60a59010e82d3418220223051881f5413d6088d03b080d640312077103b98277c067a0b99044380f2c13fe043b0217828a4086b0703042440f2e177e0cb506548294c13ce0b9f04eb40d3e19920c8104f881fa4072902238563807bc18220bbf01d18343419020c43046a82dd417020c4d05bc8296c189e0b7b0526815b414a20a5705308299c12620a87054682a4c15320aa1055582ad415820ac9056a82b8415de0b010625829dc15fe0af1057182b5c15960ac3055c82ab415460a9b054a82a3c15120a810539829a414c60a5905fd82d7c11ae0bdd01b88088c13be0caf06588329c13fe0a5304f3803fc086e0b7101e5804741086014303b080d5c044e07e703828262c142e0461021f4088e17ba0ac700f783044177e03a3062682de414b60c4b05ba829dc11aa0aff057882b8c15ae0acb056182ae4155a0aa3054d82a54151e0a890540829cc14d20a63062782dec149a056d0528829640622010505cc8088c086a09ff021b80cf4069e035700a182f4c023a09d704f3832ac134104358563807bc18220bbf06648320411aa0b7505c08313416f20a5b062782dec149a056d05288295c14c20a67049882a1c151a0a93054c82a8415560ab5056082b2415aa0ae1057782c0415fe0af1057182b5c15960ac3055c82abc18960a77055682a8c15360a95054782a2415020a7305348298c14b20bfb046b832bc196a0a5301e5810d40f15022385cc804140622037105ee83044177e0c81062182d7c0fd207e7067681dd4087e052d0111827fc196a0ca905298279c16e2032105cf80904015f00af05de4088e0622043701b380cf40086035904dc811741095021d85df8320418860b5f065b832b419720cb304ff8279c14a609df05ed804740439) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd4f003f82d7419020c4306a682c0415fe0af1057282b8c15ae0acb056182ae4155e08d705ac80224072a00ff01b681dcc066a0787850c8178c08750335809680a840669012d809682882066b0c1501b6803fc08560d0705ef8320417f60bed05f480f3c07e603e70280806740bc60761019a81dd60eda076901c8809bc142d050181f080f8c1886) (ReplayFast.packedGroup 1 0x44c3014168a0c0705aa8352c16a20b4b059f82cc416560a2d068382cb416760b4705a782d5c16b6))))
def a7 : List (Nat × Nat) := [(63,0xd8826712103f41e40ea061027410a03b), (66,0x9601f409a03c01800a8048011), (68,0x3809b10d5e687311899c4840f807903a81840c005e027410a070032010c08203b), (87,0x4a40d803c01800a804800c), (150,0xf407903941b80c204e82140a8043), (166,0xaa83e010007903a01a00b0038), (196,0x7883b01c20dc066831011804c), (232,0x7883b01c20dc0620230098043), (247,0xa083f010007d03d01d00d803c), (270,0x3f018008003f81f40e806c02080ec070030), (273,0xb404c01e40e805501e00e006a0240100064028008), (400,0x7f83c41d80e807082c015e070), (423,0x3401840b005482881400920488230114010), (440,0x5a02600f207402a80f00700350120080032008), (465,0xbe83500e805c02c01540a4044), (485,0x7e035010007d03a01b00b805802a814808803c), (538,0x8003f41e80ec07082f013a07c), (539,0x22410a07902c8154086018), (541,0x1e20ec07503701880c204e8230098043), (640,0xbe83701800bc04e8214100074026810c08203c01d80e006a00d), (662,0x9a02d00e803c01c00d4064031), (906,0x7c035010007903a01a00b805802a8148088038), (952,0x4a80f807a03c41ca0dd066827410a08003c81d0086038), (954,0x5e01f00f1074839410007903a0154086038), (963,0x3c41d80ea072837018409d0460214098043)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5105a582cfc16620b2b003f82cb416760b4705a782d5c16b60d4f05ae81ab418a20d0706408310c196e0ca5029f8305c1a9a0b5f0673833b4108608f50412828c40fb60895057d81f0c0f96084902a18286408760713037f8395c0cee0c65062f828a4142e0a53021f8174c1102000d02cb811a2104b0ac705168210c11ae0c4f06288330418860cb70652814fc17be08d505ba82e04189a0b79052d82dec149a056d05288295c14c20a67049882a1c151a0a93054c82a8415560ab5056082b2415aa0ae1057782c0415fe0af30625829dc15e20ae3056b82b2c15860ab9055682a8c15360a95054782a2415020a7305348298c14b2042b04da82bec0fee0849044a82094087607cb062f8150c0ba509b58516832dc19820c4305f682fa4170204ad04da8305413aa04eb0281813f414520a53014d82dc403d209d981e78275e07ce01a684eac3054145a0bed05f480a9c0df2070901e7828a407ce01a3004f8072c15d909b5850c81c24087508f586738210c19da0d0706408310c158e0bef05af82fa4095607ef03ee810fc15f60b59047a80cd41432043b038981bfc145208810134826e4042a0043004082236043e006883f9c235c158e0c4d05bc8296c18960b75053b8235415fe0af1057182b5c15960ac3055c82ab415460a9b054a82a3c15120a810539829a414c60c4f05bd829340ada0a51052c82e0414ae0a610533824c4150e0a8d054982a6415420aaf055582ad415820ac9056a82b9415c20aef058082fec18a60b7d058b82bf416160b19059183014168a0c0705aa8352c16a20b4b059f82cc41656007f059682cec168e0b4f05ab82d6c1a9e0b5d03568341c17be0c8106218353417de0b5f05f4827c4072a04ab03f7833b40fba0afb021f82d6408aa042b019a8286408760713037f828a41102026904dc8085402260081011380fa4028a07eb85ea80bba066b0ac705f782fa411ae0c4f0626830540542033504758285c07d20d7f03b6c083c042a004b04dc41ab6190206ad04f881fcc072906ad81bc80db404e60a308044c2b1c145a0c0705aa83014168a0c5305be82c5c11aa0b7505c08313416f20a5b062782dec149a056d05288295c14c20a67049882a1c151a0a93054c82a8415560ab5056082b2415aa0ae1057782bf416160b19059182cb416760b4705a782d5c16b60d4f003f82d741a9a0bfb06a582d4416960b3f059882cac15fe0af1057182b5c15960ac3055c82ab4154a008906498331418c60c5d063482a740f0e06ad01bc80dd4025906ad860a82bfc15e20ae3056b82b2c15860ab905568235416ea0b81062682de414b60c4f05bd82934158e056d05288295c14c20a67049882a1c151a0a93054c82a94153a0a2d068382f7c19020c4305fd82d7c0d5a05e7021f81f5416b2042b007f81db419ce0455010e828d4111a07eb00a1826e417aa045d022d8117c07ae0a1704ef80f7c17320891818d80282111b0c15051682f7c17da0be900a8806bc07c603cf01eb80a6c17ae0a290062821ec17660d2f03e181a240341045585e582f141342045504ef41fae145a0bdf010e8050c02760a35008e8020413ce0321051441db61a0e0c8105fd81d84025a076b03b681da413be0a1705e28005404de02aa83eac341c0ece07db03b04030e17be00c28356c305415fe0af1057182b5c15960ac3055c82ab411aa0b7505c08313416f20a5b062782dec149a0ac702b68294414ae0a610533824c4150e0a8d054982a64154a0a9d05168320418860aa1055582ad415820ac9056a82b8415de0b010625829dc15460a9b054a82a3c15120a810539829a414c60a5905af82bec054206ad021f81fac1372045d044081f54142e0a29019a828c40ece086d8449834ba0fd700fd03efc010c10d907d585638235c189e0c4d022e83614142e07d5052941ab605420c1505ef8310c158e05df02f1833b4184e0ce9050b8210c0fd603350436828a414620043044981f9c137201e30372815041066075902738094c0d5a0a2483c3c341c188607868044c2b1c17f60c5305be82c5c11aa0b7505c08313416f20a5b062782dec149a056d05288295c14c20a67049882a1c151a0a93054c82a8415560ab5056082b2415aa0ae1057782bf416160b19059183014168a0c0705aa8352c16a20b4b059f82cc416560a2d068382cb416760b4705a782d5c16b60d4f003f82d7417be0c81062182c0415fe0af1057282b8c15ae0acb056182ae4155e0aad05528312c14ee0aa3054d82a54151e0a890540829cc14d20a63052c82fbc16be0be9046b802240ece0273067681f740fb607df054e82bec10860849050c810ec0e260c65037f810fc145204330440826e40086026b00408083c082202270443c2ea402750881856382fbc17d60be9046b8313c189a045d06c28117c142e0a530133807cc0a3a02148424c310c158e0b5f0436801240086043f0424826e210db02a1060a82f7c17de0be901078030e044a03e900618212e17ae03d08424c308c17be0c4305638235c189e0c4d022e83614142e0a5303f581f54145206ff027d4210e158e08d706278313401f601010073803f413be09f704dc832cc08b607aa83f5c0a84182a0bef05f4810cc04ce03ca83eac0a84182a0bdf05f782fa41796019b00f1808ac035a03e702a08083c07a2004b05ec826e4010a045b038bc2e6413bd027383b38341c17be0c81062182fec17d20c5301ca81d840bbe0c2b02f18309c0bce0a17056f82bec182a02a101ba80cd40faa0c5f038b8224c0fce019b00f18150404a602730512820cc100603e7051a81fa6083a03ce83f3c0f64134107d5815083054170204eb03ea80f3c08660a29027d813fc13720a5301388078c0a8107d585f782fa407d203e7010a8066c04ce077384d0813fc1451033585f782fa404de03a3047540226158e0bfb062982df4162e08d505ba82e04189a0b79052d8313c16f60a4d02b68294414ae0a610533824c4150e0a8d054982a6415420aab055a82b0415920ad5057082bbc15fa0b0b058c802241645) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8d7062682de414b60c4b05ba829dc11aa0aff057882b8c15ae0acb056182ae4155a0aa3054d82a54151e0a890540829cc14d20a63062782dec149a056d05288296417020a5705308299c12620a87054682a4c15320aa1055782aac156a0ac1056482b5415ca0ae1057782c0417f60c5305be82c5c15fa0b0b058c82c8c180a0b45060382d541a96) (ReplayFast.packedGroup 1 0x771862f80a9c0ee203cf01f38067403460b7104d081a34091e0491022b811e4142e01c90576420961432077103c3411a6158e0a2d0044833040fe6))))
def a8 : List (Nat × Nat) := [(68,0x362099c4840f2075030818009d04281c008203b), (97,0x5541f80b403e81d00d805c01d80e006a014), (313,0x4a824c11b08401f80f907a03c81e20e505e028813a08503e810c08203b), (410,0x12103f01a80c204e82240fa07903a015409a041), (554,0x89042810c082031), (564,0x362099c4840f507903a818409d04281c008203b), (854,0x25412608d84200fc07903c41ca0bc051027410a07d03a810c08203b), (907,0x54010c06a025), (950,0x15406a02600e805c02a8148088043), (952,0x12a09381f80f807a03c41ca0dd05802bc13a08c04282000fa07903a01b009a04a022010c078038), (953,0xa104e8180086010), (963,0xf107503941b80c204e8214098043), (1002,0x3e41e20e506a8310148064), (1007,0x7e035016807d03a015409a04301d80e006a019), (1011,0x3c41c20a00460220086010), (1012,0x17c07e01fc0fa074036017008203c), (1013,0xbe03f010007d03a017007e03b), (1017,0x6c413389081e40f1075030817809d0428104076034), (1042,0x9501f00f407883a81ca0c204e821410007903a0130086038), (1060,0x9084200fc06a03101840bc05a029013a08503e81d00aa04d02080ec070035), (1061,0x17c07e01f40e806c02e00f0076033), (1078,0x3e41e20e80708334160070), (1088,0x12108401a80c204e826411208503a01840b8055), (1091,0xa0030010004101e00e004a020), (1094,0xaa82600b00380100064028008), (1096,0x12805401e409203801800a4048008), (1242,0x9384200fc07603a81d00d506203081820af04e821410007d03a01c008603c), (1259,0xbe81b00b8050026812808800c), (1260,0x7e02000fa07403601700a004d025011007800c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc104d082f441b0a045700a2826e4142e005f00bc417361702029b0153828a40a0604ea82a1c2f7c158e05cd02a1813fc1461050785638235c189e0c4d007d803f413be0ec104dc413fe054202a7051081f6c0259046382298308c181e0bdf062182e04079e03d7015080a6c054e0bd50510804b4145204eb03f781f6c09f605030283813fc153a0b5904dc827fc14a600ff05e68001c16e208cd00a1410de158e0bfb062982df4162e08d505ba82e04189a0b79052d8313c16f60a4d02b68294414ae0a610533824c4150e0a8d054982a6415420aab055a82b0415920ad5057082bbc15fa0b0b058c82c8c180a0b45060382d541a960b5105a582cfc16620b2b059682cec168e0b4f05ab82d6c1a9e0b5d00088303c17be0c8106218353415ca0ae3056b82b2c15860ab9055682a9417d60b5f05f48235c19820cc50631831a413fe0a9d05e6810bc086e0a2100968179c0fb6043f021482d6408a600ff02e680f5c17ae0bd500a180544031a046282e6c2b1c13fe00ff05f582fa411ae0c4f062680f8c07c203e500a182f4408c700c505cc8277c1d8204610231826e4142e028500bc4150e13fe0bdf05f682fa4079e03e301f080f9c028601a705e8811a6176600c4821bc2b1c198209ff02178318c181e0c81062182fac16be0bed05f48235c189e0c4d020b810fc085202a1022980f3c07ca03e700d382dc413420d85022b8116413720a170138805e208530c69065082fb4189e0c53005f82862082f0c0f05f682fa40bbe05e3050b82b7c054201e101e7803ae07ce01a28008c320415c60ad7056582b0c157208d505ba82e04189a0b79052d8313c16f60a4d0563815b414a20a5705308299c12620a87054682a4c15320aa105578235c0022037500758042e198a09f08008c303c17be0c8106218235416ea0b81062682de414b60c4f05bd82934158e056d05288295c14c20a67049882a1c151a0a93054c82a8415560ab5056082b2415aa0ae5057182b5c15960ac3055c82abc17de0b5f05f682fa411ae0c530510812b40fe205e7021f804b418d20c5f038681c240df20395056f828a406da04530216828c4034602f500d5806bc036203e704ee80f4c192e0ce505ea80ee4146a001104ff82f34021601430352804040d2e02738401820b200230a31051082fbc189a0c53043c80044021606a504198200c0d2d010b851481b6c0db202db0040826e20023087902e4817340b32059702cd815f40b5a09b904ef82a9c13ce0bc90008804161732008980498029a00930ac7060382d54180a0b45062982df4162e08d505ba82e04189a0b79052d8313c16f60a4d02b68294414ae0a610533824c4150e0a8d054982a6415420aab055a82b0415920ad5057082bbc15fa0b0b058c82c8c165a0b3b05a382d3c16ae0b5b06a7801fc16ba0bfb06a582d4416960b3f059882cac19020d4d057f82bc415c60ad7056582b0c15720aaf046b828b4011209ff06608012401d60a2103f88179c0faa039501b682d6201d7037701ba80e52009308d7062783144158e008904ff8330417f60c5305be82c5c11aa0b7505c08313416f20a5b05bd829340ada0a51052b8298414ce0931054382a3415260a99055082aac156a0ac1056482b5415c20aef057e82c2c16320b23060282d14180e0b5506a582d4416960b3f059882cac145a0d0706408310c196e0ca5029f82cb416760b4705a782d5c16b60d4f003f82d7417be0d4d058082bfc15e60c4b053b82bc415c60ad7056582b0c15720aad055182a6c152a0a8f054482a0414e60a6905318296416be00490673833b401d60b590139826d415f607f70255810fc020a010b015280a840f0d010b84ff832dc19820bdf05f782fa4042a03e901e780bbc182a03b903c3828d418be087d06a14041604ea04368075c339c11ae0c4f062882b1c13fe0cc105168341c19020c43065b832940a7e0cd3046a82dd417020c4d05bc8296c16f60a4d02b68294414ae0a610533824c4150e0a8d054982a6415420aab055a82b0415920ad5057082bbc16020aff057882b8c15ae0acb056182ae4155a0aa503ed822541bb60afb03e582a740a8605cd02e78317c09f2059b03c381f7c13710049846b8313c18a20ac70044827fc19820bfb062982df4162e08d505ba82e04189a0b79052d82dec149a056d05288295c14c20a67049882a1c151a0a93054c82a8415560ab5056082b2415aa0ae1057782bf416160b19059183014168a0c0705aa8352c16a20b4b059f82cc416560a2d06838320418860cb70652814fc165a0b3b05a382d3c16ae0b5b06a7801fc16ba0bdf06a682c0415fe0af3057882b9415c60ad7056582b0c15720aaf01ca801240ece089503b081f0c0f9605df02f181e740a860a17056f8173403ca0503027e81a4a009309ff065b8320416b2027300758209419020cb70075830540ee2012d015080124079d00eb8085803ac020a09f704ef81dac07e70519029c4012607e60d07064082fec009205e303ba81d8204e709ff065b83304113e04170214828d4145205ad02818173200930cc1062182fb417d20b8101f080f9c033a0b71002482684095608428044c2b1c17f60c5305be82c5c11aa0b7505c08313416f20a5b062782dec149a056d05288295c14c20a67049882a1c151a0a93054c82a8415560ab5056082b2415aa0ae1057782bf416160b19059183014168a0c0705aa8352c16a20b4b059f82cc416560a2d068382cb416760b4705a782d5c16b60d4f003f82d7417be0c8106218353416020aff057982bc415ca0ae3056b82b2c15860ab905578312c14ee0aad055182a6c152a0a8f054482a0414e60a6905318296417da0be9046b8314401120cc1065b832940a7e06ad03f9811a404e60b590215803fc104a0c1503b8804b4054208eb01f080f9c1092093702558067409d60b71047ac13f41341084981508305419820bdf06408310c158e0bed05f480124033a05e3049e8212200930cc105c082ecc16e200c104d080124108704fd027541dc6182a0c4305f682fa40ee1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xac702838017c0a86014305e880324054202a7051081fbc025900c9828380f9c07c20ac705f682fa411ae0c4f06268068c034e0bb305b881404019209a103848361415f6004304dc4150e17da0be902e6824dc0345005f828380f9c07ca03e101f18308c17be0c43056382fac17da0be9046b8313c189a054302e68068c034e08f705d982dc4018a) (ReplayFast.packedGroup 1 0x5f857782c04155e08d705e68017c13e2039503f781f7415f6033505ac4017e07ce03e3061182f7c1886))))
def a9 : List (Nat × Nat) := [(8,0x34e09081f80f2072830813a08503e81d40e203b), (36,0xd8826712103c81d40c204e82140e003b), (47,0xd8869b31c188c4f02420be83f01e40e506102f014809d044821410007d03a01c40d8050026810c08203b), (68,0x12805400e006e03001780a4048008), (117,0x5f419805c0280134094044), (130,0x12805400e006e03501800bc052008), (133,0x5e8274086034), (313,0x7f83e41e80e806c035c170078), (505,0x7402e016e0b005782a4148028), (523,0x12603f01ca0c504282000fa074038815408603c), (532,0x7503101840bd04e8230098043), (539,0x34e099c4840fc07903a81840bd04e82140e203b), (561,0x9e04682100be03f01e40e506102f013a08904282000fa074038813408603b), (564,0x9a02d00e803c01c00d406400d), (639,0x1f20f2072830813a08503e817409a043), (643,0x90818409d0448104072035), (742,0xc105e027412808c03e817409a043), (1146,0xc10508274086010)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56d05288295c14c20a67046f82da413a60b8106288314c19c6084506ef80efc144a02b104c340ade16d209d3015b828741bb20735043281e9c19c60d13035bc34740d4502b785b48274c056e02ad0433828940d5b080f04088338a0d4b0a2d050c828a416d20bed031280e5419fa0619067f828741d0202b70352414060a0605050514813e41372043302a1813f413420bcb02df8171c0b720c5b062f8316419820b6905f6814040d2602db016e8173412960a19022e83444145a062501ca833f40c320cff050e83a040d4b0865051a41a4e0502028305188179e0fae06a08280c268414520cc102ea817b4143205cd021880b6c0006028104ef828c40fae044b83c0820a207bb05030282813e41372044b04c182c9418a60b7d058b82c74161a0aff05788237c11ba08db02b68294414ae0a61053382e0416ea0931054382a3415260a99055082aac156a0ac1056482b5415ca0c5b062c8330417da0be901ee8175415be05cd00d18118e07ce03d281eec140c0a0a0a29027c826e40a860c5b062f83164198203dd02578177c14620c9d0140814040b9a02da81eec140c0a0a04f904dc8112c09fa0c5b062f8316407ae03e702e4828640a02045d0647832741a0a0d0f01ee4112e13060b25062982df4162e0b1d046f8237411b6056d05288295c14c20a6705c082dd412620a87054682a4c15320aa1055582ad415820ac9056a82b8415de0afd058782c3415fe0af3051480ee4077e044a81eec28a40a8609a105b48274c07ae03f101ee80cf40906003b023180b7405020283012e828c40d420a2503c1820ac0f9e05e384048338a0bbf04af051880db406de05cf82ac827c20b9304fd04d08316c18b20cc105f682fa40b9a0b7100d34150e05320d6a8280c286413060b25062982df4162e0b1d046f8237411b6056d05288295c14c20a6705c082dd412620a87054682a4c15320aa1055582ad415820ac9056a82b8415de0afd058782c3415fe0af3051482da417da039503128186419fe0aed01938112e08960a348257c1b4c095d04ff81c580a0c146204af83f181a820907000300038277c0f0a05308231c260c164a0c5305be82c5c163a08df046e8236c0ada0a51052b8298414ce0b8105ba824c4150e0a8d054982a6415420aab055a82b0415920ad5057082bbc15fa0b0f058682bfc15e60a2900db8287408c60a35019480cac13ce048302a34118e18a20c5302058112c0f5e073504228346c10c5045d86858397a08b70beb05f48285c04fa000500bc4112e18960c53022582bb4065e0869043280adc08af06b7039c4112e0f5e0865039881cd416120437812e80b72086309a105b882fb417d201a70216c06a40071042785f6828641a22041781ca80a9e0c4a02a586808329203db0c1b060c8313c189a00810041826e402130d8504d040326018603cf015080a9414320d0b00e84030e199207030275401fe1372026f012a8285c144a044b002fc130409cd0049844c82fbc17da0be906a98128403da020f01158068a00230ac7060382d54180a0b45062982df4162e08d505ba82e04189a0b79052d8313c16f60a4d02b68294414ae0a610533824c4150e0a8d054982a6415420aab055a82b0415920ad5057082bbc15fa0b0b058c82c8c165a0b3b05a382d3c16ae0b5b06a782fec1a960b5105a582cfc16620b2b058082bfc15e20ae5057182b5c15960ac3055c82ab4154a0c43003f82d7400920011021b8017c084e042f0218810b4146209ff05148140c054e00c900818030c15f50103862182e04095a06f902754032617da0a19068781bfc072900c384ff8140c181e0c8105f782fa409fe00c9024d812bc095609b9010782a740186010300848277c195e05c88064c310c17de0beb05af82fb417d20b81021f813ac08a606ff02a08068c045601b101078012c1372045d022d8117c019102a782818310c170205df06158178c184e05e7050b813ac15be0afb00f080a9c0a82027103738238c1371005f857f82bc4158e0bfb062982df4162e08d505ba82e04189a0b79052d8313c16f60a4d02b68294414ae0a610533824c4150e0a8d054982a6415420aab055a82b0415920ad5057082bbc15fa0b0b058c82c8c180a0b45060382d541a960b5105a582cfc16620b2b003f82cb416760b4705a782d5c16b60d4f05ae8012400220bdf058082b9400be05e7020b82bea00bf0aff0578801fc00920437056382fec18a60b7d058b8235416ea0b81062682de414b60c4f05bd829340ada0a51052b8298414ce0931054382a3415260a99055082aac156a0ac1056482b5415c20aef057e82c2c16320b23060282d14180e0b5506a582d4416960b3f059882cac165a0b3b05a382d3c16ae0b5b06a782d7400220c0f05ef8320418860d4d05808312c14ee0ae3056b82b2c15860ab9055682a8c15360a95054782a2415020a7305348298c14b20bef05af82fb417d2005f050c8343c072a0c65038481c4c0dfe043f057d80f3c145203e9044081db2072b0c4f0629802fa00bf0aff057880044181e0bdf06408310c11aa0b7505c08313416f20a5b062782dec149a0ac702b68294414ae0a610533824c4150e0a8d054982a6415420aab055a82b0415920ad5057082bbc16020bef05af82fa400be043f0257812b415f602a101e7804b607d2020e802fc2bfc15e2001106078310c15c60ad7056582b0c15720aad046a82dd417020c4d05bc8296c189e0b7b052682b1c0ada0a51052b8298414ce0931054382a3415260a9905528312c14ee0aa3054d82a54151e0a890540829cc14d20a63052c82fac17da0be9046b8308c08a6046301f280f9c00be09ff02e68069c16e209a106f48115c08b200c984ef8285c062a0176802fc2b1c189a0b79052d8312c16ea0a77046a82bfc15e20ae3056b82b2c15860ab9055682a8c15360a95054782a2415020a7305348298c189e0b7b0526815b414a20a5905c08295c14c20a67049882a1c151a0a93054c82a940022046302298303c19020aa1055582ad415820ac9056a8017c15c1) (ReplayFast.packedGroup 3 0xf76144a07cf03f081f6c13e200fd003c8338c1a0a0417031282e740c320a1d01a6820ac101608030406827dc146a0125049740d36145a078303c080cf413be034d01dfc000c014100798404801e20573098305928314c0a060a29014882c5c163a0b0d057f82bc415c60ad7056582b0c18b60c5f0660831640b9a0a19022e828b40a0a04f904dc8150c11ba08db02b68294414ae0a6105338237c170202dd0352832741a0a0d0f02ef80ac4146a02b904c380f74077203be8158c28b40562040b020180efe068202b781f880f5a056308dd046d815b414a20a5705308299c11be0b8106288314c056e06db042280ac4077e0a1d015a8261a0db70d150351c34840d4502b1839a8237411b6))
def a10 : List (Nat × Nat) := [(8,0x6c413389081e40ea061027410a03b), (36,0x7c83841b80d4066030413a09904a81d00e206002e015409a043), (47,0x6c035c14009904a022010e018), (60,0x8003e41ce0d806b8324170078), (63,0xd8050025010e07902c8154086018), (97,0x3f41c20a004e825011801c), (100,0xbe03c41c20c4050027412808c04001f40e806c02a810c07801c), (129,0x1c20d505e028013a085), (132,0x6102881320920450224086010), (150,0xbe83500e805c02a8148088014), (246,0x274112085030810c082021), (338,0x3b01d60cb05e02c014808c), (339,0x1d80eb06e03341880bc058029011804c), (344,0x32604001fe0fc07803a81c80dc06a831017c09d04a02000fa07403601840be054028010c078030), (347,0xb883f010007d03d01d00d803c), (348,0x16008003f01aa0c9062030417c0b8058028413a08003e81b00ba058028010c078030), (422,0xf907803a419208003601400860380180090032011), (458,0x1d80ea06e03341880c204e823009804a), (479,0x12805401a00700300148090032011), (494,0x8003e41ea0f006e03601aa0cd06483101840bc05c02c014409d04602000f007103601840bc056028013009404302080c0032011), (523,0x76037019a0c406102f01600a404e823009804a), (531,0x3f41b80c406102f01600a404e8230098043), (534,0xa682400a00300100044018008), (536,0x9003601700a004d02180c0040008), (539,0x16007002000c205e02b8140040019), (549,0x8003e41e80d806482e0152078), (555,0x7f83dc1c00df06d033813c05e), (557,0x520190061028010c032011), (558,0x3c41b80d5066832411804c), (561,0xa683f010007d03d01b00b803c), (577,0xc905c02c01480690218064022009), (599,0x7c83701aa0c906202500ea054), (639,0x3701aa0c404a01d40d206102c8150086019), (640,0xb003f41aa0c9060828413a07d0360140086041), (673,0x16007002000fa06102a8140040019), (740,0x14c060828413a07d036014009a043), (743,0x3d01780b80520250086034), (751,0x6e03541920c405e02e014809403e81d40a8043), (753,0x7c83dc1e40ea072035c1840a2), (755,0x7e83e41b80d806a8310128054), (841,0x1fa0dc06a831012806102c8150086019), (849,0x7d83d01e60dc06a8310128054), (854,0x3fc1ee0ea072035c1840a2), (859,0x7b83d01e60dc06a8310128054)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4eb06c38324418f606ff02e98277c05b60135017880bcc028a00ed04fb8159409d20d7f0005805e4142d07318623804dc010600db04dc828840532043300358330417c60bef05f482e04042a02f9011280fa405b602e504ab81bfc128e03cf027582ed4181e04a1024e828b413e200c10338803fc0ebe06cb8372828c2026f00db04dc8288405320433003582f8c17de0beb05b482fa413a60c4f062682684187e0cb506c28123c092e0489050e813e4042a035f017c808a407d204fd0339819dc0cde02db0171828b4142e0137015980ab4181e070500bd828d4144a03cf0518825640d96080302cc820aa09fb0a2102a08286209f309a1065a830fc189a09d304dc82da4189e0d85024b8330406ee037501b5827c41462058d024e838d409d20459861a8307a01b70a21014c810cc00d60cc105f782fb417d20b810040809ac01b609a1061f832d409fa0459036d828b4181e0bcd02df813e406ea07470339827c409d60a19025981c4e0346070d81158084a0db70bed05f4819dc0d0e0a19016d81a9605ea01a2822cc01ac01b604fd04d0832d4187e0a21013580a6419820beb05b482fb417d209d3062783134170204910247830b41c360c1f050b8308c08aa04590275813e402f206ff00d88068c143104fd84d0832d4187e0a21013580a6419820bef05b482fa413a60c4f0626807fc145a04fd0346808a40922048f010a8084c185a037701ba80dac008e0c1f04f8828c4184a05c782c68156203ff09a1061f82da413a60c4f0626807c403fe0a1702e1c386c091d04fd84d0830fc17d60b6905f48274c189e0c4d051681a340922048f06168386c1bd20c1f050b8277c08b201df00ba82864063e0d2c806dc288404d60299021982fbc17d204fd00f4807f403e60201050c828b4142e0cb7068581f0c1cae00da827ec288404d60081014c8330417de0be9027e83244196e0caf02de828b413be0c0f0001804340b7e037701ba827c40ab204b3024e82234042505bf8510809ac01020299021982f8c17de0be9010a80be407d2054302dcc255c079d05058510809ac01020299021982f8c17de0be9026880dac12ae03ca8281c0fa4079d04fd85e58288404d60081014c810cc00d60cc105f182fbc17d204f904ab813f41462011301b58085405f203ab011380fa405ca039700a280f54128e095101fc804d412aa0867051a413f61982006b05e5813e412ae0a21013580a6408660be305f782fa409fa0215011480fa408b603cf05e183054181e0a19072b828b209fb0cc1003582f2c09f2095304808288404d60081014c810cc17c60bef05f480ddc06ea09f102c68174c026a04fd048f8084c044e022900a28116c021a06df02258277a09fb09f105c08381c0ab204eb063d81bfc13be0a19000183054086104f98510809ac01020299021982f8c17de0be9016d8134405e202f90518808540426037701ba8011c13e2058d02ac8174c18f6013504ef80ae6021a01448035c317c18b6050302e1813f40a0a04f902e3828a4134209b9021982f2c0572006b05e182eec182a0c0f050c828b40ad2045d072b813441461056984d08285c08b60005007a413461452028105f782fa41442029902a180f7606d602ed817c808520573043305f782fa403d201fd00f98080414320a2d050b811741a160a2103e18395c0532026b006dc1dfc1462011301b581c52016303ab010a401ae09fa09a105e58140c14520433027c826e40b7e05c70282816e40b860c59066082f8c17de0b6905f48274c189e0c4d015c828840532026b02a180b9c05d202ed017880bcc05f2045b010a80ddc06ea036b04f8828c40ab20d87063f83224173a0c7b060f8277c0006010d00508029c0076006b00a281e0c016200db04188279c13ee0569072a40ae609fa09a105e58140c14520433027c826e40b7e05c702828170c18b60c5f062c82f8c11ba08db02b68294414ae0a6105338260c164a08df05b48274c189e0c4d05c08314c05720365017880bcc05ea03ef022d817241432045d02ea828b4067a03dd0268827dc01de014500908048c13ce0987056182b2c15ae0ae3057882bfc161a0b1d058b80a440d4a0a31018880c4c13be0461038841a9617c606d303c1818940d42082904a1823aa0c4b07d703f180f3a09a30bef05b48313418a60403051881b4c0f060829041581f5c0fc607cf040580f3c0d2e040b814c81a9a07bb0be301ee827dc08060a31036981e0c1052082b03eb81f8c100a03d701dc828d208070b6904e98313c189a031101898277c07cb046103d540ae609fa09a105e58140c14520433027c826e40b7e050502dc8316419820be3046e8236c0ada0a51052b8298414ce098305928237c17020c53015c8285c08b6027d000280614030e018d00c58060c07ca02db016e800ec0072029105ca82ecc162e0931058e82a1c161a0a8d057f82a4c15e20a99057182a8415ae0aab056582ad415860ac104c382b2415aa0ae1057782bf4161e03dd04fb8102c1462011300358051409a2011f008e828d413ce040304f3827dc1162056b050e8204c0bdb02ad05124102e13720be300628102c021a00fd04ef8148613e20501863d81562081709b901ee827dc00d6014502688047c023a0a3504f3820140ad60403828c81484014e09de81eec03bc023601448062c2f8c0fae07e303f080f5c13e20bd7007e80312057304fd04d082f2c0a060a290219813e4137205bf02e38141418b60c59066082f8c0a0202b902ea817b4143205cd02e4810c405b603e7000180a04079e09df051881f8c089502b982808140c0a0a0a29027c826e408660543027e82684179605bf02e38316c18be0c5905f180ae405b60281014180974146206a10512812bc0fc203cf04f880fc407c603e7007e805140b920a19022e828b4067a0e5b03c18369c146902b982808140c0a0a0a29027c826e408660543027e82684179605bf02e3816e40b860c5b062f8316419820be305b482fb413a605cd050c81174145a02b9014080a0c04ba02d1051880f740d41) (ReplayFast.packedGroup 3 0xe6b02150087805320d0b09a1061f832d40d0a048e80fac2da413a60c4f0626807c403be01f300fa828b4143209a1065b8311c0e630d8502474159613720b6904e98313c189a0d7f06b6404de13720b6904e98313c189a02670136809a404a20a170518828941afe0599026f8138409360d768005c036c13720a21014c810cc00d60bed05f4804dc01060bcb00058286409fa0c1500d180dd406d602f504f8828c405b6058d024e824040dca0431047c8137a0017013705e58020c01b609b9051080a640866006b066082f8c17d60b6905f48274c189e0c4d05c08311c0e62037701ba80dac13e20a3102c6812740ab2))
def a11 : List (Nat × Nat) := [(5,0x2000d406082740fa06102c0140086041), (53,0x1820a104e81f4086041), (88,0xbc83500e805c02c01540a4044), (98,0x17c09a03e41ea0d504001f40d804302080ec048019), (109,0x10006a030413a07d030810c082019), (155,0x60828013a06102c8154086018), (250,0x60828013a0990308144092043), (255,0x58028013a0710308144086010), (348,0x140040010407c03c01800a4040019), (374,0xb083500e805c02c01540a4044), (494,0x16106a01f40f205c02c01540a4044), (498,0x3a01920c205c02dc1600a90510248114028), (513,0xc905c02dc16009d03c81c40d2043), (517,0xdc06c03541a40c404a01f40c205d), (556,0x308144097049023c114084), (616,0xe006a02000fa079028010c040019), (636,0xc105002740fa07502a810c030010), (638,0x35019807402e01600a0043), (640,0x3d01780b805a82a4128034), (641,0xaa83f010007d03a01b00b803c), (642,0x1a80c103e81e40d8061028010c082019), (656,0x3d01780b80548250086034), (690,0x7c83241700a004e8250086018), (692,0xc804801840a0043018008003200c), (732,0x5f01c20c104001f40e806c030817008203c), (735,0x1a80c103e81d00d8061028010c082019), (737,0x3401920c205802881400920488230114010), (739,0x7c83d01820bc05a8290128034), (758,0xd6030817c09e043), (786,0x17c07c83d41aa08003e81b00b803c), (834,0x64830414009d0440144086010), (850,0x58419805c0280134094044), (869,0xe106c82640f0043), (877,0x1e20d104882000c205c02c0140086020), (902,0xa683500b805802a8148088014), (905,0x35019805c02c01540a40500268128088014), (920,0x3401840b005102801320920488230114010), (922,0xf806a02000f207403401700b00550290110082029)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1d0740828d410e60879051880db4056a0c9d05ce80e540e9200c1066a8114400060353006680e8402a20517019e801b4072e014503c281eac01ba09f6815ac26e4010209f1007e81b24179a0c0f021982f8c11ba08db02b68294414ae0a6105338237c0e1605b9016e80514056a098705ea82f4407ae03e10022404760016001b014d82864021209b9004082f8c00d6043305e681704071604b50258827c401fa0c0f06308274c16d20c4d0627812b4183e0447028281b240baa098305928314c05220b17058e82c3415fe0af1057182b5c15960ac30632816ec11ba08db02b68294414ae0a6105338237c17da0b8106928188c191e0c9d0682818740be2070b039a80b740b72014505cb8261c023e011d051a8279c0f5a047f823f8151a0b7309b901ab805240b71073585e6810cc0e9a0899049d828c40c1e0611023680db4000e031301558277a0e1709b901b280ba40b73033d0241801a20a0b0283016880a0404fa025d05188285c144a087902ea817cc146a04f9032b8184408da071701a6413e617d60bed050e80c9c089f03410173c0d740381001b8084826e400160be30035810cc179a05c1004080e2c096209f1007e8274c16d20c4d0627812b4183e0c0f02dc8006c05060281013e8097414620a170512822141132087902ea817cc09f20a3501a080cf4064e07830724828720037006b00058042417c6043305e6817041372008101c583184096a09d305b483134189e04ad060f812c413e200fd02dc8303c088e001b0632814140682033d036480b9c000e044f00348277c05d20311016d82264146106c984dc8285c08b6000501fec061400d102e784dc802040b820b6904e98313c189a05d5017381d3c0cae02db050e80ba4065a006904f38000c07fa09de8282c10cc17c6036501f880b6c12ae089901e780db4146102e784dc802040b8202e7016d825340a0902e785e680d9405ce03408282c1d34127606068173c26e405ce02e90178801a4028a0483028281a56193a0622800dc26e401020bcd0607810cc120a0901027c80d04067a047104818111405b602e90179801a408b6001b032ec19bc093104458141809f404ba0a170512817540cde04450309c17cc0c2504f9804082f3408660be301ab80d94028a02db072d80a0409f1044785e682fac17da09a10221811cc08ea0471050e80d04037b035d00de4110e134200fd05f581244092e066f032e8110c088e0a17050e8277c04fa0b9903db416e600160be30035810cc179a05c10084826e40102038b0258827c413a60b6906268313c095a0c1f06308303c17da0be9050c8068c06b602f501a0816e41342047102488125c0e9e0445016d809f4142d04718239811c40b7f068f050e416e617c60433007e80204179a0bed05f482864034601af00a28303c06b6033d01a080f9c035201b102e08116c0a0a0905048080f3c1cb6036d027c4141616e20b6904e98313c189a0431001e81144000600b704ef8279c07fb0785038840e2e181e0cc105f682fa41702048901c5813ac16e60c9b061f8311c0ad209a1050c8068c0862035b024180cf207170c0f05f682fa40e160709037c804dc143201a301ad80bd407ce0341019e80b6c05be03d301c580ff409f30a310100c21e41469010982e082f34181e000b0219801ac19820be305b482fb417d209d30627831341702049f0244808040dba044d027581c2c0e1206f9009b828640346035b017a80f9c0682033d01e980e2c14620879051a80ff405be008100418042409bd044d85b48274c189e0c4d061f8311c188609a1050c8307c0106043100338113409bd048985c080a6c053e0a190195c311c09d50201824f8170419820b6905f682fa413a60c4f062682e04040204eb038481be4143201a3017a80b6c0102008304d083614092e048f026f812240daa06948100c170416d20bed05f48274c189e0c4d061f8311c188609a1050c8307c010601a3021880bd4089a02db03a6824a409bd01f58005810cc00d60cc105f182fb417d20b81009b813ac187e0c4704d0828640106029b00d180bd407ce05b9016d404de17da0be9038581c24053e03cf0031c03ac1431000b8219801ac19820a21014c8002c0b8205bb02e28036c026e09b900318285c03ea0201051680cac06ee037501b5813e413e20a3100418127411320559075080fe618f609de8195c28b4179a0c0f051082f8c17de0be9010a80d7c07d2070501e7814ac146102018035804dc13720a21006d8018c142e01f50005817140532043305b48274c189e0c4d044a808041462008301b58268409fa0c3f06c280b860cee048e809bc01ac144200db0005817140532043305f182fbc17d20081009b807fc145a087d044a8222c146a0a3101b58085405f203ab01f48265407aa03f9044e80b8203ff01fd00ff404de0102006b05108036c001605c502dd8170405320433066082fbc16d20be904e98313c189a020105168303c179a050502df828c406ee0375044c821e413e202db051a80d9405f20e7701a08084c143a032b01948011c13ce0e1502ac4036e04d601368031c036c13a60b6906268313c1afe000b02e28288405320433003582fb417d2006304d0830fc091e066f033f8286409fa01a3027c80bd407bb008102a14018e01b6000b02e08288405320433003582f8c17de0be9004182f2c04020a2d060780f7414620885044c821e405b60a35017880be41cb6021300a28128400c6056481eec28840532043305f782fa406d60215017c80fa405b609570475408061442029905f782fa4112a089d051880f7405b500db84e982da4189a0c4f06bf8002c0b820a21014c810cc00d60be305f782fa40d0a008300fe828b410fa0895044e8222c146a0a31013480dac042a02f901d580fa405c203d5015780fe4144a099501cb81b241af200ff04f84002e144202990219801ac17de0b6905f48274c189e0c4d006d826e4026e000b00fa8285c1afe068500f4807f404020a190516832dc1a160e5703e1828c40efa077f01b581cd413bd) (ReplayFast.packedGroup 3 0x3709d30627831340b82001b044a828c4023a09450140809ec13720a17024f836aa023b001b043e828d40f82089504a7810cc00d60b6905f682fa413a60c4f0626804241432029b00d180bd405b602e300408020c056609b904d0828741b0a0e088084c28c40016043300358330417d60be905c08311c127e0709022e813ac142e049f025880c3c137209f100bd8044c06da00cd81d380e42003705c105e68303c00160433003582f8c13060b2505b482fb413a60c4f062682e0418a6010904dc8020407160c610632812d4095a04b1060f827c401fa001b014880a6c162e0a19058e8111c161a0aff057882b8c15ae0acb0561814140d9205d5008e81d3c0cae))
def a12 : List (Nat × Nat) := [(5,0x35018209d03e8184086041), (13,0x10106a83081820b005002740fa0710308140086041), (49,0x5f419805c0280128088043), (102,0xa483e010007903a01a00b0038), (109,0x30414009d03081640aa043), (132,0x7c03c419a0c104e81f40e206102c0140086041), (155,0x3741aa09d04001f40e806c030814008603c), (222,0xb883380dc050027812808c00e), (250,0x30413a09403e81d00d806102c0140086041), (255,0x2c014009d03881840a2043), (256,0x10107c83040fc043), (368,0x7883341600a00488230110010), (371,0xb883380dc05e028013c094046), (405,0x37019a0bc050027412801c), (453,0x4041e00d506082e01600a004e825010007d03881840a004301e00c0040019), (494,0x16007002000fa06102a8140082019), (508,0x5a8294086028), (510,0xa482600b00380100064028008), (545,0xcd058028011c08c04381c40c204302080d4032010), (546,0xe806a83341220870308164086019), (547,0x7803341600a0046021c10007103601840a004302080d4032010), (550,0x3601700a004e826412808d03601840b8059028010c082030), (551,0x78033810007103701b00bc050027812808c030), (568,0x12208f04381c40de043), (575,0x77033c17c0b005782a810e02e), (580,0x5e028013a09403e81840ba043), (636,0x1e00ce04001fc0e206c02f0140086030), (642,0x4041e00d5066830410e08003881b00c205d02c814008603801a80c0032011), (732,0x2820f006482e01600a404c02000e206c02c01400860380180080028011), (735,0xce05701c40de043), (777,0x7403601ae0d00648310110087), (814,0x6683241600a00488238118088), (842,0x3701a00cd062029411804c), (868,0x19009803081600a004301c0080028011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f1007e80b8c0502027d05188285c112a02e9050c80a0c0b7102e986858395a0507029b060a806bc07ce02828171c02040a8a0c150040815140866029b017482dc40d920bed05f480b8c0d9a056f83a78069a0a8b0a19022e81b2413420443833b8026205c70081021980ba40d9202e3022e8286205d309a1036d80266013204908171c020408660bed05f480b8c05d202f50034816e4034e08f7033682dc4091e09a08171c0b6c05ca089d033e81512055b001500408006c145a000b0219801ac19820b810244807b4143205b9060a80bd4035e01b101f380a0c05b602e5037c82274128e04eb061f8268408b6067d036681d7a05070081021982f8c05020283013e8097414620a170512822540c4a07770419820a40ade080302cd8165c13ee0a3504ef80494178a014480fac005400360a2d0005810cc00d60cc105f18127c0d62048900f681b740502027d050c816e414620a17060a80f9c112a062502cc804260eee0828800ac006c145a000b0219801ac19820be305f582fa41372049f0244807b4143205b9060a806c407ce0109036e8047414620895031281cd40b32082904ef8137c0aca077b050b8005402ed01098660801ac001609b9024f807b40b7202f5050c830540912001b0516810cc021201f500e18137c0da206bf016d80b8c144a0083015682684143a0c3f012dc199c091d01ed85c08096a0213000b024f801ac19820beb05b482fa413a60c4f0626836141afe09a1050b8020c1796000d00bc80ad403060322800dc002c00d60cc105b48274c189e0c4d060782f3403da001b0221826e4093e01f500e18042409be0d85047d82684010602b48084c002c17d60be9036c81b5414620109050b80c3c0e8f043902dc4110e0036094f00f68002c08660081022181d1c0ed70a1902dc81d860536074f817a80b6a0e8f0c47049f8111e0e12045c8221c02040036094f00f6810cc00d60beb05f48285c088602db017980bd402f2045b02dc823ec13420c47036d8123a0887001b04958020403da000b00358330416d209d306278313405360489050c83184096a04ad02588307c13e200fd03648268408860677004cc30b4091d001b80f68006c179a0c0f0005810cc00d60cc105f180264142e057d018780c54062e0a3104ef81cd40b2e008102e9804d40e8e0447016d81b3c105207e10312827c407c6074d807e80512088f01ed00358002c01320a1702198303c179a057d0187828c4062a09df039a81ac401020cc105b48274c189e0c4d014d8122414320c61025a812b409620c1f04f8803f40d92044683a3c277c142e0beb05b482fa413a60c4f062680bc405e6014500bc803bc0026073983d5827da0e6b0b6904e98313c189a09b9024f816641d82070b836c8137a0afb0a1705f582fa4067a03af81ac805ea013301ed06078002c00d60b6904e98313c189a009904dc8127c0daa0d7f00fa8137c0387059902c5828c401b3036d04f84026603da001b05e68303c0016043300358020401320a1902dc80a6c06b602f500d480d0405b602e5037c81b34128e075f033f8197c13420a1d05b8800f6036e003c804cc07b40d6200d900408006c179a0c0f0005810cc00d60cc105f18237411b6056d05288295c14c20a6704c182c9411be0b6904e98313c189a0b8106298311c0e1205d50275812d4095a04b1060f827c401fa044700a2804d40ba603af038580a44162e0b1d058682bfc15e20ae3056b82b2c1586011f051a80264130e011b04fb815f40af60a3104ef80db41732000303a44026617d60bed05cb82e4c171e02dd0036819ac0d9a01c3004c804ae037e0a1c808fc237411b6056d05288295c14c20a67046f804ac023e09868385c0b6c05ca066b036681516128e075e81d7c303c06ca02e901d780cf400da006900018277c0f0a054502bd828c413ee00dd81b680374072d06b180408002c0866006b066082e04093e0929024480b6c05ea025b02dc403660016006b066082e04035e05b9062381c2401b2049f0275416e617da0be9050c80a6c034500d982198303c179a0357019e80544074a01490040807b40016006b066082f8c16d209d306278313417020c4703848175409d604b50256812c4183e09f1007e8111c00da006902288000c13be078502a2828c406da00c101cb80114173a00d902dc814dc0a5209f682a2c000c08a206d302cb8119c07430c3d0299407b600360bcd06078002c0866006b066082f8c16d209d3062783134170201ed01d08311c0e1204eb02568127c09620c1f04dc827c4010202810141809f404ba00fd0223828c4142e0a2502ea817cc0d62014501ab80d04067a078303088182c0cae0c31061682874064e032d0197828d413ce05ad02a241ac6142e0a2502f9828c401fa013502e98165c0afa09df04fb82e64024a034d051a8182c10060c2f034ec20cc0b77069d035840e8603da0bcd06078002c08660be305f682fa41432029b00d180d6c035e03e7019e80e84142e027d00c0809fc062e09b90518818940a2f0599041440e8600160433003582f8c16d209d30627831340dae03a104dc80474093e0d7f0518810060b3204de81d0c1b5c08660be3004080a0404ba0a310512818940f06082904198166c0afa080300a2827dc024a0a3480f6c2f34181e000b021982f8c17da0be904a782584128a01ed004080a0404fa025d05188285c144a077701d0824641432029b00d180bd4035e03e7016f8189407a608290419824e4100601450200828d207430bcd06078002c00d60cc105b48274c189e0c4d070d823ec056a0c61063280e841432044d814d810c20743093f022e40ad61702048902188286404b70c470384813aa03db094505e68303c0016043300358330417c60b6904e98313c189a0b8104dc8127c0912011d05188166409ca04df0226830bc1b0a08fb02758307c0e1201ed021882862023b09b9024f8330416d209d30627831341702027b012d8285c144a0d7f026f8139c0b1604c104f88307c06da0c43009b813aa0037000b003582da40035) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f3050c8285c05070c470223407d616d209d306278313413420c3f034681244091e0e1b06168285c183e01df0611807b41431001b80fe807fc196a09a0800ac002c0866006b066082f8c002a0bbf064b8321c196e05c50657832d4195205bd05168277c134209e706078020c003605b900f6812d4093e04b104dc827c4021a000305cc802d40182036d01bc807d4142e027d0364407d6146206d301a6820a200370a2d060782da4180a09d301ad80f9c0682033d019480cb406620315018880c64146a0a1d050b828c40da60829004381f5c0fc607db03e78189407ae0ce3014d821040f1a0619050c400560016006b05b48274c189e0c4d000d828b4002a01f501568318418ca04b50256812c4183e) (ReplayFast.packedGroup 1 0x7d614320c470685807b4002b069f03114002e00d60cc100058005400360a2d065b807d403d2))))
def a13 : List (Nat × Nat) := [(5,0x18209d03e8184086041), (10,0xec06e03641aa0d0066825411804c), (13,0x30414009d03881840a2043), (30,0x220090037817c0a004f018008002200c), (76,0x3401600a0048823010e010), (108,0xb403e81e40ea043), (110,0x5e01f008003e81e40b003f01c00dc06a017), (132,0x8003e41e80f106c0324170078), (142,0x3601aa0c1050027410007d03c81b00c2059028010c078018), (143,0xc9807f021810407e01c), (149,0xa703380bc050025011808600e), (225,0x1820b904c81f40ea043), (246,0x1aa0cd05e028013a094), (250,0x1e20dc06c83541a00bc0500274098043), (301,0x78833c1600a00488230110010), (321,0x1e20d5066832413a04c), (346,0x1aa0bc050027412809003e81b00c205002180c0040008), (372,0x4001f20f10668324160070), (464,0x3a018e0b8054822010e028), (471,0xb883200d0058028012408c044), (512,0x7c83601820a004c8250110018), (545,0x7883341600a0048823010e010), (547,0x3c41aa0cd064827411804c), (550,0x12007d03601840a004d02180c0040008), (651,0x8003e41e80e806c0304132078), (695,0x7002000d806102e01600a004d025011004000c), (702,0x1e00c804001c40d806802c0140086030), (732,0x2980cc03e81840a0043), (733,0xf607a83601ae0d5063025812a056), (846,0x8003e41ec0e806c035c1aa0c604b02540f0056), (901,0x7c83541700a004c8250110018), (922,0x7c83541820a90500274086018), (924,0x7403081700b0054828812408a044010c06c028), (931,0x33019007d03401840b00500248118088043), (934,0x140040010407c03c01a80c0040019), (935,0xa6838010006102e01600a0020), (944,0x14d07002000fa06102c014009a020), (949,0xe006602000fa06102c0140086020)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c9051281b040eb50055809a82874179a042f0607809e400160a2900358330417c60bef05f582fb418960c5303c381eb40ea60757036681b7c0d8206e3037082884144a09b901b580b140226073703d780eac045a024f01cb80e4403820237002d80e040622032d002a827dc13be09e702d4814640af6056a83d7c288417de0be9010880854008e02a10333828620f5b02790005828a400c70bed05f481c1c0dfe006303c641e1e181e0a29066082fb417d20a31036f81d4c18ca06f9038381bfc0e060a21050c8068c06b603e701e780dd406ee033504f8831ec0b1a09df0414811460eee0eb0809ac10bc181e02790005828a400d60be305f682fa40f0e0a1902288171416e201a1012580f9c0f5a0a31036f81d4c0df20707038182884079e037504f881634026a0c6503b841eb600160a29003582fbc17d6078d03a981d5c0d8206e3039481e9e0e560a25011c81e4606f60a3483c6c1be40e0e070303b4c23ac1441013580358171400f60bed05f481e1c14320279060782dc4034203e70125806bc06b6045102178002c14520cc105f182fbc17d60135051881b7c0ea60755037c81c1c0e060721039481cac144203cf0512828d404ae0377011c80516070e082e809ac2f3402260145009a8174c196e0caf019e80c4413bd05c585b48274c189e0c4d04d0832d40f19045183c3810bc181e02790005828a400d60be305b48274c189e0c4d02e081714113a0899043f828c4146a045103b881da41342078d870d838220ed30113050c82f3417da0be905b8801ec0342035b00d781da20ee30b6904e98313c189a09b906bf81b8409bd04518005828a410fe0a35044c828c4113a05c502e081e1c1432042f0607809e400d60be305f782fac17da0be90630831940c02045105b881d6c0342072103958092c144a077101bd826e40472049f012a828820f0f0bcd02178303c04f2000b0514801ac19820be305b48274c189e0c4d062381bfc0cce0601022881d4c0eb605c102e2822741132087f039081cac14620a35051280dec0ee209b9024f835fc093a049b0510827c4183e036b007f817c40db6077581878106a0ee30a2501bd82f3417de0beb003d8044c04c6023901b08091c0ed3033d00a28100c024a09f68228c28a40d9a06df037082884146209b901b5818340ed2087f051a409e600160a2900358330404f20a2d01e482864188e0675037f8199c0c0201f700ee8285c143a045103a9818340dc209b88228c330400d6000b0514809e4145a03c9050c819d4188e06670300807dc03ba0a1d022881ac414420a17037f810bc16d209d30627831341132087f0518828d406d6076903ad81b6c0be20637060f81db60bb20d2483b4c28c414420bef05f481b040dc606e10512826e406f6004704ca81b7607560210836dc28c4142e0a2905f782fac0eb60609039081cac06260a25012a80e6e06f6039b01d6c0eb4047106b1850b82da413a60c4f06268040c0d9a05d5060f81a360be2060e8228c09e4145a006b01e482864188e000b0514819d419820667030080774143a01f7050b81bfc179a042f05f182da413a60c4f06268308c1afe0461060f826e413be045100868183411320a31018881a14096a04b104f882e6406da02410067c033c01810685851882fbc17d20a21002380dac04ea061980a6808420c1b0a2905f782fac17d2075303ab81b340dbe06c1037181ca40e560a21051882894146a004701b580dec042206058127808e20c030b6904e98313c189a09a1065a8166e0922048f06168208a07930b6904e98313c189a01eb00f082684142e0e1b0342409e600160a2900358330417da0be904e9832dc113a068901568288407920279026e8305403d601e300e782dc405420a17050e8166c0c02019d011580f9c0c060a31036f81ddc0eaa07c5031f818220c070c4305108002c1452006b05c080dac131600c304754180618860d0b0333835641852031882cdc0f241982006b0005832dc1452089d026e8073c143a01e3050b80ab4144202a105b8807ac182a0279034482fbc16d20be904e98313c189a0c1f02f8818641462042b01b58166c0efa076903bf8277c021e060104a08199c11d6091d00964180614620a1705b482fb417d2019d02f480ea40c1e05bd837180e420b3707c30697816f40c1904dd8156828a40d120a1906238342c0dfe066703118189c0ea60757061581374142e05ff03e1822cc03ba063b050e4137616d20be90301807dc0bd60ce90697409e607920cc100358002c196e0a29044e80ab41442068905b482fa40b360c6106328308c0ea60757026e81ad4137202790302828641a1606230300817ac142e06ed03b3807dc0f85060584e982da4189a0c4f0660801ac00160cb70514822740792059b06118307c18660689063281d4c055a0a2104c182c9411be08dd046d815b414a20a5705308299c040e01eb00f181864142e0a310302820840661059b81568288414520bef05b482fb417d209d30627831340cce0a19060a8078c16e202a1050b806741afe022b04dc8166c14620275033bc0dac0429059b85148199c143202ad05b48274c189e0c4d02cd8307c186606188333c2e04188e06ff0275418661442068905b4807ac03c60a17017481ddc0dbe07c30308816f619d60d6282cdc28a40d120b8106108309c09d606ff050c807ac03c601cf050b828740eee06df03e2818440a8b063f03aa40f261982006b0005832dc1452089d0156828840d120be304c182c9411be08dd046d815b414a20a5705308299c040e0bef05f582da417d209d3062783134170209a1061f80f6409220d85070d837a4185a09b9050b8277c183e0271000983094184604eb006181c1c0dfe0a19060a8078403920a1d0198828c4066a0215011480fa407a2017501e780f24063e0a3503cb81f12066b037501bb8171c13e1033181b580cd206330c4f062881f1c194a02e383c8814fa055b0a29034482da413a60c4f06268040c0df20c1f03a981b34142e01f500f18072413420a1d061f811cc0921) (ReplayFast.packedGroup 3 0x1c0c10bc181e027900358330417c60bed05f48274c189a0c5103a9831940df20707037f81c0c14420a1900d180d6c07ce03cf01ba80ddc066a09f10648831ec0b1a0d8704ef8174c105e0d1f02b380c540aa60935019e4016e00aa0a1705e6810bc181e02790005828a400d60cc105b48274c189e0c4d03d680c3c00b6075302e0822740afa026f01428288413720103024f8046609ca0ee3026f4016e142e030f05e6810bc181e0a2905f782fac17d2028700bd815f4074e0249065b8227412ba0757035a82524144a0237011c8016c06f609f7051a816a40ba6011902b9804d601b20390802ac2f34085e0c0f013c8002c1452006b009a8287400aa089d044c821fc14620a3503d6813e40586))
def a14 : List (Nat × Nat) := [(42,0x68032418209d03e81c4086041), (45,0x68030413a07d03c81c4086041), (49,0xe106e82740fa0790360140086041), (103,0x9482d00e803c01c00d4048014), (140,0x3601840b805102801320940490228108018), (154,0x2f00f805a02000fa0790340160086038), (162,0x10007c83d01b00b803f81e00ee057), (316,0x18209d03e8144086041), (342,0x2000f106a82f01600a004e81800a2043), (369,0x7883bc19e0ba05702ac14408a), (396,0x10007883b01a00cf05e02c015c0a40510274118070), (408,0x9081f80d4061027411207d03c815409a041), (410,0xf906082f014809403e81d40aa043), (448,0x4001f20e106c034018209d03e81e00e2060024810c082030), (461,0x7c035810007f03c81d00d005e02c015c0a4046), (470,0xbc83580ec05e02c015c0a4046), (484,0x30414009d038814409a043), (552,0x2e00f907483241000710360140060029), (622,0x4001e20bc058028013a0600288130086011), (674,0x10007783841b00d0067831c140060), (717,0x3401840b0051028012a0920488230114010), (734,0x2f00f8070836419208003c81d00d0038), (738,0x68033c1920c10500274086010), (768,0x68030414009d04a8230086010), (769,0xbe05501a80c104e82140fa0790360170086041), (770,0xaa83580ec05e02c015c0a4046), (774,0x4001b80d0067832414009503e8180086019), (780,0x7c035010007903a01a00b00550290110070014), (819,0x1c20cd05e028013a094), (827,0x15406a01f40f205c02c01540a4044), (834,0xf806a025410007d034010c070019), (838,0x6c034019e0c9062022010e048), (856,0x3841aa0d006783341780a004e8220090043), (877,0x7c03701b00d0067831814008804001fc0e80710300154090043), (878,0xbc83500e805802a8148088014), (948,0x17c07e03500fa0790360170086041), (950,0x3701a00cd065032410a04c), (952,0x7083241700a004e8250086018), (954,0x7c03c010007903b01d00e206c0280124070030), (963,0x4001a00c9060828013a08003e81e00e2060028010c078030), (966,0x17c070837413a07d03c81b0086041), (968,0xfe03c81dc0ae043), (979,0x5581fc0e106f835819e07902c014808c043), (982,0x6e830413a07d03c81b0086041), (983,0x5501c20d405e028013a07d03a0160086019)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa17050c828a417960b7102e9801ec000a06e7001c81ede0d0e075283d6c286417da0be905b9830fc034209a100d482f2c0e8b007b039ac00140071069f8660801ac0016001d0516832dc1452089d02cb82864182a05950518809e417da0be906a981a1c13420b7100d0808ac0352069103298019c0ba5069185f782fa4093e04a1024e8288413e202a101ba8083a0ca70cc105b48274c189e0c4d05c0813ac0b320c43060f4019e1796006702b3416660b3206e50471830bc09c90597851481bfc0b2d05958005828a4003a0a2d044e832dc04f2006b066082fac17da0be903d68165c14320265033e81a1c142e09a105b880684045601b102ff826e40c0606d1024f816540c2b017900c0805da0b2b09b900048003413be0595026f4180e17de0be9051080dac0542026f010a417fe142e028502e94099614520cc105c081d4c0eae06b5051280994009206cd0368826e40ba609a1061f8180409d505d3850b8170614320beb05f682fa416e2000500d0816b60362017882cbc28b414520b6905f48311c0ce2066706978342c0ea6075703e380ea40c560c2b034f817fc09030ce902f540ea616d20bed06278314c0317063b002ac33f40c39001d813c8002c1452006b06608303c085e0bcd002a800740316066b03388199c142e030f02be80e0604de02850510809de093e09b880c5c0074181e0279003582fbc16d20bed05f48274c189e0c4d050c8062c1442004901b580a84144a01a3027e808ac07ce026f013a809dc0c06020f04758285c13720c1f0490835fc00bd018b80c582864181e001d03d680154179a042f013c8002c1452006b066082f8c16d20bed05f48274c189e0c4d05c08040c183e048101c0827c401fe03a900d082dcc17660b71027582684096a067f034380304142e0353038240ea6003a005505e6810bc181e02790005828a406b603a9019e80c440b2d03a981f380ea406b60bcd02178303c17c6089d04b08198c0cfa07b901eb82874142e095f018780d1c0732032d01938256c13ce0a3502d4c16b410d1059784ef832bc179a0b6904e98313c189a0705019e80d04142e0313032f81184143a032d019380cbc13ce0a3502c6c146c0b5a058b829b8152e1912054a81c0c274c16d20c4d06278330402060c1f050c82f3417da0be905c0812c409d60b73064a8326c187e01a104d080d6c036201a901c08162413be08a303df80c4c0679058985f582fa40622033d033e8285c0012017681c0c26840b12058b01c04159e00f600388240c2864181e001d03d682f3404f2006b066082fb417d20b8101b680dbc13e204b1027582dcc187e0e0700d0826840386058900d480e06137209df019dc01ec1aa9018b850c8303c003a07ad002a82f34085e02790005828a400d60cc105f182da417da0be904e98313c189a0b81044c82574070207590329812ac146a04d505128012402060c1f02408068416e604eb0258827c406da018a8024c28641442036b01508095409f9001d802a82f34085e0c0f013c8002c1452006b066082f8c17da0be90518822640702001d063281be40e0e06ff038182884143201a301ad80f9c079e037501bb80cd413e20c7b02c68277c105207bf07584007600d6000b0514809e400aa0a3101c082264179a042f06078330417d60be903ac8194c0092001d0335819c40cce0673050b812ac096a049f025882684146a09b904f88135400f60005007e8289404c203fd00bc400760092000b051480154146208990035809e407020759032982874181e0beb05f682fa41432056703f181f8403160949033e81a1c142e09a105b880684036201c700e080cec02f60177000e800240e6a09de80c5c27c4143209d305b483134189e000b05148330400d60103060f801541132027901c081d640ca60bcd02178303c17c60beb05f682fa4170204ab0240828d4034204d505b982ecc16e20a25027582684096a049f065a819fc13720a17007e809840182035300c580d0402f2047100098125a0acf0a1904e982da4189a0c4f0005828a41982006b00248040c183e005505188226404f2038103ac8194c179a042f060782fb417d20b8102b38068416e60b71027582684093e067f0343826e4142e04ab051a81354144a026102be80c54062e09df02b9c165c105105678329828741462089905e6810bc17c60beb05f682fa4036201c70240825240cfa07bf00e08285c1052033b02cc805ec02ee001d04dc41206035a01c701ad8287411320c0f05f582fb40956033d01a0828d4065e032d03978279c037e0ca902d6812040ba6054702cb81634174209df04f882e64062a0085050b823bc134100498005828a400aa0a31044c801ac04f2038103ac8194c179a042f06078330417c60bef05b482fb417d209d306278313417020a2102b982864054201a3011580f9c009204eb02b38326c187e0335010780f3c0096096104dc81a440af70d7f04714012617da0be9050c82884054201a3011580d6c14520a31044c8303c17de004901ba80ddc13e2049d025981634137202130414809c40f7e0a1703c180cf200930a190510828a417de0be90024826e4008e020e82b9c28a41462089903ac8194c0cd60671050b812ac146a04d505128094c0afa0315018b8277c195e059702e98154e10be082a8255c2874059204f881c0c330417d60be903a2818540dce06e503678159c142e09b905108011c070207af0114805e4000a09a1033982864054204fc81c0c2884142e0bef05f582da417d209d306278313406ea021b04f88084c0956058d01148307c02f60315018b8277c195e005b863d8228a00ab02790005828a400d60cc105f782fac17d20055050b8016c14620381037381b940d9e09b905108154c0ace0c6103008011c000a0179011481ebc0ad7021b01094159e14420cc105c08199c09d60a19064d80a84066a054082a9c2884142e0cc105f582fb417d20c65038381bfc143204fd00d180dd4066a01b104f8831ec02f6031504ef40e0600160a29002d828c411320055050b82f340701) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5d300bc826840026048e8064c2fb417d202790660801ac0016001d0516832dc1452089d02cb828640d3e070700d180f9c0df20a21063383194182a0595051882f8c16d209d3062783134170209b90471816641b0a0c1f06128309c08aa045f019a80324027204308025c2fb417d20a1900d1808ac14420a2d044e832dc19820bef05b48274c189e0c4d033e81b7c0eee07c3064e80cd409fa020f0025815ec1371069f8660801ac0016001d0516832dc1452089d02cb82864182a0595051881a7c0cfa07b9836f81d4a0d3f0cc100358002c003a0a2d065b828a4113a0597050c830540b2a0a31013c82fb417d20b81050b81a7c137207ad027581efc16e207b900d4806820f7f09a10343818020f73) (ReplayFast.packedGroup 0 0x273))))
def a15 : List (Nat × Nat) := [(14,0x18209d03e81c4086041), (36,0x35019807d03c815c0a0043), (37,0xf907083501980c9060827412807d03801700a0043), (42,0x3bc1b40ce065830811404a), (45,0x3a01700b505802a410e028), (51,0x11004c82400b2050020806402200c), (100,0x36018209d03e810c082018), (156,0x5201a00cc06402c014008c03601600a00490230110086019), (197,0x3bc1be0da065830811404a), (306,0x10006e03401980c105002740fa07903601800a0043), (315,0xd504e8254086018), (413,0x1100480140082030014806402200c), (448,0x13a09503c8164092043), (468,0xef06f832c13a043), (576,0x3a41a80c80628308108044), (597,0x1e00df06702000fe0710360140086030), (677,0x3b817c0b0057829814a02e), (681,0x10007f83e41d00df06c02fc170078), (691,0x110048014008203000c8044018008), (693,0x15406a01f40ea05802a8148088014), (697,0x8003e41e80e806c0304152078), (708,0x1700a403841a208003c81c40d805002180c0052011), (709,0x1dc0e805f02c015e0a9053022005c028), (710,0x3fc1dc0e806082c015e0a9044021c05c028), (714,0x30413a07d03c81b0086041), (715,0x10006682f01600a004e81c00c0043), (716,0x7c83841820a004c825010e018), (724,0x8003fc1f40f6077030415e07e), (726,0xa683200b00500248118088008), (736,0xcc06401b00b0050024810c032011), (745,0x6603200d8058028010c032011), (767,0x6603200f206c028010c032011), (769,0x5501a807d03c8134092043), (778,0xa403200f20500248118088008), (809,0x1f20e106e030414009d04c8250086018), (840,0x55013a09904a81f409a043), (847,0x1b80c104e81f4086041), (922,0x1100480140092030010006402200c), (930,0x1100480140092041018006402200c), (982,0xcc04e82340d8050024810c082019), (987,0x8003c41c20dc06c0280122060), (988,0x8003e41c20dc0680324140060), (991,0xf1070830414009d04a8230086010)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f9000e82f8c0102007b04d080614145a0c0f021782f340a620665012682894092f02bf051a80b1610ee04d4815fc2874145a0bcd04c182c9417020c53027c80c9c057e0341058b80d5c163a007105868047c15fe0ac30161c2bc415960ae3056b4093613420665050e819fc142e01850516830fc16d209d306278313404c2057d018a8277c1bd20cb1024b809340eb20877051a80b0c09f1024d833f8285c145a026102be80c5413be030f018b81994143a0bef05f581cfc095602c5051a81c8c049a0237011c80144100e09f701b0c16041055024d850e828b417d60bed01b080934068201bf0196811ee08f609e68298c0174144206f903678020400f609a100c2828b4179a042f0607830fc16d209d30627831340ea6075b043b828d40956072105128117c1c36048f06cb8324c08e60103060f412160baa062a822fc28b4181e0beb05f48285c001e026101f5c117c02f10185844981eda00bb005d05e183054181e0a1905168311c0dfe089303388189c030a0081003d81d5c134203a9017dc32e40f8d0185802e83054143206ff062382f0c181e0a2d03388189c17760baf05f582fa405f606e7036f8285c001e017900c2806340a7102fb85168224c0ebe075301d481f1c1be60cb903bb815a200bb005d065183254187e0c47063381eb413420a1900098285c00f602a101ad80bd4035e06df00778224c0cfa077703e181d7c0ea605310217802de059e02e4802ec007417c60b6904e98313c189a0c4b002e81b7c05f6001301ad806bc07d60081003d826840cfe0e1b03f38123c1b2e0a2d05df832ac1962042f019e80d0400e209e704ef811c4016e0129071181214146a0641032ac21dc0ea903eb817d8004c07ce01c700d780d6c143202a1002e81b7c003a0beb05f680fac01de0893033e81ddc0ea60755038181e3406ca042f020e837cc146a065503cd816460e5e03ef80e08287206cb0be301b280f3a01df06df000e82f8c145a042f007740fae05f6001301f3808ac035e02f501ad828640542005d036f8007417c60433013580b94059e03eb0516803be179a033d03ed804ec0f060a3500898045401de087704158201413ed03eb836f8007417c60893033e81ddc0ebe0c69037c81e340f5e036581ba80ddc13e20829008a8164402760bc504ef40bee00ba06df037f819ac0086053101f58224c0ebe07530167810cc01020299017280d9405f202fb01f78085a07d7005d002181b7c0dfe066b029881f74003a0be30516810bc179a03eb004081f6c02760a35008980454021a00ef043b8277c13ee07ef83c081f7e100a082a81f5c01740cd606ff036f81d4c07d6075a83eec19ac06ae022701f18091c042d07db85b48274c189e0c4d0038804ec0252011500868279c13be07d7823081f3e0f02071081f5c21dc146a0883051682f34085e005d036f81bfc0cd60531000e82f8c17de0beb025581cac0e420a2503e080d0407d6022701278101a0f830a2505e6810bc17c60bef05f580d5c06c203f10038808e407f703fb023b40fae145a042f05e6821dc146a04ab0390828940e56005d036f81bfc0cd60531000e82f8c17de0beb01a081f0407c603eb0203c01c4080e023883e0c21dc146a088305e6810bc00ba06df037f819ac0a620043000e82f8c042e0247003880ffe07fe04768038c04fc00e201428298c09ac04ae075303ad8289411360893043b81c9c0e420a2d051a82f3409f10217837f82fbc17d2053103e08084c042e037503e2c27c4008f0cc5002341f060dbe0bef05f480a640542021b03a981d6c0422089b0449821dc0baa0a2d051a83494179a033d025581e0c0d3f06370308414c60dfe06df05f182fbc17d60be9029880a640436075303ad80844113608930441821dc12e203d70516828d4179a0341027c80fdc0e420595811c828920a6306ff05f782fa40426021702ea8258c06ea062304f883284008f04b103334010e0086004702984060e198a06668009c2fb417d20012802ec2fac17da0be9050b809c400ba000f00bc806c403060013850c80a840345000f80028003c002609a104ef814661962048e80c1c1bfc00ba0a1701388007417c60b6904e98313c189a018500c3806340306045f06858146413420bcb003d8001400720b7100e88189c0a72042f009d803f4022a010d0077827c413be09f7063d832cc0ef207ab04518309c183d05398449814e4021a09df0659815ee0ef20d2e829cc342c112606ff000e82f8c0276043303ab81d4c075206e503e3801a41926004703334146611260271065c814641a5e077b03bc8277c178a000f008681d8c13e20cc503338165c093a00470040801a20a330cb9000e82f8c16d209d3062783134085e0bcd028c8123c0922001306f4830b413be0c1f018a8308c0ec6053180858199a0a330bcd065c8342c112606ff048b8244c00f607570313804ec0752010d03e681de413bd045f80c680d64142e001d05f182da413a60c4f0626828b4085e0bcd02be80d04062a031704ef804e419620de902478126400f60471009d8307c022a0455863e814c2027309df00c1806341342007b0002804ec027e003b007e8045401de00b7009c40fce0a3202798653814e200bb0a1701388007417c60beb05f4801740ce206590339828b4143a09a1021782f3400f6000502be805e4062a031701ac8063413be0341009d80cb401fa01150077804e613ce00c984f8827dc00d70ca7063d80fca00bb0a1701388007417c60bef05f582da417da0be904e98313c189a0a1902e980a84134201a303438199406b601af0115806c4145a0a1d00bc805ec085e0bcd00078004c062e034104ef80cb413ce0711008a81644027609f1002e80dd4042d001d85f682fa41982006b0005828a404f2001d0516832dc113a0597050c830540b2a0a31034f8319418ce06f9038382884034601b100258285c01920271009c8174c0d0e09a08064c330400d6000b000e828b4196e0a29044e8165c14320c1502ca828c4137206e50064404e6142e0beb05f4809c40271) (ReplayFast.packedGroup 3 0x179009cc0d640271049785168303c17da0be903358286416e200ef00d04019613420a2d05e682fb417d20497050b819ac1432042d05b8801940342065980d7804ea092f09a1051682f34000a02610512810b40cb204968216c268417da0be9050c82dc4085a01a08332c28b4085e0c0f000e82f8c0cca073f850b814e604fa05388332c28b4181e066b02dc803be06b601af0077414e613420a2d05e68285c08b6057d01ac80c5c062a0139809c80d02049b0a2d05e6810bc181e0531002e828840d9e06f9000e82f8c0cfe067303328285c143202bf051a821dc049a027d02dc80a6c0afa01af01f380c5c061e013b0312804541051024d843b8285c09aa0a2501308174c04990531802e828840d9e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x24d851681d4c0eb60877039381c8409f20a348032c28b4179a042f0607814c400ba0a21037c8007417c60beb05f4809341342066500328125c142e057d000280c5c062a) (ReplayFast.packedGroup 0 0x92f0a21036781be4003a0be3022f828940a72))))
def a16 : List (Nat × Nat) := [(7,0x34014008c024810c032009), (9,0x2980cc03e81540a0043), (14,0xc104e81f4086041), (33,0x70833414009d02a810c032015), (35,0x1c20d506682d414009d), (46,0x1f20e105002740fa055028010c082019), (50,0x3e41e00e1068828013a07d028010c082019), (53,0x3a01700b705a82bc152028), (56,0xa0030010004101f00f0060019), (91,0x160070837c10006102e01600a0020), (100,0x7402e015e0a902180d8068028), (119,0x14d07c83c01c20c904e81f40d80500218104040019), (156,0xa483c01d00c004802000e206c028012408604101e00c0050019), (193,0x1c20cd05a828013a094), (194,0x7c83c41c20dc06c0280122060), (267,0xbe05c02ac15407c83841a00cd064828013a08c03e81b00b0055028010c082014), (294,0x1f20f007083701b00d7068028010006c0300140086030), (316,0x3a01700af0548298148028), (351,0x78033818009d04001fc0d80500218104078019), (353,0xd60661), (354,0x3fc1f20e106e035c140060), (381,0x4001e20ee0760340122070), (432,0x8003e41ec0e806c02dc152078), (434,0x2f814008003f01f20e806c030010007d03c01b00b80550218104040019), (501,0xf0068032014009d04601f40d8058028012408c0440218104032008), (503,0xa703380dc05e028012808c043), (505,0x3a01700b705782a4148028), (509,0x2f80fc04001fc0fa077036015407e03c), (511,0x2f80fc04001fc0fa06f036015407e03c), (515,0xab05001ac0c004001fc0de05e02c015c0a404602080f0060019), (534,0x6602400d805002180c0040008), (554,0x3a01700b0054822010a028), (559,0x7803401900a004e82300fa057028010c082019), (573,0x91047810c05c00f), (578,0x7603701aa0d0066832819208c), (587,0x3e41e00e1068032014009d048023010007d03601500a00490218104060019), (652,0x3401520a00488230110010), (664,0x1f20e105002740fa0500218104042019), (701,0x8003e41e20e106682c0152070), (712,0x29c0ff070837c19c06e028012808c043), (714,0xab03580ec05e02c014808c043), (810,0x7f83e41c20de06c0340140060), (812,0xa6830010004101e00e0060020), (847,0xe806f83601a00cf0658324188048), (927,0x78032018009004001b00c20500218104078019), (992,0x2e20fc06b03000fe07d03881b00bc05802a810c082019), (994,0x3841aa0cd0500274086034), (999,0x3e41920c205c02bc1520a20490228110028), (1003,0x1f20c906102e015e0a90510248114028), (1005,0x14007c832418009d04001fc08604101e00c0040019), (1007,0x8003fc1f20e806c02e016e078), (1015,0x10007f83e41b00c905c02dc152078)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29b00ef81de4034e09df05d682ecc01f600a08203c0ca4182a0be9050b82fac02ea03590028826e40dca042f05e6807c41126033984bc81d4a06530be9050b82fac02ea0187017980d6400a209b9037282e04143206ff005c8303c085e0bcd00f88224c1a16024903af8189c144203a9024f813ac19260cc503e6827c40ef209df0172c03ec1ad101f1850b82da413a60c4f0626815f4068a01f700ea807c413420a1d03ad836140e520493051a8095e065209e68124c10bc00a209b9037282da413a60c4f06268224c0ea6075f00f880a64059e02e500418053e13420d8503f3402e6143206ff037282da417d20b8105168224c1a16075f00e88189c075207c706f98324c0ece04eb024d8127c0bd5005185f582fa400a2014f050b802e403f601f700f18001403e601d7051682864143a0893062381bfc1a16075303ab8189c0d9e06e70361818ec144a0df3024c81dec02ff022900ba402e6029e0a1700288007417c60b6905f682fa413a60c4f062682684187e068b0007809240d9e06e7036181bbc144a017f0516832e40fce049106f4830b413be0c1f05e280434184e0c23012b81c1c0dfe0a19060a80724143a0479023e8279c04c2077b06f981e7c0f2e0a35020e802e204c30a1904ef8285c17d60bed05f4805d4030e01b1005082ecc0339025784ef828b414420bef05f482e0409d60ca1066281f0c03a209f103bd80a8406ea07630110c08840429017f850b82fac17d201e100bf8286402ea0229024c40926029e0a170028826840d160c3f00078007417c60bef05f582fa404ae01d305168303c085e0bcd00ea805fc03e20a1d03ad81c840e52072b0512828d404c2017501ac806340492040701a24074e1342068b0449806141972075f00e98077c09220a1d050c818f404e30d0b03134095e029e0a170028826840d160c3f00078007417c60beb05b482fa413a60c4f062681be40dfe0a21050c809c403c201df00e4828b4143a0893065c81f9c0eaa049106f481ca40c8a047904ef828d41be609e705e280434083a012903bd8050c0373018d00ba4053e00a2001d05f182da417da0be904e98313c189a0681036f8125c13420c3f070d81f9c091e0d97051682efc192e0c930655832c4181e042f04f38277c021a01b9050c80784039a01e7050e811cc08fa0c1f0081828840542047503818095c06720e23032081d5410ee0a35005cc04a40286014f00d7802e4174a019c812bc28b4085e0c0f05f18095c0eaa0877051a804a4065201430298c0d5c068902578516810bc181e072b039081ca4144a0a35012b80ca40f820344823ac2e0409d6075b0615819040c1d01b985168274c16d20c4f06268386c187e0681037f806e40c46062b00f0807340c1e0639050e406e60dfe010d0516810bc181e09d305b48313c189a0e1b000e82f8c17d60bed02ea81764183e0c370238811cc08ea0e23050e80d140f12035d01af81d6c03720499039382892092f06df002881a04003a0be305e5801ec022a0497044d8224c10ee0a2d051a807dc03ba01eb03ed828741432014b01138311c0dfe075b039082894093205d50311834940c6e046d06508183c0c2209df03338001c0f0604b103b1827c209330bef05f48288400860257010dc084c04360210824bc0144022a007b036f81a04003a0bed05f481d4c0eaa06f9038381bfc0e060a21050c8305403d601cf05b8828b4143a019d03bb81ca4035e03e7051a823ac083a0364808ac1b7c0d0201fd00f48076c145a0a19050e8224c0eee0c47037f8342c117e006583af80176075206268028c007417c60bed05f480174144206f90367814c400a208930032819f40ea60433008a826841796006f00d7816e4188e03f7822e8305416e2029b00d34045600ba0a21037c80144112606cf0298801940cfa075302198007417c60b6904e98313c189a0c3f065c8386c0fce0bcb048b801bc05d201af02dc401960df2001d05f182fac16d20be904e98313c189a0a17003281d4c0866027d008a82684187e000f03f3805e41bd2018d04ef80fae178a03878086804ea022b0433000e82f8c1796045b00c6806c4027605b9007e81f1200cb067103438286413420c1505e58001408590051802e828840d9e06f905f582fa4145a0c0f021782f3400ca0051061f80454142e045f000782894049a027d01f54045600a20c3f0032828b4179a042f0607814c400ba0a2103678007417c60b6905af8274c189e0c4d070d8016400de0357019e80d040f060115018a8277c196204990163c11c4183e0c7d011bc12b411e1011584e982da4189e0c4d070d830fc17da0be90303818240baa05dd050c8307c03420c3705b88125200a30065051682f34085e0c0f029880174144206cf037c8007417c60b6904e98313c189a09a1024b8285c00a2005902dc8311c0baa006f01ab8051c067a0783030381844000e0c33001c8307c16e201030077c32840c45006f8367804ec0fb60113007e80454021a0a3504f88277c10ee07e1022540166145a0c0f007740146092e0a1704d080194145a0bcd02178303c0a62005d051081b3c0df2001d05f182fbc17d6075303ad80934110608770512828d4058e07db01ab80524048e03e3019e80d040f0600510131801640462038701c280fdc13ee03d703f1820b4022a058102c18277c0006042d03f8801ba00a30be3000e810bc179a07db01f18091c02920a2504d08303c14420bef05f5808dc0472005101bd80e1c07ee09f701eb81f8c105a011502c08160c13be00030216801a40fe305d5025a812ba092f09a10032828b4179a042f0607814c400ba0a21036781be4003a0be305f782fac16d209d3062783134000a042d024b81fc40ea6075b0126821dc144a0a35013080b1c0fb60357012380cf40682023703c180c540652005104ef8279c13ee046102c081c420fe305d5062381be404fa096504968188c1942066703eec12c4096a09f1007e819960276053980a4801a2092f053105168303c179a09a10002810b4188e0065021780174092d) (ReplayFast.packedGroup 3 0x1d380f18074c145901c9860a8285c137206e505f782fac16d20be904e98313c189a06f90383828840652022b00d88085402f6037500e48078c13e20a1d04d08164c1c050329837f81c1c16d20bed05f48274c189e0c4d0203407c6142e005104dc82fac16d20bed05f48274c189e0c4d00ba806c406520c1500f881c1c0dfe040780cd8068c134201e106c281f9c145901f181948305417d20a1705f5805d4036203590028826e40dca040700ef81d4c11360893051682f3403e101df80ef816e2080f0be9050b82fac02ea02290028826e40652069105c0813ac198a09f106498305403620187037282fb4080e0a2d044981d4c1a5e))
def a17 : List (Nat × Nat) := [(40,0x7c838414009d03e810c082019), (44,0xa683e41e00e106482740fa0500218104040019), (46,0x1de0ec06f83701a00cd04e8230098043), (50,0x10007783b01c20dc06c034019a0a004e8230098043), (55,0x2800f907083541920c004e820008604101e00c0040019), (92,0x3e41c20d0064028013a09904601c0098043), (119,0x3701a00cd06202f411804c), (138,0xf9070832414009d0308144086011), (167,0x3c41c20c205102801320920460228086010), (191,0xaa83200d00580248118088008), (220,0xa083200d00580248118088008), (228,0x1f20e106e83401900a004e82300fa06802c0134086018), (233,0x3e41c20dc06c02801180700288134092043), (239,0x53019807d0308134092043), (248,0xf907083401900a004e82300fa06802c010c082008), (269,0xaa03500fa05802a8148088014), (272,0x9483500e805c02c01540a4044), (283,0x6a832414809d046022010a004), (292,0xb003e41e20e106e034014009d04601f40e205802a8124086041), (299,0xae03f81c40de043), (304,0x3301900a803601a00b805802180e0060008), (312,0x3c41b80d0066832811804c), (355,0x6a83241840a90510274124091047823011408803881bc086004), (370,0x9402a00d004101a80c0052008), (404,0x5301c20dd050027413208c0360134092043), (412,0x2000f107083701b00d006682800e204d), (451,0x140060020008203c01800a4040019), (501,0xa0030010004101e00a4040019), (507,0x14c07883701aa0cd06482300fa0610280128088011), (588,0x2a80e106a033414009d03e815c086019), (664,0xa083c010007103701b00d0030), (668,0xa082600b00380100064028008), (818,0x60026010005802080f00700300100064028008), (1006,0x1aa0c004e826012a08002c010c08203c0180080032008)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x583061d8249c059f06ab026940936137206e500f88274c16d20c4d0627835fc17da0be906328319c0df207070381815940fce0a2102c982dc413e2019d01ba8092607ce03ce80e5c0144137206e5001f807c4035609d305b483134189e0d7f05f182fac17da0be905168224c0eee067d06f98182404920cf701268072c18ca0c67037c81c1c0e060565027381f9c14420593061d82dc413e2019d01ba80f9c079e043303aa818fc04a706ab02fd4072e17d60bed03a981d7c059e063f050e8072c0b7201c700e080ccc0f360a348126c1b94145a067d012481ddc1126061d04e982da4189a0c4f06bf8311c0dfe066703f381d4c16e20115023e407c6182a0c0f050c828b40ce2024880d5c00fc00a209b9037280e3c03560249016a807c204930a19037f8311c145a089303bb837cc1a16006480f8c01441372003f01c7806ac03e2024d024f8288417960a19037f81b94085e01f702f5807c403ee042f0028826e4007e038f00d580934093a09f1024f8288406ea04a105e5828640dfe0c4705f782fa40422035f017c809240679024d85e5828640dfe0c4704dc8274c16d20c4d0627835fc0dca0beb05f482e0408f2033702b28139c09d609df00888164c194209f1031182e640baa05d905108307c09820a2501298093403ee02d50050812a6030e017c8126c324c19420a2d04498395a03e301ab050c81bfc188e038f0028826e413a60b6906268313c007e0d7f037282f8c13420d97020381f9c177e0c970649832c4145a062303338277c085e02d502ea81764093a04a105108307c13e203750238803ec1732034500e4c0d4c018101ab81c780144137209d305b483134189e003f06bf81b94170201ab04d0830fc080e07e705df8324c145a042f00f080b5403e101ab81c7800fc00a209b903728007417d60bed05f482f2c16e201e3023e811e4066e056504ef804440b06059304fb827c41732024d00d080724035601c700508029c0f0602d50049828b413ce089306f9812a4121e079d048580fba049b09b9037280cdc13be056502c9827c41732058304fb8044413a60b6906268313c1afe04e70625831440dfe09650333824940ea60c8b06498226c112608770126828b4146a04d3016a81e8c024a0c39061a8279c0c7705b702a64072613be01e305b882f2c137206e505f582fb417d201a10216806ac038e008300508029c0f0602d50049828b413ce089306f981e740eaa07a103cc807241439038f801f80144137206e505f682fa40d02067d0335819fc145a0a1904d0810bc179a02d505b880ca6067a00b981ad80682007f005104dc81b9417d60b6905f48274c189e0c4d050b802e4007e0c0f021782f3403f202d501c7815f4067a035900bb80ca41432067304d080024001a047904ef8126c093e059d060f8288409c204c1020ec094c1449032985f480144137206e5050b800fc05aa00b900fc82fac181e042f05e680e3c067a035900bb80d7c06b6035703208007417c609ab04c982da417da09d3062783134170203290348813ac08f2033706628268413be09f103398361401f605b900d18137c02760143014a8160c171a09f701e8c02340236009081c7c285c137206e505f582fb417d2067103438286413420b71023e8068408f2031f80d8805da007f0641005c8285c00a209b9037282f8c17d60bed05f482e04145a06890449819c40cc60687050c8287413420c1505b882f2c0342047d00d88071c035203e70061811e4066e017900bb800fc085a09df01c780c7c0052008304f3832b40c7606f9038381cf414420253051281b0c079e03d1020e828d4100607990190820ac1066086b06838164c107e07f48361c0dd406ee09f10322c164c1051063b8516832b4143a0beb05f682e0409d607590650818ec0f950641805c8285c00a209b9037282fac17da0be9065182dcc192a0c3f06238319c18c209a1050c811e4066e0bcb00fd83054085a09df00d08020c036201c700d4805dc007e02d5018f828b41126066303ac81f2c143a002904f3818ee064207a100e4c28d4029f02c900e0402e6142e005104dc81b9417d60bed05f4802e416e60c3f06238319c18c209a1050c811e417960c1500f1810b40342008300d881d4c02ee0893016a828b201730a170028826e40dca0b6904e98313c189a01c9016a828b40172089303bd837cc0c3a014f060a8285c137206e505f582fb417d20b8100f182dc408fa0479027581be406520a2100d88071c02f202530133828940eaa0721039381c8c143a0a35031cc0ccc0381061d86508324c0f85033784dc82da413a60c4f062681674062f0ec1026f40b5613720b6904e98313c189a0317018a8277c0b3a0ec102998138409be0c39024d8307a03930a170028826e40dca001d05f18072403aa0bcb016a82864017206ff0607810bc03ee0337024f828840bd702530133828940ea60893012640cde142e01f7037f82f2c137206e505f582fa408f2066700bb8328419260cc501ac8063413e2033d01a38224c066e075303e68020c0ef2013b007d8277a05ab0a1704dc81b9417d60bed05f48305403c60b71023e811e402ee035900d880ca4034e02d503a98226c1126033d0516411e608f209b8823ec305417da0be903488127c04560a210239c0a84034d01d5850b82e041342040705df8324c19720a2d0607810bc03aa01e100f8c0cf406b6035f019481a4409d501d584d08313413a60b690627836141b2e040706498325c17da0be90629828640dfe062303338189c0936049f060f817ac08e60cd5030e40726142e005104dc82da413a60c4f062682e0403e201c9050c802e40dfe0c0f021782f3408fa09a102038361419260cb906cb813ac0afa049b00ea8307c092f0473050e411f6142e0beb05f4807dc0012017b02be8277c06b201d384498342c0ef20cb301a380cdc116501c9850b826e40dca0beb05f482e04039201d300bd808a40d2204eb06498101c08f3000900068277c08eb059d026f4101e16d209d30627831340e6209a080e9c078403a5) (ReplayFast.packedGroup 3 0x49f077102708126c0d220c1f01278130c097e023101c2827da08f30a1d00e6812aa06730877051a826e40dca01f105b48274c189e0c4d00f380ce410360a1d01c7c0acc09f1033980f3826e40dca01f104bb8209c067a077101af81a42066706ff062380934137206e500f882fb417d2075300f380a6c12fa097b0199825dc067a035b01af8069c0d220b7103338324c080d033384dc8274c16d20c4d0627835fc0c0e060902ea8176414420c1f0361830ec079e04e701f481a42049b09b904e982da4189a0c4f06bf81b94112607770304809340dfe03388126c224c137209d305b483134189e0d7f03728312c049a075303af8079c0b72022b03488159409ce))
def a18 : List (Nat × Nat) := [(31,0x7c83841900a004e81f4086041), (92,0xb883300d8050026812808800c), (167,0x14e06f83380fe06e028013c094046), (213,0xf9070828013a07d0360124086041), (228,0xb882d00e803c01c00d4048014), (229,0x7c838414009d03e81c0086041), (233,0xb803e41e20e106682a410007103601a00a0030), (234,0x7083401900a004e826411807d034010c082010), (248,0xf907083601920a004e81f40da043), (292,0xa683f010007d03a01b00b803c), (294,0x3e41e20e1068032414009d04001f40e204d024010c078018), (295,0x1c20d806b03241840b8051028013a099049022811007f03e81780ae0520268118086018), (297,0x73037c19c0c7061025c10c046), (359,0x6f831c16c09e04b824810c016), (362,0xf906c028013a0710348124086018), (395,0x3601840b8054828814009904a0248114018), (399,0xa683200d00500248118088008), (404,0x78033010007103601a00a004d025011006000c), (409,0x10007c83841a00cd064828013a08003e81c409a04802180f0060018), (411,0x7c83601520a004e8250086018), (412,0x2020f907803841a00cd064828013a08003e81c40c204d024010c060018), (455,0x3c019c08003f81c40d8061028013c086030), (488,0xa0030016808203f01b808403c01c00c004802000a), (515,0x6802c014009d04c8230086010), (526,0xd602c8154092043), (569,0x14c03e81b00aa050026812808800c), (570,0x7c83601520a004c8250110018), (572,0x1e00df06702000fe0710360134086030), (587,0x91047821c09c043), (596,0x9481a00b00500248118088008), (782,0x2000f1074034017a070), (796,0x14e07783380fe05e028013c094046), (797,0x7f03001740b605802bc1540a604f023807c02e), (802,0x8003e41e80e806c02d4132078), (865,0x2000f9074036013207d03c01d40aa043)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25502ec800840736033d01af80ec41316049901c88045c0ee1039b868581eec0c56063703af40ace14620a2101b582f34181e042b05f182fbc17d206090164809a40532021501af8089c0566033c80bec2f3414620bef05f5809bc02fa033d04b9802b40eb60a35039081cac07360a2480bec28c417d60be901ac80ec402fa0391000280e1601fe011704dc827c4093a07708125c00fc1462005705f180074085601c700888287403b20c0f003182f3416d20b5f04e98313c189a0b8101ae8307c0be2024b01a38311c0baa060f01c28188c08ba0ca1019e813ac06ae049f04dc8044c07b7007b009d40e1612ca096704b4808b2068f0bed05f480e1204970bcd05f782fac06b601af012580cf40566060904b9802b40eb60a35039081cac144a025f01bd808e205670bcd03be81eec13be07530087807360106013a8088c2f8c003a003f0518810ac038e0c0f003182f3400ae0b6905af82fb417d209d3062783134022201d900e680d6c07e202b301a38288406ba0c1f02f88183c0baa0385850c82dc40341035d862181774020604ad064c810fa068f0c0f0518810ac06d6034703ad8190c0591034784c080c9e053208ea8164c02b40db60a348159c25b412d6096f0116c02b403ff08a103a94076616d209d3062783134061e031303048181c0be205ef060f828940bba05d9002440736067a034704bf80c9c039700ad051a4071e179a0b6904e98313c189a0e1b06bf81184137209df0089801ec000e0311009d8052c028e00a1805080456176600388088c00fc14620c0f003182f3400ae042b000e82f8c022a0113003d804ec029203a500d780714044e01ad051a802b40502011102dc8318c038205d5024f812d40962006904f8800140006036d03038277c0f0a039080e0c288406d607ae80d6c2fac17da032700e080acc023702c903ad40456007e0a3106078018c179a005702158007416d209d30627831341372011503b88126c093a049f02508307c13e2036d007f8046a022b09b9001f828c4181e006305e68015c0856001d05b48274c189e0c4d008b804540936049d024f81284183e09f101b68046e035600ad008d406ae14420be305f782fa401060299009d806a6044e020e808dc28d4064e0a2105f782fac17da0be906258314c0ea6075b025580b240f7601c1039b80d74045a05f301a38084402da0608808ac00fc1462011704dc8303c00c60bcd002b810ac003a0be305f582fb409ce04d904fb80444015a075b051a80c9c0592012500e08071402850111801f828c4181e006305e68015c0856001d05f182e040106013b00d780f8c0b720c4703338030c19420cc504f880db4079e029b014c8188c0baa0a208056c1d4c0e76075a802bc00fc1462042b000e82f8c11ba08db02b68294414ae0a6105338260c164a08df05f582da417da0be904e98313c189a0b81062981a040cfa066b033f8197c145a0a1904d082874181e0bcd05b88068406b601af00d88071c035203e702c480cf4068209df018980cbc064e032d0230828d413ce0ca703888045c0286013b06d0816d400f609b9023e8163c0afe09f104fb80db402360987056182b2c15ae0ae3057882bfc161a0b1d058b80a54079e03db006182fcc191a01bf0028c00b40a8d003f800e82f8c139e09ab04c982da417da0c0505f48274c189e0c4d05c080144137206e5001f835fc03e201cb021782f3402220681033e819ac0cfe065f050c82684143a047d05b880cdc0aca04e700d08277c0b42058302c980d6c035e01b100e3806a4035a03e704fb827c40b12033d01a08050c02760b9903c180cbc064e032d06d08049c0236008305de828d41b160877005682dfc052a0057037c81c0c144206c301e74015e10ee09e704fb8287417d60bed06268312c09aa0759051281cbc00ae01bf0269800b418720da28088c072c00a209b904e982da4189a0c4f001f835fc0dca0111050c8311c0dfe01cd00d581d4c0ebe011500ff8076413420c97050e81254049f063d0313406ae039a0111050c8311c03960bcd021780144137206e5001f807c403560b6904e98313c189a0877051a8093c0aca066704138324c1036040700ee82872049f09b904e982da4189a0c4f06bf8007417c6049b024e8307c13e2022504fb8039c024a014300a88093413be078102ce81824048b0c3b0270408960b060217825f81382039b0111050c81bfc188e01cb05e6810bc00a209b90372800fc03e201ab04e982da4189a0c4f06bf8007417c601cd0303818240baa05d905108307c187605f3027381384144a04a102ce816840b0609df04fb8093406a6015101128091407c2021700a180944024a0753043b828d2039b0111050c81bfc03960bcd021780144137206e5001f807c4003a0be303bb81e040f0609df019e80d4c06ae024d02b2807340665024d85f181274093e04a104f88288401f70b99007d8079e06ea00c080e6c311c137205650333816841926013b00418101a022301cb05e6810bc00a209b90372800fc03e201ab05f180934049e01cd03c18044403ce0dff02dc40736137209d305b483134189e0d7f03728181c0c12038500f58073413420a1d061f812540be205ef060f828941856056502738160c11ce09f681c2c26e40dca01f1023e81594070a059304f8411f60d22049f01158004c1441038584dc8274c16d20c4d0627835fc170204e7061d8307c188605dd0061828840542037501248004a02230be30028800fc137206e500f8806ac0396042f05e68093c049a001d05f682fa40f060111050e80734067a035b01af8068c0d22070702b280cce104e07528088c1e0413be076f04dc8274c16d20c4d0627835fc0dca033302b28139c022205830413827dc0eaa0721039481cac144a0057051a8289417de0beb00928050c0673024701c2808c2066709d305b483134189e0d7f05f48126c093e0c1f02f481a32049f024d04dc81b9403e209d305b483134189e0d7f05f782fac0dfe0333043b828d40672075b023c8206c0e42072b04138093c1449) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x49503f38123c19260cb106558277c13ce03110087804440e0e06ff03c68286407e203df01f180f9c033a034500a182ecc014b00b3005240446007e0a31008780c44187e0bcd0607810ac003a0be305b48274c189e0c4d05c0813ac0222035700a880d14049a047104dc8307c020606848088c050c027601290040c0b640395006385e68303c00ae003f0518810ac003a0be305b48274c189e0c4d05c08018c022209a1061f8386c0fce048f0649832c4195604eb04ef8279c0622010f019e80d4c06ae024d00a1804ec1372012900408072a0223003f05188303c00c60bcd002b810ac003a0be305b48274c189e0c4d00e380444143a01d901258288406d6017d0159817c40bde0c1f05128310c0092) (ReplayFast.packedGroup 0 0x167))))
def a19 : List (Nat × Nat) := [(31,0x3e41c20a004e81f4086041), (40,0xee05f02c015e0aa02780b802200f), (43,0x7083441920a004e81f4086041), (49,0x1c20d8064828013a07d0388140086041), (64,0xe106e03601a00a003f0144086021), (80,0x94044015009003401400700300148080022008), (82,0x2500a803781a007e03801800bc052024), (86,0x3fc1c20dc06c0340140060), (89,0x1c20d8068030014009d048823011008003e81e40e206c028812808804302080f0060010), (125,0x13405a01f40aa04101e00d4052014), (138,0x8802400a00300128080022008), (141,0xe106e03601a00a003f81800be04f), (212,0xa083500e805c02a8148088014), (213,0x6a030010007d03a018408604101c00c0028011), (214,0xa703841b80d8068033814007f038814009e043), (224,0x5501c20d405e028013a07d03c8160086019), (227,0x64830013a08904001e40e20500218104078011), (230,0x14006002000c204101e00e0060011), (236,0x6c034019e0c904e82200fa07903881a40a0043), (243,0x13405a01f40aa03c01c00d4048014), (255,0x7f03f01f00f007083701b00d00600280100060), (267,0x6c02e016e0a004c822010e018), (274,0x7c836016e0a004c822010e018), (278,0x3f01f00f007083701b00d00600280100060), (290,0x6c031c1700a004c822010e018), (294,0x9a027413209503e810c082029), (295,0xec06f83701a00cf066823c11804c), (356,0x7c03841b80d8068033c18c0a004402000e80710300154090043), (403,0xbe03f00fa07903601840aa041), (409,0xf907483841b80d806802e4140060), (412,0x14106b01fc0bc057029011806e016), (419,0x2980cc0360140086011), (430,0x7083541920a004e822010a004), (450,0xe1064828013a0790218104072018), (493,0x140060020008203c01c00c0032011), (574,0x66027413209503e814009a043)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x113002b8285c08560b6904e98313c189a0a19060a802cc03c205d304d0807f4197207e7034380796092201e5061680db4183e09f1010fc3314020501fd850b828b4179a030f02be4079613420a17051882fac16d20be904e98313c189a000f0247805e41bd203a700c98277a03c30a1705f582da417d209d306278313403ca01e300f08003c13420a2d01ec832e41bd2049104ef830b4178a031b060f805d4020601870662805ae048209f08059c2864187e07ad00f18268200f70057050b800fc1462028705f782fa4144206ed01b581ad400f6021103018010c1431007b801f828c406d60113002b8285c0856021f01d5808ac07d2039100c980c3c13be0a2d00ed801ec14320013060a80a8403be01e50475822240ead007b85b48274c189e0c4d0623819c40086000f0034801ec1342006386f481f9a00af003f0518810ac003a0be3002b8018c0d9a06e1036081b8c144209b9051280dac0226011f0113808ac02d60c47005980676179603da80b5c288417da0be9050c830540542019d05b982dc40165011f851082fbc17d20215024c80a84143100b385188288406d60b6904e98313c189a09a1070d81f9c091e0a2d0649832c40f5e09df01d5801de062203908031c2da413a60c4f06268018c145a007704d0830fc1c3603d8803bc047c188e011f05e58018c145a01db00b5800fc1462042b000e82f8c16d209d306278313400ee0e1b06bf826e40226007b0003804ec029201470059800e414420b71022e4047e1796006305168076c02d60057001f828c40856001d05f182864182a0b7101a3806bc0496011f0041804ec0226011704dc811f40ee1011f80ed800fc1462042b05f18260c164a0b810629802b40ea60a350444808c4023e01a7858b82b0c163a09a50565401fe15e20ae2803bc274c16d20c4d062782d7c00fe035d060f82f2c00c60a2d00ed805ac00ae003f0518810ac003a0be3046e8236c0ada0a51052b8298414ce098305928237c17020c530685811740baa0485060a82dc4034e01e900fe80a2c05360295005681d6c162e0a3501d482c74161a0aff057882b8c15ae0acb05618047c0496014701f180f5c07720987003b80b2c052609df01598183c00120909001c40ace18960c5302f8817cc0e6d029383be832cc0f91028b860a82fb417d209d880fec25f403b901e981b680dbc13e201cf825881a82034f0c1505f682fa412ea02a104eb823aa00ff0bcb0031828b403b6016b002b800fc1462042b000e82f8c16d209d30627831341442036b00fe8342c034e01d1031381764183e01e9014c802b4146a01cf012580544044e028b0137801fa05170a21051882fbc17d202110021826e4094204e7026f81364022e09f70107c0df4135d01e98031828b4007e0a31002b8076c02d601fd06858288406d60bcb02158007417c601e9017c8089c049601cf051a802b410f600830134802dc0ebd01a7801f828c41442036b05f782fb417d20b81060a82dc4054201a7011580f9c041e08eb04918030a03fb0a2101b58286400260c15015080f9c09fa08eb0134807761112075280edc00fc1462098305928237c11ba08db02b68294414ae0a6105338081c16d20bed05f48319c0df20707037f81c0c14420a19060a80cc411d607e701f382dc40339016b8031828b400ae003f0518810ac003a0be300ee805ac033309a1061f81f9a02d7006305168015c007e0a3102158007417c60bcb00fe8311c1a160199022e8189c02d6024b00e7828d4015a087b00ed81d7c04eb0729050e405ae13a60b6906268313c03fa0c470031828b41a16019900e881764183e003f0518811741442036b002b8189c17c6001d02158077417de0be901d280544044e01e9016b81d6c0752016b01088010c137204a1033381dc41926011703e4809560efe039080b5c05ac00ff0275012a801fc13720a250126817cc13be023983be8182203d30a2105f782fa4042a020f013a801fc094209b880e7c00fc14620a2101b5828b408560be304c182c9417020c5300948047c13ce0ac3065682b2c15ae0ae3057882bfc161a0b1d058b80edc052601cf01ea822240f8e03a903af4073e14420bef05f682fa407d203ed010a80a2c04d202c103ad4066603fa0bcb0031828b400ae003f0518810ac003a0be304c182c9417de0bed05c08314c182a019900f48073c015a075303ad82874146a0889039081cac144a037b011c8092c023e0ac3056582b5c15c60af1057f82c34163a0b1701db80f4c04c703ed0145408e6144a042b05f182fbc17d6024701f1808e411d603cf01318288406de09b9024f8399203fb0bcb05f180074007e0a3102158015c00c60a2d00ee8260c164a0b8106298286416e201e900e7802b40ea6075b050e828d41112072103958289406f601fd011882c5c163a0b0d057f82bc415c60ad7056582b0c023e024b803880e1402850231850c8305417da0be901db80a5408c6019c80fec289414320c1505f782fac16d20b5f05f682fa413a60c4f0626806bc048e019d011c808c4054202630510826e406ba049f060f807ae098604e680eec28c417de0beb05b48274c189e0c4d070d835fc134209b905e58044c00f60007009d80524074a024700ee8286403d201cf005681d6c143a0a35039081cac144a037b0131808e203bb09b905188311c1a1600b305108121408ba05d500f1807a4039e00ad03ad82874146a0721031b828940c22037b01318072e0efe03928059c26e40086027500344018e00ae003f0518810ac003a0be305b48274c189e0c4d05e68018c01660e1b06bf81184134209b904ef807ac03fa01dd0089801ec06220a19050e804ec0dfe03a5005681d6c146a07210512805f606f60111813180e4a01670063002b800fc1462042b000e802cc03ee01eb00fe8077414320a1d062381bfc015a075303ad8044411420d0b03dd8189c0c6e06088088c28640dfe075b0623828c419920d1103588189c1442063701b580b2201670bcd0607800fc1462042b000e82f8c17da0be904d0830fc0165) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x36d0118c27c4198a01f58258813aa00c709a105b48274c189e0c4d018780c6c145a006304ef4078600ae0a17001f828c4050e00b3062381ae4144a01e5033a8003c03c206f90089810ac003a0be305f582fa403ee019d051680e94031a01f500ba83314063a09f1030e80db410f6079101cb40796007e0a3100898015c142e042b000e82f8c17d60be900f282684000a02308125c063402f101e580598311c007e0a3100898015c142e042b000e82f8c17d60be903398117c001e01e50118c05e40457018d00ce4078601660c47001f828c402260057050b810ac003a0be305f582fa4182a01e100fe819c4001e017900c680674134201e5865c828c416d209d306278313403ca07e68059c00fc1462) (ReplayFast.packedGroup 0 0xf0c311c03ca067500078078400c602a180ba80e9c0722))))
def a20 : List (Nat × Nat) := [(43,0x3841920a004e81f4086041), (49,0xe105002741180790348124086010), (59,0x17807c02000f20740388160070029), (61,0x1c20d906a028013a09803e810c082019), (63,0xd60689), (89,0x1c20d5066028013a07d02c010c082019), (136,0x17807c02000f2076034015c070019), (143,0x5501c20d405002740fa07402c015c086019), (181,0x12805a02a00f206802180c0052008), (190,0x17807c02000fe079034015c070019), (204,0x3c41c20a004e8220086010), (206,0xa0030010004101e00e0032011), (211,0x37719341b405a), (229,0x2f00f807883a419208003c81d80b0038), (231,0x7a03701b00d506202d413a054), (237,0x7883841ba0a004e81f4086041), (238,0x7e83c41c20dc06c0340140060), (240,0x1f00e106e03641aa0cd064028013a08003e81e40b0057024811808804302080e0038019), (244,0x1b80d806a831013a07d03c81d40a8043), (245,0x6c0280132094044021c030017), (250,0x6e03541780b5050027411801c), (254,0xf006402000f206c02c0140086041), (263,0xf806002000fe07903a016008203e01e00e006e030), (271,0x1c20d505a828013a085), (277,0xa4830010004101e00e0032011), (280,0x6e035414009d046010c06801c), (284,0x7883601a00c906302a4110048), (293,0xa083200b00500248118088008), (298,0x2f00f807883a419208003c81d00b0038), (305,0xbe83680f405e02e016c0a404a), (314,0xff070837c09c043), (325,0x1f808003e81d00b8050026810c07800c), (329,0x3c41dc0ec0680324152070), (336,0x3e01b80d5064028013a08c04001f40f206802c012408c04402180e0038008), (345,0x3f81be0c9063827410e05e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x129029b80e5c13ee0c3901bf8139c0d7e0a248049c26e4093e06d9019b401ee04fe027b019b828c2001309b900f982fac17d2031b0004828c402f206d9012c8139c00af04c1051240036188e09b9024f82e040e1204eb06498322c194201f3004182f2c17d60b6905f48274c189e0c4d06c283b04001a0039001d8277c02f20bb305b880c6c014e0315013f8096414620a2d05128015c098a058302724015e0e120b6904e98313c189a0c4b0628827dc0126009504f38015c0bc20c1f0616815240a9a07990031c049c0b6d005784f38311c16d20623021d8196c0f260a1d0016c00b40a91001f800c826e4000a0a2905b48274c189e0c4d000f809fc04f602590133828c4144a0a2102d081294093e04e507608131413be00ed04fb4007e003209b90002828a403e6008305e5810cc003a0be305f582fa4007e0179000f8003400ae09f700728039c027e09f1017883314093a0489016d4015e137209df02cf800141452043305f782da417d209d306278313400ae0c69063280a7c09d202db025f80bd405f20c1f02dc831f40e120a21010a80dd406ee05ce802bc26e4000a0a29021982fbc17d20b81002b828841c3e0299017a80be4042605b9010a81284188e03750085813aa00af09b904ef8167c16d209d30627831341702049f02748137c097e06d9060f828c41886031d02758324c0421003f84dc80014145201f3004182f2c0866001d05f18260c164a08df046e8236c0ada0a51052b8298414ce020705b482e0405e6018d00d880b6c1c3e013f02dc80a7c144200e506238127c13ee04eb02c28331413e200ff028381c2c146100198002828a403e6008302198007417c60b81022d809f405e6018d00d880b6c1c3e019d02dc80a7c144200fd0623808c2000b001d05f182fbc17d60be9001f828c408560057050b8018c003209b9008980a1400f6030f00f2828b4033a000500ed80634048e017900fd8075c03e60a1d005681d6c034207a6803dc015c142e003f051880064137202850089810ac003a0be305f582fa400f609a100ce800140371007b802b8285c007e0a31000c826e4050a0113021582fac17d20c3f003d8288406d6039101d3805ec02ea068b0007401ee187e0057050b800fc1462001904dc80a140226042b05f582fa4170206f90059819cc001e02a0800cc018c00ae0a17001f828c40856001d05f1826ac13260b6905f682fa413a60c4f062682e04021e0019013d8060404be02850137828941442049f00928268403aa007b06c281a1c0ce6068b01ab80d6c09ce0a2d050c81314179a01a304fb8050c02760295009180f42011b0091004640496024a0057050b800fc14620019013782884093e06f9012f82894050a0181013d8018c021e042b05f582da416be0be904e98313c189a0bcb00b5828b401e20c0f00fb80d6406b6034700bb8311c0cce000d00c3c326409ce04c1073a8307a02d70a1705188045c146a01a100b580024001a09df027380a1c098a039901be827da02d70a17051882fac16d20be904e98313c189a016b00bb83314030e09f101b68349c13ee04c5027383b04048209de80d0c1a2403ae075b03908287202d70a1705f582fb417d20b8102758199c16e60a19060a8078c063e01a08092c015c142e003f05188006404de0a21024f81be404be0a2501428060404f600630087810ac003a0be305b48274c189e0c4d01d880e7c074a007b05e58050c01e20117051a8049413ee04c50273813941d82000d02bb805ac13bd0117843d8243201e30a2d06078020603ee033c803dc015c142e003f0518800640302042b04d0807540d0e068b05168303c179a033c800cc00fc1462006300878015c142e042b05f582fa400f6008101c880e9c02f60175016080064145a01f900ea4020600ae0a17001f828c408560b8101b580db4050e0a2104f88277c0df2049f066282f1401e204eb0333827dc187e0a19004082684182a01e300fe4043e16d209d30627831340226010f007f8045c13be09f1076080b2e093a04de8160c01ec00ae0a1705f582fa402f6017503448006403ab01d5061f8268201e30b8101b580db406de0a2104f88127c198a05770703813aa010301db003d8018c00ae0a17001f828c40856001d05f182fac17d200f1004080e440726036b01b680dfc06fa0a2104f882894146a049f066281c8c10f6066703af81d640d1207468040c285c17d60be901d280e9c0286013b00bd804940d1200808143c0dac06da036f0510827c4093e022986628078618f6058f02ac401ee00c60057050b800fc1462042b000e82f8c16d209d3062783134061e031b018e828b413be01db0760832cc0422012904fb801ec03ca0bcb00a180e94035e01e101cb80db40b6609f080f0c28b406fe037d0512828d40e46087b03af81d641a5e068902dc404a6189a0c4f04e982da413be012187608047e0afe07aa803dc015c142e003f051880c3c145a031b04ef832cc03b6031d05c08049402420a3504f3821ec0f3203210697837cc19420ca3050c81a2408fa04ea8031c015c142e003f0518810ac003a0be305b48274c189e0c4d0143801ec137206d1036282884144a036b003182f2c03c20c47008f80c3c0636031d05168277c0ce20d0b0760832cc0f86087b051a80dec042209af00948049413ce09f70113c15fc0e21021184ef82da413a60c4f0626803c4022e073880f0c286403c60048808fc28c41442036b050b810ac17d60be900f08078c143206ff008f8006402e9011f8510828c417de0be9008f4078614620a2101b58285c08560bef05f582fa40092017b037f8047e074e022901c88084401fe04a104f88331409f50063803d826e400ae0a17001f828c4050e042b05b48274c189e0c4d04d0830fc1b0a03f50031828b403aa0c0f00fc807f200f70057050b800fc1462028702158007417c6011300f08288400f6036b036282894023e03ab011380e44033a01e584d0830fc00c501e1801f828c402260057050b80a1c08560beb05f482e040df206b90512807840165) (ReplayFast.packedGroup 3 0x12b09f1007e804ec06ae02f100a380b6c05ba029b022e8188c145a066f032b8303c0682003b0049c06dc1439001f8514828640ec201de8006c002402da00050514807cc01060bcb02198007417c60b6905f68274c189e0c4d04dc835fc0daa049f02738137c09b209f70079804ec05e201af070f80b6c0b72029b014f81224188e05d5022e8328419920cc501ca81a84145a09f1066a8337c06f202d503fc40026000a0a2900f98020c17960433000e82f8c16d20b5f04e98313c189a0b81000c826e4003e013b01788052c074a014700c6806bc1c3e05b905108311c0e12049f02758324c19320cc504f8800341cea0c1f00048277c00f60093051880c7406da))
def a21 : List (Nat × Nat) := [(2,0x1c20a004e81f4086041), (4,0xc805002740fa069024810c082011), (6,0x1aa0a004e81f40d20490218104030011), (12,0xc805002740fa0490218104032011), (15,0xe006602000fa0580280124086020), (22,0xee05802bc1540a602780b802200f), (31,0x52414009d03e816009204302080e4030011), (43,0x9904b821c0ac043), (49,0x7f030017e0ba05b0278082037), (61,0xa9050027412806102c8124086018), (64,0x17007802000e206c0340124060011), (70,0x2800c005a01d008403c01c00c004802000a), (73,0xce037817c08600f), (74,0x3b01c00dc06a83341920c406002d011808003e81840b005002181040780300100064022008), (120,0x17007802000fa068024810c060011), (135,0x6c028013a09903c810c082039), (139,0x7f83c41c20dc06b8280132060), (143,0x3a01840b705802a41440990490228110028), (144,0x1d00c205b82c01520a204c8248114028), (148,0x3a016e0b004e8264086028), (195,0x6c035c1aa0cd06102f41440a004c825012408c0450220030004), (240,0x3d01780b50548264128034), (242,0x70828013a0790348124086010), (264,0xe805802741100790218104072028), (275,0x3a01840b705782a41440990490228110028), (276,0x3d016a0a904e8264128034), (323,0x2a413a09903e81e40ea043), (357,0x6c02e016a0a004e8264110018)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xa17036b800141452008305e5810cc003a0be30013807b409120a1902dc8305405ea01af01f380b7c0276013f011d80e3401ca0a250518827dc0f06062502c3802561016082c8013c0024142e000505148020c17960433000e82f8c19920cc504f88009c012a0a1902dc82dc4051601af01b6804ec146200fd008081592012b00270662827c418d20cc900048285c000a0a29021982f8c0baa009505b880a2c06da03750257828c2012b0009050b81754004e0cc504f8831a419920c9f06508000c0dae000505148007408ba06230516819bc0cae0c0f005980254017b07830189828c20167008305e5810cc17c6026b007e813fc00c3013b001cc0f8c079d00278662827c418d20cc9064f8328400060009050b81b5c000a0a29004182f2c0866001d05f18237411b6056d05288295c14c20a6704c182c9411be0beb05b482fb417020c53014c80a6c052202d1050c81174162e05d5051682c740d4e06a102148188c181e0b0d068b80de419aa066f032b82bfc0ff20a1d057881e0c15c60ad7056582b0c012a00fd009d8051c02a201c501f1806fc07ae002704c38031417ae0bb306b38018400710095864f83264142e0b6905af8274c189e0c4d04dc835fc1cea0d810036c139c00d30c3b060f4000e00120a170002828a401060bcb02198007417c60bef05b482d7c13a60c4f06268314c001a000304dc835fc0daa049f02738137c014e04d9064c8327c18d209f70079804ec05e201af016d816e40532029b02ea839d4085206a7060f8337c098206968001c2f2c000a0a29004180024142e000d02198007417c608dd046d815b414a20a5705308299c13060b25046f82da413a60c4f062682e0418a6009506308318c18ca049f0258812d4095a09f1060f803f40276035701788052402a201af016d80b7400d2006d02dc80a6c05220003000382e4408ba0b1704ef828b4163a0785060780d04161a0aff057882b8c15ae0acb05618261c01660c9105ce80304018e036d005e828c413ee00ed82c081eaa01670a1700018277c0f0a045d051681754000e00b3064b8120c0a6e0529061e8168c01cf06d30305402ce16d20bed03118105c0cae0ca702df402561796000505148020c00120a170006810cc003a0be305b482d7c13a60c4f06268029c19420c93064c8327c198a0c6904f8803f4027603570178806bc05b605b9014d81754012a045d03118000c000e0a2d032b8277c1cea0c0f01a0828740f0a0537060f80cb40a3609e68053c28a403da048903a7816e2001b00050514810cc003a0be305f782fa414420299005380b6a0013000505148020c17960433000e82f8c17de0be900f98002402da000d05108387c053200a7817880be40426013b009f8085401ca036b01ba80ddc13ee0a3104f8815e4198a04b302b281564021a03f88006c0014145204330041807cc0012016d000f805bc1796001d05f180034012a01ed024f81f72012b05d503848311c1452008305e5810cc003a0be30650833140129) (ReplayFast.packedGroup 3 0xa210134809ac04a202990136828c413720a2503c1835fc004e05650273816840b2604c1009d827c4183e01af01f180dd4188605b902ec810fc0c0e0c990336813ac145a070f0014c303c079d002784dc82884179600050514810cc003a0b6904e98313c189a04a1024e8126c13e20c1f01ba81304035605a102704001e00060009050b800141452008305e5810cc003a0be305b48274c189e0c4d036b8009c093e04b1025a812b4137209f1060f80a0404ba00fd0518828940276078302f980d5c028e015100d7816e40baa044503058184408c200070616830c4185e065703368277c007608d1050e80afc145a0b990014828d4068200c104f38200c065e0379041981abc10b20da28013c000c0012))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb6904e98313c189a073302f7818240c2205d903108307c000f0c2d03274000e00120a170002828a401060bcb02198007417c60b6905af8274c189e0c4d05c08000c000e) (ReplayFast.packedGroup 0 0x1dc331409d602af051281b1c007500b3843a8020e0f2e0df2801dc2874142e))))
def a22 : List (Nat × Nat) := [(1,0x5002740fa069028010c082011), (3,0x6f034019e0ca063022410e04e), (4,0x5002740fa069024810c082011), (6,0x3501920a004e81f40b00500218104060020), (19,0xf906c035c1a80a004e825411007d0218104030011), (20,0xbe03f010007d03a01c40b803c), (28,0xa083f010007d03a01b00b803c), (29,0xf9074034019a0c905a828013a09404601fc0c205f027012008601c), (48,0x7e030010007d03a01b00b804101e00e0060020), (52,0x31c1840a204b8248114084), (54,0x6c031c1840a205002641280920450220108018), (65,0x4001fe0f1074034019e070), (74,0x7c83d01d00d806b82e016e078), (83,0x7003541780a004e825010007d02c0140086020), (89,0x3fc1f20f1074034019e070), (94,0xe906481c40d2043), (115,0x7c83a01aa0c90630310110048), (118,0x3e41d00c205b82c01520a20490228110028)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1914 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1914 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1914 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1914 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1914 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1914 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1914 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1914 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1914 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1914 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1914 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1914 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1914 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1914 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1914 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1914 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1914 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1914 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1914 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1914 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1914 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1914 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1914 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1914 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1914 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1914 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1914 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1914 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1914 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1914 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1914 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1914 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1914 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1914 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1914 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1914 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1914 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1914 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1914 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1914 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1914 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1914 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1914 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1914 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1914 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1914 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1914 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1914 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1914 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1914 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1914 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1914 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1914 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1914 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1914 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1914 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1914 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1914 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1914 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1914 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1914 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1914 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1914 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1914 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1914 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1914 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1914 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1914 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1914 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1914 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1914 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1914 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1914 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1914 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1914 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1914 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1914 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1914 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1914 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1914 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1914 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1914 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1914 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1914 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1914 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1914 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1914 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1914 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1914 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1914 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1914 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1914 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1914 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1914 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1914 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1914 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1914 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1914 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1914 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1914 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1914 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1914 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1914 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1914 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1914 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1914 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1914 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1914 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1914 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1914 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1914 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1914 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1914 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1914 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1914 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1914 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1914 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1914 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1914 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1914 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1914 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1914 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1914 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1914 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1914 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1914 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1914 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1914 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1914 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1914 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1914 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1914 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1914 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1914 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1914 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1914 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 50, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1914 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8754) : outRef i%2≠0 → outRef i/2<1914 ∧ newAt (outRef i/2)=i := by
  by_cases he0_68 : i<4352
  · by_cases he0_34 : i<2176
    · by_cases he0_17 : i<1088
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
              · by_cases he15_16 : i<1024
                · have h := routePg15 ⟨i-960,by omega⟩
                  rw [show 960+(i-960)=i by omega] at h
                  exact h
                · have h := routePg16 ⟨i-1024,by omega⟩
                  rw [show 1024+(i-1024)=i by omega] at h
                  exact h
      · by_cases he17_25 : i<1600
        · by_cases he17_21 : i<1344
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
        · by_cases he25_29 : i<1856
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
          · by_cases he29_31 : i<1984
            · by_cases he29_30 : i<1920
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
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
    · by_cases he34_51 : i<3264
      · by_cases he34_42 : i<2688
        · by_cases he34_38 : i<2432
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
        · by_cases he42_46 : i<2944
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
              · by_cases he49_50 : i<3200
                · have h := routePg49 ⟨i-3136,by omega⟩
                  rw [show 3136+(i-3136)=i by omega] at h
                  exact h
                · have h := routePg50 ⟨i-3200,by omega⟩
                  rw [show 3200+(i-3200)=i by omega] at h
                  exact h
      · by_cases he51_59 : i<3776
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
        · by_cases he59_63 : i<4032
          · by_cases he59_61 : i<3904
            · by_cases he59_60 : i<3840
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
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
          · by_cases he63_65 : i<4160
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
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
  · by_cases he68_102 : i<6528
    · by_cases he68_85 : i<5440
      · by_cases he68_76 : i<4864
        · by_cases he68_72 : i<4608
          · by_cases he68_70 : i<4480
            · by_cases he68_69 : i<4416
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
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
        · by_cases he76_80 : i<5120
          · by_cases he76_78 : i<4992
            · by_cases he76_77 : i<4928
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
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
          · by_cases he80_82 : i<5248
            · by_cases he80_81 : i<5184
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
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
      · by_cases he85_93 : i<5952
        · by_cases he85_89 : i<5696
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
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
        · by_cases he93_97 : i<6208
          · by_cases he93_95 : i<6080
            · by_cases he93_94 : i<6016
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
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
          · by_cases he97_99 : i<6336
            · by_cases he97_98 : i<6272
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
            · by_cases he99_100 : i<6400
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
    · by_cases he102_119 : i<7616
      · by_cases he102_110 : i<7040
        · by_cases he102_106 : i<6784
          · by_cases he102_104 : i<6656
            · by_cases he102_103 : i<6592
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
            · by_cases he104_105 : i<6720
              · have h := routePg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
          · by_cases he106_108 : i<6912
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
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
        · by_cases he110_114 : i<7296
          · by_cases he110_112 : i<7168
            · by_cases he110_111 : i<7104
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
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
          · by_cases he114_116 : i<7424
            · by_cases he114_115 : i<7360
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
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
      · by_cases he119_128 : i<8192
        · by_cases he119_123 : i<7872
          · by_cases he119_121 : i<7744
            · by_cases he119_120 : i<7680
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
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
              · by_cases he126_127 : i<8128
                · have h := routePg126 ⟨i-8064,by omega⟩
                  rw [show 8064+(i-8064)=i by omega] at h
                  exact h
                · have h := routePg127 ⟨i-8128,by omega⟩
                  rw [show 8128+(i-8128)=i by omega] at h
                  exact h
        · by_cases he128_132 : i<8448
          · by_cases he128_130 : i<8320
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
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
          · by_cases he132_134 : i<8576
            · by_cases he132_133 : i<8512
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
            · by_cases he134_135 : i<8640
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
              · by_cases he135_136 : i<8704
                · have h := routePg135 ⟨i-8640,by omega⟩
                  rw [show 8640+(i-8640)=i by omega] at h
                  exact h
                · have h := routePg136 ⟨i-8704,by omega⟩
                  rw [show 8704+(i-8704)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8754 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8754 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8754 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8754 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8754 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8754 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8754 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8754 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8754 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8754 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8754 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8754 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8754 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8754 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8754 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8754 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8754 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8754 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8754 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8754 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8754 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8754 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8754 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8754 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8754 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<8754 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<8754 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<8754 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<8754 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 58, newAt (1856+i.val)<8754 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1914) : newAt i<8754 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he15_22 : i<1408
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
      · by_cases he18_20 : i<1280
        · by_cases he18_19 : i<1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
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
    · by_cases he22_26 : i<1664
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases he28_29 : i<1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
