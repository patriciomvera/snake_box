import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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




namespace C6NextNew
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x2fc0c004441102054814042c109203403b1e3409b02640981db076902547601d7c0920244758024013104cc13404d82b50558143079c3d302d80b7104010104003d50f403cf0f1c0fa03e40f8088020e082420807d01ec07ac1ea01ec07701d807301c807103c00eb03a80e703980e5 else 0x1b110f843dd0ed43a10e6439665397e83710dc8c9b0dd03950e1040d0fdc3f6338c3f597e4e28065419731301a1031811d046cce233841190460ccd0458cc53310115330cbdd1664594164c94e2520947156c55a1564a9a24d89352b2c58824e094405d81771bbc18605fc1fb08081ff) else (if page < 3 then 0x2f510ab4ef0bd2991d4e12ae0fd13f40fe34bc54b12b60fe93fa0acf4bfcad23f3d4195060fe24bc08a138a89694f189dd2770e273898968482c9a737d920648109a637d49c638492eb2714e1147949a337c51e499552ed4ba0ca61f847d61f48cec213d20831587221c1d0f11e106c3 else (if page < 4 then 0x5b4e6c59a9a5ff0bec2fc0c7c30d0d396750a35850612d84a61266a55fbd7cb06e563906f01c107141d0072823808dd7f008d97d108d022e5b216e104a56e004996c604956c55b100ad02b167d02a967c59b40a759980a6599268899f6663995a62f97f4b002c090682c60b142c353c7 else 0x6ec1aab29617f1286ca566e20a5528697ed29217da6a98a476a957d929457e62941b385f94a456a717d86a6e6a91fa87f26d11aa759187311d1473f1ecd68668c9a2c68ac4c01a046485f497cf19198db198c6405ebc67619d598319117c119858c99a9d9a45aa03a30ec044510ac436))) else (if page < 7 then (if page < 6 then 0x399d804738e6f99bd26e39b726c99aaa68e9a0e6699972635980cb90677cb932eb4ba42e74b9867d4bec2fc5bdf2fd19f66e00abe2afcade2b859906cf9c212b8d9a06679b426d0598f6ed1b3d9851be12a319062a91ab72aa18e86f90aab6410aa36405ab32a9dab1639d8fc6ab18e6 else 0x4ca1b4f6d5533d6d693316d39e654cedb5973adb54786116d495527a6b3925449a9abf49d9acc494de3e49d1acb73652726b21ac778566ab99aa65d9811087679109f425909575dd01a405d03440dd9ae406503b66c19ab739d9ad74b9d0d3538e6b3afd80c39a4ebd39a1d0a6009cd1) else (if page < 8 then 0x537dd7479ae7219c4e6df9ab66919a1a66c997e638981943d514144d512943e5119bf16fa140850914275081bb8508dbbb7bb94266ef9d33787271b9c4a6f69b966de9b2e6ac9a4268599ae65e98153866dc53a64e793964e413d84f753e64f89b8b4f913d64f6d3e079b13294cf9b5b else (if page < 9 then 0x117845d115c45681cc45a116615c8566158115206e81b606c07781dd091a00f091200c090c24a09255e272b95c25765ca257115d3576d5e072b27239c8a7149b826ae9a1dfae5209c0d5255490523548a520d4cb5349c275365c2c5321d6a70914dd70c14c975b9c2579a54d770a9d68 else 0x85ecac52a4623088b08ff240092f240c9172428a8388b60ba29fa1c0880e1bc881c7fb222c88581f488a882a07b2222205220a07981e220188021c71d247c71f047c0808601f1f0e1c41efa01d80721be86f601b861608f143c510144851a860c6bc856e15a1ace0a884fa15e0f003c3)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x8e311588e211578e163848550f863ea8f8a3e50f8c85b504a85a234d8596098364cdb43654d96366cedf831630e83122f78bda30c32e4d2b820cd2934ba30d8204d2d8c260808c20bb12ee0bb62ed4bb43004c008610c04300e22e2ffe17d85f218085fe224888e17a860a181889a225 else 0x526d4ec539a3638d963b989c14e88d994eb8eee26d8d8a3b84ec53ef4fae2384fba23e88dd3f84fb223b88d623a8ca13fa4fb623d8cb22368eda23c88e63274add2cd4b0d2b94b012bd8842216883e2138c6220d8e3a2128c5d34446b51d146b91b54a121d68bfa383435d0da457115a) else (if page < 13 then 0x5e2582b60a982991c58259099823908a458915641c906a45691456ba5aed7025c0608c5c1e08b917d700822970582257048222453914a42390756535a7e03280c56a480c242f5a756a380bd6a280b96a180b641f907a27e54d1551551554054e553757a55ec57be2898dd95f18a323f7 else (if page < 14 then 0x863e472864da168649a11863646d91b21966862195684a18e91be46e6856191928246b92fa15565b59596569965658195b67119cd85ca17185bd9c662b18b662b98b064b64a364b242c64c214f924d92b90aa429923583e620d8829259881924a48f923a47a91cd79e5e057825e1578c else 0x891a24091d9ba289164fb91d6248890647894524776e8624493e247493de1fd6ca9b146c89b156c6db17886e21888664f96a59a7e6a39a806a09a898785ae46b8e438879a4fa6b861e58779ae087924eb90d61e39395a22694a4ee939e4e667ad9e767a9a10683e1976831a148641a13))) else (if page < 18 then (if page < 16 then 0x9595cc98a05c8b7209c7c71e5c7672d9cba8a4dcbd8a5a4d172d1cbf8a62291934e2949489cb58a5dc14704e4c4931a278931e518930e52e6f55bd46f49c0289822626ffe25e92a1c088991c0192adc0493fe4a792aa4fe929a52c92a5ba86de1b766e71b98890db9b8925b9f890a479 else (if page < 17 then 0x8e8e3a59405e548eaa505958de4d8e8a3a88e9e5039669e118dd1de3775dddf7765e0a93624d678424db935e56f7579d5c8dae4ca8dbe4cc75edd7f8daa370933636c932636e932dd2495c1cf77455d18746e334746a333747a33991fe3318cda47c8cd647b95723328ce247e8cde47d else 0x7d3df4c7d39f607d923ed7d89f668fbdf6b94f25a296f23dc7bf5eff8f9e5338f19ebf7ae9eb47addeb67b41ed48f3e3d2949ded594963d494a6572949a52a7b6252895c65a096a9e5d7965e6d79c63c08f11e708efe3c18f1651e95ae3c39671e2d78ade478e85e4b793e3a48e99e4a)) else (if page < 19 then 0x8d6cfb68c84dbd8c1ccc08a0cbbd24d21ff86e475014f61570f1a09d9c967269cd673a7f05fc07ef9fc9900dfd1901e550902240a7f424069026552902e554965e40c955659896b63f47ea9fa57e89fa07e7dfaf7ec1fb17ed5fb87ee5fbb9649fb37eddfba952dfbc7ef63ea7d51f50 else (if page < 20 then 0x349cbef29d8a75299ca2728109d621d085d1ef07a51e44780189c5f5177c5c810e83df08f9fc59729fad96f65bb96b1ec196a5e61967de3077ca590758a56c73f254f70725206dfe5116cd24f693924ce92f5973927d8c692317a391416c2906565a90095568fd94a68f1d2d8477d0e2 else 0x12a44a2125c538122848514d84617e002af0ab5d960ab02a90aa02a762842a65e602a4547c2a236a829c24b429814c02957b0dcad727dc9b6b55ac06af59aa6495916645187c607181b605d80d5fd55c85655571536d3d34c8931d4c6125848e522944550324004e733838def374cd28))))) else (if page < 31 then (if page < 26 then (if page < 23 then (if page < 22 then 0x30f5a9430f0c3b62ecc3a5e68c395520c374738c3436c0c3023388ca23248c6230c8bf22e88b922e093122c48ae22988a4227c89a24c08921ba1e851b99da11b95c561b886e11b7d8ba1b797991b755211b6cdad1b5092e1b384f113b04e713844e013644d713544d114e44bd12ec4ab else 0x53e94f553d155253c92ad4aad2a94a8d2a04a652974a592954b3d292463d189460917d45e517245ad169459d1d945951644578f613d74f5b3d24f473d18f423cf0f3a3ec4f333ca8f2635bcd6d35b0d6a3584d60357cd58355cd5636dcd4c3524d4334f8d393119e993111daa3109c83) else (if page < 24 then 0x2be7a29e8679f9e6de837645d8f7631c487115c436bf1afa6bc5aea69a1a65697da5c695594b651d94664f593764d189a625d896624d88b62258855cf57395ce172f5ca97215c7570f7e996317af162b779d6267211b296a5561b65a961362f960e5e756095455510543950a540d500 else (if page < 25 then 0x51b90c20d4d4660d18c92322d0bd0d110ac3208f200d0cf1931fcf143c84f173c40f0d324c0a1322009f31f409e31e43f3208c8212b3076d0cf4a9c1da1bc250acae62ab541e2b88ad62aa8a9e2a603540cfc0870ce4083044810f04080ff03ec0ef03a40e4026809701f807a01d412f else 0x80a20228082017804200e802e0077f6a08781fe07681aa02c8095ff1693114a785d9196455cd77505cd6645dd2d3488d2173a4d20734de1f74d9cee7369d3273a9ce67361cd5733dbb661a1bb26ebcaa1484945c2a7d210505d20c5054f15506c5e442c45e237845a9377cfbc3709d4b))) else (if page < 28 then (if page < 27 then 0x8c9a18a8c9635e862e32284e21518fc214a8c161478c0637f85263778bf235885223548bee34f8d4a34e8d32027809a2f88bae2e9858a15f899e160882614689621cd83fa3e389de26f898e25a89521a4868e1458062016850a1408052129849208681fa07c81d207281be067818a05e else 0x8e5259d8e4e4f3966e59992c24ad95864af963255f92ba586961235696225858c724698c7a4688c7656490f643b957655b8b5e2f2906258995aa5678bbe415958a55e956a49b94be4f194b649993c252b9052413904a4118e822598fb225b8e7e3e08e7a3508d463908f7c0018de618c) else (if page < 29 then 0x7f817ae3d6a2b1074d0857abc89d3e3dfe37df451f6650507472416f2a9a03b46fe09e5a9c315842a0a36c1c92923e55384c18d92534c009275c9a547e91ed843234463bd47300390982e3d3953ba059876d4258846420648352c53058aed7cf8b1a36bc58e774467e3e841a847c6392 else (if page < 30 then 0x5e6de2c0529ab62cf81872159021810d523012c51454edea886d0f0552e01b04d89a9f55345d4845d74b6f114375f29fdd82891cb3de035243700496cb19766abd8af2ddcb8c80f919474951998281ad6775450c14811a08b3e2b977bc011827c251097c8d70c9a2e38ae01a67e60147 else 0x678aea366563f58dde1306395462c5cb194186795264df9027d91d24669f51368507323f1e9114d159e18cd32a844a11f05147e4102808c8128d5c3608f1335f051e369a0a1771a0028290d5e000cd5b7d1cd857fad8b800d0036313df57854cda484bd80536449140c9016d826cd9e)))) else (if page < 36 then (if page < 33 then (if page < 32 then 0x41bc31b5f2495363502f784c053a55fdd4a361d36a36b864114b916080fde887a1c9105e8576126dcda546f17972c41fe7012952f7a51c8669d5964368cd7714709ee146ddea51045669e515a171d48f177949047a6dea526482be34dcfa70af61b0772d6187f8944b46ea2d5250a024 else 0x9e3278a9e267889e1e7869e0e7829e067809dee77a9dda7739dca7719db276b9daa7679d9a7659d727589d467509d3674c9d2e74a077c32e053dee505c8afc162810462e408814cc03e814932d097426d50c83900969aae16adcf80e3dec4126c95178de737159456114f81613515ff5) else (if page < 34 then 0x74ddd5f1bc48041d3474f7881e5e2ac8ab02abcc2c30acc2a223888d2a54a94117c6cb1b2803802f82927621df17305cde7311d297309ce173393fe4ff1555554d40f503940d50312d147751dc476cdbb36e8db957dd5f958055ff57f96036eb1bad630d8c2631279c9e5e7929e3a78d else (if page < 35 then 0x5075baa254800f4fa0c1f3070c12002827309c42690990263098403000940230084020007c01c005c0130048f0232b8c6b31a8ef23b9cee93bcceef0bcc2ea0bc43610b302c7035c05f015c05d51bd4a352894a151594555151057428d0a24285b7b6de9b793c28f083c1dc1931c5d38 else 0x23c1399762a22a63c9aa07fe5d9866e0d8b00d53ab3e2df4d02f06f76d748f5947dd2074986f86b08dd6104905a0ded71414a4c80838a2c62419382133d77a416d77d5dd537d6bf59b56968ffd667d2b47409d6f134989b5cc40b04db178b0e79002755952d54b000d6b354f057ed602))) else (if page < 39 then (if page < 37 then 0x12d04e811c846d1234d8312cd20735d51a5142d01022acd55769cd3a4f0cd684f7838b5d3d1e1359dcc511f07246724fda8b6e1203625ea6095d0af35a44c97fccf1b767971341962dd138e2c711f4fd424260751f5d74d124599663d59037fc849c8b7cd533fc44f5215204f4054924 else (if page < 38 then 0x4605ffc5d95755408d2b012d9c4d0ead0b5521d77e5ba5d9277614ab2dd1cab788c4eb2d850b36c117197c704ea12e5f3f4e90b2a2d00ab17ff55172ce4bac8d2d94c76e18d23e1450e12960557775900815d1a612983032cccf595cd20fa64d97565d8cb68131c921480971b12c5203 else 0x11c48aa237545b149c8dc439c50046600ee5c60c29767cb584ef8b2b7ff82d9355128f8d8090e6a3c4b22c20ba211944903d5d3bf11b846f2bb171a749c8c742b84c835991802db62e68b78b437fecb72776c48e12be0d9121c4883504d3d36893c2123c504474cb6f224047023f8aff)) else (if page < 40 then 0x46a959f37542da0b791900b748bb5114d51771520e5a7089724648f40c053858145fff76d91d0023de380cc03004de5fdb6498d7023a02dc0c3c4775db951b801140014dd2c880492b64ef448283a1d215de57590da84cd7d017784f05201351dae52e1db705200fcd6ac8b885d088ac else (if page < 41 then 0x6b0d57e13950ad22c08af7701518223cb600b6c4835cd4923322974e1211d7675d44b506d446283d1a915da847e6f8936e2d9047f124847413a60054e7d4025d90b26359492259080b442a08a942c1d89231609a0b5c8ef245850102cc0bd09483b52d4d444226447313998c712e23a9 else 0x284211b003f2c8d1844fa88ad11d92a60da13f04fc446a11edda922d848911d571113104ff8ad44a30cd4c27302c4673d0c25b5434478665571211e54076bb439b))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x14405797162aaf094459469794de2fb9cf3630aaaf01a00671380bbbaabc2d230dc603574cc997e78167000647a0fc54dd06200f6255c1501391c3911b411e2ef0c0a05540af110411105581d865251381a44a0224e1a5f6ef88a0313909507082b324a4e543af8bf208e42381194e76 else 0x464870951701ce7a3091c31c8d9f7e8e2666310d1c145eaafaabcb83aabca3c2ee84640775911aabeaaf3520d55034d4100bb0e0c2ee13c6520e0d94f1cdd9138eaaf4c089431c14c906304ce7647491d173535222898404d44d25326da5d3afc0875d994fb7bed080711c9265d2921c) else (if page < 3 then 0x24ca67c15057f92820976281ce5607a0d9b4cd4bf796a9533aabe0c5aabc1e32f1d3fbaabd31733ecc6814c0939742c9cb048aaafaabca924e905874d3dffdaabd944aabd35788941d927d0bc37c4426c188c93407884e29504186721eaaf1554dfd137d3b303d01c484e5d00433540d else (if page < 4 then 0x2b3c6b25d8a1544a914110df95cf73a5cd956b1a0c21649220e16aaf17fc95f08804f908851e5085850a712dc4e73f895415a5a8273693124bec33842b842903f186a159a2d773dc5434a815e527109351476aaf89014500752aafaabeaafaabd33d39d10a1862436faabeaafaabc858 else 0x2ef5795236d4025e5dda67e686c32f020bd06a6aaf5098c0d830aaafaabeaaf1eb8bc282d81d1aabeaaf2ee6aaf43f6aaf398eaaf4b0d42b8710c9a655d4280d4e1e410d09ac101eaaf68f8eb6aabd33c1ad2aaf024464aaabdb7706113598e047af43156067e9949a574128faabd4e4))) else (if page < 7 then (if page < 6 then 0x2a76aaf7c2d40825a6aafaabeaafaabeaafaabd8de03e6aaf72c8c6daabd9199426508941c1a5aabc19b89e4ec38581c3a1b30a8412d01980ab932f53812f46530c925ced2c40d544fe7618e57aabdcea70e2aaf3ae1a4c64143e77219f988ac4928850213f63ce5ab24f623b24f0bbf else 0xaabddcd13ad4ac406486d5a7aaafaabeaafaabd2b15342aaf3a014c5aabeaaf253ddc3aabeaafaabeaafaabeaafaabd3c469884087131c9938280cc069ce716a28a4b6ef11a3aabeaaf103d0057136aaf1920da76de01546ee9b7e94191d1aabeaaf6981d65aabc9923f7ce70aabd6af) else (if page < 8 then 0xaabeaafaabeaafaabcda8aabe05073d8dacaabe517aabc599aabeaafaabdee9aabeaaf58dcbf556390b9711994d5659db650e104f3d16aaf29c11d6aabc3bbaabeaaf7beaaaf7c12aafaabd365aabc59aaabeaafaabeaafaabddceaabc44f810aaaf72de1a20e4c9a4aabcbb72f643b5 else (if page < 9 then 0xaabc179aabeaafaabd829aabeaafaabeaafaabeaafaabd2c6184423507caaaf85aeaaf3e2aaafaabd142182da481e00c49aabc0cdaabeaaf31f89dd18321b80802aaf5acaaafaabe3265878d5a71dd11957daaafaabeaafaabeaaf0fdeaaf7436aafaabdd0eaabe370aabdbd781ed5af else 0xaabeaaf0ef2aaf5adaaafaabdbaeaabeaafaabeaaf139aaafaabd5ca767ceaf3a82aafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaaf5052aaf33f6aafaabeaafaabeaaf24eeaafaabeaafaabeaafaabe263aabe29eaabeaafaabeaafaabc70326757a20efaaafa7b8571aabcd21)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x1812aafaabeaafaabeaafaabeaafaabc644aabeaaf8a86aaf36f4d24aabcbb1aabeaafaabc4f1aabeaafaabeaafaabeaaf3adeaafaabea0faabeaafaabeaafaabeaafaabeaafaabcc9faabeaaf8740ca0aabc91e1626aafaabeaaf1536aaf268aaaf066aaaf813aaafaabe80baabc948 else 0x42d5fa17b22aafaabeaaf48000e07b28e475b6156b40f8963aabeaafaabeaaf7b356b1aabeaafaabeaafaabc33baabe1b015c2aafaabeaaf5b056acaabeaaf4416aaf08cdecbaabeaaf0faa0cf65696e713baaaf437092f309eaafaabc965aabeaaf69255aa85eaaaf96c6aafaabd22d) else (if page < 13 then 0xaabeaafaabeaafaabeaaf1642aafaabe3f5aabeaaf5b98cc7aabeaaf585eaafaabeaafaabeaafaabeaaf3321b2eaabeaafaabc3e8aabd3a5aabeaafaabeaafaabd1baaabeaaf8585143580615baabd6e3aabeaafaabc980aabd812043d6dc5b6ccc9aabeaafaabeaaf3902aaf27f4940 else (if page < 14 then 0xaabd118347eaafaabeaafaabd117aabc5a5aabeaafaabeaaf2d2aaafaabeaafaabeaaf79c5b49aabeaaf8772aafaabd0e739edb8414f52cc6368b46aabda80aabeaaf505d4a4aabeaafaabeaafaabeaafaabeaaf699aaafaabd6b74396aaf4bbaaafaabd5a37f8aaafaabeaafaabeaaf else 0xaabeaafaabeaafaabdc6faabeaafaabeaaf9366aafaabeaafaabeaafaabdda2aabdda3aabcd5faabeaaf4b26aafaabeaafaabdc48aabeaaf6c16aafaabeaafaabc790571aaafaabeaafaabeaafaabeaafaabcb8faabeaaf89b92cbaabeaafaabeaafaabc847aabdfaeaabda86348aaaf))) else (if page < 18 then (if page < 16 then 0x8312aaf936aaaf3b183db79d2382aabeaafaabeaafaabeaafaabeaafaabeaafaabe14caabc9d8aabe33207d55cc07d0029aabeaaf39ceaaf51eeaaf5182aafaabd6a6aabeaafaabeaaf8d9eaafaabcbd3aabeaaf8d896a3aabeaafaabdda5aabe505aabda84aabeaaf268eaafaabd93d else (if page < 17 then 0xaabe2d99932aafaabeaafaabeaafaabd2c803e2aafaabeaaf1564b4803dd6b3075594b33f8b746c5957f03241850629f6aaabeaafaabeaaf3a45f7d582da8c97693477ac81dc0b56aaf0b52aafaabeaafaabeaaf27666579019f6b64e2aafaabdfec8f702eb08deaafaabe0afaabc2b1 else 0xaabeaaf152ceb25ae2aafaabeaafaabeaafaabdfb256da2c70ac89d6aabc0f5aabe0e0aabeaafaabeaafaabeaafaabeaafaabeaaf0602aaf0626aaf054c152aabda8daabda465e75a8592ae4ac1f46aaf15acb71aabcceaaabe1d5aabc0c0aabeaaf6946aafaabeaafaabeaafaabeaaf)) else (if page < 19 then 0x88fd92601981c639deaaf1c19a53698da6516552bd64f9a870560a4c508da924b69fd2aabe0c9aabc1e6077cd1d34991a5aabe186aabeaaf474e096aabeaaf1b3eaafaabd422aabeaaf56c21d787525dd3b26aafaabeaafaabeaafaabeaaf7da6aafaabeaaf4ad2aafaabcec5aabeaaf else (if page < 20 then 0xaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaaf5d82aafaabeaafaabeaafaabc06f01b423b2dc809030c95b40ee0c3330d0c98825615e85de1760899e7579cc0ca06a8157aabc17b06540bc3128178346cba62d919643334a474b9110a4c9cd03129cd49366016607581d7 else 0x5ab53b61692aaf3b6179c5e6d8d7635899b03f6aafaabc6430ffcf488a1d570056499c56cd9184ed460d646d92460f9ae5aabeaafaabdea6aabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaaf2f62aafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaaf))))) else (if page < 31 then (if page < 26 then (if page < 23 then (if page < 22 then 0xaabdd0c062e52d94b1b3a7472007aabd4564258e9d02b95fd46a09deaabc9df6ee6aaf0250093256495847f8941021520e08e96b42d2d57656049372dceaafaabd57188e60b0049a16a39563610f9a1ae7b982b404423cd91f84ed15caaaf2d1dda1258008d1ac6aaf025972a1628e7f else 0xaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabd412aabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabcb765602aafaabdc7e71f2aafaabeaafaabda6c) else (if page < 24 then 0xaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaaf else (if page < 25 then 0xaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaaf else 0xaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaaf))) else (if page < 28 then (if page < 27 then 0xaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaaf else 0xaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabe1c9aabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabe33aaabeaafaabeaaf) else (if page < 29 then 0xaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaaf else (if page < 30 then 0xaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaaf4c62aaf else 0xaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaaf)))) else (if page < 36 then (if page < 33 then (if page < 32 then 0xaabeaafaabeaaf8282aafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaaf827eaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaaf else 0xaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaaf) else (if page < 34 then 0xaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaaf else (if page < 35 then 0xaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaaf else 0xaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaaf96caaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaaf))) else (if page < 39 then (if page < 37 then 0xaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafa0aaaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaaf else (if page < 38 then 0xaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaaf else 0xaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaaf)) else (if page < 40 then 0xaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaaf else (if page < 41 then 0xaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaaf else 0x2aaf2f26aafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaaf))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x8b025806c01e00c005c0240068b02580ac01e00c005c0240069701b805c00f5c06e017003cb80dc032017ae03700c805e5c032017003ee01900b801f700f806402f1404a015003801800a80480092a05501a8056540aa015002ca80d402a005aa03500a8016540aa01d00ad501a807402b5403a015002ca80d4032015aa03500c8056a806402a005d4032015002ea01d00c8057a01900a801620050018008002200e006002220090018008002200e006002220090028008002200e00600222009002800c002200e00600222009002800c004001100700322009002800c004001100700222009002800c004001100600228804401e009a204f008803e1c08e017007802000f005001a1c08e027007802000f005001a3c09e02f007c780bc01e0079e02f007801e3c09e011007c780bc02200f9e02f008803ef00f804401f1e011007801e7804401e007bc02200f003c481240520098902480640131202900c8026480a403200992029008802624032011004c900c80440134806402200992029004801648064012005a4032009002c9008802400b48044012005c804401200592029004801e48064012007a4032009003c9008802400f48044012007c8044012007,0xe080da40d400d110ce30cb40c860c570c2a0bfd0b990b6a0b3b0b0c0ade0aaf0a810a530a2409f609c8099b096e094208de087a081607b2074e06ea06860658062a05c605620533050404d604a70478044a041d03ee03c0039303640335030602d802aa027b024d022001f201c401970169013c011000e200b400870059002c0000) else (0x4c816407201d00d00660220095980ec06e033e603b01b80cecc076035019d980dc06a033e603701a80cfb01b80d40672f094cbc2232e03700f806002f015009801d2e05700f806002f015009801d2e05701b807c03001780a804d2e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801dbc07e02f007d780bc04e00fde02f013803f780fc05e027fc05e027007ca4223e40d2039014ca00d003801800a404c0240044a015003801800a404c0240044a015006801c00c00520260124a015006801c00c005202400449814c06601b00b804e0220035380dc04e007a7017809c00f4e037017809f380dc05e027dc05e027003d380a404e007a701b80a404fb80a404e007a701780a404f9c05e029013de029013801f701780a404f420610208086840c2021008d08104042011c20410108046840c202100cd08104042019c2041010806684042019008e1010806402304042019008e1020808403b8404201d00cc101080740338408202100fc1010807c0230404201f00cc101c80840331804c00e004001900b00500111804c016004001900b00500111804c016007002000c80580291804c016007002000c80580111804c016007002000c80500110806402a0099900c805c0130806402e009,0xed70e730e440e160de70db80d8a0d5d0d470d310ccd0c690c050ba10b3d0ad90aab0a7c0a4e0a2009f309dd09af094b08e70883081f07bb078c075d072e070006d306a406750648061905eb05be059105620533050404d604a70478044a041b03ed03bf039103630335030702d902ab027d021901b5015100ed0089005c002d0000)) else (if page < 3 then (0x608104072021c102080e40638204101f80e6080fc0720219f849ffc17e07f01fcf817c07e01f80e806c02e00f5f80fc06e02ffe03f01b80bff80fc07602ffe03f01d80defc0fe04101fff02080fc03f7e04101f80bff810407e02f8203f017807ff810407e0378203f01b807e080fc06e02fbf02080fc077fc08203f01dc101f80ec05f0407e03b01bce017007802000e406c03400c5c81e4072029f20390148066e40f204101cdc8104072019f204101c8066e4082039014f902080e40530407202900cdc81e4072035f203901a8067c80e406a029b902080e406be408203901ac101c80d403304072035014f901c80dc033e4072037014f902080e406f0407203700cc101c80dc053e407203701af203701a8067901b80d40530407203701acdc253e40ee03901bc101f80e406f3605b01d807c03801b80c804d3605b01d807c03801b80c802d3605b01d807c03801b809802d3605b01d807c037019009802d6e037019809edc07203700bf903a80e406b3405a01d007803801a80c80493405a01d007803801a80c80293405a01d007803801a80900296a07501a80cfa80d40660159902c80e403601a00cc044012,0xd7b0d4c0d1d0cee0cc00caa0c7b0c170be80bba0b8c0b5e0b2f0b010ad20aa40a760a480a1a09ec09bd098f0961093308cf08a008720843081407e607b70789075b072c06fe06d006a106730645061705e905bb058d055f0531050304d604a9047b04650437040903a5034102dd0279024a021b01ed0189012500c1009200640000) else (if page < 4 then (0x2f813c096047a685269a141a68446980cc02e014009a04a0220032980cc036014009a04a0220032980cc03601700a004d0250032980cc03601700a004d0220032e814409a00dba04d0258116940ca035016809804b021002b2c0b604d025e5813c09a04bd604f026812ed813c09a04ba48507c81a40b2049c205902881269006802c01400920460220022900c803401600a00490230112900c802c01400920460220022900c803401400920460220022900c803401600920460220022900c803401600a00490230022900c803401600a00490220023240d2049004e48164092009c90348164093a40b2049004e481a40a2049d2051024802724092045004e9028812408f8e057027811eb813c08e007ce057027811eb812408e007c7027812408f3c092047003e7027812408f5c09e049023e502a811400b8a04d0228017140aa04d022d5026811400b940aa04d022e28154092045aa04902280171409a049022cd024811400b5409a049022d0426f4109ad0425f41094d0423341088d0010004101f00f007003001050018004101f00f007003001050018008002080f807803801850018008002080f807803001050018008002080f807003001050018008002080f0070030010608204082039,0xe6a0e3c0e260e100dfa0d960d320cce0c6a0c3c0c0e0baa0b7b0b4c0b1e0af00ada0aac0a7e0a1a09b6095208ee088a082607c2079307640735070706d806aa067b064d061e05f005c2059405650537050904db04ad047e044f042103f303c4039603670339030b02f502df02c902b3029d0287022301bf015b00f70093002f0000) else (0x7d03081740b7840ba05b02aec81e40b2019d903c8164093e40b204900cec81840b2019d903c81840b3e40c205900ce102c8124033e40c2059024f902c8154033e40b2055024ec81840b2055c205902a8067c81840b2055c205902a8127c81640ae019f205902b8127081640ae019f206102c815f081640ae049b205702a8067c81640ae055b205702a8127081640ae055ab8506ac0d602f01600ae052023005aac0d603b01780b0057023005b5c0ee05f02bf903a81640ab5406a01d00b805802a81480895406a01700b005502901100295406a01d00b805802a81480295406a01d00b805802a8110029aa07502a8057a81540a6045ea05d02a814f4c0ae055029f302b81540a75006801c00a204e0260120021a20610288047440a2049008e881c40a2049d10308144093840a2049008e881840a204dc2051026804688134092011c205102681278814409e011c20510278047881840a204fa204f02480470814409e049a204f02680470814409e04da785077c19e05f027d3819c06e02f014009e04a02353819c05e028013c09404600753819c06e02f014009e04600767817c09e00fbe04f023803f7813c09600f,0xd7b0d4d0d1f0cf00cc10c930c640c350c070bd90bab0b7d0b4f0b200af20ac40a960a680a3a0a0c09de09b009820954092608f808e2087e081a07eb07bd075906f50691062d05fe05d005a20573054504e104b204830454042503f703c8039a036c033e031002e202b402860258022a01fc01e601b7015300ef008b005c002e0000)))) else (if page < 7 then (if page < 6 then (0x690338124053e40d2067024f903881a40cf610abd842ab610a7d8429b610a4d842836109bd8426b61097d842536108cd842236004001840bc05c02c01400416007002000c205e02e01600a16007001840bc05c02c01400416007002000c205e02e01600416007002000c205e02e01400416007002000c205e02c01400416007002000c205c02c0140041c206102c81470817c0a2021c205f02c8087840c205f02ee102f8174043840be05d028e102f81740b35e06f01800be05a02b013803d5e06f01f80be05a02b013803dfc0be04f00fff02f815c03ffc0be057027ff02f816c0afbe07f030817ff81840be01fdf030817c09ffc0c205f027ef81840be057fe06102f815f0817c0ae04ffe06102f816f0817c0b6057ae8456040fa06102ed701b806002e81680a804c00e6e81f40ba04dfa05d0268077740fa05d02afd02e815403bf40ba055026ee81f40c205dfa06102e8077740c205d026e102e813403bf40c205d026ee81840ba055c205d02a8077e81840ba055c205d02a8137e81740b604dfa05d02d8156e816c0aa04d,0xc6f0c410c130be50bcf0bb90ba30b8d0b770b610b4b0b350b1f0b090af30add0a790a1509b1094d08e90885082107f207c4079607670739070b06dd0679061505e705b9058b055d052e050004d104a304740446041803ea03bc03a60377031302e402b602870259022b01fc01ce019f01710143011400e600b8008a005c002e0000) else (0x3f81dc0ae037fe077033815ff81dc0e6057f703c81dc06fee07903b815fc81dc0ce037f2077033815fdc0fe07903bff03c81dc06ffc0f207702bff03c81dc0cfe40ee07302bff03c81dc0e77407a01f00ea0720320150069ea07502a80d7d40fa07501afa81f40ea055fa07502a80d7e81d40ca035fa0750328157d40f207501afa81e40ea055f207502a80d7d40fa07903afd03c81d406bf40f207502afd03c81d40cbf40ea07301afd03a81cc0abe40ea07302afd03c81d40e7710a0dc425f71094dc42237004001c40dc06c03401400617007802000e206e03601a00a17007802000e206e03601a00617007802000e206e03401400617007802000e206c0340140061fe0ef03f81bff81bc09e02fde06702780bff81bc0ce02ffe06f03580bff81bc0d604fe206f02780bff81c40de02ffe071037813f881bc0ce04ffe071037819f881bc0d604ffe07103781afc41d2071034da01d007003481980c80480147481a4092029e903c81a4053d20790348127c81a4092029e903881a4053c40d2049014f481e40e2069f20690328127c81c40d2065,0xcaa0c7c0c4e0c200bf10bc20b940b660b370b090adb0aad0a7f0a5109ed09be098f09600932090408d608a70878084a081b07ed07bf079107630735070706d906c306ad06970681061d05b9055504f1048d045e0430040203d403a60378034a031c02ee02c0029202640236020701a301740145011600e800b9008b005c002e0000)) else (if page < 8 then (0x1fe08103f80fffc10207f037ff82040fe077be85e6fa161be8536fa141be84defa135be84befa129be8466fa111be02000fa07a03a01b00b803cbe03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f00fa07a03a01b00b803cbe03f010007d03a01b00b803cfd03e81d40bbf40ea06d02ede81f407e03d81c80d405a01d7f03d81cc077f607d03d80efe81ec0d603bfa07b035816fe81ec0e603bfa07b039816fec0fe07d03dff03e81ec077fc0fa07b02dff03e81ec0d7fc0fa07b039de42e3790b0de42ab790a7de429b790a4de42837909bde426b79097de425379088de010007903b01d00d005801c5e01f008003c81d80e806802c5e01f008003c81d80e806801c5e01f008003c81d80e805801c5e01f008003c81d80d005801c5e01f008003c81d00d005801c7c81e40b2039f903c81a4073f208103c80e7e40f207501cf903a81a40b3f207903b80e7c81dc0b2039f207703480e7c81dc0ea039ff07b81fc0efee07702b80dfdc0fe07701bfb81fc0ee057,0xc3d0c0e0bdf0bb00b9a0b840b6e0b580b420b2c0b160b000aea0ad40a700a0c09a8094408e0087c084d081f07bb078d075e0730070206d406a606770649061b05ed05bf05a90593057d05670551053b0525050f04f904e304cd04b7045303ef038b032702c3025f0230020101d201a301750146011800ea00bc008d005e002f0000) else (if page < 9 then (0x6782bc11e00fcf04f823c01f9e08f043803ebc11e087007e782bc11e087cf048823c01f5e091047803f3c15e091047e7827c12208faf04f824411f2208f043803f3c12208f043d7824411e0879f048823c10f900a804c02401120860046402a0130090044821001192089042802724152089042cc822410a009a904c822410b22089042802724112087004d4822410e0098082040fa0418082040fa0618103e81840830207d03c8106040fa079030c081fc0c20418103f81c40830207f03c8106040fe07d020c081fc0fa061bf85f6fe179bf8586fe14dbf8506fe1358083fc10207fbf02000fe07a03b01b80bc03ebf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebf03f80fe07a03b01b80bc03eff03f817c07ffe07f03780fffc0fe06f02fff81fc0ee03fff03f81dc0bffc0ee05f01fff81fc0ee06ffe077037817ffc0fe07b01fff81fc0f605ffe07b02f80fffc0fe07b037ff03d81bc0bffe07f03d81dff81ec0ee03ffe07b03b817ff81ec0ee06f,0xce70cb80c890c5a0c2b0bfc0bcd0b9e0b6f0b400b110ae20ab30a840a5509ff09a9097a094b091c08ed08be088f08600830080007d107a207730744071506e606b706880672065c06460630061a060405d40570050c04a8044403e0037c031802e902ba028b025c022d01ff01d001a201730144011600e700b9008a005c002e0000) else (0x50827c132091de05f028013e096047007b701780a004e825011801ce106c8284133820b90508266e014009904b0250110018d8050026412c0940440063601700a004c8258128018d805c026412c0940440063601700a004c8258110018d805c02801320940440062e414209900cec82e4142099b905082641137209904a80676414209904aec8284132097d904c825c12bb20d704c825ed813c09804b824810c016d705b825c02fae097043805f5c16e097043eb827c12e017d705b827c12fae09f04b821f5c13209700beb82dc1320979904b821c02fae09904b821edc132097043eb827c132097b704f826412fb20d504c82575013809804a8248108014d505a825402baa0950428056d412a08500aea82d412a085d504e825410b6a09904a80575416a09904acc825410a015d504c825410b6a09904a82175413a09904ada82741320959d04c825410bc20d10508247401600a00488238118088b0050024411c08c0440043401400910470230110010d0058024411c08c0440043401600a00488230110010d10588284123a2091047804744142091047d8828412208f9104782240234209104782268412208f046e8833c12208fae04f024011e08a043003b3815c09e047822810c00e,0xe570e280dd20d7c0d4d0d1e0cc80c720c1c0bc60b700b1a0aeb0abc0a8d0a5e0a2f0a0009d109a2094c091d08ee08bf089008610832080307d407a507760747071806e906ba06640635060605d705a80579054a051b04ec04bd048e045f0430040103d2037c032602d0027a022401f501c6019701680139010a00db00ac00560000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x3cc1760b7059dd82d4166033f305d82d41676e0b505980cfcc16e0b5059dd82dc16a0b3ee05f02c015e0aa053023af81600af055029811c02eee05f02c015e0aa05300bbb81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02eef05f82bc11f5e0a704780bfbc15e0a7047f782fc15e0abaf055829c11fd00b805802a414c0a40445c02c01520a60520220051d00b805802a414c0a40147402c01520a60520220051d00b805482981480880147402e01600a90520220051d20b905480a7a41520a7044f482e41520a7b9054829c113d20a90538296e41520a7052dc82dc1520a7e605b02b814e0a2043009adc14e087013db82bc14e087a9053821c04f6e0a9053809f9c16e0a9053db82a414e087af054829c04fce0af054829ebc1520a7043db82bc1520a7c005082781380980480083801800a104f0270130020e0060028413c09c0480083801800a104f0260120020e00600284138098048008384142091010e08284122021e10608284123c20a104c808704142099010f08304142099a104c8244043c20a104c824704142099048f0828413a091c10508274123c20a104e82670414209d04cd08274132091e1050827c123820a104f82478414209f04ce0828413e099,0xe7e0e4f0e200df10dc20d930d640d0e0cb80c620c0c0bb60b600b310b020ad30aa40a750a1f09c90973091d08c708710842081307e407b507860757072806d206a306740645061605e705b80589055a052b04fc04a6045003fa03a4034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x3f817e0ba05b02b813c03eff05f82dc07f7e0b705780fffc17e0b7057ff82fc1760afff05f82ec16ffe0c105f827f0417e0af01fff830417e0afc105f82dc07ffe0c105f82df0417e0b704fe082fc16e0afc105f82ec16ff00c005c82d816809801c7c82e4132039b90548264073f20b905482670417209901cfc8304172099c105c82a4133f20b905a80e6e416a09901cfc82e416a099b905a82a4133820b905a8267041720b5054fc82e416e039b905b8264073f20b905b8267e41720b7054dc82dc152099f906082e416f820b905b8266e416e0b504cdc82dc16a0a9be05c02dc1640a604b00dbd817c0b805b82c814c036f605f02e016e0b204b00dbd81700b7059029812c036f605f02e016e0a604b00dbd817c0b7059029812c036f705b829c12fee0bf05b825efc16e0a704bfb82dc166097f705b82cc14f6e0b3053825fdc17e0b7059df82dc166097bf05b82cc14f720b704b80def01700b50590290128034f405e02e016a0b205200d3d01780b50590290128034f405e02e016a0a404a00d3d416a09501afa82d4166095f505a82cc14b720b705a82cfc816c0b40598288124032f205d02d81660a204900cbcc1760b3019dd82dc166033,0xde20d8c0d5d0d2e0cff0cd00ca10c720c430c140be50bb60b870b580b290ad30aa40a750a460a1709e809b9098a095b092c08fd08ce089f08700841081207e307b407850756072706f806a2064c05f605a0054a04f404c5049604670438040903da03ab037c034d031e02c80272021c01c6019701680139010a00b4005e002f0000)) else (if page < 13 then (0x7403601a00c90620220091d20d90648127a41a20c9024ec8344192049e906c8344193d20c90628127a41b20c9062e8832418a049e9068832418bd20d9064831fa41a20c9063f4832418e0c5d1064831c18bb20d7064831f4419e0c9063f303581900c7061021808dcc0d6067031c1840860236b831c10e047cf063821c08fce0cf063821f5c19e0c7023eb833c18e087e706b833c18f920c7043811f9c1920c7043eb832418e047d7064831c10f9e0c9063811f3c1920c7043f3833c1920c7d7067832418fb20d506483174419a0c9062f203501980c50610210089aa0c50428117941aa0c5042f2833418a085d5066831408baa0cd0628217941aa0cd062e4831410a045e5064831408bca0c90628217541920c5022ea832418a085cd064831408b9a0c906282179419a0c9062ea83341920c580030417c0bc05c02c0141820be05e02e01600a00204001820be05e02e016004080030417c0bc05c02800810006082f81780b00500102000c105f02e01600a00204001820bc05c02c01400408083041420418083041620418083041720418083041720a18083041720b180830417a04180830417e0a18083fc1820bf,0xd7b0d250cf60cc70c980c690c3a0c0b0bdc0bad0b7e0b4f0b200af10ac20a930a3d09e709b80989095a092b08fc08cd089e086f0840081107e207b307840755072606f706a106720643061405e505b605870558052904fa04cb049c046d043e040f03e00389033302dc0285022e01d701800150012000f000c00090006000300000) else (if page < 14 then (0x708344192091f10708344193e20d10668247841a20cd028f0834419a091d106683240a3a20cd0648247c41a20cd064f0834419a0c9f1068833c123c20d10678147841a20cf048e8833c192051d10678324123e20d10678327841a20cf064e8833c19a051d10678334123c20d106783374419e0cd064f0837c1a20cfee06f034019e0ca063023bb81bc0d0067832818c04ede068033c1940c6047013bb81a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04eee06f033c1940c6047013b3c18e08f027f7833c18e04fef067831c11fbe0cf063823f3c1960c7047e8833c11e04fec06803341940c40460133b01b80d0066832811804cec06e03341940c40460133b01b80d0066831011804cdd066831409bda0dd06883374419a0c5026ee834419a0c5dd066832c09bba0cd0658237b41ba0cd065e6832c18a04ddd066832c18ba20cd06583174419e0cd065f503681980cb0610228095d60cf065812f6c19e0cb025f5836c19e0cbeb066832c097d60db066832fac19e0cd065ed833c19a0cbf90748364193e20e90688327a01b00d00648318188048d8068032418c0c40440123a01a00c90630310110048e806c032418c0c40440123a01b00d00648318110048,0xe570e280df90dca0d9b0d6c0d3d0d0e0cdf0cb00c810c520c230bf40bc50b960b670b380b090ada0aab0a7c0a2609d0097a092408ce0878082207f307c4079507660737070806b2065c060605b005810552052304f404c5049604670438040903da03ab0355032602f702c80299026a023b020c01dd01ae0158010200ac00560000) else (0x7c83641aa099d906a8324133f20d906a8327841b20d502cf083641aa099f907083641abc20d906a8327e41b20d704cec835c192099f906c835c193f20e106c835f841b20d7064ec835c1aa059d906b8354133f20d906b8357641ae0d5064f083641ae0d5f606f03601ae0d2063025bd81bc0d806b834818c056de06c035c1a40c604b015bd81bc0d806b834812c056f606c035c1a40c604b015bd81bc0d806b831812c056f606f035c1a40c604b015bdc1ae0c704beb834c18e097d906b831c12fc20dd06c8357d01b80d806a8348188054dc06c03541a40c404a0153d01b80d806a8348128054f406c03541a40c404a0153d01b80d50690310128054f406e03601aa0c404a0153d41aa0c504afa83741aa055f506c83540abea0d906a8317741b20d504afa83741b20d5f506a834c0abea0d50698257541a60c504aee83541a6055dd06a834c12bea0dd06a834f741aa0d3062ec83541a6095d906b83541a7e40da06a034c1840920296d835c1a6053f306d835c1a7e60d706a834f6c1ae0d5069f803801a20ce06603200a1e00d106703301900900287803801a20ce06602400a1e20d10488147841a2091028f883841a2091d106482440a3e20d10648147c41a20c9048f08344192051,0xe570e280df90dca0d9b0d6c0d3d0d0e0cdf0cb00c810c520c230bf40bc50b960b670b380ae20a8c0a3609e0098a093408de08af08800851082207cc0776072006ca0674061e05ef05c0059105620533050404d504a604770448041903ea03bb038c035d030702d802a9027a024b01f5019f0149011a00eb00bc008d005e002f0000)))) else (if page < 18 then (if page < 16 then (0x1f20f1074839fd01d80e807283101480648003841bc0dc06c03401410007083781b80d80680182000e106f03701b00a00304001c20de06e03401400608003841bc0d806802800c10007083701b00d00500182020e10508186020e10688186020e10688286020e106c8186020e106c8286020e106c8347841ba0a1030c041c20dd030c041c20dd050f083741a20a18083841ba0d1e106e83641430107083741b3c20df0508187841be0dd050ff03801be0da06702780bdfc0e006f835819c09e02f7f837c1ae0cfff06f836c19ffe0e106f827ffc1c20df067ff83841be0d7e106f835c19ffe0e106f836ff01c00dd06d035013805cfc07003741b40cc04e0173f01c00dd06a033013805cfd06e83340bbfa0dd0668277f41ba0d504eee835419a05ddd06a833413bfa0dd06a8337f41c20dd02efe83841ba09de106e83340bbfa0e106e8337841ba0d502efe83841ba0d5e106e835419bfa0dd06d8337f41ba0db06aee836c1aa0cdfd07083741b7c20dd06d8337e81bc0dc06d834819405af807003641ac0d40640163e01c00d906b0350130058f906c82640b3b20c904c8167e41b20c904cf08364132059f90708364133c20d90648167841b20c904cfc83841b20c9,0xe190dea0d940d3d0ce60c8f0c380be10b8a0b5a0b2a0afa0aca0a9a0a6a0a3b0a0b09db09ac097c094d091d08ee08bf0869081307e407b507860757072806f906ca0674061e05c80599056a053b050c04dd04ae047f0450042103f203c3039403650336030702d802a9027a022401ce01780149011a00eb00bc008d005e002f0000) else (if page < 17 then (0xf907a835416bf20f507282d7e41ea0e506afe83e41ea075fd07c83d416bfa0f907a8357f41f20f5072fa83cc1aa075f5079835416bfa0f507982d7e41ea0f305afc83d41e60d5fd07c83d41e7f40f607a03cc1a40b20394001e20ee07603a01a00b08003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee07603401600708003c41d80e806802c00e10107883440e30107883a41a3e20ed0748346020f107781c6020f10778347c41de0e9068c041e20ef074ff03c01de0ea07303380ddfc0f007783a81cc0ae0377f83bc19e0afff077839c19ffe0ef07582bffc1de0eb067f883bc15e06ff1077833c0dfe20ef06782bffc1e20ef057ff83c41de0cff1077839c15fe20ef073833fc41de0eb057f883bc1d60cffa07703b01d60ca05501aa020f907883a7e01e00e90730390190068e906482a40d3f20e905481a7e41d20c9034fc83a41920a9f107483240d3e20e906482a7e41e20e9034fc83c41d20a9f907883a4193d20e506482a7e41d20e5054fc83a41ca0c9f10748394153e20e90728327e41e20e9072f4839c1920a9f9074839c153f20e90738327c41d20e7054f883a41ce0c9,0xd500d210cf20cc30c940c650c360c070bd80ba90b7a0b4b0b1c0aed0a970a4009e90993093c08e508b508850856082607f607c70797074106eb06bc068d065e062f060005d105a205730544051504e604b704880432040203ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x4001fa0fa076037017807cfd07d03d01d80dc05e01f2000fd07a03b01b80bc03e7e83d417a07dfd07a83740fbfa0f506e82f6020fd05e81f6020fd06e81f6020fd06e82f6020fd07a81f6020fd07a8376020fd07d83d6020ff07e83eff81f80fb07903a81b40baff07d836c0f7fe0fb07581effc1f60f305dff83ec1e60db8003e41ec0f407403601710007c83d81e80e806c01e2000f907b03d01b00b803c7c83d81e80e806c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c4041f20b903cc041f20d903cc041f20d905cc041f20e905cc041f20e906cfc83d41d2079f907a83a41b30107c83d41730107c83d41b30107c83d41d3f20f70748366020f907b8367e41ee0f503cfc83dc1ea0d9f907b83d41d30107c83dc1eb0107f83e41effc0f807b83c81cc0d603b7f03dc1e40e606b02d80edee0d705b81dffc1ee0b703bff83dc1ae0b7ff07b83cc16ff20f705b81dfe41ee0d705bfc83dc1ce0b7ff07c83dc16ffe0f907b835ffc1f20f7073fc83dc1e60b7ff07c83dc1e7f80f807a83c81c80d403a7e03e01ea0f207202d00e9ea0d505a81d7d41ca0d505afe83d416a075fd07a83540ebfa0f506a82d7f41ea0e505afc83d416a075,0xdfb0da40d4e0cf70cc80c990c6a0c3a0c0a0bda0baa0b7a0b4a0b1a0ac40a950a660a370a0809b1095a090308ad085607ff07cf079f076f073f070f06e006b106810651062105f205c2059305640535050504d5047f042903fa03cb039c036d033e030f02e002b102820253022401f5019f0149011a00eb00bc008d005e002f0000))) else (if page < 19 then (0x6bc15daf0176a4151a901469c14da7013684141a10106640319704b6541299500a6440218f04763c01d890444001fe0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44001fe0fe07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e3070037c1b80db06d03641ae0d406983401980cb065032018e0c44041fc0fc07c03801800808083f81f80f007003001010107e03e01e00e00600202020f10608206020f10708306020f90788206020f90788306020f90788386020fd0788306020fd07c8306020ff0708206020ff0708306020ff0788306020ff0788386020ff07c8306020ff07c8386020ff07c83c6020ff07e8306020ff07e8386020ff07e83c6020ff07e83e6000ff07d03d81dc0de05f4001fe0fa07b03b81bc07e8003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07b03b81bc0be03f7f83e81ec0ee06f02f80fdfe0df05f81fffc1de0bf03fff83dc17e07fff07b837c0fffe0f707781fffc1f60ef03fff83ec1ee07fff07d83dc1df0107f82fc0ff0107f837c0ff0107f83bc0ff0107f83bc1bf0107f83dc0ff0107f83ec0ff0007e83e81e80ec06e02f2000fd07d03d01d80bc03e4001fa0fa07a037017807c,0x134b1335131f130912f312dd12c712b1129b1285126f12591243122d1217120111eb0ff30dfb0c030a0b09b4095d090608d608a608760846081607e607b607860756072606f606c6069606660636060605d605a6054f04f804a1044a03f3039d036e033f031002e102b202830254022501f501c5019501650135010500ae00570000) else (if page < 20 then (0xff07c829c0fe079013ff835414207f02a8087fc1fa09903f81f4033fe0f904c81fc0f2019ff07082640fe06100cff832413207f0248067fc18209903f8104033fe0b704c81fc06e019ff06a825c0fe05500bff830412e07f020805ffc1fa09503f81f402bfe0c904a81fc092015ff05b82540fe03700aff82a412a07f0148057841820910308104023fe0b304881fc066011ff05782440fe02f008ff82a412207f0148047fc19608f03f812c01ffe09704781fc02e00fff06a82240fe055004c02080ff83fbfe07efe83f3f60fafc83e3f2078fb83dbee076fa83d3ea074f881c3de0eef781bbd20e8f481a3c20e0ef817bb20d8ec8163ae0d6eb815baa0d4e9834ba20d0e7833b9e04ee683339a04ce5832b92048e3831b8e046e283138a044e0830382040df82fb7e03edc82e36e036da80d366032,0x9b00967091e08d5088c084307fa07b10768071f06d6068d064405fb05b20569052004d7048e044503fc03b3039c03860370035a0344032e0318030202ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0xb404800d00215c0900170042a0120028008518240021200230084c024003001093048004240026010fe04581fbf80fc00bf803c002fc0116070f0038002f580ac00bd402a002f3809c00bcc04581333009800bc804581232009000bc004581030008000ba804580a2a005000b9804580626003000b9004580424002000bff07e83e40fe07d03cff83f41c207f03e8187fc1ea0e103f81d40c3fa0f107081f40e2061ff07e83540fe07d02aff83a41aa07f0348157fc1c20d503f81840abfe0e106781fc0c204fff07e83340fe07d026ff83a419a07f0348137fc1c20cd03f818409bfe0f906581fc0f204bff07e83240fe07d024ff83e419207f03c8127fc1ea0c903f81d4093fe0e906481fc0d2049ff06e83240fe05d024ff83a418207f0348107fc1a20c103f8144083fe0c906081fc092041fd07d82fc0fa07b01fff835417207f02a80e7fc1a20b703f814406ffe0c905b81fc092037ff06082dc0fe04101bff835416a07f02a80d7fc1920b503f812406bfe0c105a81fc082035ff06282cc0fe045019ff838415e07f03080bffc18e0af03f811c05ffe0c905481fc092029ff05a82a40fe035014ff82cc15207f01980a7fc15e0a903f80bc053fe0fd05381fc0fa027,0xe300e010dd20da30d810d5f0d300d0e0cec0cca0ca80c860c640c420c200bfe0bdc0bba0b980b760b540b320b100aee0acc0aaa0a880a660a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))))) else (if page < 31 then (if page < 26 then (if page < 23 then (if page < 22 then (0x1ac056011ea028c0a9a8054011e70138047980a3026660130047900a3024640120047800a3020600100047680a301a5a00d0047500a30145400a0047fc09803f0063e013007800c7802600e0018e004c0180031ac09802b00635013005400c67026009c018cc04c01300319009802400630c1300189802180630013004000c5b026006c018b404c00d00315c0980170062a013002800c5182600313002300c7f01f8027f009303c7c01e0027e00930387801c0027c00930306b0158027a8054009e70138027980930266601300279009302464012002780093020600100027500930145400a00273009300c4c0060027fc09003f0043e01200780087802400e0010e00480180021ac09002b00435012005400867024009c010cc04801300219009002400430c120010900218043001200400085b024006c010,0x9c509a30981095f093d091b08f908d708b508930871084f082d080b07e907ba078b075c072d06fe06cf06a006710642062005fe05cf05a005710542051304f104cf04ad048b046904470425040303e103bf039d037b03590337031502f302d102af028d026b0249021a01eb01bc018d015e012f010000d100a20080005e002f0000) else (0x33818004e020660300098040c80600120081860c002060010c081fc0b603f00dbe016c07801b7802d80e0036e005b018006dac0b602b00db5016c05401b6702d809c036cc05b013006d900b602400db0c16c036c005b010006dfc0b403f00d3e016807801a7802d00e0034e005a0180069ac0b402b00d35016805401a6702d009c034cc05a0130069900b402400d30c168034b402180d30016804001a5b02d006c034fe05701f805df00ae03c00bbc015c0700177002b80c002ed6057015805da80ae02a00bb3815c04e0176602b809802ec8057012005d860ae0176002b808002eb605700d805d680ae01a00bbf815007e0147e02a00f8028f805401e0051e00a803800a3801500600146b02a00ac028d405401500519c0a802700a33015004c0146402a0090028c305400a2a0086028c005401000516c0a801b00a2d01500340145702a005c028fe03f008fe0146078f803c008fc0146070f0038008f80146060,0xb0a0adb0aac0a7d0a5b0a390a0a09db09ac097d094e091f08f008c1089208700841081207e307b407850756072706f806c9069a06780656062705f805c9059a056b053c050d04de04af04800451042f040003d103a203730344031502e602b702880259022a01fb01cc01aa01880159012a00fb00cc00aa00880066004400220000)) else (if page < 24 then (0x21400bc58e07c08ddfbb8db7b10d63fc0f803f01e3f81e007e0387e03c00f8070f807801e00e1fc0e003f0183e01c00780307803800e0060fe06b01f80adf00d603c015bc01ac07002b7003580c0056fe06a01f80a9f00d403c0153c01a807002a7003500c0054d606a01580a9fc0ce03f013be019c0780277803380e004ee0067018009dac0ce02b013b5019c0540277f03300fc04cf806601e0099e00cc0380133801980600266b03300ac04cd406601500999c0cc0270133f819007e0247c03200f0048f006401c0091c00c80300123581900560246a03200a8048ce0640138091980c80260123f818607efe03f010fe0186078f803c010fc0186070f0038010f80186060d6061815b50186054d402a010f3818604ece027010f3018604ccc026010f20186048c8024010ff818007e0207c03000f0040f006001c0081c00c00300103581800560206a03000a8040,0xa7a0a650a4d0a350a1d0a0509d609a709780949091a08eb08bc088d085e082f080007d107a207730744071506e606b706880659062a05fb05cc059d056e053f051004e104b204830454042503f603c703980369033a031802f602d402b20290026e024c022a020801e601c401a20180015e013c011a00eb00bc008d005e002f0000) else (if page < 25 then (0x5e80f6c4063b401bb407be803768097d012ed018e200df406388097680aeb006fa02bac04b880aeac057ac07602bd602f015f602f015d280972809400b9406a025d404a005ca029012d2025002ea029012df00f803ef807c02ff807c02f7c04201fba01d00af402a00dba02100ec201d00aed816eec0773e01f9d00edb01ddb00ff601fb601dec03bf00ec680366807401b3401a0059a011006c401a0058e017003ce017003c7007801e7007801ee00f003ce009003dc012007f004801e2805400b2805400b1401200594012005a802400b0e007,0x69f068a06750661064d063a0626061305ff05ec05d905c605b2059f058c0579056605510530050f04ef04da04b90498047804570437041703f603d503b50394037303540333031302fe02e902d402bf02ab029702840270025d024b0236021501f401d301b40193017301520132011300f300d400b6009500750054003400150000) else (0x31414a085c504a82169412a085c5046821714112085a50448216541120858d044821708144092045021810986087a3043c9821e2c10f86085a3042c38217b81cc0a7d40e6033f6075039fd03681376819409bf40da065fa071036f10368197681ac09bf40da06bee067013ef033809fb81bc0cfa40ce027ea069032f981cfac0d7ce067e5032f3035f3033eb033f3032eb032e7032fb02f816ef816c097ec0ba05bbe05d02dfd01e8077e80f406bf408203d8203d00ec101e80d7e80f4077e80ec06b0407a03bec06602bf603f01df101880478810406304062011e2031014e2029008c101880a6080c405f880bc053da06d,0x78e076c074a0728070606e406c206a0067e06350620060b05f605e105cc05b705a205810560053f051e04fd04dc04bb049a047904580437041603f503d403b3039e03890374035f034b03370323030f02fb02e702c602a50284026302420221020001df01be019d017d015c013c011b00fa00d900b8009700770056003500150000)))) else (if page < 28 then (if page < 27 then (0x7882c4153620a9048e082c4153e20b1057d882bc123620af054f602f01600aa0520233b411bda0bdbd046f682969411b7a0a5ed058d88236f4163620a5ed055d58236f4157560a5b1055f582ec157d60af055dd82bc1576a0a5042d4829410b6a0a9052d9828e9c1477e09f047cf825c11f7e0a104fd0827c11f4209f04bee827411bba0a104ed0827412bb40ba04f027012408adb05ded827eec13fb609dbb04ecf82765c1272a093cd04e82373411a0859d04682173412208d9d04882364411a085ab045c7822f1c14e087c704b821e9c12e087c7047821e9c11e08797047821f1c11208797044821e3c112087,0x76f074d072b070906e706c506a3065a06450630061b060605f105dc05c705b2059d05880573055e05490534051f04fd04db04b9049704750453043e0429040703e503c303a1037f035d033b031902d002bb02a60291027c02670252023d0228020601e401c201a0017e015c01470132011000ee00cc00aa00880066004400220000) else (0x1ee0f3059fd83dc1e7ea0f3059fa83cc1a7f60f5079fb83d41e7fa0ed066f6839419bfa0ed072f883b419bfa0f1076f883b41cbda0eb066fe83b41d7e20ed075f783ac157f60ef075fd83b41d7ce0c7053fb839c18fde0e7053f7839c18fd20e7053f783a41cfea0e5062f4839418bea0e9072f683a41cbe40ea07303901840a2f3051f9830fcc1d7e60e7eb073f2828f94187e60e5eb072f38397ec1b60cbfb06f836f7c1b60d3fb06e836f741b60cbdd06d834f7c1ba0dbd3061e5830f1c1878a0c3fd05e82d6f416a09dfd06082f70417a09dc105e82d7f417a0bbbd05d82d6ec1660abbf05d82aefc1760b3fb05e82efc4162091f106082c704162091,0x7f107cf07ad078b076907470725070306e106bf069d067b06590637061505f305d105af058d056b05490527050504e304c1049f047d045b043903f003db03c603b1039c03870372035d03480333031e02fc02da02b80296027402520230021b020601f101dc01ba0198017601540132011000ee00cc00aa00880066004400220000)) else (if page < 29 then (0x6102bc144092048823c114084b0038010006102f01540a004d024c001f20f707a83c41840be05a82bc1440700177903c41de0e406102bc1454806401a00c20550280134092008b803c00fa07103601a00c20500184001fe0f907403601ae0b803c7703601840be05c02d415e0a2050026412408a04400b8031dc0be057829811c02ec2053828812408f0450212000ff07b03b81d60be04f027012408a03f68028012208e0440043981ac0ce063830810c057027d802bc140099048823010e010f906a82f01700b5052026406910048014009a03001000440117c07e02000fa07a02680770816a0a204c825412408a0437a02e016a0b204a00d3081440990490244114089a403200d005702a814009a0490235301d00d8064831811006c02e01540a004d0240033fc1f60eb04f027012408ac906102881320920450227d81bc0d806b833c1840b5051028413209504902280adb00d706102e016a0a205002641240910450063601ae0c205c02d41440a004c824811408800c7f83e41820be05c02c0140040fe05f82b80fc03f01bf402c01460880147702f81600af05502980de03fb404201d008803c01c009002800c004b604f026012e09204300dc0337807c02000f206802a80e006a019bc03e010007903401600aa03801ade01f007f03c81d00d006101b80d7fc1fa0fb04f027012408afa05f02f01760b20557203501980c506102100aa04dbf03f810007f03b01c40bc04f01f7203501980c804201100480140060025c01e008003f81c40d60500185801c008003081780aa0500105c41f008003c81d80d005801c4dc17407a01f00f00760320154001820bc05c02c01400610108046000f1076038419e0b005781c3901a80cc06402d010807402200f007002400afd070837417409e049022a6c0b603b016407c03801b8098032009be03f010007d03601700aa03c01afc835c14609901b4cc0e406a0330190084022a0030008203e01a80c00520208003f41f20ec06e02d40f94006001fc0fa04101f00c0041e20c9058028c13202888024009e04d01780800230007883a01c20cd05801c33813c090047822810c04f008f7036817c0b0057829813c09c04900ba500a803400e00520260045e01f008003f81e40e806801b80d7cc1a60b3,0x19df197c190b1873181d17ac173b16d7161915d0157a14ef14a6144313e0137d131912c2125f121611c0114f10aa10540ffe0f4d0eb60e1f0dbc0d730d370cd40c580bf50b840b130aa20a4c0a0309a0092f08b3084f07eb0787072306b2064e05b8056204e40473043703e0037c032502c10278022101ca016700ea009300220000) else (if page < 30 then (0x3601a00c90630310152048fc07a83c81c80d906b83240e91007083441920300100044018008d006181f40ba055a0030010004101f00e00411804c018409204101c006402c00897045021006e017ce057027811e08a043013c05f8c0a604b023811008780030416a0b00500264081ca0d504c82301100850027883841320910460220021fa0f906082e01600a00207f83e41e80f107402e016e078f406082e016a0b20520253a81660ae055828811402ac806082fc0fe04801fca015007903400d40600290047c032010007903b01a00b00500248118088038f206b03501a60c2049015c0ab0007f83041780b80578103b81bc0d0067832815c09e048022809c02f008f083741aa0ba04f0248115d00d806803341920c205102481140880430122f80fc04001f40f407402e5f01f808003e81e80d805501e5801c008003e81840bc0550280127081440970490228112084c205482881320920450227e41aa0b805a82c8132034ee06382f815e0870175f01f808003e81d00d805c006fd82d81660a204900cb5419a0a404a02301100850027b03781b60d806b835418c056b0038010006102e015c0aa050027f903681a80d306102480b6055ec06e033c19a0c40460132c00e003081700ae055028013c0416007002000fa06102b81540a0020cd06483141840a2049022810de80bc05c02d413208501a7d03b81d80eb067833415406af406a82f01700b504280d3241840a20490244114089ee81f40abf20f107703b01b20d005801c34019e0c205802881400920488228110010ed050024411c0880087a02e016a09404680d3a81cc0e406b83541a60c20517c83d41e20ed073030816a0a28003c41dc0e806801c21e04201100480140060026102a414409204882281131006782bc120050027010805c029011008003c01200880300150f02d00e803c01c009002b601700b504c825811008500c5301920c504281b00b80550280134019fa0f907a83a81cc0c20517c83d41d40e606102d41457c09403f015008003e81d00d806802e00c00520260044001fe0fa07b033c17c07eb082400a00300100044018008,0x183a17e41781171016d4167d160c15d0156d152414cd1477142113cb1368131212bc1273120f1178111510be10270fd10f3a0ee30e7f0e0e0db80d620d0c0cc30c5f0c160bb30b500adf0a7c0a2609b5094408e1088b082807d2077c075906f6066c062305da0577051404ca0473041d035102fa0297021901c3016d00bb00640000) else (0x9402a00f204901c00c005202400450018008002080f00700250107402e416e0b00548290110028a603300b80500268128089c0c087d0c1e40728c02600c205501c00d40400190047c83c41820bc05c0280081f80c004001f40f4074036010407c03c0180082fa0c0040010407c03c0180083e018008003c81d80e805802080f80780380186c4344d0018008003c818408203e0180067fc1fa0fa077038419e0b703f5e01f008003c81d80e80550208067d01e60bc05c02dc16a0a401a7e83541780b805a8214069fa0fa07a03b01c20bc03e7402e01520a604400a3f81e008003f81d80e206c030817809e03e0186c035c1aa0c205c028814009904902281100188003e41ec0e80648304132078c9055828012208e0085f01f807d03c81b00b8055020d3019806c02e0134092044008eb02d812e09204782180ae037ff070837c17409c049022ba81740ae0558288115410480140060020008803001179074030016c0af054829011008003b010407c03c01c00dc02dfe0cf05f02bc14c02e007d2019006802c014009a04900880171816e0a604c8238110087e806a02c014c0a40440150051d00c205c02bc1520a20490228110028b803c0100071037014006002be805c02c01520a404380a34019e0af0488230110010e806102e01600a9052028813209204500a30814e0a204a8248114089fd07883a01a00c105801c3341920b50520264110085c906102a41440920450227a01a80c105202640a802888024010805002200c00480140090030013a01a80c905c02c014808702a00a2000fd07d038419a0bc03e7403081700b705802a41440920450220051840b7054829c1440920450213b01c20db068033c19a08c0265a02100e805e02200e004802200f0050012d0108074037011007003201700900280097105401a007003001480980490007e83e81e80dc03e6f02f814009f04b023bb41ce0b80548220051c20dc05e02741320940467802d416009904401e40e0069024f402d41600a904c8220051b00b5050026412c08800c53019806c030816c0a004f026803280110060024010005002080e00600200088023e41e20b50548298111820b50548298110028,0x18f41883181f17bc1765174d172816b7166115ca156614cf14b7144613e31372130f12b91263121a118310ec1088103f0fdb0f770f140ebe0e750e110d450cef0c7e0c280bc50b480ae40a8e0a3809ae0958090208ac085608000776070606af062505c2055f04d6044d03e9039f0356030d02b7024701f1019b012a009200490000))))) else (if page < 36 then (if page < 33 then (if page < 32 then (0x7c03c010007903a01c40d806802c0140070030a603300fa06c02a814009a04900667032018e0c2053821809e0499a03c0168074038015407803801200679604f026fe03300fa07903601540a004d0220104019fa0d5050027412808cd0054828013a0990488042f80fc03e81e40d80550268107c019807d036f402e015208d04400a2f00f804001f40f206802a8124071d00c205b82c01520a204e82640514c06601b00b80550268124023a00cf06102bc1520a2049024411808a0087c03d01800bc05a82a014809804a00e0069aa0c90628308144092045021a000f907a03601700b7059825c0f1f20f407403601700b7059825c0f1f20d806b82dc1320940440063a01b00d706783341920c402474035c1aa0c9062022010e048bc03e010007d03c81a00b003500cf403081700af054828812409104500a3e41e80bc05a82a4128034f9074033c19a0c906102881320920450122c20c0040010407803801800830816e0a204c825c12408a0426a8334152094046022010a0048003fc1820bc0578280081f20f607503a01cc0d806102e016a0a203c7f83e41c20dc06c034019e060f906e03601aa0c405a82500a9dc0e106b834019e0c9047013be41920b505802a4110028e805782a414808804380a3c419a0a00488230110010b0038010006102e014009204100cf883241400910460220021fe0f907883a01a00cf0385041f808003e81d00d805c01e50018008002080f0070019008eb0344df01f807d03c81b00c2055020ff83841b80d806802800c1f20d805b82801320880438062000f1074034017a070f906c02a414009904a02200310007f83e41b00c905c02dc1520788003fc1f20e806c02e016e078a0030010004101f00f00600198802400a004902080c00320110067703a017c0b005782a414c08801700a3b817c0b0057829814a02e8802400a004101800a40320110067083341780a004e8252000f907883341920b00386a03300e805c02c0140087840a204b824811e08a0425f01f20f506a82000fa06c02e00f3d01780b805a82a4128034ff07b83a81c80d7061028ac00e004001f40c20550280080033c20d505e028013a085,0x18b3181c17ab174816ca16a7161d15d4157e151a14eb14a2143113c1135d12d3124911e61175110510a2103f0fdc0f6b0eee0e980e0e0daa0d470ce40c8d0c030ba00b3d0ada0a840a2e09d80967091108bb085707f307db0777072106be0674061105a0053c04d8046703ea0394032302da0283022d01d70166011000ba00490000) else (0x32f18df1d184f1c18471b183f1a183719182f08175707174f06174705173ed315fed215f66012664b116e4a116649115e18102617101e161016040f86030f7e020f77b61c7f1c367d80673af0cdf38188e6c30fc405ab870b4ed20440022d20460032d404602200180089d60fa03d60024010006d02801040700200088022800c002080f806e03501800825c0ae037010406002f015007c0231804c01600700370100064022007e506e03541a00cd04601323009802c00e006a02000c804400ba00cf057828012208c00845012807d03c81d403801500900135c19e0b70530238110087bf03f810007f03d01b80bc037dc03001740b405402600e803c01c009002aba05a01d00780380120055f010007f03e81d00d805b02680f25c0ae03700dc06002f015003bf81f40f6066032010804401e00e00480157c07e02000fe07d03a016c0ab2805401a009203801a80a4023f00f007583a41900689702b80fe04f01b80c005e02a0077083041780b8058028010207d03ce082fc1200360170042680b404a81d007803801a8090033780b805a829012807d03c81d6000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807303901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c460026012a08002a812408203c01c006402380098040015409204101e00d4032011c004c02000b004902080f007001900a00470013008002c010407803800c8050022008f807403001680b0054829013008801c00a35419a0a904a0230110085,0x11b2119a1182116a1152113a1122110a10f210da10c210aa1092107a1062104a1032101a10020fea0fd20fba0fa20f8b0f740f5d0f460f2f0f180f010eea0ec60ea20e640e3f0dc20d5e0ced0c7c0c260bb50b5f0aee0a980a3409aa095308e2087e07f50791072d06e40673060305ba054904e602fb027101f4016a00e000560000)) else (if page < 34 then (0x12f89260ee07601b80d930092e0ee0376242d304b025002c014c485aa09600b6202d304a00530e04a00527512fc1ec0f403b01d27513041ec076ba85a9051027804401eba45a7051027804401eba05a5051027804401eba45a9051008ae8169c144022b9c5a5051008ad515fc13809800e0062d415f413809800e0062d415fc13801cb4c57d04e0072bf154c1240900090042bf1554124012af8553049004aaa022810800a0025540450218014006aa408a00574107903c00e4070e860f003870307503981c806a0330193a11c5c1d40e6035019ba11c0c1d40e40350193a01c5c1d406ae8470307303900cc064e80717073019ba01c0c1c8064cc463706002e808003acbc63306002e808003acc463906001032f18d4180040cc463905d00eb3018dc17403acbc63505d00eb2e18cc17403ac6c60d05b00db1d1844168034c7060f05a00d31b1834168034c245d505400a308174c150028c1c5d105400a345197c1900c2024010b30832018404802168a3308308085a20cbe0c202168632e830808598c184042ddc6c506d016b6d83680b5ac8d120cc0266b03438330099a2c19804cdb46b3d6468bd14663cc463bcc0639,0xd8d0d410d0f0cc40c930c620c3e0bf20bc00b740b280adc0aaa0a780a4609fa09ae097c094a08fe08cc089a085b081c07f707b80793073a06ee06a20670062405f205c00574052804f604c404920460042e03fc03ca039803660334030202d0029e0252021301e101af017d01580126010100cf009d007800600048003000180000) else (if page < 35 then (0xcc20da0610108077acc1b405a9a02d00fa05501c00d4048019fa07903a81a80cc04201100480140060026082e40f2039ae81c80d406603201080455103901a80cc064021008a2a07203501980c8042011520190084034014009404401200500180097b02d00e803c01c009002aea05a01d007803801200552c0b403a00f007002400a99816807401e00e00480152702d00e803c01c009002a2e05a01d007803801200545411804c00e004001a00a0025ec084022009002800c004ba8108044012005001800969021008802400a0030012be0420110048014006002574084022009002800c004a88108044012005001800939021008802400a00300122e0420110048014006002454084022009002800c004bc83a80f406e03601ac09402aa083980ec06e034019c08c026be83900e806c0340194088024bc83900e806c0340194088024be82e80f403e01e00ec06402a9a82e80f403e01e00ec06402aa082e80f403e01e00ec06402abf82e80f403e01e00ec06402ab082e80f403e01e00ec06402abe81b007803001500900194103600f006002a0120032e206c01e00c005402400658413c05e01f008003e01600750413805c01e008003a01400646413805c01e008003a01400650410c046013005801c008003d341080440120050018008002c441080440120050018008002d041080440120050018008002fc03b506202f808803ef8076e0be01f7bc3b505f00fbdc1d982f807ddb0e3417803ced07160bc01e76438905e00f38a1af82c816003201871836305800c38a1b082c0061c40d7c1600308b443106c01622c10bc1b00588ac42d06c01636619e82a8055b10ce415402ad8066e0aa01549822d83780bd9e0c4c14802498049507703b00dc06c,0x13f813b91394133012a71278122111ca117310e91092103b0fe40f8d0f360edf0e7b0e240dcd0d760d1f0cc80c710c1a0bc30b6c0b080aa40a4009dc0978091408b0084c07e80791073a06e3067f061b05b7055304ef048b042703dc03ab037a0349031802e702b6026b023a020901d801a601740142011100e000af007d004c0000) else (0xd806082dc140099044021c0317807c03c016c08003f81e40e807002c00e3c016c07f03c81dc0e10007f83041780b70580280133ea0d4066031418408402a8137a605702afa839412808c0440217c019c0ae04b823c0e1e00ce057025c11e08a04301c009f6e0b005782a414809904400a2500b403a01a007803801800a8048014004f806002e41680af053821c071fe0b005782a814c08e0177f83f41e80ec06e02f00f95406a01d00b805802b815409a04201d008803c01c00a0048014006b082700c205c026810403a014fb81e40afae0c905c02801320910438063be0ff06bff83e81d80eb06782e815409e04e024811406afa07703b01d60db06782a80d5800b404001d008203e01e00e006a0300120053c01780b804c82140f207503801574e02f014f8024411e070017803fe018008003c81d80b005502080f80700350187c030015c08003c81d80e805802080f8070030017809801db00d406803301920c606102201080550268123b41a00a0048822002140060020008203e01c00c004bfa0fb07883a41920c205102781380920457903c41d40e90648308145b00b7050026412808800c5e01f008003f81e40d006102b80e26411204800874035c1a00cf0648264110048a0030010004101f00e006a030d806803241860880246b834019e0c90620264110048bc03e010007f03c81a00b005701c6b0308114086042015bc41de0ce05701bc09ffc0e006a03381920c604f026412c07903b81780a9fc0c005f82dc16a0b3057027808202ffe06b01840be04ff607982dc16a0a604c825806de00e906481e40e0069f1077833815c07e037f8833c1900c104c812002198092045021810804cf107483200f20690245501a808803a01700b0055024010804401800900400140090037c038010007903a01a00c205e02e01600a0038e806a83401920c604401225c0ae03700f807a030017803bc41d80d406803381980c906303081600ae054822010807002a813c09a048017ff03bc1ca0ce05701bb041780b705a82bc140040c105e02e016e0b005782800818806402a013008a04201100480140060027c82f016a0a904a01f40ea055b4e0c004e81080819841b40c202d010b6d1984184042,0x194c18e9185e181517b1174e172b16e21699162915c6153c14d91483142d135412f012cd126a124711b0114d10b6104610230fda0f430e850dee0da50d410cb70c610c0b0b9a0b6b0b080aa40a5b09f80987093e08f5085107d40798073506ec06a3064d060405bb04ef04580402039e029f02560200019d011300b0007100320000)))) else (if page < 39 then (if page < 37 then (0x3e01e00b103800e4021820b10380043e01e20c9060828012808803c00e4030010f1064830016a0a004a022008003900c0043c41920b8058028812008801b00a0021e20c906102e016e0b0054828812408a04400a3e01e20c906002d01600a004401c0072010f006082f01600a004c825c11007903800e406b840b805802a414c0a204902281100860145e02e016e0b5053829012e09401a6783241840b005102801240910450220021fc0e006082f01700b005002000fe07603081780b8058027813405ff00f006482d014009c04a822811008403800e4031e20d0064830c1100480144001fe0f207883b01c80d006102c0144070bf03f815008003c81780ae04f02080bc051e20c905a023411007902080e7c01820b505302200e0028f8078030016807001ccb815c06e01f00dc06002f014803b381900ae04f023c10c048f807002000fe07903081540a004f02680e006e035f907803a017a09904401c0051c0c1e00e403901c00c9920890240060021a80cc05a01d00b805802a814009a04401e00e006a014f783c015c04fe006001fc0c205c02c014009e04101e00e005ffe0fd07d83981c80c20517782e815c0ab051022ba01700a905202441100288003e41e80f306c02e016e078fe07203781a80c805a027810807402200f007002400af9078032416a0880380104063f20f006482d416008803800a3a01b00d006482801220880438120021aa0c90520250118088042d3019806c02e014009a044015c001e20ec0740324122070f507403601a80cc0648308144097049022811008402a813409140060018408203e01e00e0061fe0f907b83a81c80c20514001e20e806482801220880380043e41e40ea07483241840a28003381900c105e02dc1600a004c82500900180085f81fc08003f81d80bc04f01b80bf5c1700a004c8250110018de05f028013e099048821e820b603b00f8070037013005b581900b604b823c10c048c805b82c015e0a004c8120050010e606b03381900c7061015c09fc80d4066032018a0c202a8137f41e80d806a831012806102e813710148094046022010bdc0c805b82c0140099043812005c010ff07903c41de0e4061028b201700b7058029011008702400a2fc0fe04001fc0ec05e027810405fa80b404e025412008400878026412e07001b805f1816e0af04c8238110087bf03f81820bc05c02c014008003f81d80bc04f017eb83241700b70500264110018,0x1bc21b791b4a1ac01a3619b919221898180117771707167d15a5150114ab14201395133212dc1293122211cc112810c51079103d0f8c0f5c0ec50e6f0e260dd00d6c0cbc0c590bf60b790b230abf0a68099d093908e30872081c0777070606b0065a05f605a0053004cd046a03fa03b1033402de026e01fd01a7015e010800630000) else (if page < 38 then (0x7e83cc1e00b7058826412807001a6a8324148099046022010bd00d706a83401920880438123a01aa0d0067832412208804381231e04f017fb02f81700b7053026410e036a7048021c0fe04101f80438019c0ae04f023c11408603053819c06e02f013c09a04600753019805c0280134088031b083f810007f03b01b80bc03ee806803241860880246b035019c0c702a011ff81f00f107703a01c00d006002c0100070ff07883b01d00d005801c3301600aa05302380fe04c02080fec00e004001840bc0580268082000fd07d03b01c00da06602f013807c030fe03e01ea0e406a02dc16a0b303a7c034019c0c205802b813c09104402180f0010b003800c205702a813c09a020ae0540104063ec0de06b832413208702b6b83501a00cc0648308132088043815409a048fd07d03d01d80dc04681f3e01a00ce06102c015c0a204f024411008603c00434019c0c206002c015c09e048822010c0400084001fa0fa07983b016a07ca083e010007903b01d00d0038f806002000fe079034016008203801b8082f20c0040010407c03801060e2d3828813c02200f6202d412809104402170818008a0430210081c00c004001840bc05c02c010407c0380105041c008003081780b80580107d03b81d80eb06502ab3818408a043021009dfe0fd07883401600af0386d03381980cb061022809e04dbb05b82c015e0aa053023805da00b0048822c110010d006102a0122088043013808203100867832414c096048822010f0007883b81d60d005801c3f41f40ec06a82f00f8075030817409b8c0b70578258122088043fb82f01700b705a829012e09401a74035019e0cc06483081700b50580250122088043815409a04801a0042980cc03601840aa05002681100194007803a01800b8058022010007001e00e0041e00cf048823c0e002ef006c03501a00cc064831811008403801235c1aa0d305d027813809204578032418e07002b013ba01b00cf06482441100870247403601a00cf064822010e048b0038010007903081540a004d0107403601a00c905802441180880438120021b00d505c02d41400990440063e41e20c805c02c011004802080e406bc80d4066032018a0c20268123c41920b805a02c012008802080e4021f20f006482e01600880380104072035,0x1a1719a7195118ee187e185b17f817a2173f16db1684162015d7158e150414ae143e13da134f12df124811e411b5115f10c810720fce0f370ee00e7c0df20d9b0d4f0d060cbd0c330bcf0b860b3d0ae70a840a2109d8095b090508ae083107db076b06860615057d053404aa044703fe039b033802c7023d01da015d00fa007d0000) else (0x1f00f1070832414009904881c009003900c0043c41d20c904c0104072018f906c02d41400990440214031e00b4038010407ba00bd0500244110010d806082d41400990440214031f40be05e02ec15403701a80cf981ac0ce063824010c010fd07c82d413208501a4d816c07601f00e006e026004801f601a80d0066032418408f044021c0aa04d0245d02be828813c09c0117f83f41e20cf04881c2c00f1070034419009104001fc0b80480107e83c41980c804c82440f204802080e7e018008003f81e40e805802080e006e020c405a8264122088042d7d0a6033019009e04e01fc0d8061028013c09a04802080fc03800ce806402e016e0b00440120051fc0f606002e016e0ae053027812c03e01b7d02f81780bb05b82d415fae0d505c02dc1320940440063d01b80db06c035c1aa09402a7e83e41e20d806482e012008802080e4021c00c004001840bc05c02801040780380180082820e004001840bc05c0280082fc1560a703f81f20f707a03c01920bc05c02dc160091047022010e08003801840aa05002781040680180087c83c01d00d006482e013209104401c00900280087803b817c0a604701c005df20f006482441100790380104073fa0f907803a01aa0c905082440e004802080e4030010f907803a01aa0d006482440e004802080e4030010a004b81800ae04001b808203e01800bc04c020e807203601ae0d40660324184088043815409a048ff07d03b01d60ca05781aa000ff07c83c01d00d806a033018a0b804f02200f007000c7c83c01d009904401c0082031f907403401920a904c82441100870240043e41e00e805302641100700147e83e41e00b804c82140e0034b0038010007f030815c0aa04d0107f83f41f20f70768308145fe0fd07c83dc1da0e4061028b801980c003c81840aa05002681100820380106a8310148099046022010b6007002000fe079030815c09a020fd07c83c41d00d005801c3a01700b0054824011007901c80dc050010f1064824011007902080e4021840a90538294144092047822a020fe07e83e01e20ef07403801a80cc064830014209c04c824411008003c01200820390148080021fa0f107403801a80cc064828413209104402000f207002401040720200087403801840b8058024811408803000d8051d00b8058024c1100340147402e016a0b00548220051d00c205a02c012408a04401e4082039e80680300160099048822010e04001c80a0021a00b005382441180880438043f41e60b805b82d4148034f807002000fe07903a01a00c205802b8134041c00c00508244042018f1074035419209904881e409004101c8060021b00b804c824c110018a0030010004101c00d4060020,0x1ec11e2a1dd41d711d351cec1c891c261bd01b871b161a7f1a3319ea195f18e21858180f173416d1164715f1158e152b14a1140a13a6124b11a7115110e110300f8c0ef40e500dfa0d3b0cd80c4e0beb0b880b170ac10a5e09c70971090008aa082007bd075a06190527049d044703f1037402dd027a0224018d014400ad00640000))) else (if page < 40 then (0x1e60ed05b82d413209401a5f01e20ed03e81e40b8055020f302b81500a704300bc053fc0e0067033018008003e818409a0440200080019c00cc04001fc0fa06102e013c09a04401000330816808a0430210069c00cc04001f40c205e02e013c09a04401000333815c09e04c023c1140860278062f20fc04001f40e806c02e00f3c41a00c905802a013208a04402181080480147f83c41d80d00678304160070be03f010007d03c81b00b803c01aea829013208c044021408b900b705802a414009c04b022010e0480140063601aa0b5054826412c08800c6c035416e0b504c822010e018a603300fa061027813408800cbc03e010007903a01a00ae038d706482dc14c08e044021f541920b5048822010bfe0f107603841a00b005781c3541780b805a82c81480349a02d00e803c01c00d4028005b805a82c812807d03c81d65c0ae01f00c005e0260070036980cc036017009e04d0220032f00f804001f40f20680308154071840b30450218109c80d4066031418408a043021009be20c906102c01500990450218108028d805b82d4132094044021c031c00cc04001b00c205c02c013c09a0440100032c20cc03601700a004d0220032700f80700240060021d00d706803341920c2051026412408a0440122000ff06d03041780b004e026412408a02066832416a09904402171b83681840ba02d0108075c00c005082781380900087b035c17c0b805b8298132036fd07602d41600aa0460217a81d20e406102f81700b705a829814409601b6402c014c08803c8120082039d806802d4140099048822010e0180087f83b01d60cf06682a813c09c049022bfc1d80eb067833415409e04e024811406ae806a834019a0c904c8220091d00d706803241320880438123f81f20c005c02dc15c0a604f025810007f030813c082036017808001dd00d806683241840b0051024812208a0440120021fe0fd07d03e41d80b503e6a834019a0c90630264110048f106483081680b0049022811007902080e7c41920c0058022811008503c8100072035f8078832414c09904401e0072028fe07b03801ae0ce064831813c09904b021c0bc056f807002000f207603a01a00c205c02c013c0416107c02000f207603a01a00b1fc0f804001fc0f207603a01b80d005e02c00fbd81700b7053025808203f01b00bff41d80d0066831011806102e8156c00e004001840b80580278083501900b404e0254108048f006c030014009604401c0072018,0x1c1d1bc71b631b0d1a6919d2198918f21882181e1787172416b3165d15c615631500149c143813e21399133612e0127c122611c2115e10ed10b110410fc40f610eca0e660e1d0d860cfb0cb20c590c030ba00b4a0ab30a5009d3095608cc086908060721067d062705c4053a04b00440039c030502a1020a019a012a00c600700000) else (if page < 41 then (0x4001f20f0074036013207d03a81c00ab7c08083fc1f20f0074036013208003e81c00d805c02a8134083f20f1074038414009104401c0021f20e8064026411004802080c6f810007e03e41e60e806c02f014809804a02000fa06c02a8134082018be03f01f20e8070036018e094047822010c08003e81800aa04d0208063fc1f20f1074034015e070f7067031c1800970428103e41e20e8070034019e0cc0648300160099047822010a08003e81c00c204802000800316007f03801a80ce04001840ae04e0268083f81c00d4067033018a0c004001f40c20400100033e41b00d006102d41440a004c824812208a0440060021e00d806a034019e0cc044021c0e0048f906c035416a0a004c82200317c07e02000fa07402e00f004be40f107783981c80c8061028813c08f0430123601a00c205c02c01440a004c824812208a00c0043c41de07f037f883bc19c07f037e082d41600a004c82400fe04001f8042500a803400f40700290046a0270132095048021002a010dd06582e813c09c049022bd01b80d806a831016a09902a6c03541a00cd06482d4144092048823c1140880247003401920c004e026012208c04401c0030010f106a833419208c03e81840bb7807c02000f207603a015c0aa038b002000fa079030815c09e04d0106c02dc12008804381f40f207500c0043a01700b0048022010a0280087e03700e807003301820a104e024010c07903801500900180085e02e013209004281f40f20750087683541920990440216fa0f804001e40ec07402c00e31c83080b404201d7883a01b00cf064822010e048e006002000fe06102e014009e04101c00dc041e00e806082c014809904401c0051b00d506082d414009904400638019808003e81840b6058028013c09a044b404d02100e804401e00e004801a00a0034d01e00c405a026411808804281d00e004101e00e0063f00d50648300140099048822010a03800c7802b80e0041018f803541780a905202640fa07903a81c3e01c00d906a03201700a004c825011005800c7402e016a0b00548298111a80cc03e81d00c205802a813c09a04400a0033541820b7050026411008700c6c83541700a004c8258110018b0050025c12208c044021c0214c06601c80d806602e01540a004f0268108044012006002800dc80d406602a813408a0420110048014006b5009c049022810804d00900340156107e03201820bc05802b814009904001fc0fa07403701b00b80480077e038010007d03a01b00c205c02c013c078020b083f010007d03a01b00b803ce805c02c014809804400a0031e20e806a833c1920c104c02440fa07903801340900180087883a01a00cf05782441100700087f03c41de0d4067033018a0c205702100fe04e026fc03c41d00d406703301920c0050826412208804301f40f207003081340900400086cc1e60b5,0x207f20011f351ec51e621d7c1c961c401bea1ad11a4619a218f11874181117ad1716167216431607158a153314d0147a1417137312dc127912081197111a10b70feb0f7b0f320ece0e8f0e2c0d950d250cc20c380baf0afd0a730a3709ba092308cd083607d30770070d064105b80545045f03c803640301024301d3012f00230000) else (0x7c03c41c00d4068033c1800a8048823011008003e81e40e006c03401840ae055026811008203c0140080021f00f107203601920c206002a0132092048822010c08003e81e40e006803081000720180087c03901c00d4066025010007903a01b00d006102e01600ae055027813408804201a00880400180090013e01e20e4070035019e0c005c02d413209104282000fa07903801a00c205702681100800340107e03e01c80d405e02e016a09904281d0069f00f106483081800b405802a011408801cfc03c41b00d506483081800b5054026412208a0440218072018f807883a41b00c9060027013209104382000e006102400600210007f83d81e20ec07203401840b705a82c014c0a204c82580e0036fe07c030015c0a604f025810007802f013c072029010003be01800b605400e7e01800b905400e6700e004801c0060021ea0e806c03501980b805a027012008402400600210007f83e41ee0f207883a01c80c205802880e1f20f107083241840c1051026412408a04401200316008003e41d00e0064830413209004001840b80550278134040010f9067830414209004302000e006102a81200300108003c41d00d806a03401980c906102c0110084038015409a0488003e41d00e006a833017009c04c825c12a09004382000fa061028013c090010f7067031c12e0900430042000ff07c83c41de0e807203601840b805a828afc10007f03e41d00d805c024010005e02b813c08202f0085aa04e024010804d0080036d5830814409e021008ad5830814404201d008a7012207002400e0030010b083f81e00c1055025c12208704001fc0ec07002f013c05d7502980cc0510270124091047822810e08403e81840aa04f026808803c01c009002be41e20e806082e01600af050023c0e0040f9078830414209c04881c009001800877835819c0c706102180ae04fe807203501a00cc0648308144092047822811008402a8134091e00e806c03401400910380120030010bd03fc13c09c04902280fc07b03901a80b403af6078037819209904381c00ad2e07802b80e006e01b80c005400e,0x180b16b1158b143e130b128111f7112c10610f880eca0e8e0e520e090d650ccd0c290b500aac09e008e0088a07f2073306da068e064205ec052d041e0394031702b401e9016c00d400710000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2661 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10306 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x10200010011800100000100000211012201110200a020121000010100010000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10307 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10307 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10307 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10307 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10307 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10307 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10307 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10307 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10307 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10307 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10307 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10307 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10307 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10307 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10307 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10307 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10307 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10307 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10307 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10307 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10307 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10307 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10307 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10307 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10307 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10307 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10307 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10307 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10307 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10307 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10307 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10307 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10307 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10307 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10307 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val)<10307 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val)<10307 ∧ rawSeed (2304+i.val)=rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val)<10307 ∧ rawSeed (2368+i.val)=rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val)<10307 ∧ rawSeed (2432+i.val)=rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val)<10307 ∧ rawSeed (2496+i.val)=rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 64, refAt (2560+i.val)<10307 ∧ rawSeed (2560+i.val)=rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg41 : ∀ i : Fin 37, refAt (2624+i.val)<10307 ∧ rawSeed (2624+i.val)=rootMask (refAt (2624+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2661) : refAt i<10307 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_21 : i<1344
  · by_cases he0_10 : i<640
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
  · by_cases he21_31 : i<1984
    · by_cases he21_26 : i<1664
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
          · by_cases he29_30 : i<1920
            · have h := seedPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := seedPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
    · by_cases he31_36 : i<2304
      · by_cases he31_33 : i<2112
        · by_cases he31_32 : i<2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
        · by_cases he33_34 : i<2176
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases he34_35 : i<2240
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := seedPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
      · by_cases he36_39 : i<2496
        · by_cases he36_37 : i<2368
          · have h := seedPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases he37_38 : i<2432
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
        · by_cases he39_40 : i<2560
          · have h := seedPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases he40_41 : i<2624
            · have h := seedPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := seedPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10307, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2661) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10307, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2661
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba3055c829a4160a0be303258227c0ea6075506d6834cc0aea05b302ca805940bea0881043b83a1c030e0bf303df80fcc057203db09c8833640d730691035c4311617b60b71026183384170e0ba305e284a5c28ce12d1068882f4417c6024b01ea84b5a00ff13bd05ed80a2416e2124f07d28145c09fe0515026182e1c194214b102f08339417a2007f068d8125c08ce0d0b068482d0402b2024f01258287e270a03d581778061a04970b7100b18059417e60239844d816ba02b30b71055c829a417c6089f03a981d540b5e05b106d68362200ff124f067282f4417b6028905b883e940a2e051502618338418020b87065082e8c156e0ba105818299c1fda0bc509b584a5c25a20211024b819441a220be3075c83094049e02ad017780bcc05f203f7078384f3403e6018700d38079422a2115f003f80924049608a1011c8337c0b5e03db01f2805a402b20a1f01ea401fe188a007e8672c519c114704690339c346c092d01a58927852c4277a01a50582829a415720ba305f7849fc24b60b8702e98050c026e012d059282dc4102a0d4902ad847b40a6e0cef068b84f6426be13b7025382f6c0ce6066f07f682f1409d604ef014480d34092e0515028b813240b4205a702d5847c417c60e5b02cb823e412a60f51044880fdc1bee132f02fec3a0c17e501a58927852c4277a099906c281c0c103a12ad0451819cc034a0ce502fe82af41fef0b0907dbc2e9c19dd0ce586c28339426be14be82fec4fb40286037385bc84af2034b066d033981df40ede081d0a5a852cc1b0a07030956833a419da04c30a5f84a8c034a0b89059382f7417ca0133009480dcc17a602ad02fe82f1c1a360ded07db8125c0d7606b5027f8145c1a12046b06d4852dc16630d3304afc17d41263057502db417f60ede0be503be82f7406e60bd30156826cc0512066d026184a8c16860b07055d829ac174a0c0103c681e0c0e06096f066c808441fee0eb9017780bcc05ea02f701fb817f41f660e69027a830941a36046b025780cac282e08f781a38229e0466023e8195c0cac037301b90103417f60cda04c3095182d0c0efa0bdd01b982f4c25ee09a304c28260c103a0b2708e881dbc17ca11f5075282e2425aa0ca104bf825b419da0ce906758265c0ce6099304d4826b40f1a09af03c1826d4130e081f04db825ec1b0a0703095682694101a09cb04b082754131e096704df813fc0a2e04e104b88061c12d6016300b28274417ea098b04368270c1d3a0e5b02fe8125c0aee057904cf834242382120f04c0837b40b5e0e5304de82174114e09cd049882714247d086d81af80f6c1bd6093104368498a0bfb098b04b5826141306096d0676833a419d60987040f826dc103a097b06c281c0c255a09a504068258412ce09c3074e8396c092e057702bc834242382120f04c0816bc1ca609bd045382734138a095e81b9c33b419d20ceb06c281c0c255a126b0234845b409c2049701b4c0d7c1d3901a5840e852d40cda04c30951836140e0612ad0676852fc19d2067303be81dbc0f1a07830a598207c101a01a500a1804dc025a0b1f059082c340512034d08b682c7406d20b1b068d837b41f6e06bb035a813fc09c20da9069981efc0aea08f7072d40da6055a034d014482b9414a20b15054f8130c19da0c0106758361419b20211075c80bcc077603f7021c80e8c1fde126101b480ddc06e60deb04988470c282e085d068d8483c092e0d0908d2406961b0a081d038184ab419da14bf060081df40ede078d03c1852d42966081f04b78295415460aed05bb82c4c17020b83009d804bc0512034d04c1845b413460b7f02fe83ecc24f20c25068d812bc16fa141f066c80844034e01a5075c80bcc05ee03bb00f9808fc074601e5066f80dcc1c5d05fd83b782e0c055a09b303368130c25460b31097b82074162611d103be82e0423ea11df01a680a2416ee0aed05518295412fe0ce904cb819cc132609a904d681e34135e078304da836140e0612ad040f8272c131e04ff028b8138412e2138504b580bcc077603f701d180da406ee036d01b982744171605fd05be8346c1bda0497035d81ad41a120da902d7816c41b130d890699417f613820985014483a940986096d06768300419d20ceb04c38207c136e081d04bd836140e0612ad04d28203412c209d504b3826fc19b2021107fb8470c282e0d1b06f68125c1a1211a502d7816c42382120f02fe815e41ca609bd042e82624130209cd0498848fe139e095a88e1c130c19da0ceb06c28309418ee049701ed834241bd609310a5c445b619da0ce9067581df41b0a070309568203424d60469027f81384092e0d7106b68356c1ad20e9d02cb837ec0aea11c10448834cc197e082f034b8470c105908a38a5882074296a14b30927836140e0612ad040f82034277a11b50a5d852fc297a130309e282e9416120a6b055d82c1c17120b2705ee833bc28be0ca10099804a4190e028905ff8345c276e04a709af835340a2a04ff028b8125c178e04ef0334818bc19b204c905f28093c114612cd05e9811cc270a021109e080ab405de02f3017a80bdc07ee142f07bc8308c030e01e502fd806ec17ea0839095980f6c07be035f01a38324c0b220e5b0a42835640b42116d00b0815ba0377016700ab847ac1c82023d00dd80d64068e123f09774228e19b20d85038184ab416120cef06a68345c17ba028905c482074164e0c8706508203410020f3505a184fec114602ef01fb8061c02c60bf509b3820dc07b603df01af816441cb60d6f06ac8363c0aee0d3308e08238c23af0cbf08eb4228e17ba024f066c80a2417120ca1096b80b6c265e02b105fa84d9c106e06d30a6280d7c112203db0451837ec07e605b50a63c0594030d14c582c88396c1b1e059d02d2834cc1b630db1049144f161b0a07030956852fc297a14b50a598531c02860137070784f14153e0b15057282c7c28be0bff068b84edc094e135f014480d3404c60515028b82c6c09de062f066c81324164214c90a6282c7229930cd9058f832842991) (ReplayFast.packedGroup 2 0x69304e78266c105a095b048581d7413590ce5840b82f6c049e0289055c829a40d1a064709d381a1c17e6062501578339405b50f6186af83584100a12290741c3a1c1ec10ce5840b82f6c16b60821059282e1c190e0ca105d182ae414d20b05017780bdc030e023d00b180d7c17e6059509d3815dc24510cdf85ed80a2416e204c305ad82e1c1942))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1385015680bbc05ee09b300c38058c02ca024b04e882fcc13160d11044d8394c132e068704e3816cc139a062502c6815e40aea099101208270c11ae09810699808d4125e) (ReplayFast.packedGroup 0 0x46b))))
def a0 : List (Nat × Nat) := [(63,0x7c83c01b00d406803241800b004e026412208704001c00c204801b00c0030010), (172,0x7c83c01b00c605c029813c09c04b01c00ac036), (210,0xf8074832418009c04c82441000700308120030010), (220,0x14e06701b80ce05e02b814009e00e), (221,0xaa05381a80ce04a01fc0fa06a02f01700b405802b815409e04d022010808203f01a00880380180090038014004), (282,0x10007e03e01ee0f407803b81d80ea07483a01ce0e407003701b60da06b83501a60d0066032c1940c806383100f907803b01d60e006c03501a00cd06483001700b705a82a813c09c04b025412408a044021c10007803801a80c205c02c015c0aa04f024010407803601800bc040014), (284,0x7f83e417c0b805b829812c036), (293,0x1f20f005c029812c07002080fc06c02f), (405,0x14e067019c0bc057028013c05e00e), (436,0x5c02d412808d03e81d40aa034), (441,0xc00450218108040), (490,0xb0830010004101f00f0060020), (766,0x8003e81ec0f006782f80fc070), (825,0x34019a0b00488238110010), (860,0x7603ac1b80d0067833411804c), (1078,0x17c07f83d41e20e4068030816a0b005102000fa07003601700aa03c), (1105,0x68033c19a0b0048822010e010), (1107,0x15406a01d00e605c02c015c0aa014), (1147,0x15406a01f40e605c02c015c0aa014), (1176,0x5f02ec1700b705a829812c036), (1199,0x7f82ec1700b705a829812c036), (1295,0x70030010006102e016009e04101f00f0060020), (1432,0x7f83681700b705a829813c09c04b0248114036), (1570,0x1f20f007003601a80d006603241800b804c822010e080038018409003c01b00c005e020), (1647,0xf907803b01cc0e006c03501a00cd06483001780b80520278138099046021c10007d03801840ac03601a00c005e020), (1650,0x1f20ec07583a41c00d4068033c19a0c906002f01700b7055029013c09c044021c10007d03801840ae04801a00bc040014), (1732,0x36817e0b304f027012408a), (1752,0x7f83d81dc0de06d832c17c07e), (1857,0x7c83cc1d40e606102f01700b705a8290144034), (1968,0x3e41d40e906483081700b705a82c4144034), (2011,0x3e01440920450218108078), (2043,0x1f00920450218108078), (2283,0x3e81dc0ec075836c19e0aa), (2335,0x8003fc1fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c806383100fc), (2659,0x14006002fc10004101e00c005e020)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62900d482d52007f0ca10731800fc051201ab05e082ef41792024f09708287a0357028906508336423ee01a902ca823540356024f09e082f5416d214050408806ee0b3e057080d5c2f9c27ee0bcc801fc2e6415620a63057d82efc17ae0bcb05ef80a3c055a02110a2e84fcc05b201ab017780bd41d2a0e1109778058c02ce003e80b0c2df402c213f880a7c493c02aa0703097483614255a14b109de8053c0d1a01bb00de81e0c0efa086d0939852fc09ce055303e88352c27e9086d86c2839140e0612e909568174c0fa21315067783534276e135f02a9818ac164e0b1f01a6821b41a2e0fb3028b84c6210db14c106b783e8c25c6095683e8c3914026e0abd03e8406f6249e0d8500dd839140e0612e90956819fc037a14bf02ef8154c26060cff0677406f60e06124f033f81a041b0a01bb072281a3425d212ad02e984c0c28be0cef09ce81f440a2a0517068b833f40c4e0cff03158125c09de05530a5a82c9c163e0b1b03ae8132426320289066c82c7416420f5101fb8511a0377124f0346832840e0612e906c284ab4028601450099804a4190e0ba5055e82c2414d60abb058382d7416e60cef09ec84d7c276e04a705ff8345c17ba062b031782f1c1f660ee9024b80a2419b204ff028b806f40f1a076f05f2824ac25b20bd3023980ab40422138509e0850bc05de02f3017a80bdc07ee0c2300c383de403ca01bb05fa84b8c10da095b86b783ab212570d17077482f7416ba0ca106c28501c1686081105fa84b8c26ce0d6f07568242e06be14c08408c058c07aa132e80dec493c0e0612e906c284ab4157a0b0906778345c1f660517027f8125c1dd20b5d09db82f1c26be062b09ec82f74094e068102778132417ca024f03ae84b6417a604730a4580ab40422138500de8399c25ca085f017780bd4040e0ddb02fc835741c86018683aec1b0c0c8a085f06f181a4e27fe0dc68346c1c0c25d20d85095682e24257a1395068b82d241f660ee902e984f6426be0d4d09db8145c0c56062f05be8500c23720b830a61803540553055305894053e249e0155038184ba41b0a12ad0a5884ef419d60ce9067084e84029e02a903be81a4c0d1a1273093583ecc1cd211c702e9835a41a360feb023384b8c10be0f25058d81d741639068d83be81e340f060ce90675836140e0612ad028b8138409ce07d1034684c4416b9068d8381836140d1a049702338342408d2142109c982c84163a0b1f058680ab4051202db01fb810e424c213fd097141f46026e0121059383c8416e5069383be8338419d20ceb038184ba41b0a12ad00a1805140266012905ee82dcc09860693093583ecc1cd211c705e98346c08ce12e3042f82f1c0ebb11ad08c7852220d270b5d038184e8417ca077d03c18361409fe0517027081a34092e04670684811ac0d26046906f682f4c25c602ad0a5b41a4e08d60d09023382d7417ba0ce10674833ac0e0612e906c284ab4178e129f05e980ab4291214b706f484b8a0d1b070306c2835c41d3a12330971823b412ad02a98674833ac249e0703097483614255a14b109ce81a04251612390688835c40a2a0517091984b8c10be0957015484e4c260a13188154c493c0e061239028a8255c0a2e0d85067484ba4255a0ceb09ce8050c02660129098d8069616ba13e105b94053e0e060d85092784c3c1712124f038184e841706025900d281df41702034d014481e0c0276012f006a8053c16920b61015482dfc0d1a0fb30734849e4184a0d1b0685812bc16fa068500d48507a0d1b0b4905c4809641b0a0517027084e14077603a301b682e2c25c60d6b06b7837a41bd613ff0158c22440b2102a985a481df417020ce10674833ac0e0612e906c284ab424d60469032381384092e0685074e8346c23ee0b7c80d2c33a419d60703097483614255a139d033f84a2c2472129105be835c4184a0515028b82dfc19b2028f097184f0402c306290a354055629620155056f84df4159901558927852c4277a01a502f08205c0d1a08210582829a415720ba305c382c9419420133009482d6c16e2015506778345c27b2135f09db84dec094e133105ed819bc0c5e0fed05e28145409fe0517027783f6405120be303dd8093c02c2049706b083ab4110203db01fb84e1405520bd080b0c205c17b60be3012784cc4051207bb05e283fb416b604a705ff82084164a0b8706438328417460ab9055b82e8416060a67053482c1402c20bd108f880844055a0eb309e0811cc285e02ef017980bd405ee03f706118061c1ef203db01ef8079403ce035f00dd83ab41cb60bf306b78363c0aee0d3309148238c26750161840b82f8c17b60289099882d6c10420b2505c38321c19420ba3055c829a4160a047105a080aa405de03f700c380f6c02c6035f05f983ab41b1e0d33061c81f2c02c102a9840b82f6c17c6024f05ad82e8c15720a6905828201405b6132f015480ac417e6089b00b0822f41d0e0e53011ac210412550161825383ab41cb60d8f02bb834cc24520ed9034b8394c0f29015580d28205c10420b250a5882e1c02520b71009982d6c156e0ab905348299c21a210d7064384ef419420ba305d082c0c160a0811034681784249e0c0107d28130c27c213c3028a813fc0a2e0bdb025780a24046a06e5038381bcc0cd60bc5095182d04056a024f075880bbc05ee11e100c38437402c2016300b28055421da11e305f9841c406b20347044d841e424a205b305fd815d417f21181085941236210e109a815ac2f4416e20ab9053482f8c113e075303aa836b4056a07d10699815d4048305f502d9408d6034a0817041082c9429620b87009982d6c249e068d009482dc4278604af04b484ef427c20bdb014483a941f4a051704b881454136a09a90261825b409fe098504c184d1413920c870650825ec1362082304db82e8c15720a69058281784130e080504b082754131e096704b782664137e09a5003f835941ac20d6306aa8357c1aee048d04bf82d0412ca11d106228337c049e11f507b0832fc19ca09a305e88492c0469) (ReplayFast.packedGroup 2 0x497027782e0419b2028f0a37851c416fe12cb0108851cc02c20b8b063b80acc05b203f701ed80e4c06be08d4801fc1c0c0f16067f03408178425d20d850956833ac18020ce109d084a2c247212910685819441a22139d06b8835b4184a0d5b06b4814540a2e12e3042f805840286013300948321c007e0b5305a882d5c055a01bd814784fcc0357))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb6705b68204416d50393831384f241d8a13f480b0c1c0c249e078b033f81a040bc2130306c284c8c25d212ad057784af428be139d068b833f40c4e0515027f8145c16fa) (ReplayFast.packedGroup 0 0x273c501c23720fb103ae82cbc16ea))))
def a1 : List (Nat × Nat) := [(31,0x1f20f10740324180099049024411008704001f40e006102400e4052010), (167,0xf8078832418009c04c82441000700308120030010), (170,0x3a41920c004e02441000700308120030010), (176,0xf907883a01920c004c824410c08003e81c00c204802000e4030010), (210,0x1f00d806a826411008703c00d8068018), (213,0x1920c505a013408a034), (221,0xf705b82cc1600af055029811c02e), (222,0x1c00cc064831416808003e81840bc04f02680d004000c), (282,0x8003fc1f40f6075837819e07e), (288,0x7f83d81760b805b82c812c036), (340,0x7403001700b00520220080028), (344,0x7e03e01e40e406a02f01700b505202500e8034), (346,0x3e41e00e006c033818c0b805a827813809603801840ac036), (457,0x1f20d506483141840b804c822810c034), (582,0x3591984184042), (627,0x7c83c41d00e407003501a00cf066032418e0c206002d41600a204c825012208f04402000e0061024010407803601a00c0040010), (841,0x3b41d40e6072030816e0b50510264128034), (942,0xf107403901a00cf064831c1840b705a82c014409904a023c0e0034), (1032,0xe006002000fe06102b815409a04101e00c005e020), (1157,0xfc07c03d41c80d405e02e016a09904281f40aa034), (1197,0x3d01da0b805a826410a034)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98304bc8261c13960961065082754131e096704cc826fc134a0495024b813fc0a2e04df092b825c408ea096302d382ec40f260ea5014480d341382066704e882eec26ce083704528476c0f9a14c104de835bc1ab20d8f0699801fc1b8e140102bb81c6411ba05b300b282624030e02ef01d880b6c0746024704e68269c187209c704e7826a412da09b504d581d440cae06c7035f826541342099b03ca825640f7606b304ce4199e190a016300c380bbc07620195016d81916074605ab82098038a0b4f0b8f055482bcc14b60e5905bd82ee4026e0b4f05db8361402860b1906a48052c025a0b650906833bc26be04a7031981cd426c60ead072d835bc1ab20d8f02bb834cc00fe0dc680aac00fc171e0aa9057982b4c14b60e5905db8361416f614b105dc804dc169e0143058c835240296012d05b28483419de0d1707748129c2756052f09de8328409d604ef027f8145c0b4205a702d5813241cb6059705d980d441ade0d59047c8363c04b20d3300aa81bec0dda0bad05d783364051e140e80aac2ee404b2035105c78296c15520af306778345c166a0bb706c28125c24ae007f06e3821bc1bee0bb1014480554106e07cb04918124e055e036d015ac4e3405b5015585dc8096416f60bb705dd8255c055e036d00b182174107a138a803fc32fc105e0697042e820b41ca60956801fc52c4249e0155001f82c1414d20ab905d182b7c170e014f03c5801fc056a0d7d024982c9427020133009482d6c16e2048f89bd83f22056b13bd001f801fc0de60bc5014783fb40dfe0707056f852c4249e015500a781e2c0bc20b87065082e8c15720a69058284a0416b6064505ed848ec02520b71015a833bc2662137b02538145c1fb20be3075880fdc07b6147f0a3e82552056b003f0a588055400fe06ff09278053c170e0adf02f084a0416b6064505ed81b9417a20707099b84d140f1613bd065082dc4098613c307d2813fc0a2e048f015a81a0c1a22064b05f183ac405de02f5017c810e4030e024b05a0817ec0ae205af02db835641136058d09a540ad616e20ce105ed81bcc178a06ff037282e1c1746066708fb84a8c056a08d1046a82d04115e081105f941916249e0b8700a784d1415be078b02f0821fc28ca08d1046a84d0c115e0954803fc493c007e0adf00aa82e1c2962014f099b84d140f1605e109de8328417460ab9053482c14269213410340819fc0266012905ed82d6c16e2007f0a43833bc0a2a04ff028b8345c19fa0cff031183f64178a0be303a783cd40c8a06c105a08125c10220d6506b08355417e60ead02cb83a1c0aea07d1865f8394c23b1074f856f82dc417460a69055c82c1419de0cfd07ec82f8c178a0fed099882f6c05120b5b065082f440e9e12d7099c80fdc28f906c185e283fb417b60289056f82e1c266e078b065082e8c15720a690582811c40d860645036082d0410220bf3099c851f4113603f3046a8061c1d0e016502e4c394c1245007f89de800fc02aa14b105c38493c029e134105ed80a2415be05e109a4804a40f160681099b8328427420be3091c84a441a1e0d11028a8145c17a2007f0127835dc270a0b4101778092c030d014f85c382fbc24fe125b00a58050c26260b24801fc0554249e14b109de836140e0612ad0974800fc153a0ac305668328409ce0ae109918053c19de0d1707d985134092e00b103c0825241c160681033f848cc1f460e97056a837540d860cfd0313833fc0c56062f06408378c051e0ad7056c8371c0422147701f980fd425da011b80c38046c159605c900b0c225411a5014f80aa81c0c1b0a003f0a588493c255a12e905668139c15c2132309de83284159e0ac1056182a6c149a0a9d06708053c02c20ad9014481e040eda144d056d835c41ad20d1b091984b8c10be0ad50465822fc15c6145d066c8502c055e0133056483a740976006900318435421b210e30a4b8055c078a068d81ef8197e087a04268273c2a74272e014b00a182b141a92140a80b0c2b340ef607730570851340296014306b48502a029f0ac3054e8493c0e0612e906c284ab40d02067f09ce84a2c24721291032582b541ae20c25005882b5c15b6028f091980ab40fde13f30314806a415b1003f8927805540e0612e906c284ab4296213bd00a7817840f161323098181a040cfe003f07228517c273a0515028b8197c02c20cef06508345c19fa0627067f818ac0c5e049702778154c16360b1f066c80a3c0d1a0b0f03e882cac13460b1d010880acc05b213f3017780fdc18de0fef02738287e0236018684d1c2c3c1c8a12e908dc81d7416420f4d058841a36051e0cd906508048406ba0b1101ed8132407ee0b21099784b5c16560fb1058e4197e0e06078b033f81a041b0a13a1099a84a2c25220d11058d82c84184a0d69058e80a3c055a13f30314806a41e79003f83818493c0f16067f034081784260612e906c284ab4007e016100a1804cc02520c8701c98197c28be04e783c58493c0e06067f097483614255a1303034080e4c0cbe0cef067e813bc273a0ca10991814540a2e04e705a882d1c16aa0cd901478132416ae024f034682d4c1cce138506ec80fdc11aa092b81af80f6a0d1b140707d882cb410220b5e832fc3614255a0ce3070c846bc0cbe0d1b06f68125c10be06c30a4584ad20cbf0dbb067184f1c233904e7828b81454249e0d85038184ab425d2078b033f80e4c19420681098184c8c19de139d068b833f40c56049702778139c0cbe028903e881d3c16ce0bbd026482f04049e0e670a4584e141bb2085f01fb823541902068c83e8c24dc293e0e9683a7c3364051204ef03a78268c12560e67096b837640fa1092b866c80a2428da092b05b44268e19b2028905f382db4179a02b3010880b64125703f701ed80d7c10db0fdb072d41d3e19b204ef07ec81d3c16d20b75046a80844056608810a0680b620cbf0bbf05b582f2c19b2028f02648084425ce0bd7032f80ab4113a02d903e8c235407ee068d844080f6a09cf0517028a81c0c0f16068109748361409cd) (ReplayFast.packedGroup 2 0xd41092b4091e16f60c8505a78328415520a5b027f8145c270a02ef01fb8061c07b603df00b180594201e035105dd8363c1cb60d3302d18238c1251007f85dc809cc135e0b7b009b82d3c171e0a5b055482bcc1cb20bb706c28050c16320d4900a5804b416ca120d06778129c12d60d17077484d7c2756052f059a8321412fe053b04ba826dc130a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x143009b804b423360dd3058c82d3c16ca080f06a4814bc241a0b3506778345c094e0ee900aa809cc00fe06fb03768213c10ae0bad09b182ebc19b2028f01238126c09ea) (ReplayFast.packedGroup 0 0x1fe0296))))
def a2 : List (Nat × Nat) := [(31,0x1920c004e02441000700308120030010), (63,0x3300f807883a41900c206002c014e0a204e0264124091045022010007d03c81c00c204802080e4030010), (141,0xa004001f20f3074036018009804001e008203c01c80c0040018), (167,0x7c03c01d00c004401c0072010), (176,0x8003e41e60e806c02e016e078), (346,0x7c038010007903b01d00d006102f01700b0020), (583,0xf906c030816e0b505102801320970490228110018), (585,0x7c038010007f03c81d00d006102e01600ae020), (627,0x7883a01920c2058026011408803c8104072018), (725,0x25c0ae03f81dc0be03e01800bc04c00e), (740,0x3fc1ec0ee075837817c09e04e024811407e), (802,0xbc04b81f00ae04001fc0f2074034017c0b003e01800bc04c00e), (815,0xbe83f810007f03d01b80bc03e), (838,0x7f03f010007f03e81e80dc06c02f017007c03c), (1000,0x1fe0ec075833c1740aa04f027012408a), (1078,0x3e41e80e806c02e016e0b504b82500f0034), (1173,0x17c07e03d410007d03601700aa03c), (1295,0x140060020008203c01c80dc060020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10d7003f80594177205e10a3c84a1c169e0247009482d9407a2078f03c381dfc0ee20bb105d980a2408ca06fb038681bb4175a0baf066c80ab41d7202f301fb813841dca0bbb00bc833bc26de04a709af83ab40f7603df072d806a41b1e03c301e280f1c0aee13df07bc83b64184601e7086e8439c20de107708588427c210e10890848834bc09bf07cf03ca405e617760bb3014482ebc1d720439017980bbc055a0b6505bd83284171e0aa905798296c1cb20d8506008130c09be051700bc80274012e08af059a848442546083502d34137e17660b7b00c381b1c09be0b348270c220410ee03da826fc2d942546053f02fd8169c1bb205ae8232c2dec176e0d8505c782aa415e60ad3052d8396402ca0bb903b882ecc0f0e078f02f084a1c169e0247009482d9428f2046506778345c094e0495024b8145c09be05a5059a8501c28e60baf05dd84e1405de018700b4813840b5e0563075183a5c1ade08bf075641386116a08b907d183ab208cb0b7b05db83614171e0aa9057982b4c14b60e5900b282ee40ee20bb303c381e3c0bc2128705a78091c02520b6502618168c166a05a5027083a841cd211c705d7811941a12046b09718216c0cce08b900bc84d620b4b0b4f05bd82b4c171e0aa905798296c1cb2147905db8361409ea0517036382eec126e12e3074b837a427fe120e82d1c2edc1b0a1407023384a8c092e05a706b88375410bd03d1801f82dec29620bb706c282e3c15520af305698296c1cb2007f00b282ee40bc2128705a78091c02520b650a3c84ef4194207ff05dd80f440df6070905d683364051e05a3067784dec094e135f028b83f6409de136505d981c6405de0bb1090b8061c1022087d00b482cd40b4a08d482d1c1bb4175e06fb05d681c24171e0b8d084e8420420f61073055482bcc15a60a5b072c82dec15e20aa7052c833841f4a13c3027f8145c095e136502d180bbc2826018700b3843ba07a3003f05db801fc29620b7b06c282e3c15520af305698296c1cb2016505dc81784250e0b4f0123804a416ca07ff05dd851e4277a0ca10a34814540a2e03d106778129c1fb204ef05d981c6417620289012781b1c166a0bb706c282ee426460b4f05bd83284171e0af30a0382ebc270a02ef01fb8061c0bf605a5046a821ac1102087d01ed839e41902085e82d2c16941cb608b1073d41c661d8a087f07ed40f46007e0ad30a5882dec176e0d8505c782aa415e60a5b072c801fc02ca0bb902f084a1c169e1469028b813fc0a2a0247009482d940ffe147909de8328427c204c309e182ec4095e028901e882ebc0e3207ca83ffc24dc1f3907cb859a82d9416f60bbb01598058c030e02ef021a80b6424160211045082eb426b20d1b098641c6616f60ca105db8361408ce1473024b82eec184a0d1b02d181afe19b20bac81e8c2ee4176e0d8505c782bcc280e0469059a8125c1ae20d1b042f82eb41066082f038c83f0a048f1313058c4059602960143009684d6c16c9007f801f82e3c171a109d0840841ec20e613bd05bd8328415520af305698296c1cb20bb706c282bc4154e0a590a58801fc0bc2082b040c81ffc10161287058c82d3c02860129064382d94048e06fb038481c340dda0855042782eb4175e028f035f81dfc117608c303b882ec4176605a7090b83ae426be02ef017980fdc19de0c01026184a8c166a07cb0270812bc23c2016500bc8025c07a21491024d40f4605e6028f066c835b4184a0d5b06b484f7c03e60f0702ca8069c03ca01e702bb815e40aea0e4106e383164105a03d1089e422be175a0cd905c682bc4154e0a5905dd80cb42416042701be80dec078603c50a168505a02cb028f066c82d9416f60ca105c782bcc030e081100b282eec0b66092902bb8491c1b8e07cd847080f7a0f970b4f05c782aa415e60ad3052d8396416f604f5072d813fc0a2e057700c3820441b8e0165073582eea0d7f0bad05b282d3c171e0aa9057982b4c14b60e59035f833bc094e135f027781b04250906bf81478336416ca0b7b065082e3c15520af305698296c1cb213e107d28130c27860bb1028b81afc166a0719046b816341102087702d980f6c02ca0f6c838cc2dec1136089f05dd82044176506bf85b284a8c0a7e05a7044f81afa0b4f0baf05c78486417650247801f82dec29620bb7003f820641632012905b28321c171e0aa9057982b4c14b60e5906c281784250e0b4f040581ffc105613bd06508169c0efe08bb046182ec40512024706778345c094e0ead024a8125c1cb60d6f027f815dc28c20ea28123c1e1c0f1e0b6505a782e3c15520af3052d83964176e0d8505bd8130c048e0baf038c812541cd211c709bb835a408ca0467068483a8c0b2a0b3508d2816bc241e11a8838cc2d9409860b4f05c782aa415e60a5b072c82dec0a2e04e109c283a7405de049700c38119c1a121389059a4169e007e0b7b0a5882edc00fe0819058c804a416ca0c8700a182e3c15520af305698296c1cb20d8502f084a1c169e080b03ff820ac277a0ca10a348145409fe051702d3833bc1a2e04a7024b83f6409de0bb3036082ec40512024f038c8495c0e9e086b0743839e4254d074f87ee8396a0e330bb706c282dec171e0af3079a82cd40d8e0bbb041b8226c10ba0e99046b41b1e02c602af095c8061a0d830ec5043f83f720b4f003f0569801fc15e60a5b055482e3c1cb214b105db8361416f605e1094382d3c28d20517027f8145410320b19009482d94190e0143040581ffc105613bd09f08130c27860bb1025780a24048e0baf02d38125c08ce0d0902358199c113606bf846b81ace0b1a05b08333c2cd416ca0b7b09cf82eea0b4f0b7b065082edc1b0a0b8f0579835c4184a0d1b042e82eb419b205a305dd8226c241e086b046b4168e175a0211055382aa414b60a5908688435c16f602b3016c80bbc05e611e109ae8061a048f0d8502348125c1ae20d6d06b482174105e015587418371a00ff003f05c782aa415e60ad3052d83964176e0d8505bd852c4277a096f05dc801fc2755) (ReplayFast.packedGroup 2 0xa87053c82754131e096704da84ecc0d8e0d2f0696834fc12fa0a7d07378262c0b5e05b7041f820c4112a08a102c6815e413760dc7047282714138609810310818b4139a099f00bcc26442019007f898f82a5c02520121053d829fc1afe0fba801fc52c4277a003f05db82bcc171e0a59055382bc4171a0a5b055482b4c16f60d850868839641942))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa8f0a2a8265428420ea50144847d4049e096904bd80f0c12920e0b0a5282a2a07870a990157826cc150600b104b8825dc12ca096d04e982a04130a09cf040b826e4130e) (ReplayFast.packedGroup 0 0x78713c30685819441a22064f04d682a441352))))
def a3 : List (Nat × Nat) := [(31,0xc004e02441000700308120030010), (63,0x78832412008802080e406e010), (170,0x7c83a81cc0e406102f01700b705a8290144034), (178,0x74032016008803c8120082039), (188,0x4001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e6072038c1c00df06e036c1b40d906b83501a60d0066032c1940c80638310044), (291,0x7403201700b50580220090028), (481,0xfc07c03b01d00e406d033018807f03f01f20f107403601ac0d4068032418e0c506103001700b705a82c014209c04c8258120088043821010007d038018409003c01b00c0030010), (623,0x7f03e81c00dc06d83581a40ce06502780bc05a), (624,0x17c07c83d416a08003e81b00b803c), (723,0x1cc0d6067032018e048), (857,0xf607a82e016e0b5053025812a036), (863,0xcc06401f40da048), (864,0x4001f20d806a82e016e0b504c825c0f0034), (867,0xe006002000fe06102e01600ae04101e00c005e020), (908,0x3e41d00d806a82e016e0b504c825c0f0034), (935,0x4001f20f406c02e016e0b504b82500f0034), (998,0x2f80ff07e03ec1d608003e81b00b803c), (1023,0x7f83e41e20e806c02e016e078)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb430108849a405be037d01bd80bcc282d011d893e8144c0e06137702ed81844128e093f030d81df40ede078d07d98345c1a360d6906128471c1cd212ad02d28217c0ace011d06758351c1b760570808ec144c26ee0e6909568176c07120cef07508342c1a12055d008e8035407160f29058e82c6c16560b0d0144818b60566126882d2c144c0e06137702ed81844128e093f030d81df40ede078d07d98345c1a360d69061284ab40712081d04068207c0cda011d06758351c0ae30dc5070782bf40276034d09fa811961122059481c4c348c1a4a04f4808ec144c1cd20d4309bb84ab40bb60cef0750830041a0e04670235813d4023a046502f680e24157e0ba905e482f7c16160a6d059582f9c17aa0b45066c80a3c0422034d009d80ab405be0b5f017980bd405ee023f8257808ce0656023f01198505a07130389058e804ec0ae10389815981694065a062d014780e220c5b0bbf05e080d340c57036d09c540e26056605db066c8084424d202df01c480d9c06da036b08d580bcc1f1a0ab3057f82994282d05a5859d82cdc167a028901a68084406da03a301dd83ae20ae30bcb05de82e5414c20aaf057c82f3416a60b39014480d34055e036d025780e8c2716043b01dc80c9c06520429011e80efc2829046585b382dd4165e0b6d05b480a3c08a3036d0157849a2023b012f008e82c7416360b2b058680acc051e12688226c144c09ce0fb3068b835a40e061377073484ab40bb613030276846d41a0e145f09e4836ec1b8a0b090707804ec028613f502ca83bb42862035101c9c251c1121003f8273852c4277a003f02268119407260a4f056982b7c14ea0acd056e83614129a08170381811040f021233074b848ac15c60d71041b820e40a0e128b024b84fc415ad0395801d82b1a072704e70226811940bc2039505db82bcc171e0a5b055482a24176a0d8501c940e5609ce044d023281784072a078b022882a541506094d040b801fc088208d305408145e11360a988228c139c089a046502f081e2c26060395028b82c1414d20ba305c382fa408820451037f8145417e60e690a2f84e040fe60d7703e3847c20a2f078b06c282534102e0703042d8234c11a212e90340848ac1bd20de306ec837d40a2a0b0106e341136089a044f021f8112416f20acd05c382dec15060aef05c582e240bc20d8503818205c0f1612e30469837a402370de30916400fe09ce14b109de800fc023504e788dd8493c15a5011b82328046c152a0a750544829e4150e0a83054981784102e078b065084c7c00fe0949037e8234c11a20681033f83a5c15020dd9044d8227c11420dcf06fa82a6415220e7906e3829f4105e0c8500b182a3426e202bd07d28482c0a3a0169821a8061a0237046500b48293c15a60a9d056f82b0c15a20acd056e81c0c102e0d8506508139c0f020949099181a040cfe139d0a3d848cc1f460e97056a8148c19020d6b06b8837a41bc60dd509458125c1b8e0cef0361833f40c5e0627056b82b640532147701f980fd4279a0c6f008d405a608ca01690582829a415720ba305db82e1c17d2078b037f81454290e1469041082d6c02660b2480b4c11940bc20d8500b482bcc171e0a5b055482ed40727070903c38168a02d30465040b805a40a2a147a80b4c11940bc20d8503818205c0f1612e9095684c0c0b4a062d0650819fc0d021323058084e7428be0bc3027f8145c0cce131705b7804cc190e07ff05ac82fb40ae20cef01c98345c094e062b05ec8125c1fb2075d0a3a82f84179e12f101f98399c2916018706ed8217c02c6016902cfc35740add0571840b81e2c0ffe0bed05ac8361426060703097484ab41602139d05e1833640cfe0681067084a44251613e109d08342c1a220bcf06b8835b4184a0d5b06b482f6417c202bd042f806a405320e3308fb85174279a118f046a81654086e08a102cf8482c0ae1066780948048416460fbb05ac418b6260612ad00a1804b41c8a05a3098b411960c5a0465052782b4c15be0ad1056682b841b0a01430273820741589062d854a82a241506131f054b4119608ca0b05053482ae417460bb705c382fa417de127f037f814540f06014b0a2f411961b0a0465057982e3c14b60aa905bd82ed417720709028a83ba4275605c787348345c1cd9046586c281c0c255a046502e38188416020ab505c282e7c17d605fb00a1849d20c43051509bf417ee17d6014305914169615de0b8502d1c145428bd04658381852d4103a12e9023281e0c170a0beb009682dba08cb081d02ef836140e0612ad09818119424e6051505c284c4417d5046582ef84c0c255a142106a4835140aa6145f028a82e140787014305f5400fe296213bd001f82a5414ea0a89053c82a1c14e60a4b0541846ec263e0a9702f08205c0f161351003f82a040ffe0a9901e1831f41ac20d5f06bc835fc14fa0a7b00b1804cc14fe0e63054780a240b460cef0a1b83e9408ca0a8d005881bf40e0a02b309a6838420b470a7f053a81e2c15060ca109bd84edc1d5a00b10545822041c22058d866c83eba08cb0289054182a6402c60a75054481e2c102e0ca108dd84e84286e0fa5054882a34016202af0127838440d8e043504a4852720787003f054a82a2414ea11bb0a5882a0c263e0a97040b817840f16007f054081ffc15320a4b053982a1c14f213bd0941849dc190e03c3037e81bc40e0a06e3054582a3419b2028f01598119419de137b025384ecc097e04ee8232c2a5c0ffe0a9905418328414ea0fa5005884ecc05b20d3d069f80bbc07ee018702708058c25e608d1053e80f4610a20e6e81e1c00fc150614b10544829d423760a95098f82a5c0bc20a79003f849dc02661283054081e2c102e0a4b053982a1c07860cef09bd8129c1a9a04ef069d84ecc12920fa309508234a0787003f053a82a2423760a950a5882a0c263e0a9703c58205c0cfe068104d28178414f2007f093b804cc13060c87094182a040ffe09b109a88272412c213bd065082a1c12de099904df83384274213e107d28130c0785) (ReplayFast.packedGroup 3 0x11d868d830940e060e69093e84ab40bb60389008e805fc04660ba50584829ac15760b0705e382f9424f60bdd067783a8419b2028f06008342408ce046b05e984e1427260b43010880ab405e602f5017b804cc06560b5d0a0b812bc11ed023380bf8144c1f660d17068d830940e060e6909568176c0712125f00a18383c19de0ea10600834241a0e0467023583c0409ea0b0d054f82c5414a20ae5058d82c7c16420b1d025783364051e034d015684b5c042202f3017a80bdc0465011d83be81dbc0f1a051307d98345c1a360c25038184ddc1cd2127d09568176c07120611049f80474174a0b09053582aec160e0bc705f282fd417ba0cef075083364051e02af06008119c17a6))
def a4 : List (Nat × Nat) := [(31,0x18009c0380120030010), (141,0x7f83e41ee0f107683901840a2), (142,0x3e01e20e006c83581a80c90610304140099048823411008404001f40e006102c00e4030010), (180,0xbf830010004101f00f0060020), (287,0x55029c14c06a03381980b504c82540e806c02f01700b005702a814009e04d02100bc0440120070030014006), (452,0x1700a004c824c110018), (457,0x10107c03d41e40f10720350182074), (458,0x15c098047813c03000f), (481,0x1f00e00300104072029), (488,0x8083c41a20be057829811c02e), (550,0xf807883601920c1058026412207d02400e4030010), (552,0xfe07003041780b8058028010007f03c81840b805802b813c09a02f), (562,0x7e03e01e40e406a02f01700b505902900e8034), (627,0x448120030010), (651,0x1f20f705b82400fc010), (710,0xa083f010007d03a017009a03c), (719,0x3b81da0be05802bc14c02e), (721,0xe106c03401840b805802881320920488228030010), (739,0x3401840a705102801240910468228110010), (765,0x1f00e00540180082039), (784,0x3e01e20e1064826412207002400e4030010), (789,0x7f03e010007f03c81d00dc06802f01600ae03e), (790,0x7f03801820bc05c02c014008003f81d80c205c02c013c09a02f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2df066c80bcc07ee0ec10a0b40e3e05660b35019682a240a260e69024a811ac1a360bad066c80844282202de817cc2a240a260aa9052d82e3c15e605db0273813b405f20cef068b84dd409360b4f06a0804ec024e1257090d82d9205f305db027382a240a2604ed08ff834341a0e0b65024d804bc1ad2011d82ad82c62021f14b1001f8176c24fa04e709de804740f161303033682a5414f20a8705258205c12960f8f0087813b405f20cef09ba8510c14fe1283009d8048c0c2608d302d482a0205f305db027381e2c09da04eb0545829e4150e13030525852ac129608170670847fc286e0a810546801fc04220eed0a5184822021f13bd0a588139c007e011d0336849f4152a094b07c782a2c051e0cd9053c82a1c0bb6078b09818292c29560817028d8043c19de1443017c8234411a6038f053f84a0c19460361009182a040ffe089d044f82a641522039905478529c265e137101fb81a0c07b60cfd06cb8140609de05a9030c40e66150e0a4b027384c0c14f20cef0313812a40cfe0683027781b8c2941038f85438292c09ce078b0981829e419de051b093e82a5412960f8f054580a3c19b214ab040b8129c10fe04ef05478529c151a14a10108852a405e603f7072a80e0618ee04e0817cc139c24fa0a95040b8176c150e0a4b03c584c0c14f20cef0a218146c2956013b01c7829fc151a0d9306a68529c1cc60a8e8087c4ef4296204e7001f804740cda0a79054382a1414ee05010a4c8146c24fa0a9504a583e3c1516081703c58176c19c2149b0087829ec0b2a0fbb07ad82344295e0d11068681a0c034f073b02774043e277a14b10273800fc023a066d093e82a5412960f8f05458205c0f16143705468084419c2028f066c829e4150e05db09818292c2956038f04688234c1bea010f053f852bc19460123043d83e24150214ad01fb8227c02a311a7016c4043e0bb604e7033682a541296081703c58234411a60df50a1b82a3419c20c01093e83e3c1516028f066c829e4150e13030525852ac14920a85053b829c410fa087f0a5682a3c23ee0a990918852a4267a06830159813bc05f203f70548819440c9e13f302c781384049e038101248069c194208ab00878454c02a1038f84a584c7c0732038f009d804bc270a0a7f0540810e41b260667030c82a64202605ed037ec0acc0de3032d0212419b60bb6078b0981849f40a2604eb011f82c1414d20ba309358517c17a20707037f81bcc1fda0bc50147819b419de1375067d812a416b60bdb065184a0406ba0ee701ed80fdc1d720be3090082dc402460b250410850ca0cdb0513011f829a40bb6078b093e82e8c26060b050a2f81bcc178a06ff0383849ac17a204ed08ff847741a1a0d0705b882f8c1ea6049b06b6835a40cda06c782ad82c920cdb02ad02898176c02520123030882d6c1cc6093b05ed82fcc049e0eb901bf849a42925023f840b806b61296122a808ec52c4007e05db093e8139c277a011d054a829e4150e0a710539829dc150a0a4b052482a5c263e0595009d804bc01aa0a7f05408364c0cce0a99011f81e0c0f1a076f03be82a44151e02af01b680a24069a03a3024980eec087603b9028d80b7c231a061b0a2c81c1414fa138b02148480c064e032901df806b419de04af86a68129c0b2e023182ce813d2035b04e706008130c09ea04af011e850540462115500d6845ca047f011d054b852c409ce003f093e8176c152a0595009782a0402760a7f0525829cc150e0a79011f84dd423fe0cee811fc0474007e127d0a588176c152a04e7054b84c7c0b2a012f0540804ec14fe0d93033382a6401aa0a4b0542829dc14e60a87053c8272c130e13bd028c8146c0a02023f0a4c81bc40e0a06e3034582a2c151a028f015980b6405e6066d067785104287e04a70131813bc092606c3826482a420cdb028f066c82a5c09ce0ce109f08511429360a8f072a8098c0c96049305484165614f20a7b093b820742641023f828d8146409ce0a95054b84c7c14960a730543829e40bb6127d009d804bc01aa0a7f05408364c047e0a8f01448098c069a0667054c8124c152204c90277812bc094e059506774199e127e05a582f5818620b2b0ce1054b82a3c04c6051b028c82a540c96068702ca837b40c4a023d017b80ee4270a02db01d1822a4151a0a4b053982a1c14f20a95093e84fac153202b901578393a0b2b0a8f05438472415150567823b84812047f0d93028d81464152e0a4b053982a1c14f20a95093e8139c095a135509f082a4419de025909db8189c287e143d0545819fc0d0e080109b884fac26120a98808ec52c4007e05db093e8139c277a051301c480474160a0a6905d182fbc24d60bd101c581e0c0f1a076f03be82f8c17b602ad014480d34047e0707033b80b7c0776057100a18159a0ae30ba3053482c140bb60b250a1983c841a920b71009382d6a0acf0bef02ed804ec01aa0b5b01d18364c1dda036d030d8180417e5023f85f782f6c069a0289053480e2417460b05093582f44055a0ab705d082c0c14ce0e69024a830941a360d1707f682f1419de021106008341c08ce046b016f813d4168202f3017a80bdc047e126681c5c29a40a26127d02ed80e2417460b05093582fbc09d604ed01c5833bc1a2e1375067d8126c16b611f1009d8049c164a0b71026ec14bc0ab5038b82ed813b409d60bef05348338423fe0d0d093382dc4025e125c808ec144c12e609cb02ed8261c13aa127d02738258412ce096f04cc826fc0e06062107d9826941cd2137704da835a41a36099f022681e340ede077d04d7826b41352011d06ce836e41b860da306cf83684174e0b93093284ba4173a0b9b077c8264c134e099704cd8050c0276012f006a8207423be0ea501a6826340c22061b04c182d34130a0b6304db825ec1382093f04a382134231a05ed04e982eac139e089104de825fc16660989015780db40b22059508e8826cc24d204dd0257815e413420b9704b6825a4130204750119c258c12b9011d83be81dbc0f1a051307d98345c0239) (ReplayFast.packedGroup 2 0x39905a78049c16ca04c309f240e6616320a8902898176c048e0f01029b8342416ca0e6900968215c1dd9038f860082ee4233e02f9013982ebc1512051305c682bc4154e0a5902ed8139c0286013b009780354169e0b6506c983bb4283a118d03338186c128e094f05d882cd417760edf014480d34065a02b309c580dac06ce038f037d81c34175a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x125702f48184a07330b8f052d82aa415e60cef05dc8144c0bb60d93025384d7c244604f503c9848741a820735092b83ab4026e118c81c7c2ee415120513027380e3c1632) (ReplayFast.packedGroup 0 0x2c7c47b410ae))))
def a5 : List (Nat × Nat) := [(135,0xc904e02641000700308120030010), (142,0x6402e01600a60520220090028), (168,0x2c00fe070035810006102e014009e020), (211,0xf506c035418a0b804c8258110018), (214,0x1f20f107403241820a004882200e0010), (280,0xbf05c02dc1660a004c8250110018), (281,0x8003fc1fc0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031000e), (287,0xf907883241820a004882200e0010), (380,0x36019c0c806082c013207902400e4030010), (448,0x17c07c83d416a08003e81b00b800d), (453,0xf807803601920c104e026412208803800e4030010), (455,0x3e01e20c806082c013809904382000fa06102400e4030010), (460,0x7c03801b20ce064030416a099048823c11008602c0120072018), (599,0x2fc1780b805b82d41400990440214068018), (622,0x5c02dc1600af0548290110028), (640,0x10007b83601820bc05c02dc16009904a0220080018), (691,0x33c18c0b70578264110087), (696,0x3c01d00c1058026412408803c81c0072028), (711,0x3c41d20d106703201820b805b82c01520a4050026411e0880430120080028), (714,0x1e20c905c02c012008803c80e4050010), (722,0x8003fc1820bc05c02dc160040), (819,0x7f83c41820bc05c02dc160040), (865,0x16e09904b82400ac010), (867,0x7802e01600a605202200e0028), (888,0x17e07f02000fe07602f013c07c02f), (894,0x17e07f02000fe076030813c07c02f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xacb033382b8c01aa0a9d052784ef403ce061902f3817b40bca0ac706998320c05ee04870683811ac1a120d0b023482b5c0566032d01be82b640f22028901a684e140926138b017480fdc087208a900728109c0b620c69062f83194078e03db06f5835cc0b16090506d3836940ea1037d857180acc04e60761056d80db4084a043909c28511c28960ad4817bc338415c20273056482b7c14ea0703024b80df41ad20791003184f6c0573059b02cb4079e021e0ae1005b809cc14ea003f02908147c24fa14b108bb82b7c09ce0ad3007382b2402fa014306c9804bc159606670571803540e0613bd03018079c1a0e0d090685811a40b6e05af056b815dc06e202b9056c80a24069a138e815cc1d840c8208ad040081a1203cf003f008782b7c128e0ce1060082b84016e0273056182b44159e0ac1053a8141429320521028f849f429621177027382b4c01ce0ac900be8050c1b26012f05658199c15c600d5038182a6c149a13bd024b8346c15aa0cd901478079c15b2079101a68199409a613db0951814dc0a820ac7064180bdc270a12df015c8018c15ae06cb042684a7a00c70ad9054d82934153a0a4f025d801a400c610d508718436205ef04e7017380bdc07ee119907424079e277a010f053a800fc24fa04e7056f82b4c0e060497068d82b54051e0cd906b48356c184a06030570802dc04e6050502908147c29621177007382b2402fa014306c9804bc15960667057180354153a0a4f03b084f5415b6057702ba80abc06da13250249834cc05e604390807830e40e66072101c782b5c0f9e021100f98079c0f2a03c702168516c065a059d82b582b1a071f0a75093e8139c15be0ad303818125c1a360ad506ad835c415a20ac30a048191c109a11c1065f81a5c0daa0daf0416402de021e0a75001f814840a3e127d0a5882b8422ee0adf027382b4c01ce0ac900be8050c1b26012f05658199c15c600d5038182b4415860a9d052784ef4016e0cef068b83534092e038f06f58251c1e5e13af0985821741bc211c081c7c2b8415920ad309ec82b64069a028901318124c15b60d17038180e3c0c86064d056b80acc270a02f501dd80fdc07460ecf020080e5425de0ad506f68188c0b1f06b50226c1aec07330da903df40e5608e6039481c7c35340d0206870406833f404870591096d8165a01cf0ad1056182a74149e013b009382b1424ea0aca805bc00fc2962010f0570845dc15be0ad3093e8139c02fa0143008782b84296204e7001f849f415a60adf08bb805f4025e0acb006a804ec1b260ce1053a814140a42051f038182a74149e13bd033382b8c016e061902f3817b40bca0d3301c782b640512026301a68124c15b604d3032581a1c01ce0d1b06f681894092e085d02348517415ae02b309c284e2c05ee08a9012181c6c0ea9038f827382b4c15be017d05638320c15c60a75038182b0c153a0a4f01be8513c08d60d0b023482b540d0e0ad70147818a40566032d010880b6427e602e901c5c319c01c9037d857182b7c14ea0703024b835c41ad20d1b042e84f5415aa145d02ce8166c27b612a9056d82b5c288e020d815780db425d500b7857182b2c1b260ce1053a814140a42051f057082b4c0e0604e704a38180c016e0ad901448098c069a0493056d8134c0c9600e7068d8125c1a12046902d782b5c06e2138e8073c2b6415a20ad308e482b52016f0ae305658139c15a6017d060082b8414ea0703056782b0415a20ac3054d82934153a0a4f01068121c289e0d070233811ac1a120d0b023484a2c15aa0ac702db81a1c15ae0801040683364051e0c830196815dc0c5202b301088371c05b213f3065f80ba407ee0c67063b8308401ce03db005b845e2041b0acb0569829d40e060a9d05278139c092e0c2506b48346c15aa028f09ea815dc0aea0d330106819fc252212fb031482b5c234e13f28106c2b54051e0ae3056582b8415a20ac3056982004109a11c1010682b5c056613f3031481a1c1a1e0d110325816bc15b60377045640836051e0647034b81a1c0d9e06d503148083427e5017d8562820742625010f801f849f409ce14b102ed8043c02f6038900be82edc15e60b8f052d82a24176a070904a783ba41cd213770a2f8345c0c220787067782ee41a1213aa80bec139c2962003f02ed8043c02f60389093e805f40f1602f90582829a417460a9505f480dee0dfe145e817cc05ec09ce023f053c82a1c149614ab0549405f6021e003f0273852c4277a017d054a82fa40f06038a80bec05ec0bb6127d0273805f415260a9704a784c7c0b2a0eed0156c04ec14fd017d82738176c02f60389093e811340e06062107d981e340ede077d0956839a4238e1377058082e7c17d60d1b068b82f8417b2126b05e1833bc069a0bcf02338342c167e11910591817ec025e00d503088186c16de093f02f682fb4057a032d0315405ee0a26051905494043e2962003f02ed849f409ce13bd008782edc15e60b8f052d82aa41512119f028980be41296017b06778345c0936017d05a784a1c0c260d43092b8523c0bce081905b28048c1631017d85448144c09ce0b8f052d82aa415e60cef068b8126c1b26137b025381dc409ea1227090e405ee05f20a8902898176c09ce0ce100bd82d3c250e0f7106b68126c1a0e04ed027a81dfc2705017b86708300405f2094b08cf82ebc1512051305c782e34213a0aa9052d82bc4154e0a5905798176c09ce0d9307768187402fa017b00bf80e3c0f1e078703bf81dc417620bb3014480ab4270a02e90179810e40732012905b2817ac0bce05e505dd82cd4065a1203021380df406f603c50859841e420e210e902c781bec0e1a0bad066c8504c282d058f859a8300415120b8d057882a9c14b20e69024a811ac184a0d1b007282eb418d202110a0b40e6616320819012340e3e0bb604ed08ff8343416ca0f03009482c6205f30a8902898467c15520a5b05c782bcc0bb604e705dc80be404e6038f06778345c1dd20495024d80e64169e0137009d8049c16320b6506a58163c0aa5) (ReplayFast.packedGroup 2 0xecf01ed8101408021192817bc33641906034d017b80e8c06d60417020180d9c08260ecf01f68039401c60c5f06318316c016a0d730717850541bd21148817bc0eac07f20ecf01ed810340812119280f3c043c15c200b7013982b0c15a20acf0560829d4007e05050a4c814840a3e127d0a58845dc15be04e705698039c1592017d00a18364c025e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x289068b82ffc15c20703056782b0415360a4d023a811c4158e02f7056a837b40c4606bb035a80df60d1e07be817bc320c069a0289066c80bdc05b602e901dd80fdc0746) (ReplayFast.packedGroup 0 0x71f1135087740bde15b2))))
def a6 : List (Nat × Nat) := [(49,0x16a81a809c04c0254108018), (91,0x1f00d805082701000700308120030010), (115,0x1e20c905c02c013008803c80e406a018), (135,0x2701320800380120030010), (189,0xc105082640c0010), (190,0xf106482e016a0b004c0220050018), (243,0x1f00a104e021c1000700308120030010), (262,0x16107f02000fe07903701840ae03e), (289,0x7e03e01c80d405e02e016e0b505202500e8034), (342,0x16809003c80e4052010), (348,0xbf05e02e016e0b50538290128034), (379,0x7e03e01e20e006a033c1920bc0580290138098048823c10a08003f81f40d006102c00a4040018), (380,0x3e41e20c906082641240700300120030010), (445,0x1c20d806483081700b005102801320920488228030010), (446,0xfc07003741a80cf066832c13805c), (453,0x9702b80dc03e01800bc01c00d), (455,0x1750b5216105102780bc03e011008002c00e), (458,0x130091047813c03000f), (460,0x3f01c00dd06a032c13805c), (550,0x7e03b01c00dd06a034019a0c404e02300b804c), (711,0x3f01d80e006a034019a0c404e02300b804c), (718,0x7702f81600aa04c023805c018)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1165006542136031a084b80c78011a107f0d0906808156a02b7015b03d2c04840319029d814e81e94177d083b832f83b3a10730b51057b82ab416ce0835807b8161a10670d910694834c425b9016f8059805bc106300d10078c03c401d1082f80a6820ae000e00cc8362c1b1410330dd504254204610b60dd1042e4203e1076047102b9402fe0886036f00af810aa017b08d504748234a01730a5d052f802e4017e00bd059b8434c0a7e0b668406c0344019e0007040580c2c2961080b80018003c0f91080386708435210031031081a81f220f9f00f100ca81f2e238a00d08009c09c4015200868003c004c000e07c9886a8111619c210d2819fc14d4018a0b36818bc204c100e0dc68063c031c0a7a10d2810ec058c18b60445064780c5c0062021d007280cfc1c5907bf81598111c205107bb81bf8108e057a042283c8c203c10060dc683c6c2e4c17220bf908448423c21320c2b0614830cc15ea0af7055582ab414be0a5d08688435c20d210e50836841d4216210af083b8425c20de108d09b481d7617ee075986978424a0eab00f5066d8042a08970c9d022580d3c23a9073580cb8041a0e4307c9027e41c6e1abe0d65065d821ec0c7207fc801cc00a40072049682b1c158c1bae05428386c12dc246d070585c982e442116109b0840841ec20e60af5057b812040ac20d310838841e420fe1099084781c0e21121091037dc30ac0dc70c2f035ec43bc21bd0491835e8344c09220e08836ac0a241d7106cf84928239c124506c9809681a5e02b6122e8336c34541b1605f30699419961aaa0d5902de8146c0c35010d81ce804340745064f86aa835640bb20611828d818420c9b06c9034f81b2a0c830ca301448386a0c6b0cd3073a41896126a0ed68310c34ac1a4e10930617843b20c3b0cf7067e813aa0347063500d182a3a0c33063500d182f6a066f0d5b06ae83ad206670333063880cda0c0700a100548126a0bff0d4f0957417ee0b620f7502f7c36fc1b820db70865417a615da0aef055182a9414ae0a5508688435c20d210e50836841d4217610b70694841dc20de136882d8c16c40bb70dbd06da8430a0b630bfd0863836cc219105a9849b839ca05bb06f309cc404fe027e0e3a80ffc0a1c033603bb01d980ed407720e7700ec83de4047a01ff004280b720b37019b099441656284604ea82c5c23ec1b56090282b0c41ac21d210ed02aec309c21bd054185fe8150421820db306de842fc196210c482a0c2ff4196a0caf0862836d4217d050585fe836fc1b8205050658832bc2191050586db837041b7e10c3065a8431a090304810613830b421be04bb8859843a4090f10790838412062102107b0839841ac21da10ef08388437c20f20c2908594113e0a360e248026c30cc0f6204a506908142c09f500478023831bc0099043f816b80a9405b901b580d7806d40eb1043985ba8362c1aa20e4702ff4048e0246101a821bc0c2c1db9042d876381572084f077f043f85142082f0171092c4104e1b4a040d86d381d6208130d8b06f0815841e910405811481c1c177501a9863b831e4035206af094e4100e06f202f9817c82dd2071f0d5f06b082204071d040186af8358407b604e101c7c0d740b21038d85a2829bc1de20bd481c2c04640707019900c640dde1b1a0ee106e08161205f308a901bb82f9a04cf05af06ff816da014700a1005181fca047f0be705ba80e14115501e781c18060602de011480bec4214210e108905fc82fec1eee1094805bc4ef4296204e7001f849f400c6011d056982b7c14ea00b7038182b8408921177056e8147c26ee1014808ec52c4007e006300c0849f409ce13bd02ed80474160a0a69055c82e8c176e0a950289805f417d206ff03c18517a02fb0a690582849f415720a9505d18144c24d6044f021f811240c22061305f982fbc1ada05ef03c58126c23e204ec808ec52c4007e05db00318060424fa04e709de8254403ce017d008e810fc02f60389030880be41ada023e808ec00fc00c609510a588176c0302127d02738099c1512119f05dd8144c0c220eed03098359c1ada0b4f02f7817ac0be6049b05b28495c02460d09008e4099e09ce003f093e852c400c6018102ed82544277a01e700be81e2c102e0f8f07aa8099c0a26122a8133c00fc00c609510468837d424fa04e70a58829e4150e0a9903ff852b41502087b043e852bc14fe01230a214079e12a205db00c08112402f606110776835b403ce023f854483ba4176901e787d980ab40b29017d85dc82a5c0a2607030073c4ddc0c210063801f849f409ce14b1008782b4c15be0a750381802dc15c2006308bb82b7401ce051f04a782b2426ee061100a1805f2016f0a75056f82b4c007e04e70a46808fa00c7010f056f82b4c14ea0703056782b0415a20ac3054e8293c007e127d0273852c4277a0ae108bb8039c15920d9300be8050c025e0acb033382b8c016e0611030d846340bd2126b07d9839a4128e094f05638526415ae0c2506b48346c1a2e0ad5067780a3c04220d0b00f384f7c071a0ad909b58018c04ce034d00d481e441d3a059703428372c0aee0efc81c6c2b8c05660ad3031481a1c04e60761093480bde06da0ada80f3c0acc22ee02f3021b80b7c071a1202805bc043c007e127d0a5882b8422ee0adf027382b4c01ce0ac900be8050c1b26012f05658199c15c600d5053a81c0c15a20ac3054e8293c277a051f029081414016e027300f3833bc1a2e0d4d09ec8125c0f22066501c7818640bce05e5020080bdc15ae03950240410061bd613af092282172071f0ae1056982b44149e0a9d0561833bc27b20ad901a680a241a9a0d170282814840a3e0acb00be8364c0e060acf04a38180c05ee0ad7015980e54270a048101dd80fdc0746101d0767822a406d6036701e28101408021439083d841cc071e0ded0311835cc0d0a0d5102af84704078f057702da40e3e07ee02f5017982b5c05120a9b054e8293c149a10d1086b82b3c15820ac3056a83364042212ef01ed831dc194a141708708306c071d) (ReplayFast.packedGroup 4 0xc8b031a8253e067a00d283c6c2aac155a0a5f052e8434421ae0af7057a84da420de107705c982e4417f2078d084484374211e094d884c8252e20fe10b1083c830b42581094981cd80ef6077a0334849bc09b4044e02de8491c359c1ac209058795823e610420552847bc17cc1c9104638057802ac0c25031d80238011400520894818cc0c64063a05fa8115c08ac0e020bac8230c118419c204628474c205c246508e381378238a11cf03db065480f8a06eb0c9301e580dd4022d08e5861a834241a1a04fc8471c0284100108e1827683cc409e108dd8644802d4005208c38069822fe01ae0046802ec015c00ba10d501e7c189c0e7903cb81e580f3c0bf5043388a18042a085300f300b580dbc02160433021441fd601d60b3683f9c1fcc0e9207f4845dc086c117300a10015422d617260b9108458426c20fe10b3084c830c41163117d0847422b617260b9108458426c15ea0af70240834bc115a0c2906188437c212210e90844841c4211e10790457c426420fd00418020800aa115b0af5057b841ac21ce106f083b82e4c1722108b084d842cc21621079084c841c4211e10e90455c4224115310df0450c30ac2121002b80228011c183a002b03e44227e191a018d04268063c00560045044ac30740f91087d837f8127205cf02e50173821ae0112085f860c8034210b7013306258321c0166015b00aec064c01a1015380ae8054c10a9085780b38055c10ab10ed0428c42cc090d084f80b38057c02ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4504c1c035c031e09818a2b8060a0adb056f02b68350c0921097f86b18357c2425097d837784e6212f700570895425e6022a011f808f8034212ef11ed0592425d617d20f8304b9c089c04460bb704b8c4edc1789096f86b78363c12db0f1d0699425ae1a3606f7024a425a616b60d4d02cb4259e102e078183c081a0212cb0d2b0694822d420f21071069382e4c17220af5057b8439c21da106f0616830bc20ee10b10848842642112108e84b1c320c1c0a00cd005a80cf6189a07c8819ac0cf40326033504b0c31e41f3507058382834b41159095d8695834bc0e09095986bc8388a1253092506d7824a212af03f107138179e18d203de82dfc179c0b7e06128376c1bb4205d095582df83b9212a3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb4d00be8420c21561073057582ba4169605610838842a4131b1439034cc30a4185a06bc80f4c07a40d32109084c5c32ac05870c4901614038615d20aeb08358439c20de10a70840842a420e210e90876834b41a4e10b306148437a01b3018500c18036401c20c7304c4c3c5c067100db819d8035c031e033900c28060c01b6098786398033a130b) (ReplayFast.packedGroup 0 0x131f))))))
def a7 : List (Nat × Nat) := [(3,0xaa808a0148064014009), (9,0x11805082600f206101c0064028008), (21,0x1550220090045014009e0300100044014008), (28,0x6802c012208c04400bc01e007), (32,0x1550220090045013c060020008803c014008), (35,0x440120050010004401c008), (38,0x1aa0cd06082f013a099), (46,0x2aa03d01b80d806a832411405401a806402a00a), (49,0x1380800380120030010), (81,0x8003841bc0d80680084032011), (91,0x9c0380120030010), (92,0xaa80cc0538130052027), (94,0x7e83ec1f20f60740360170078), (95,0xbf03f80fe07a03c81b8082037), (99,0x15501520a704500bc04e00a), (108,0x5001800a804001c40d8068028010407003001780a404000f), (109,0x2220c005402000e206c034014008203801800bc052020), (112,0x6602bf82d006801e), (115,0x2000d006082e01600a00488220080010), (120,0x9482b80dc03e01800bc054026), (134,0xbc03e010007903b01a00b0035), (142,0x1380990380120030010), (143,0x9b82a00700300148098048008), (145,0x9402a00d004901b80d4052011), (159,0x17807c02e410007903401600aa035), (169,0x6602d382e814409e02080fc06e022), (173,0x140040010407803701a80c005e020), (174,0xa082a00700300148098048008), (183,0x5702a00fe06e01c00dc06002f01500a4048008), (190,0xcc60c2), (192,0x13605b01fc0ec03801b80bc04c016), (209,0x19a0c5048012408a010), (212,0xa6034418a06102a814009a03d), (218,0x6f03601ae0d204b013c092047), (243,0x13607b82d80fe03801b80bc04c016), (244,0x6db067832c09a04b), (255,0x5e41c00d406603200e806803081600aa0500278134092019), (270,0xf005701fc0e206b027810405e011), (277,0x1c20d106601c40a204c), (287,0x3f81ee0f2073035816c07e), (307,0x3cc17c0b805b829812c036), (334,0x1c20dd06601f40ba04c), (353,0xaf03780fc05f02d015809c00f), (366,0x6a83341920c604c8244110048), (371,0xb082a013005801c00c00520240100064010007), (379,0x1ac09803f81e40ee018), (380,0x1fc0f703f01e40ee036), (395,0x3e41e40ea07483081520a2), (396,0xe0607203881bc0c804f), (398,0x1550220090045014006002f0100044014008), (409,0x5c01e008003881b80d0050), (410,0x4a41e00c004001c40dc06802080f8060019), (411,0x1b80cf066831015604c), (414,0xaa808a0148094014006), (415,0x1980a9053813006e027), (442,0x38184d816c07d03d81e40c803b01c00dc064016), (443,0xb605982b81560a2049022806402a), (449,0x9b820008203e01e00e0060020), (450,0x5b02000ec04101f00f007003701900c004c020), (454,0x3f819c0ae04f023c10c07e), (455,0x7c82e016a0b104a01f40ea055), (478,0xbc83c010007103701b00d0030), (483,0x7b03cc17c0b805b82d414c036), (485,0xe0607d03d81980c803b), (487,0x7a03701b00d5064825010a054), (512,0x17c07e03e41700b5058825010007d03601700aa03c), (513,0xfe07b81f80f2077), (514,0x1fc0d104881f80c2051), (516,0xef05f82ac14408a), (518,0x6f03741b60d806b831812c056), (521,0x3741b60d806b831812c056), (523,0x12e05f82b80dc03701800bc05200e), (529,0x17e07f01fc0f4076037015c09e03e), (531,0x3e41b80d506202d4132054), (532,0x1fc0b404001fc0f407903a017807803b01c00dc06a024), (534,0x3a01840b805802a414c0a4051026412408a), (537,0x5d02d00f407401f00f007603801a80c8054024), (539,0x9402a00f204901a80c0052008), (540,0x3f81d60bf05b02ac13c07e), (543,0xb003800fa06102f01600a0020), (546,0x5540450214014006), (549,0x30016807d03c810407c03801a80c0048014), (551,0x10006082f01700b004c8184042011), (560,0x1900a804c0240112008), (561,0x80030417c0b80580184042011), (576,0x1980afe0ba0510278138022), (579,0xc6c5d3), (584,0x1a209e047821809e011), (605,0xcc05a905d0288074022), (642,0x1d08e060f3), (672,0xe80703), (686,0x2d415fc13801f), (688,0xba457f0510278138022), (689,0x3bc16c0a7051023c10c026), (694,0x1dc0d105802bc1540a6043013c05c011), (709,0x4001fa0f4076036c17807c), (714,0x3e01c00d406402e014009904a02200b0018), (717,0x70033018007903081540a004d0248104070020), (724,0x7f83e41e20e806c035c170078), (728,0x74238181a80cc064), (735,0x8003e41820b705802bc140040), (749,0x74238183ac0cc064), (755,0xbe03f010007d03d017007802b), (756,0x65e060027808003a), (759,0x70307981a80cc064), (765,0x70303901a80cc064), (767,0x2ec16e0b0057829811c02e), (769,0x58024411c08c0440184042019), (776,0x8003041780b80580264080021), (780,0x1e00cd06281c0092045), (782,0x36018a0b8050026410a018), (784,0x1bb8d8a5d22d3828813a022), (786,0x3fc1fa0c105e02e015e040), (794,0xb803c00fa07103401840a0030), (800,0xbe03f010007d03601840aa035), (806,0x3b81bc0cf066831811c04e), (807,0x4001f20c10558264080021), (818,0x30417c0b70558264080021), (822,0x3fc1b40c105f82ac138092), (843,0x140060018408203c01c00dc06002f), (844,0x1750afe0a204f0270076022), (862,0x2ea15fc14409e04e008803c01c), (866,0x3f81e00ef075031c0dc04f), (868,0x14006001e40c204101e00dc06002f), (871,0x3fc1fa0f6077037817c07e), (874,0x16007002000fa06102b81540a004f), (881,0x2ea15fc14409e04e016c04401c), (886,0x3c419e0af0500244118010), (893,0x1750afe0a204f02700b6022), (897,0x3599750afe0da0510278138022), (898,0x2bf833013804c), (902,0x3541920a4046022010a015), (909,0x1f20e80728354162085), (912,0x7f838417c0a004f825811c01e), (922,0xa082d00e803c01c00d4048014), (938,0x13405a01ec0e603c01c00dc06a024), (940,0x3771b1413e05a), (942,0x3771ac413e05a), (960,0x7c83a01c20d00648318110048), (966,0xddc0cc05d027813804c), (968,0x3c81e20ea07483081520a2), (978,0x140040010407c03c01b80d4060020), (989,0x17e07f01fc0f406e02b813c07c037), (991,0x17e07f01fc0f406e030813c082037), (996,0x554045002800c004), (997,0xa004a01800a8040010407c03801800a404c008), (999,0x4bc1800a8040010407c03801800a404c008), (1017,0x4001c20de06a8340140060), (1018,0x12e06602b809803e01800a804c00e), (1024,0x2aa046013008a02c00e006e035010006402200a), (1025,0x554045021c014004), (1029,0xaa808a0148044014009), (1030,0x55409402a013808a03c81c0070030014809804800a), (1031,0x78833c17c0b005782a814c091), (1032,0x4001e20ec0738340160070), (1036,0x3f81e00ef075033818e06e), (1045,0x15502500a804501a0070030014809003200a), (1047,0x15502500a804501e40d0030014809003200a), (1048,0x5702a00dc03e01c00c005e02a0148098048008), (1049,0x10007e83e81d80e006602ec0f8061), (1050,0x7902d81680b3051024806e035), (1052,0x1e40cc05b02d016604c), (1053,0x3f81f808003f81f40f407403701780b803e), (1055,0x2e01600a9052023c10e028), (1061,0x504120050010004401c008), (1062,0x4802000a004101f00f0070030010004401c008), (1063,0xa603f81980b404101f80b804e02200e0048014006), (1064,0x330174c17403a), (1066,0x330169c1740a204f00e804401e), (1067,0x6602d382e814409e03f810407e022), (1069,0x15008002080f006e03501780a4040008), (1071,0x12805400e0060029012005c010007), (1077,0x12808c02a013005801c00c00520240100064010007), (1086,0x7083241600a00488238118088), (1098,0xaa808a0088034014006), (1103,0xaa809004502000a004f02080f80780380100044014008), (1104,0x1b6c1b401d), (1108,0x6db2d415fc1b409c), (1109,0x6b32d415fc1b409c), (1110,0x57f06602e813804c), (1111,0x34418dc184042), (1112,0x68906d03300b404c), (1114,0x63706d033017404c), (1116,0x2aa044012008a030814009e03000c8044014008), (1117,0x1550220090045018409e03000c8044014008), (1119,0x4a4120050010004401c008), (1121,0x4801a00a003801800a404c024010004401c008), (1134,0x2400d005001c00bc0520240100044010007), (1136,0x3601840b8053828814009904b0248114018), (1137,0x2aa046013008a030812407003701a806402200a), (1138,0x1bc0be053828013e087), (1139,0xbe03f010007d03a01b00b603c), (1140,0x4001f20f10760324122070), (1147,0x7f83e41820b8058028013e040), (1148,0x7c83241700b00548290110028), (1154,0x3e41920c205c02c01520a40510248114028), (1169,0x1f20c906102f41700a90510248114028), (1172,0x4001fe0f6077036c17c07e), (1179,0x16007002000f206102f0170092011), (1188,0x7c03c010007903a01c40dc06c0340160070030), (1189,0x1978c6a5a705d028813c022), (1190,0x68831a969c1840ba0510278084022), (1191,0xb881a00700300148098048008), (1192,0x3c00fa07103401840a00380148098048008), (1194,0x7f83e41e80f1074030416e078), (1195,0x4dc1f80ba04001f40f405c01f00f0076032), (1196,0x4001e20ec070833c15e070), (1198,0x2bf836c19804c), (1200,0xa0030010006d02080f8060019), (1201,0xaa812805402280d003801780a4014008), (1202,0x2d3833013a04c), (1203,0x7c83c41c20d00648318110048), (1204,0x7802f01700b204a02140e0034), (1205,0x38419a0b00500244110010), (1206,0x7603841a00cf06682e813c09c049023011404c), (1207,0x70834019e0cd05e82d413c09c049023011404c), (1208,0x78032416a09904402140e004c), (1209,0xf005a826411008503801840a2011), (1210,0x2c00f007002d413208804282000fa07002a8080032011), (1211,0xf005b82c015e0a404c82200e0028), (1212,0x5b02a00ec03e01c00dc060029013009002c008), (1213,0x111042011006a02400c8030010005), (1214,0x70835419a0c90630264110048), (1215,0xc40588250110085), (1216,0xa004a01800a804001a008203801800a4040008), (1217,0x4441800a804001a008203801800a4040008), (1218,0x1800a804802000d005002080e00600290100044018008), (1219,0x9402a00d003d01c00c0052026), (1220,0x5402000e206e03601a00a003801800a404c024), (1221,0xaf03780fc05f02b013809600f), (1222,0xc725d42bf830814409e04e0168084022), (1223,0xafe0b404f02700b4034)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x947832a8195c21a6000500e8413de1f8a04f7076b40f361ca2067f09d083f7a079303cd01e480bea0c2b0d8306cb8251c0c290a53865180d3c07c90a5186c1810ea127f0e2d056d80bec19a203308430c2a7c15420a5305288434421ae1069057382b9410c210dd06948349c216610eb083c8428210c31081083d8428c15ce0ae508738428420f210b30696843b20be705cd06cb80c04126a0ac506af8240c0c260ebf0771817cc09460e36842ec24d41589068b842e81a2c10c107b583da81e760f3a13b88278c0a2404c602de821ec13240eca04f08219c24fc1589032981948332c01d103dd866a833340bf502a5864c830dc07ba010b021980fbc18d202a481eec30dc18ea0c6308a280a9607ba02a501f1410ee1b2e09470227403ee087a043b064d830dc074603e3017e80c0c18d20ccd02fd803ec227d0ae183b282b76095a04f0856dc0bec0bf6031b818d80cca15b3039f01d780eb40232011700858306418a207c881adc18740cfd016b80b580d6a15af0c1d0628844ea06b703ef064c830dc01e6012708a28318c0215034981a480d6c0bf50ad5860e83144226d0ad18278813ac15a2073c8569c1dfc095a14650213813c415a30cf7076442b3e198e0cc9008c42b36099207650300c23840b5d030187768180414fd02fb818080bec0bf505bd82de8462a10b30e5109dd4214e10a60859036542b2e19a20c55089b40f4e07a6042b81b3810aa15930ebf096481612158f0c11060281f220f3f079f03db834ca158b05bd02f5c17ac0c250321862c80c8402db016d007442a4e153e0aa105298294421a210d7058b82b9c15ca0b150a1c841ec21460ac30549843b41a5210dc8561c2a7c15420a5305288434421ae0b17057382b94162a0d2f06968349c212210dd08448439c210e10a10560c426c157f10b3083c42af61ebe05e58253816520bb305d90773416de056612248245c122c0905058182f2816040b6d0a77858b82b9c15ca0b150835829dc21ce0c270614830ac133610a1083d841e421460abb887682ad61a5e0d2d09da412761a3606dd02348127215670bff025483af213c70d8104f1825aa113b00a90290c1484260d080584028234c11a2089d074342016100a12290558c3a1c2481051f828f8360409290aaf80438303c01150a77858b82b9c15ca0b150835829dc21ce0c350616830bc21421439083c841ec21460561052ec34ac14b90aad86cd8221413710aab81ed82ca214830deb05208384a15530ed303fdc1d7c0ff50a77853b8349c162e0ae7057282c5414ee10df0539843a420f610a28539c34b41a5e017d05394206e1b2a0f9083e1c206c06720b2683b5c1f0c0ed607fa83bac1dd40e790485824283a82154f019500fd848d401d50aa5871b83d921547034b01a1817ea097f04bf06a1816ca153b0d81054dc250423f10a99872c846fc27520e5c801dc00ec08ea0b1c854bc39a408ce0d7706778218e1a2e049483c3c1e1c0a25081f8728848020673030d040f82c62062b085d043180c5406710a93854f82a8414a60a5108688435c20d20ae50573843ac21421079058b805f4162a10b50859841ec213610a30843843b4211210dd0548c34ac21210a8f8276813c40ea60cf30682833ba0f5707ab069942a36183e001100ce8012c151701f907a742a1e033a0f4100fec07f41e9d0323864880c8c1e720a648033c2ffc18a2006708964185e000a05f180148012a0bdb0b2b0212c0c840849017182f8817b4161a017105884184e0c2e0d61030942a16191e014b07ff40d8e11120b0f01b18221c163d08fb874f823ec1ac20a8386b68126a15030887044682ca406c20b0e853fc364c0b9a061a853ec328c27d10a7b8374840ba11b3087504978236214f301870917802c40bc20f56853bc2b9415ce0b1700be8420c20fa10a5087782c5420d610df0876834ac1a5210a3053ac41ec14e7108108bf842d214e307e90537c1fb40d010305841180c14164d0a6d8676833a419ce0ceb03eac39440ede0e4a8057c02bc0faa02d684a2c365c128a08fa8535c095c036f01b700e84299600620a6381918039214c3014500a0813b214bf0d770233812720613078b07d240c1e060e0309033f40b86055e024f01704144e0bb2051302764268601560051801880142131f0b4d057582ba41696106b00708439c186a0c2d0617841bc1342098f0853829761a5213b4852dc073c03a2019d04d542966283608e0852bc4fbc07450a5583c18293e0dfe067e8526c1e2c102f0817033f4292e0c7612128524c333c19ae05fa84e8c005c001607c88070c2744185600e084eac021c13a70c0b00eb4274620d60b4d00be82bac15d200e10618827441a520d27085a8273e139e10ec84e8c2d3402fa0aeb05748268421be0d2d0874842d4139f10a9083842736183a001100224272e07ce02e304e142726195a03de84e3c4f3c009109c581f980bbc1387027f01ef832b405b1093d878a823ec11a208d706fe83774062d028586a58345c264d01e380f1807ce050a01f2841bc20dc124b0deb043140d0618720df9075b405de06fe0173803a80452019700cb00bb805ca0677103b019880cec06820f048293c1f1c127a08370492414960a4e0d270292427060f8a089903fc814b61a7e0d3702964095600ea02550044426fe11b207d983ec83c52137b0d5906ae826ee10ea09b983d1823ea113308990493c1f14124d09b780d78076e033601da84dac1dd4136707a303f840de606de03790492426c6189a0c4f0717426be183e0e810224426b603a20f4104d5c06cc0f9109a981d380ecc009609a7810180742107b083d08d042696191207c9018e8313401af00d7006940386169a0b4b00708263c2305044982248268e051e02d484d0c2d3402fa10830855841cc15d60ae905a58158420e210a904cfc266c21be10ef04cec30b4185e143884cdc30a41856143884ccc06bc1cad099782918029c260d09958053804ac0305099385a382bac165a099180628150a122709130424c377c1091098f8697834ac131d) (ReplayFast.packedGroup 5 0x23ec2b641a66047d023782a5401420227016a82bee05c60046856cc2fbc15720ab705818299c14d20b050696815fc0af6058302b082dc416b610d900988328c069e0ad88084c2f1414d20ab905d182c141212090d048780acc055e0bd105f181cfc19de0633068f80424111f0c81075a41cfe0caa064d0152c341c15f9010985d182e8405560af105fd8241c121e0bc5015982f44055e0be303ca8424c17ee0fab084c841fc20f210710484810c4121a0419020781084056e0b0f0488829a414ce10d1055c82adc21ae1069058182c1417fe0d1f031980cdc1d6a0d6b06b7837cc1be202a5032682bfc21d610ed06998158420de10dd071a84364194a07c901ef80fa407e203f901f980fbc0212073f049d82e1c013a0e11064683214253210da839fc18cc1a3e0ce105ff82f8c17460ab9053482c1417de073f038f81d4c111e04b302ba815f41d7a10ad003d81364022e0ec7009782c92111f0bef05ad80d3c111e073d025482b7c04e20afa839fc2f8c1572075b03a8809cc0eca0761056f82edc01360009003981364011a0575002a82d6a021307170586815fc0af6058306fd82fbc215a0b5b039f8049c069e04b7008440a96178a0d1f031983ad41be60ba3055c829a4160a0643034f82edc0e2e0b0d05f7809b4054a0adf03b281d16095207448152c2c340e2e0a6905338434415720ab7086b82c0c160a02a5058a8437416220ca503b282c240e8d0b15883f841e420e210e70876841bc1a5a0b138858841da16230bef05ff829a414ce10d1055c82adc21ae106b086e84364194a009b03e480f7c161203e9039f812dc09660aaf009e82d6a161f0bc505f182f4415e20bfb05348299c21a20ab9055b8435c17460ba1058182c14052e02c7014a81e5421ba10e70837841dc21260bf707d58426420fe10790838843b41a5a10b1057f8195419de0d1f031981a7c0e2e0af3056f82c341d6a0c8106f980a92161b071703b182c2e10d207468152c330419360bef058481cfc10ca04b305ad80d3c027a00f9015242c2617de0871043780f8c16b60b0781fc82bee027a039e834fc195419de0d1f032982bec0d3e06910580c40cc1b8d0aff83268350415fb0753038f81d4215f70653032a833bc1a3e0633035b82be61bce0af786f88371a0e97074b057ac35040c990af383b2813040ead0af18866815040a0a10cf065c832cc196e05b083cac1a3c0e2a07948577c2fbc073a03a30086804bc069a0b5b059282f6c1a9214248576c0484025a012905ad848ec17dd069985bb841ac230a06988384c36140e1213d68575c119c0a7e0568818fc0c7c04330219019942ba61ac20d6707bd83c820d330b7900be842e420f61073057782bb40ac21071083c81a6421790ae7803284f4a103b0d5906b784ada0fef0d7f040e83cac0aa507f1825283c3a0daf07f7036b81fc215cb02b3071840cc61c5203308571c0acc1eb104a1868e812841e1d0aa1823b811fc08e210d3054fc0014008d))
def a8 : List (Nat × Nat) := [(29,0x15009104780bc05000f), (40,0x110028013c06002f0100044018008), (51,0x53412a04401a8030010005), (87,0x16006f828410006102f01600a0011), (101,0x5f02980fc06601f80e806c02e013808803c006), (107,0x8881a00700300148098048008), (112,0x2bf82d006801e), (125,0x1c0c2fe0fc07c02000fa07a03c81d80e805802480f8076037), (132,0x10107f83c01b80d504e01fc0fa070030817c0a804c), (181,0x17d05a01fc0f407903a00ec06e035), (182,0x12e05701fc0dc03b01800bc054026), (184,0xc105f82a007e028), (185,0x13605b01d80ae03e01c00dc04c019), (187,0x13605b01fc0ae03e01c00dc04c019), (219,0x14806401a00b00570280124010007), (237,0x14803401600aa050026812408c008), (241,0x14c06601f40d805b028013c09a00c), (249,0x14c06601f40d805b028013409400c), (254,0xa483300d805c0268124088011), (268,0xb803c010007103701a00c204f), (298,0x11804c015c0aa03801b8080032008), (322,0x3541880a904c8244110085), (338,0x7b03781ae0d5063023c10e056), (368,0x16004001fc0c205c02b81540a0020), (381,0xe0607903901c40d4069), (384,0x3fc1820b50580280132040), (386,0x1d20c905401c40d2028), (387,0x6c03401920c404401c40d2029), (388,0x7c832416e0a004c822010e018), (394,0xb804001e20ee076034016008003701b00a0030), (397,0xb803c010007f03881a00ce050), (399,0xb803c010007f03881a00c204f), (400,0x9702b80fe07101d80c005e026), (401,0x5c025c0f005702000e205002780f805e011), (404,0x12e05701fc0ee06701f00c005e02a), (408,0x7c03c010007903b01c40d806802c0140070030), (412,0x1e20e905401e40d2028), (413,0xf0060024010007103401400820380180080022008), (416,0x3d41a80d306102480b6055), (420,0xe0607d03a81a80cc035), (429,0x3a01b00d006482e01400990440214090018), (433,0xfd07a82a00ea028), (444,0x8003fc1dc0de05f01e40ee037), (484,0x1c0c0fa07b03c81c40d205b), (486,0x7403601ae0d506803241840a204c8248114048), (489,0x17e07f02000fe07903981b807c03b), (494,0x70303e81c80da066), (530,0x17e07f02000fe076038817807c02f), (533,0x17e07f02000fe07a03c81cc0dc03e), (537,0x3fc1e20c105b8280132040), (541,0xfd07883041700b004c8184042011), (542,0x6b83541700b70500264128018), (548,0x16007001f40f206102c014009a020), (574,0x17481f00f307803801b40cf059827012408f04502000fa07603801840b805802480f8032008), (578,0x33c1840b005102801240910478228110010), (581,0x57027811e08a044821802200e), (590,0x33c19a0b00500244110087), (592,0x1c20dc05e0274132085), (607,0x7b02e016e0b204f826411e036), (632,0x16007002000fa07903081780aa050), (635,0x4001fe0c105e02bc132040), (649,0x7c836018209904b0244110018), (655,0x3841a00c10488230110010), (656,0xe00508244042018), (658,0x1c00c00508260120020), (659,0x3fc1ec0f1070833c17c07e), (662,0x3741800bf0508260120020), (704,0x6082ec1700b7053025806c033), (731,0x17e07f02000fe076030813c06e02f), (734,0x6082f016e0b00578280132040), (748,0x3f41f20c10580280132040), (754,0x7c03801a80c805c02d414009904402140b0018), (757,0x4001fe0c105c02dc140040), (758,0x2fc0fe05402000ec07102f00f805e028), (760,0x110048014006002f0088030010007), (761,0x1fe0fd07a03b01820b5051028013209204501f0080032), (768,0x1ec0d806102f81700b70510280132096049022806c018), (777,0x2000c105f02e0140040), (778,0x1fa0f106082f8140040), (779,0x11004801400920300178044018007), (837,0x4001e20ee0760324160070), (844,0x57f06002e813c040), (847,0x7903701ae0d5067833418e0c2051024811404c), (875,0x4001c20dc06c033c140060), (900,0x3fc1e20ec07082bc122070), (927,0x1ec0ee06f035c1aa0cf066821c0ac04e), (930,0x6e03601aa0d2062026410a054), (933,0xee06f03641ae0cf066827c12e04e), (949,0x8003e41c20dc06b834019e0a0), (954,0x7c83d01c20dc06a8310128054), (963,0x7c838418209904b0244110018), (970,0xfa06f03701b60d706a833c19a05a), (974,0x10007f83f41ba0d506082f016009c04c8248114040), (975,0x3f41ba0cd05d027812408a), (981,0x7e83841ba0da05d027812408a), (986,0x8003fc1fa0dd06a83041780b004c8248114040), (993,0xf107482a00d2028), (1002,0x35c1920c205c02d41440a004c8248114018), (1004,0x8003f41f40f4070836414207c), (1016,0x3841b80d505e027413208c), (1019,0x1e20c906102e01520a40510248114028), (1021,0x8003841bc0dc06b83541a00a0), (1026,0x4001f20ea06c03241840b805b82d4144078), (1035,0x7c83c41b00d00648310110048), (1037,0x1c20cd060828013a094), (1038,0xfa07703ac1940bd), (1039,0x35c1920c205c02dc1440a004c8248114018), (1051,0x8003fc1fa0f1074034019e0b0), (1054,0xf107782b80fc06f), (1060,0x3f81f60f0077839815c06e), (1065,0x8083c41bc0cf06302380e204e), (1068,0x3a01ae0d006683241840a204c8248114048), (1070,0x3fc1fa0c105b8280132040), (1072,0xcc00a801d00a003c01c), (1073,0x3401600a0048822010a010), (1095,0x37019e0cd06202300da04c), (1100,0x8003fc1f40f9070835c17c07e), (1102,0xe005082440c2021), (1132,0x7f83f41f20f607403601aa078), (1149,0x2000fd07a037014009104702200f8010), (1161,0x3ec1ee0f0077839815c06e), (1170,0x4001fa0f107703a01a00b0), (1171,0x8003fc1f40f6070835c17c07e), (1182,0x10007e83e41e80dc06c03081780b805482880f8078), (1183,0xe0617007802000fe07903901c40a0030), (1186,0x3f41f20f4076037018207c), (1187,0x5540a4035c19e0c806382280d0058028012402200a), (1223,0x15fc168034), (1224,0x7302d815c0a7051021806e02f), (1225,0x39816c0b4057029c10c034), (1226,0x140060028410004101e00dc060019), (1227,0xc00508244082021), (1228,0x14806401a00ae055028013c09a049), (1229,0x31c830808401d), (1230,0x31c830808401f), (1231,0x6392ea15fc1840a204f0270084022), (1232,0x220061028013c0820300178044018008), (1233,0x16007002000fa06102c014009a020), (1234,0xaa809004501a00a003801780a404c0200088028010006), (1235,0x2900c8034017c0b0050027812401e008), (1236,0x17906402400d005f02c014009e0490180044018008), (1237,0x155011404f024811c014004), (1238,0x5540a4032011406802c014009e04d0248044014008), (1239,0x7002400fa07903081600a004d0180080022008), (1240,0xe406a03301080520250110048014006), (1241,0x8003f41c20d806a8340140060), (1242,0x8003f41f20e106a8340140060), (1243,0x29006802c015c0aa0500278134092008), (1244,0x8003f41e80ec070835417807c), (1245,0x8003f41f20ec070835417807c), (1246,0x4001fa0f9070835415607c), (1247,0x4001fa0fa07c83d81e80e807082840f8078), (1248,0x4001fe0fa07c83841b00d7068030014209804801f80c0020), (1249,0xbe05801f80e004001f40d806102d8140078020), (1250,0x5041f80e004001f40d806102d8140078020), (1251,0x97044015c09002800f806002f013008002200e), (1252,0x17c07e02000fa06c02f81700b603c), (1253,0x4441f80e004001f40d806102d8140078020), (1254,0x8802400a00490180080022005), (1255,0x31c169c1680a204f00d004401e), (1256,0xaa808a02480a4014009), (1257,0x14806401600a00490230054010005), (1258,0x14808c0320130058028012408c0380100064010005), (1265,0x7083341820a004882200c2041), (1312,0x10007e83e41e20e106e02d40e2061), (1316,0x70303901b40cc04d), (1317,0x354148094046022010a045), (1318,0x7c83c41a00c90620264110048), (1319,0x7403841b00c90620244110048), (1320,0x7e83c41820b804c8184042011), (1321,0xbe02000fa07a03c81b00b8035), (1322,0x7403841920c404c8244110048), (1323,0x7e03e010007d03c81d80e806c03401700b003c), (1324,0x6a83081700a705102801320960490228110018), (1325,0x2aa052019008a03401600a004f0268124014008), (1326,0xc6e0c204e816808403a), (1327,0x34015e0a00488230110087), (1328,0x6c02801320960440104072029), (1329,0x12e05701c409e03e01800bc05400e), (1330,0x12e05701c409e03e01800bc054011), (1333,0x14806401a00c20570280124010007), (1334,0x6b83241700b5050026410e018), (1335,0x10107403841b00c906302200c2048), (1336,0x8083a01c20c906302200c2048), (1337,0x31c830813e042), (1338,0xcc461106d0308174042), (1339,0x15fc150028), (1340,0x5001f20d806b83541840c0051026412408a04402000c204101f00f0060018), (1341,0x38419e0af0500244118010), (1342,0xbe03f010007d03c81b00b8035), (1343,0x30417c0b50580280132040), (1344,0xf506a82a00ea028), (1345,0x2f41600a00488238110010), (1346,0x7c03c017208003c81d00e206c03401600a0041), (1347,0x33019006c03401700b00500268124022005), (1349,0x8883300d805c0268124088011), (1350,0x33012006c02e014009a049018004401c005), (1351,0x1ec0de06c035c1840b8051028013209604902280ac018), (1352,0x1b6c13a05a), (1353,0x15005a01d00a003c01c), (1355,0x1a00c205782881400920488228110010), (1356,0xd8068030816e0b505102801320920488228030010), (1357,0x7f83841820bc05b82c0140099), (1358,0x7f83841820bc05b8280132091), (1359,0x8802400a0049010004401c007), (1360,0x15502200cf057823c114050024808002200a), (1361,0xe0607d03c81d40d4066), (1362,0x3fc1fa0ee070833c16e09e04e024811407e), (1363,0x14106602b80d805c028013408803e01800bc04c00e), (1364,0x4001c20de06b83541a00ba050027812408a), (1365,0x17c07e02a01000740360170078028), (1366,0x4001fa0ec070835416a07c), (1367,0x8c02600b00380100064028007), (1368,0x8003e41e60ea07303601840b805b82d4144078), (1369,0x35419a0a404c8230110085), (1370,0xc6e0c204f816808403a), (1373,0xc6e5d22d3830814405a02100e804401e), (1374,0x1fa0f807003201780b805a82801320880428160068018), (1375,0x330183c17403a), (1376,0xd1460f06102e808403a), (1377,0x15009f02d00e805001c), (1378,0x4001fe0c105b8280132040), (1379,0xaa808a0138094014009), (1380,0x4001fa0ec05d02d816a0b305102480f8032), (1381,0xb881c40ca03c01800a8018005), (1382,0x1ec0d706a830817c0b805b8288140099049022806c018), (1383,0x9b02d80de06701f00e006e032), (1384,0x1e80dc06c03541840b8051028013209404902280a8018), (1385,0xf906e03541840b805a828814009904902280a8018), (1386,0xb881b007803501800a8022005), (1387,0xbe81b007803501800a8022005), (1389,0x1c0c2e00f004001fc0f207203881a80c8050), (1390,0x6c03541700b5050026412c018), (1392,0x6b83541700b5050026412c018), (1393,0x3f81e008003f81d80e206c030813c07c030), (1394,0x17e07f02000fe076038818409e03e), (1395,0x9a02d00e805501e00e006a005), (1396,0x1d00c205e82dc1520a20490228110028), (1397,0x7702f816e0b0057824410e02e), (1398,0x7803241600880380104072037), (1399,0xbc03e01e00bc04c82000fa07603801a00b0037), (1400,0x1c0c1e0070), (1401,0x7b03781ae0d5069027c132056), (1402,0x77037819e0cd063027c12e04e), (1403,0x3c81da0ea07303341840a2), (1404,0x1e40ed07303341840a2), (1405,0x584120050010004401c008), (1406,0x3d81bc0d706a831812c056), (1407,0x3d81dc0de06b835419e0cd063027c0ac04e), (1408,0x3c81d40e606e03541a00cd061028811804c), (1411,0x17d07c02000f207603a016006a019), (1413,0x7c83cc1b80d806a8348188054), (1414,0x3e41e60dc06b8354188054), (1415,0x1f40f607803b81bc0d504e02000fa07a03b01c00c205f02e81680ac054027013007c01e), (1417,0x32f183417403a), (1418,0xcbc5a705100e804401e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8d054a403e617460ab9053482c1407be03f701fc80fcc01f2010905c3802c41dee0187009a8323415be0e59054a404261276004d004d82b7a01f307ef03d882d6c00f609530039c013400e60ade803dc1d8c1f7d0073805482d6c0fde0ba3055c829a4160a093b03048143c17de0591054a809c406a202d501cf8089c029a0bb7079582c9200070bc5053482ae417460b05048482434121e02b3015782f4417c6073f06778347c17fe02b7015581084081e041d020c810c412220907057882fec17420b0f0084823c40fc2079b084982fdc1f561099083f841e420e2047d003d801cc0e2e072503938000c16b60d4d075e804c415be0125007c8364c1d52059302e58181c0c120d7306c6834cc15fe064303a68118408de04fc807cc29a415720ba3058282f4417c60bc5039f833bc1a3e0bff05ad835341d7a0131056f80494170e0953022d82c9408ba0fcf074982edc152a0c8d0113803e208b70b870650829a415720ba3058282f4417c60bc5039f833bc15be0125031980504190e122f017780644032603f301ef831d419aa045b05db83cac1fae045f84118033208b70c87056f8050414d20ab905d182c1417a20be305e281cfc19de012503198347c156e0b03053383ed41dea06df011381aec152a069107498033401a20311060c81ff421a60dc7086c8194c15fe05608098c2d6c17460ab9053482c141cb20ec7022d83944152a0b2505db83224044e00f90756817440b9a0952807cc2a5418fe0d9305c3802ac030e018f01f9815fc0089000385f181c5c14d20ab905d182c1417a20bc5039f833bc207a00f9056f804c41d8e0b250001804ec0266045f05f74000e17460ab9056f82c1414d20ec7059283964152a0c89072882edc19460003013682fbc12760b870093848bc0e6703f301ef404c614d20ab905d182c1417a20be3039f833bc1a3e0bff077582acc1aae0131032981cc61b8e0587865f83aaa02630a69055c82e8c160a0bd105f181cfc19de0d4d06ab8359c15fe07530699813241c6a00bb841a82dc200070adf065182f140c660d1f05ff843c421fa106508888417c20b200bb01fb80fac026204d10559825fc1f8e0d6706ab8315c1a9a0b2500018322419060a9505a08040e08e2056a8001c43c42202106308878417420ae112306518447415be0bc5068f82ffc15720ab705d082c0c14ce0b05088a8413c209605b300018319c20821045087b84124209a1113088d8448420aa105b08868418421fe10f301a78040c17de111907ec8161a0007113b08838412421ea0c3f00368453c0006116082d9c413c20961047081f8410c18ce104508838412209a30ba3055c829a4160a0e5907638116c1ca20a95059282edc19120227021b80b5417de00ab022fc24ec170d0131856f82e8c15720a690582831c418d20c75063d8335402620ec7022d83944024e0b25006682edc12760457818582fba02630bc5068f84104208a1049089282b7c0c660bff055b82e8416060a670559825fc1f8e0d6706ab82c94223e1107088b844542212111d08258449c208e1189081f8000c00161495054a402ee224a0adf065182f140c660d1f05ff82adc17420b03053380f7c1d9e0c710634831ec19aa034f082082fbc208a093b082482e1c245e0199009382acc1fb2097f07e38359c1aae0b7105928447c220e1117088a84424223a104b0893843dc23120103005d80462024f0b8705d182ae414d20b05072c8116c1ca20a9505db802ac044e103a807cc328c16060b05083f841e420e210e9053482ae417460bd105f181cfc19de0bff053384344156e10d7004d824ec170e00a5009a83bdc032203f301ef83b3c18d20c7b0093844cc21ba10df087682c5421b20d2d057f81f242282064303a6803e401e60bb7013782dc4155e05c502d94049e20fe1079083880154020610dd087682c541a5a11408092c009408ae045f000e82a2201370bef01388026a00f7079b047881d9c0ec60765039881ccc17de0953056f801ec0137034f009e8023628760ece803dc1d84176e0765056f8347c17fe0bd1055c829a416b60d4d06c983af40b260ea900128172c0c1206070230835cc1b1a0d33023781d2c1e25007385d182e8405560af105fd8424c17ee0fab084c829a415720b05048482434121e02b3015782f4417c6073f0677818cc17fe02b702108103c08320431055b82c0c14ce075b03ab8190c176e0073069982bcc099e04d1056f82dc404de007b05ad812cc0e82087f044682fbc1d9e01310a1d401ee19460125003d82c5401e60957008b401ee04de10d1086b841ac21ba10d9004d801540f9200090046401ce05660bd1015782f8c121e090903ad8190c176e065303ab841fc20f21071053482ae417460b05048681cfc19de0633068f82ffc056e040f020c810c4120e0a67086882adc21ae0b03061b834b4162a0561086e843640f92007b043d8049c15be026f0039800240136086506e380234096e005503a08222c16b5008d86528023210cb0cc10432821c410de0869076782d6c160e0bee8093c2e8c160a04a9026481d0416e2012705ad80fa610de088b06e34049e17460b0501b083b3c07f203e906e3821a417de026d009380e7a10f70cbf06a983aaa07d30bff05d182ae414d20b050775821ec1d8e0bef059280c2c1c71007b8696829a415720ba30582833bc0c660d8d09d3801ec1b8e03e90254813240e820b71044581ac6106a0b5a81f4c32941a5a0ab9056f809bc00e60009004d813640aea0b5b002a80236011a03e90898815fe18f603de803dc34b414d20ab905d182c1419de0dfb02bf81d0416e204a9003d8136208fb1079083881e6c14d20ab905d182c1417a20be3039f833bc0c660bff053384344156e10d7083482c0c1aba0d6b06b781ac40d4e0de706f881b340da6065303218371c176e0717023e81d5c1a8210eb06998158420de0e3502bf84364215a0dfb03e4801ec0e8204a9026c411f60e2e0cc103cd8347c17fe0ab9053481d9c0ec60765039881ccc15be0865075e8009408f9) (ReplayFast.packedGroup 2 0x10b103f7841fc193610790838843b420d610d903e4803e4058e02cb01648042416b6007b05f78254c009a0609028782b7c0b22100f054a8049410de03e3034f80f9c0c9a002d002340426178a07b10084824ec009a0bef056f80d3c027a03618a1d80f8a02130bc505e882e8c15720a69058282e1c12a60763058681cf40d3e0361032683dbc0912))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x419021882bc417f60a67086882adc21ae106905d082c0c00060d2b06948349c186607b102588424c21d60eb505fb841bc19020d6b06b7837cc1f561077075e813ec2132) (ReplayFast.packedGroup 0 0x384868243c056602af05e882f8c0e7e0cef03198347c17fe02b7015581084081e))))
def a9 : List (Nat × Nat) := [(1,0x10107f83d81e00d5066830814409204501fc0fa070030817c0a804c), (57,0x1780b004041fe0f006a83341820bc052028413a09404482000fa07603801840b8034), (61,0x7c83701ae0d506202d4128054), (70,0x3f01f008003e81e80f207603a01700b0038), (77,0x7e03e01e008003e81e80ec070030817006a019), (93,0xf207802d81680b305102480e0035), (129,0x77033c17c0b005782a812202e), (146,0x448214032009), (147,0x1e00c004c822410a08003801b40c2038), (152,0x8083f01e80f0070026411208504001f40f4070030817007c034), (432,0x7e03e010007d03d01e40ec0740360160078038), (500,0x3d41d40e606a830816a0a2), (555,0x1f00f003801a4092029), (559,0x2500f9074832415003801800a4048008), (616,0x58025010107f83c01c0099044821410007003081700b0035), (707,0x3e81dc0ec075833c19a0aa), (729,0x3600550230110008), (856,0xf207802d81680b305102480e0037), (920,0x3e81e40ee07603981c80cf06683081540a2), (921,0xa083f010007d03d01b00b803c), (1085,0x3e81dc0ec075833c19a0bb)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd9b0749823f4152a07b9002cc089c05a9002785c382fbc178a0df305e882e8c15720a690582839441e560643056f81934028e00a50138834041dee0cef01d88347c19ea0cf3067b80e7c1d6a07af0475823bc17b6035307f082d6a00070bc5015782f8c05660bd1015b81084081e041d04878243408620911048482e8c15720a6905828000c17b60289003982d6c01aa0bef049d824e4125e0b870650802441d9e0ecd01a380d6418e20c69063a831ec199a045b001382b7c1f3600a50177806440326019500c783e0c0912005905db83cac0c86076d075382c940c9a0753054a805040046008904ec8013a00b30adf005282e8c15720ab705d082c0c14ce0a69058280094044e0a95074982c940282008700448033401a20059060c80bfc1c5d048985e881b7c17c60ba3055c82adc17420b030533829a4160a046f011382a541a360f3505a0803a401ca0475060a81934007a0655074a82ffc19dd046f85f182f4417460ab9053482c14176e064303b681a1c0c9a0753031183e2a004f0b87065082d6c17c60ba3055c829a4160a0027023783e6c014a02ef00ca83e0c0dbe048904ba8089c19de12d305db412260ba20be303b882e8c15720a69058282a541a360f3505a08039408ea0497024c8393c071d002785c382e8c15720a69058283b1c1ca20e59016482c94176e0a9500c78009c08fb00ab01138011208df0b5b02e882f8c0ee2045b01af82e1c1942028905d182ae414d20b050725802c41c9e018707ec813bc1d3a038f01778065416e204c5069d80b5419de06df06a683cb41d5a0bb706cc8089c0a520497079a811d42901045b85f182e8c15720a6905828098404ca0bb7056f80fbe1ca212d30167c4edc19dd009185c383284051202af05f180acc17a20ba3055c829a4160a03f301f78024404c202cf013282edc030e0adf0728848f207df0b87065083bdc245e00a500558321415be0a9505a080b2407cb06dd01d24024607e603f705c38328417460ab9053482c1407ca0adf00a083e6c01220b2506428323405aa0b41054a81b7c1a360fe281f2c175407e60b87065081dc4059203e500a0804ac1f360b2505b883214099205af01f5c14bc168102c985c382e8c15720a69058283b1c1cb20b25054a8321c059103e581f980fdc170e0ba3055c829a4160a0e4b00588061c05aa0c85064681b7c16820a9501d2c346c1e6900d5814480acc17a202af02108103c0832090f0218824441212026301a680354058f02c7049a824ec061b0ecf01fc80e8a058f0b5b05f182e8c15720a69058282e1c058e03f901d180e94119a014300a3804b4164a0adf05b883b1c09920fd9072784e02058f0b87065082d6c17460ab9053482c141d9e03e50476823cc125e0c7107b58052c028603ea806ac0d3404c60b5b014480abc17c6042102078106408620911048482e8c15720a69058280b1c170e0ca1018683b3c07ca08ed0479824bc18e20f6b006a8052c07d70147009682c9415be0b71075681324072f0f1f02d740c36170e0ba3055c829a4160a03f901f980c34073e0ef704668233c014a00ab005882b7c1c9a0a948186c2e1c024e0ba3055c829a4160a00d501cb8052c028e012d059282b7c16e20ec707908053c18fa02c9805583842058f012701a68098c05120ba3055c829a4160a093504a0824ec1d9e03f701fc80e7c22ee00d50592835ec1a920f3702a9833bc1d8e045d074982b7c176e0a9500508089c1f05007381448103c0832043105d182ae414d20b0501ae801cc126a093b076782fbc013603f901318043415be039f006a82c941d8e0d7b009cc15c4024f11a3018682eda00e70ca301ae80a24055e0be3015982f440842040f020e81064121e090d02188244412120ba3055c829a4160a0b870039833bc0caa064d023d811a408ee0a9505a08323401560e1100ca80fcc01ca0c6901f2401ce170e0ca301ae80a2400e601350099804e402420137056f82c9416e20bef022c813240b5e052f049781dc427020b410767802c4190a0f6c8039c347c170e0ca300398049c07e60ef70917808ee01560c85054a82d04027b06dd079a4049e170e0ca301ae80a241d9e03e50497831c417de026307b5401ce170e035d0144801cc15be0125005283bdc01f3019107b9401ce170e0ca305d182ae414d20b050093839641d8e03e5054a82c9407e60c8d00558385200070bc5015782f8c05660bd102108103c121e090d02188242417460ab9053482c140e7e0cef068f818cc00060a3f051d80a2400e6035d0651828541d9e03f701f580fcc07de00f905c3804c41dee122f01678029415be04d10a15404c61a3e0135009982b7c164a04a9022c8400201f30a3f021880a24081e035d076780fe407d603f7051d810641572093b05f78026c04c6010d056f80e7c147a04a902688035412fe05708039c000c05120a3f053482ae417460b05048482434121e02b3015782f4417c60bc5039f833bc081e0419021882d6c1a9a04b30039824ec1b260bef013180d341d9e03f901cf828740b22086f039c81cdc0e5e069f03ad401ce00e6000305e2829a415720ba3058282424121a090f015980abc17a20be3039f833bc16b604b3068f82ffc1a9a0ebd04eb80a2414760a3f031981084081e043105c38254c0ec6087f009882b7c014a0265007c835bc1b1e0eb503cd81ca41a66075704f78133c16e2012b077b8042603220088807cc2b7c04ca0b87005282d6c10fe0ca1025980a24147e0421020783f3c1d520b25050e8321c245e019101f98021c04760ece8039c2f1414d20ab905d182c141212090d048780acc055e0bd105f181cfc19de0b5b02598347c17fe0d4d075e8000c05120a3b051f818cc056e02ab02108103c08320431057882fec14ce10d1055b8435c20d20ba10581834ac1a520d27061981ec41b321093087583ad409f60bf708378320413fa0fab083b8426421620c9b076680fdc07f203f3003982e1c12a60ef7043f828741d51007385ad8366400e5000385e2829a415720ba30582824240005) (ReplayFast.packedGroup 3 0xa2e157a0b2505b88053c18fa0d75005881554044e0b41029d80b5401c600e901458134618b20f1a8244c2fc406a6035505ad8116e1b3611e481acc37cc0e7e07af067780d1e1a3e0073831983ad2004f0b8705f782f1417e20df305f182f4417460ab9053482c14004e0bb70048801cc17b6073f03d7833bc1a3e0cf7075a40246170e0091056f80bfe028e0141805283bda01230b8705d182ae414d20b05076383964164a0a9506438050c015601848039c2fbc04da0ba3055c829a4160a03b1003982b7c1d8e0b2500a180c2c0739007381d880bbc17de026d05f8837cc17460ab9053482c14028e00a507b180e7406a60355018582d6c164a))
def a10 : List (Nat × Nat) := [(1,0x10107f83c00fe07d03801840be04c), (19,0x4041f40f807b03c01dc0e006f030011208003e01d80e006102b013809803e), (44,0x16007002000c205c02c0124040011), (57,0x7603701aa0cf066823010a04c), (72,0x140078030011208003c81c00c203e), (106,0x4041fe0f003f81f40f2070030817c0aa034), (124,0x14104c01840aa03801a8080032008), (132,0xa082600b0038010006402c008), (147,0xf007481e40e0069), (152,0x78035419a0850380104072035), (156,0x3c01820b004c824811007903801a4072028), (158,0x33c19a0af0488230110010), (160,0xa0030010006102080f8070019), (285,0x1e00cf06682301100700308104062021), (325,0x16009703f41f00f007403801900c005e02e016a0b1052026411008504001c00dc06102d01600aa049021010407c03901b00d005002200c0048014004), (355,0x8083fc1ec0f006f033c17c08003e81e80f207603a01c00d005c02c015807c034), (356,0x2800f0060026411207f03e81c00c203e), (359,0x19a0c906102d41440990490228110086), (383,0xa00300100079030810407c019), (390,0x3f01f008003e81e80f207603a01a00b8058), (419,0x3b01b80d5067833410a04c), (428,0x3f41ec0ee06f035c1aa0cf0668308144092045015809c04c), (459,0x7b030817c0b805b82a41440960490228108036), (466,0x34019e0cd0578244110010), (498,0x19e0cd0578244110010), (501,0x1e00b7054829c0e002e), (503,0x7b03781ae0cd064830816a0a204c8248114056), (557,0x3fc1fa0f4076037016a07c), (567,0x7c83d81e00ee06f034019a088038015809c048), (574,0x11004801840920410180044018008), (580,0xff07803b01b807c03c81d40e0055), (616,0x16808402f0158088038012008803c014004)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa690582824ec1272092f05c382fc41942028f066c80f7c07ee03ed01f980fd41f6a0023056f81dc4059200c9032a833bc0baa0187091780b1c01620b71026484e020bab0a95068b8336418de0c87064282c9416820d4b079a81b7425da0ffd023ac4f9c17b500c985f182b7c0ee20b8706508008c152a0cd901478087c17a20ba3055c829a4160a075302628132419de0b7105ff8345c019206dd0163831bc190e12ed07fe82c94033e028505ed40b1e15be0b8700c3848bc0162012100a6c4dec16b500c985c38008c152a0bd1055b82e8416060a67036583cd408ea0b4106428038c030e102100608027418b20e40800cc000c055e0be3015982f440842040f0487824340862090905d182ae414d20b0505db8190c0032093b049781db4170e0bf103a983284051e0cd901ef80fcc00460a95037281b2c1a0e0471067783a9c170e0bb7034081a1c11920821096a833f4030e0f9b0058813ac15bd00238646802ac030d0019815982f44055e0be305db8190c00060421020781064121e090d02188244412120bef000c824d412820bf101478032404e2009b05ad8035417b6076103a981d6c0e2a002302ea8049c058e035100a641756176e0023013883364051e068303408187c0c5206e7037282a5401420c1f02e6c4efc08910023813882e8c15720a69058283cac1d4e0b25054a8008c0a1f0c890168c088c014209ae80a6c2f6c17e2028f05d182ae414d20b0500a6833bc1a9a062702598484c0e7a0d39068f81ef2029b0bef013882f441a0e0d0d0365849740dce06e500a682a54073a00a101dd8112201930003000c824d417e2028f05f780acc17a202af05f182edc0c8602b7015581084081e04190487810c412120af105fd82e8c15720ab705d082c0c14ce0a69058282b7c1ca212d303b78143c19de075303ad82ffc098204c9026580b440dce06e5054a8307c0baa068300938007417b604a9038a8424c17ee0fab084c841fc20f210710876841ac21b207c9006480d3c16b6050b82e68353407e30d9308074032616e20adf05f882fbc17460ab9053482c141d9e03f101fc80e841c721177009782d6c1eae0b25092e835241b26050b006484f541a66057d00894007600060bf1066c80a3c17de04190218800720bab0bf1066c8189c0c5e0bdb00f880d3406b303f5076740b4614d20ab905d182c14055e0909048782edc17c612d306778394400060019049a82fc419b2028f05f780acc17a204190218846e4004e0127031382f6c003b026301a68035419460a56800cc2fbc05660bd1015782f8c176e0643000180adc0842041d020c8243c121a0431048482e8c15720a69058282e1c06b20019056f8394425a6076f067781d4c17fe04c9026582dc4025a001d036581b4c2372002700938189c19f2062f05ed80a1c04c612c501ce80b44015600b101d580ec4076a12ed07bc82a54205e122f04ed82d04068b0c6508104007616e20ba3055c829a4160a0bb7056f83944170e0bd1055b82e8416060a67037381b94152a0c8d00558307c030a019900c78045400920045060a83c9c01660e9105a040066170e0bef05e882f8c176e064305d182ae4156e0ba105818299c14d20b0500a38029404e20ef70177806640762019500c780e7c073a0127066180d140dce06e503f682a54251a0c8d060f82f6c008a07610006800740002001903a981a0c22b606270189833bc198a04d502698174e022a0b7081a2c049c17a20bb7032182e8c15720a69058281b2c0ba6034505ed846540c4e0d01067740d1619860ba3055c82adc17420b030533829a4160a034d01a980d54068a0bf105ad824cc1b36128d011182a5408d20471023a833bc16820bff067f833f4190a00e302c98164401ca0cc502c48316c16e200c107174174e176e0ba3055c829a4160a0685034483a9c0ec207e9054a82f6c0aff0223094640d66170e0bef015982f44055e0be305db8190c00060421020c8243c121a043105d182ae414d20b05051981b6412a606d306f9828dc0d5606a5001382b7c028e00a5013883bdc0762039f01ce81224146a0bdb011dc1d841fad00278728846ca000702af05f180acc17a202b7015581084083a04190487824340862091104848241c17460ab9053482c14178a000305f8824cc125e093505f782e1c004e035905ed808ec04c60bb7036c8190c0da6050f056f8051c014a12c305f78051c176e0bf106f983d8c073a0489009381a8c0d09050f836c84b4c05170eaf08d9408ee17b60bf1049a82e1c125e0bef06f9824cc17a20ba3055c829a4160a026d0287833bc1a3e023b017780ec40516039f01ce815c406a6048901858029416b608ef059282b7c0b9e11d28145c2e1c17de125b00a58051c1b360d4d056f83cb423a6028a82b8c2fbc04da0bf106f982e8c15720a69058280e7c073a0353024480c2c16b607b703dc82c9405aa06df011382a541afa0f0d075081556092e023d869e814aa04770b8705f780bfc14d20ab905d182c1417de050f067782f4417b6026d068f808ec16b60d4d05f88366c170e0df3056f83cb4094e1213030c818dc047a048908e981ab40d4605d302e781b4c1dee0b25032b80b4406160eda8287c2e1c17a206550326811a408ee047b068383424152a0b410646802ac044e04fb00c28052c025a04fd82d782dc209f7019500c780ee601ca0c670024408f617a20bdb05f7809b41a3e028b011d82b7c09f603ab01dc808f204770b8705f7804dc239a023b077b408f615be0ce105ff82f6c170e0bef05e882e8c156e0a6705ad813f41dee02cb0055802c4013a023d054a8165423d606dd02e78325c25560f6a827ec2d6c1b360adf05c382fbc02960143009682af4164a0b710058813240b5e052f029d82d04190a133e827dc2e1c17de0df305d182c14073e03a3009b8496c0296014300968049c1e1a0b2505b88355425fe0555029c81cc205170bff05f7809b4170e0ab705d082c0c14ce02ef01d880654073e03a307b1804dc24b6014b00a1804b4024e0adf06cd80a2c1e19) (ReplayFast.packedGroup 2 0x90d04888328400460a9501f6831f4190e0c85059282d040bab04710737815ac0a5e0d5b05b88126c025a00b1077b40fb6170e0ca102188108401920bef004880abc17c60f6700c3848bc15be00b1092d804dc02961223006a80b26095a0bda8064c000c0032021f015782f8c05660bd1015b80aac0842040f020e8243c121a0431048482e8c1572))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xef700c382f6c24b6013700a58050c18fe04ad044283e1c164905d5804882e1c18fa0c87064283234164a0b4102ea82a5207db043102108032417de009105c380acc17a2) (ReplayFast.packedGroup 0 0x39785b882af4164a04db01cb4181e17de0b8707b382b7c251a))))
def a11 : List (Nat × Nat) := [(1,0x8083fc1e007f03801840be04c), (12,0x8083fc1e007f03801840be048), (14,0x4041fe0fc07c03c00fe07003401840be055), (17,0xa0030010006102080f8078011), (19,0x35c1a00cf06483101840a204c8248114048), (100,0x8083fc1f20f003f81c00c205f), (166,0x1f20f006c028013208804281c0068018), (285,0x74035c1aa0cf0668324188048), (286,0x3801800a104e026011e020), (325,0xd7068033c19a0c90610288132092045022010c048), (355,0x5001f20f006c030011008504001c00c203e01e00dc060018), (356,0x1e00b504c82540e0054), (360,0x38012007d03c81840b004d0180064022008), (418,0x9702b80dc03d01b80c005e00e), (428,0x5341f808003e81e80e805c), (459,0xfd07c03d81e00e006c835c1900c205f02f01700b5051028013209204502200e005801b00d0050018), (476,0x97044015c090037014007c030017808002200e), (502,0x28010107f83c018007f03e81c00c205f), (504,0x6082e016a0a404a01f40f2075), (570,0xf0052026411808804281c00a8045), (637,0x50415c090037014007c030017808002200e), (638,0x7b03c017c0b805302580e0036), (645,0x6082d413209404281f40f2075), (647,0x38012007d03c81840b004d0148064022008), (682,0x7003401800b005082701300910460220040010), (696,0xbc05801fe0f8078038019e0cd060023011008003e01d80e006102a8124070020), (703,0x16007002000f206102a8134040011), (742,0xe006601f40f206c03081700b0050026811004000c), (745,0x13607802d80ec07001f00e004c016), (746,0xa003c01dc0cf06002f8100079038018407c031), (771,0x5802800fd07c03c01c00c004001c00c205002680f8060020)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43104868243c0832041d0207810841282000905d182ae414d20b050749800740616039d03bc8097404ee0be3056f814540b9e0f56800ec2e8c15720a69058283a4c1ada0d6706b082edc00060be9049982fc412720bef01a782d6c17b609090488810c4121a090f020c81074081e042104a080024007a001d02dc83c840a6e05390093833bc105204b306e68484a007b0d6706b082fbc0aae055b00938173c073a0277056f4007616e20ba3055c829a4160a0e93000182fa412660bf1049c82fbc069e0b5b01a180d440696094105c3832840842041d020c8243408620911055b82e8416060a67006280074190a018900cc80654022a01190040803a401c60c59062d8304c239e0e8f08b38388401fe0cbd017e8452c13c20203001e402061ada0d6104ef815940936007d824f8125a003b0d9906c7835841ab20bdb05d182ae414d20b0505a0815ac0a6204710236833bc17a20d33025980af417c6075f09a94002617e20b87065082e8c15720a69058280ec407f20189077b831c418fa0c87064283234188603df076680f8c164a0b41054a8329c17b6034f07498148c16b60a9704b581bfc0dd207e5038582f14176e0bd1015e82f8c0016000906ac8363c1b32056f02b5814c408da0ffb075d834ca00170d4902dc8137200130bb705c38328407620189064382c94069e0b5b06a48509415be027705f182f4417460ab9053482c14191a0a95074980d441dee0c3d064282d0418e20c6101d782adc17420b03053382dc40012000b00938181c1f720f4507fd8006600ee07528004c3524002a0009004083904022a0117007e814d40b260e6f0259839fa001703b300e780744033a01ed00d9806c422f20cbf08a64000e081e041904878243408620911048480aac056602af015b8000c003200c905f7809b40016093504a082fc4051e0cd9003e802a4003a012f009d82d6c01aa0bdb014880ea407f203df06398328418da0293030d829fc0b960adf059280c2c00430021006640a4e1af6127d05928007c1efd0291805482fbc04da039d01cf80c2c164a0d7b02e583524284a061b005282b7a0277034f0a1d8294a025f0bf105f7831fc1b2603df05ad8028607f2009b81a780e7a003b000b0484810c4121a090f020c8103c055602b3015780adc000600190064824d41282007d005482fc419b2028f05f7809b412220ba3055c829a4160a117700bf800740c360c7f06b38364c07be0b5b01fc8026c021a013b056f8049c1e660b24800ec032417de000b08bb824240862090d048781064081e02ab015980abc056e0003000c824d41282007d005482f8c12220ba3055c829a4160a0d7b093e82c940142030b009782b7c003a0b71056682f6a015300a9028d82b7a00fb0bf1066c80a3c17de026d010f82f8c17a20ba3055c82adc17420b030533829a4160a0449017180bcc077603f707678397c07be0a5301a680d4418da0c7f063b8326c16b60bdb003e80e7422ee0ea90677830040e7e0e410048c067403e1007d809380c2c164a0d7b02e58194c2625000b800c8032417de026d00018087c05660bd102108103c0832090d02188244417460ab9053482c14170e060900488254c00160c7d064383214191a05d5059282d04152a02ef01d8811c41d26056902b5814bc1aba0d5906ad82dc41e6a049b009681b740162039f02cd8112405aa0bdb01498221c23c9000b8064810c4081e000305c38182401220953000c82fbc04da02af05f180acc17a20421020c8243c1222090905d182ae414d20b05000580ec400fa00a50055802c415be0a95072c80e5c073a0127018582c941afa048507868126c16b60d69068b847340aae0cef05ed819541a1a010583b281d4a01230933016682fc419b20083865080f7a00fb0003000c8087c0016018f006482fbc04da043101d88106412120911015782f8c05de009101ce80c2c164a0653018180bf4024e039f00f08065403320191015982f44056e02ab021081074121e090704a981124251a02d505ed80a4c052208870314818bc07da055702a282dc4018a0115008c83374020a04cb003e827d40eca04e3004181d4c242a065700ebc067c03ad0105866e82f6c110e0b25055b82e8416060a67056f8400c1b360071008281a8c06ca059308ae812e4002a00868062c03140a6a0b408351c337401fa116b01b24194e17460ab9053482c141d8e0e93056f82a54004a0e608317c35941ac208fc8314c35ac1ace08fc8303c2c9416820d7507cb4151e1aae0556803ec2b7c164a05cf05ad8170416e20be303b282e8c15720b05053483b1c05220ab705d082c0c14ce0547003e82d040a6a0fb902998045402320cef0265803cc095207570710848540e2e0cbf0076c18e41b8d007d806280454023204cb00798458c1c42007d062d8304c01d903ed859282e8c15720ab705d082c0c14ce0a69058283cec1eb60b4101f682dc4018a00e9008c8316418b60cdd071040fb61e420ae90165c359423c9009185c382fbc17460ab9053482c1424b6014700968052c02860adf05b882c94099205af029b83b1c19de04a7027a84d540fde0017894682f6a00170b87006482fbc00060019010f80abc17c602b305e880adc05560421020e8106408620911048480fb41ece0bf1056f824cc00160ef700c38181c025a014b00a18319405d20b710592813240b5e052f029d803a41681000b85f782e1c1ece009101368087c156e0ba105818299c059600ab005880274152a03970917831e418ee0c9d064b82d6c0c520b25018580e740752145700058005c1c810629854a82b7c17de0ba3055c829a4160a0d7d02e783c341d42122301ce81b74095a03b500f88066c17b5060985c38006401920bef01368000c043e02af05f180acc17a20421020c8243408620911048480fdc07f203f3004880fb417e2093302ea83d9c15be06070055802c4152a039701ce848bc024e030b064e82c9416b604db86be83c2a072f0adf05c382fbc17460ab9053482c1424b6012d009b8052c02860d9b03ea80e5c1c99) (ReplayFast.packedGroup 2 0x43104868243c0832041d0207810841282000905c382e8c15720a690582835841ace008101ce8049c06160b2507498007415d2055706238310c16e20ef700628487a01030d9906c782f6c17460ab9053482c140ef2025d013b82f8c15be051502568396409e60743026084a52003b0bb7000182fa412660bf1049c82fbc069e0b5b05ed824241222))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb030533829a4160a011500bb8046400ee0be303af81d4c1a220cef05ff812cc1e320081807e8164a003b0bb7000182fa412660bf1049c82fbc069e0b5b01a8824241222) (ReplayFast.packedGroup 0 0xd585f181d4c08da0e3e8064c2dc416b60ba3055c82adc1742))))
def a12 : List (Nat × Nat) := [(1,0x4041fe0f003f81c00c205f), (4,0xbc84041f80f607803b81c20de06002f810007f03d01e40ec070037017c07c038), (5,0x2dc16a0b005782a4110028), (11,0x5801e00e006a02000f2070030814009a020), (12,0xf606f03601ae0c602b00dc032017), (14,0x4041fe0f006e032017a09103f81d40e005f02d015007001c), (16,0x12805401a009203801800a4048019), (30,0x2f00f807802f416a0a905302201000760380124070028), (62,0x7082c01420910470230110010), (64,0xf405e02d414809401d80dc068033), (65,0xbe03f010007d03d01b00b8041), (72,0x14c06601b00b80500268124018005), (77,0x17807c02000fa07903b0160070035), (80,0x17d07c02000fa07903b0160070035), (84,0x1e00c105081c00c2021), (98,0x1e00a905381c006e027), (100,0x13607b03d01e00e106f03541780b605382900fe076038016807c03801a0098038019), (106,0x7b03c01bc0d806302d815e098049024411e086038015806e019), (118,0x7903a81cc0d50628308144085), (130,0x7b03781ae0d5063026412c056), (157,0x3e010007d03d01e40ec06c02e0160070035), (235,0x14806403140b0050026812408c008), (357,0x3fc1fa0f406e02f016207c), (459,0x3f41f00f607803801ae0c005f02801220880380160072018), (621,0x3a016a0a904c8244110028), (675,0x3a01600ab0548298110028), (771,0xf007703a017c0a604401c005c028), (788,0x1fa0fa07a037014a07c), (791,0x1fa0fa07a037016207c)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8705d182ae414d20b0500e6833bc03aa0fa7037b81b6c152a0bd1015e80a4404ee009f01ce8049c061602fd000e40a4617c60adf026283c2403df0d0503a94075614d20ab905d182c14001e0bc5000182fa40f52093305f8824e417de090902188243c0832040f0210825041222090d020e800240166034d01a882f6c069e0b5b00e6833bc180200c905db80d2c170e0ab705d082c0c14ce01ef01ce8097404ee0be3056f81454098a051d054a81d4c1dee0c8d0682819740caa018f00f084f8c17a20b25010b8007c139a01d5030c8462203df0a69055c82e8c160a000f05e28000c17d207a9049982fc412720bef0484810c4121e041902078108412820911048681074001200b301a680d4417b6034f05ad8073419de00c905db82e1c07220127018580bf4164a00fd000e8029c15bd01cd82598021e0c66073c800ec000c17d2094105c3810c408420ef700cc8064408320939049982fc41212091104868243c083a040f05f780024001e0bc503d4802cc069a035101a782d6c01920b25007e82b7c1a920bb701eb80d0c06960ca7065082adc17420b0305338300404060087062080a8c003a115708ba82a5418120c1d000a8323422720089062e8311c20490087856f82c94170e0087080380094152a0d7d02ab4032617b60bef05c382fa417460ab9053482c140dde0773030f83e9c039e073d0677812b409720adf005383bdc032200c9013b80e74039a00868064c2b7c17de00c901ce8097c17c6064b03a9803561a0606868064c2b7c072201270043811540cfd00b385e282fbc17d20ba3055c829a4160a03a101cf8049c03be0bb703c281bbc1f4e00b303118187c19de0bdb01358094c29060ade8059c2edc178a0bf105c38328417460ab9053482c140d12067f079583a9c1a0a0b25054a833bc190e00ad067883dbc190206b48007c24241222043104868243c0832041d02078108400060be904a0824cc12720bef000482fc4170e0ca1066c80a8405320bdb000780f8c0742039f01f981de403be0189077b82edc191a0a95037f8265c1f4d000f800182fa412660bf1014c80a7c05420ca7049c82fbc069e035105ad802cc03de000f05db8007404420a948007c2f6c12120911021882434121e0419020e8103c0842000305f4825041266093905f78002417e20b87065082e8c15720ab705d082c0c14ce0a69058281dcc0e0201cf07d3833bc180200c9015e80afc17a206470365811a41a020d07023d811dc152a0b41011083234015a119500c48049c032a018f01ce80394009e025f062c82b7c27c60e41000782c920193070103b982bc417f60ba305d082f8c0c96075303ad8341c099a0715084982fdc1f561099083f841e420e200c907de82f4201930a6905338434415720ab7086b82c0c160a02c10109843b4152a0511086e402ce00060be9049982fc412720bef01a782d6c06a20bdb04a082e1c19420421020e81064121e090d02188244412120ba3055c829a4160a00c903b980354164a0c8700c480664039e0cef014880af417c6064b03a9834341a0e04d3026a82dc4022a00b309a340a4617d20bd103708191c0d960fa70234811ec08ee0a9505a0802b409f501cf825980f3a01ab000305f482f6c01920773049982fc412720bef01a782d6c12120911021882434121e0419020e8103c08420941000482e1c120e0ba3055c829a4160a0d490795803540dfe0d7d09ec83e9c19de0515028381444132e0adf077b80664039e020302ab8156c104e0809040a816e4073a0b71012f82f8c0c96075303ad83bcc0e2e0715008b8371c1a660d5306c7808160afa0e348101c34341a22053d029b82dc402ee01ed83a982f8a039f0a69055c82e8c160a0f2b000182fa412660bf1049c82fbc069e0b5b09ec833bc1afa06ff03b980d4412120911021882434121e0419020e8103c0842094100048282413ba01cf018781544073a025f05f18192c0ea6075b077f8341c0e5601d1874e8125a039f12f9097d82f44057a0be2806ac000c17d20bdb006481dcc12660bf1066c82504170e0ca1049c82fbc084204190486810c412220a95060f832340312018f006a83e4c15720a69058282e8c1e56034f05ad8352406a20bdb056f812b4284a05cf074e8396c0e860d8f097e828141c020cef09f08161201ab0ab9053482c1417460f2b01a782d6c1a92035101a58328401aa0adf09f1812b4284a05cf074e835840ab601b1897e804be1a1a0cee806ac063c152a0c8d05ad83524156e0ba105818299c013e004500248003400020c490720845bc22720c5f062c8325416820d7502b78002c0a6a038505b84032600060be9049982fc412720bef01a782d6c06a209090488810c4121a090f020c81074081e042104a080024170e0ca105db80074152a0c1f0646806240326018f00648035401fa0f99056f403f617de034f05ad83524176e035105ed82e8c15720a69058281ddc1d8e04ad0a128173c1cb6073d03a183584007a0553070083c3420320dd306e68371a01ab0a95064682f6c17de0ba3055c829a4160a030b000f80e74008a0779013b802b415be04ad02e782b4201930a9506468307c176e0bdb05f782fa4156e0ba105818299c164a030b000f80e74019a0e0500228012c0ef2025d013b83134188600ad060a82b7c1f4e1159025680b140e7a0205035781c42003b0bb70484824440862090d048781064083a040f02108000c17d209410499824e417de000905f882e8c15720a6905828007401920e93072c82c9415be030b013b80e7201930bb705f780d3c16b6035105ed82e1c19420ba3055c829a4160a00c901ce81de404ba027705f182b7c0a2a04ad0568813cc237e074302e781314098204cb05b881c54164a0cef0643835340942018902c9834cc0332057d008b40326176e034f05ad80d44170e0ca105d182ae414d20b05009380c2c164a0d7d06a4850940aa60557056f816e416e200c500648066403120ef707d6832140a460b41054b814c40dd207e5067782f441a2e02bd07fd803540935) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d5856f82fa4178a07a905c382e8c15720ab705d082c0c14ce0a6905828300405260a9500ea83eb205270e9306be8127203ab0c8d0803831040546102708ab845d418ba0c09060e844e2003b090902188243c08320421000182fa412820939048882434083a040f049982fbc0012000f05e281ea401660bf101a680d44069e0b5b006482edc17b6) (ReplayFast.packedGroup 1 0x1d5815f80c2c05fa0bd105928075419de0bff02598347c20020e93001282a54200a0c41081680a9c0545))))
def a13 : List (Nat × Nat) := [(7,0x10107f83c00fe07002f817409a038), (14,0x10107f83c01b007f038017c0ba038), (67,0x7a03701b00d5066825010a054), (89,0x2f00ff07e03e01ec0f006f037018008003d01d80e8070030013007c038), (100,0xbc03fc1f00f607a03c01bc0dc06683241800b504001d80ea070030015007c038), (106,0x6c03401920c6062025c10e048), (126,0xbc03e01e00e106e032015209904001f40ec0750380150070028), (151,0x30814e0a204b8248114084), (216,0x6a83241840a705202881320970490230114088), (230,0x7a03701b00d506682d410a054), (231,0x7a03701b00d506482d410a054), (232,0x3d01a00b805a82c01280910470220068010), (234,0xf006e035419a0c206002d41440a004c024811408003f81f40f207503901c00d806903201800be05d02d01600ae054027013009204101e00e0032012), (246,0x7b03c01bc0d806302580e0056), (247,0x7b03781b00d704b022410e056), (257,0x13607b03c01bc0d8054829c10e07f03800f8070019), (258,0x3e817c0bc05d82d4154033), (328,0x1ec0f006f036016a0a004381c00ac018), (329,0x19e0cd06102a41440a00490244114087)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29f88f4803141a220b41034081bfc0dc20a9505e8800c40533032d00714077e1942018901d882b7c0f060ba3055c82c94160a0a69076382fbc052203a107b58049c03be0f5b06868344409da07eb034040a4617460ab9059282c1414d20adf076380d34069e0bdb05ad8352427c614250686835840ab5027985b8807d60b8200c880f2c2edc17460ab9059282c1414d20adf07638328417de018901d88079403be0f6b01a680d3c01fa0bdb05ad81d240fbe05cf094440796176e0adf05f782c941fd203a101ce80d3c01fa025d013c82d6c0fbe0290807ac31f4190a0c8d05a0800541529006d85d182ae4164a0b05053482b7c1d8e09090488810c412820933049c802b417e20ca105f782adc17420b0305ff8352c05320b7100af80dbc053e0189077b831ac18de0c71063e83214191a051d05a082a54152e0d1704b581bfc0dd207e5038582f14176e0bd1015782f6c095213e70775813ac09e605cf090382d6c069e02bd01d780eb4076a0f45008b8041c03ea01270414803d41876006d00f28451c197a1170815ec0dbc1c0602bb80ef80e7a055f019b07fa40a7e15be0bef05f882e8c15720a69058280664076203f3014f80e84073e012700ef81e24176e02af05ed8094c17c602b3015bc1bbc10b102b385f882f141fda0fee8157c2edc16e20b2506a582e8c15720b05053482b7c1d8e04a90313825fc0cfe055703f58031409e61207008a40a7e164a0d4b05d182ae4160a0a69056f83b1c17de034d01a780d4417b60b5b03bb812b40b9e04eb074e81f7c25fa00fc814cc2c941a960ba3055c82c1414d20adf0763824241222043104a0824cc127200ad05f88328417de05c1014f8156c1eb60c7d06b0835d4024e0b4100b180624076202a705f1813240b5e029901b782bbc095203a10155c091417b502a785f780db4073a13dd012280a8e284a0bda814fc2c9415be05c105d182ae4160a0a690763824241222043104a0824cc127200ad05f88328417de052f029d82d04190a016300c480ec40296029902648168417c6036d014f80d3c27a20b5a814fc2c941a960bef09ee80e7c024e01df01298154c176e0bdb00cfc189c12fd014b85f8832841682016306428062407e6019502548129c09560bdb05ad8112c18ea0c6307668102c01d100ad85f782c9417460ab9053482c1424b6014b00a3804b4026e0adf05b883b1c01920cef0253802b40a5e0b4100b18067c0b420299827a81f9c09dd019f8592814e415be04a7000782a54191a0ba3055c82c1414d20ec706a482fc419420bef04b48396c1ada0ae906e58484c024e0829000f8189c276e051d05ed82f141fda018701f983fba015b0bef00a382b7c24b60a69055c82e8c160a0b2500a5804b416e200c906778129c001e0a95064683b1c1a92013705f8832840ab605af02da83d6c1ac20d6306ba813240aee0127080783e1c23e60b4105f18224402c6036d03bb84bf409d60bb7028e809740013018701d880e8a0007043104888242417460ab9053482c14083a040f02108000c17d209410499824e4170e0bef00048496c029601470096804dc02860adf05b882c94015a01018677803260a6e12f48056c2e1c001e0a95064682c941a920ba3055c82c1414d20adf076382fc419420bef0253802b41ac20d63080783e1c23e614c103bb82acc09d60fed028e83dba015b0b87000782a54191a0b2506a482e8c15720b05053482b7c1d8e0bf1065082fbc1e4211ed02ad8049c1682053b000f81f9c0a3a04ef00c381684032a13d1001ec03a418d20f6e800fc374c237e04f503c18168410520dcb072d4003e164a0d4905d182ae4160a0a69056f83b1c17de051506be83c840ab60127029b8374c19de135f030e837340f0608288004c000c17d2093305f882504170e0ca1049c82fbc0842040f020c824340862091105d182ae414d20b0500078002403120ef70637831c418fa0c8706428323407be0b2505a082a5407ea0e9304cb825ac152e0bc5037f81c2c176e12ed07fe8067c17b6001506778352c1a2e13e7090982b7c09660277009d82d6a002b05310233815a200130431020c8103c0842000305f48250412660939048482444121a090f020e82fbc0012000f000a82fc4170e0ca105d182ae414d20b0501f983b3c07be034d01a780d441fda0bdb05ad81e84019201cd05db833bc003e06f7037c81fac0db60a9505e880af40522009f000d840ea003f0a69055c82e8c160a000305f4824cc17e2094105c3832840862000f020780fcc07be0fed049c82fbc1d9e034d05ed81e8406a204190210824241222090d0487810740012001501a782d6c039a0cef006482edc031e019907d38007c0a2a0adf013b80e74024e030b0592835241d260d7d01018155a003f0a69055c82e8c160a0fed05f780d3417b607a101a880d3c16b601cd067782edc170e0a950056800f40616001f01ce840ec04ba021705f181cfc17a1003d854a829a415720ba3058283fb417de034d05ed81e8406a2034f05ad8073419de0bb7063d831c4170e0ca105928352401fa0adf013b8080c00361007081d8013c09720217039e81d0c17a20631023d81b2c0d9a0d05032c81a44007a0dc70059c38040b25001585f882e1c19420bef05d182ae4156e0ba105818299c14d20b0503f281f9c0fae01d500c48064407e60ecf01ef80d2c069a034f01a1831a4199a0fed05ed82d6c0166075f03bb81dcc0ef20cef05f182b7c176e039d060080af4057e02bb018580bf417a20b2507178385c05260015054a84014013e005300448388400ea0c3708a082dc40af2010080eac2e8c15720a6905828321c190a0c8d059282d04152a0e93054b402ce1a3e0bf1076780f7c069a0c81066c82f6c003b0633035a4003e12120911021882434121e0419020e8103c0842000305f4825041266093905f78002417e20b87065082e8c15720ab7053482c14194e000f05e281ea40166034b01a680d3c06a2034301eb82f6c16b600c905db800740ebe0777013c81f9c17c60adf01ce80af403a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b100ca8083c03be05cf05ad80d3c057a03a107b58049c053e0607002581a0427420647032882f8c17a20253019682f6c27460bc50977800c4152a05150a434012e17e20b5b01a783284031203f300c782adc17420b03053381bfc0dde06e1038082a54178a0fed05e88307c204603db01f18383400620c3d01e28025400960e4106288300c0895) (ReplayFast.packedGroup 1 0x4b84a0824cc127200ad05f88328417de0b2500018243c121a0ba3055c829a4160a0adf0763801b419de0c01007a809e402be036f00f2806240f06))))
def a14 : List (Nat × Nat) := [(1,0x2020ff07801fc0e005f), (4,0xf806002000f207603a01a00b004101f00f0060020), (7,0x1f00f007082e016e0b504881c0050018), (10,0x7702f81600af054824410e02e), (14,0x7603701aa0d0066823010a04c), (15,0x3e01e00e907082e016e0b5053828013209404401a0068018), (30,0x9703f01800ae04001f40f4074037010407c03c01800bc04c020), (37,0x8083fc1ec0f007082f810007f0380104050018), (86,0x2020fc07c03d81e00e106002f810007f0380104072028), (89,0x7a03cc1a60bc05a8290128034), (100,0x7b02f81700b7054826410e036), (122,0x7803b817c0a904381c0082031), (128,0x7b030817c0b805b82a41440990490228108036), (165,0x3fc1f80f006002b813209504282000fe0790380104070026), (207,0x1aa0c90588250110085), (234,0x1e00d005001c0082031), (242,0x4041f00f607803841bc0c8060021c10007d03b01c008203e01c00c0050018), (250,0x3d817c0b7054826410e036), (316,0x7b03c017c0a904c821c0e0036), (328,0x1e00d805c021c0fa07903a81c0050018), (332,0x12e05701fc09e03e01800bc04c00e), (337,0x1e00bc054829013207d03c81d40e0054), (339,0x2f00f807802f01520a404c82000fe07d03801a00ae038), (341,0x1e00d403c81d40e0059), (343,0x3f019807d03c81b00aa050026812408200c), (345,0xbe03f01e00cc03c81c00aa041), (347,0x3a01c20d706683241840a204c8248114048), (349,0x17807c02000f207603a01a4092038), (350,0x2f00f804001fc0f207402480e006e035)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35105f180d0e0ebe01cc8193c2f14152a0d6506ba81ad41d6a0b41037c82f4402c602d5801882132059b009f05f7809dc1942034d080483d8c26c20b5b01b682dc417c605b9013dc135c0b5d025f801b8063c152a004b004f8006c04d60bc500cb80ec408620941049982fc4194209090488824e4015a0a69055c82e8c160a005306778084c17de027705ff82c94121a060707ad8058c04be0fc705ed80d341ec61361020382dc40b720f6f063a83fe204d7022107304097e09c6100b0803812dc17b5009582188250412660bf10650824241222093900568012c14d20ab905d182c1400a60cef001b8084c17de027705928352c121a045d04fa802540c0e055706428058c1afa0f9b054a80fcc200e008f04f48484a04270c25068b8347c152a0bc5064683eb4013e001b011083d1a012b067b033a82fbc024e09f505928117404ee0d4b06508484c13d21007054a835f4092a00a7096282dc405aa029f01cd82d6c075a03b107be84042006f0b25053482ae417460b050029833bc1a96004b048482444086209410499824e4015a0bf1065082fbc121a0bb7022e800dc012a015f00b18104416e20b4106ba814bc0016060702b782d6c024e0d5b01a780e84075a03f9004780f8c24260c75080840256164a0bb7022e8352c17e20ca105f780afc033203b100c780fcc011e009501a680d3c06a20bdb05ad81dcc039e13d9025981f7c0f4207db054a8484c03aa0bc50343819fc013e0c25074e8049c0a9a039d01098097c25250213854a8383404260049001a84d1a012b0bb705f782c940742039f0093809ec0d06067f037f81bbc01ba02cd054a82f141682060705b883234013e0c1f029a838741df50037853482ae417460b050029833bc164a0bb7022e82ffc009609090488810c412820933049c802b417e20ca105f78243c121a036d01b78106c06d60407020a82f8c16e20769015f80ec4032a018f01f98023c012a064305e880b340cfe0127001b80b54073603e301358320419b20fed05ed81e84061f0d1f035a40b56164a034d01a782f6c16b604b304bf80a7a006f0bf1065082adc17420b030533814bc0a760b4106428038c01d2003706348316c22f203e28166c2c940cd600dd05a0814bc0c0d0095853482ae417460b05067782edc07e6008f00c782f8c0ed207530267802540a5e0eff006e82d02057f0189077b83eb4014e0a95037f80752012b0bb7053482ae417460b0506778063c07e6008f077f81bfc0dc200dd054a82f44092213468047c189c0c4602b305ed4014e12720bef048782424012a0bb7002980db406de0be305b88192c0ed2006d826981d4a00a70909048782c941222043104a0824cc127200ad002580254176e02bf05f883284121a00f500c480664059a006d00018014c011d02cd829b8080c0a7a0b7103b4805dc17c5005385f78049c19420b25007a80624031e0ab9053482c1417460bb70795801b40c0e00530685803740d02119503c282f6c01ff034d07b5403760dfe06ef037082a54178a0bd1004f8383200a70ab9053482c94160a0ba305db83cac17de012707ad832840312024d006e82dc401fe005303258194417c602c5803a8092200a70b2505db82ae414d20b0505d183cac17de012707ad8037416e20c01002983bba01ff0bb7060082fbc04be027b05f18192c00a60752806ec2ae414d20b0505d183cac19420bef09ed816e417c60b5b012f80d3c1ed50053855c829a4164a0b0505d182edc1e560bef009383d6c1942018900c780ec40332043500c8801dc0b32011502f1835240aae0d7d054a8027c00a6034b07b583d8c04f60bdb034181a040c3e06e105e28030e1c1a0bd08029c3314156e0ba105818299c0626005308ad4023e12660bf1065082444121a00f504a0810c4031203b100cc810d415720a69058282e8c176e0f2b0600824e417de0003048782424073a03a101388091404be027b05ed82f8c0406064b03ad81d4c0e2a0d0702698133409aa0b71008b80454268e00c3004780f04064e042e8047c24cc17e2093905f780d3c16b6034301a5832841282043100c48063c086a019105db8000c15720ab705d082c0c14ce0a69070b845e400a606ff034381c8c1f4e05110699830dc0afa00fe8029c2adc17420b03053382a54013e0c1d00068023c009e0053006e800bc203e042e815fc2ae414d20b25058282e8c012a0bb707958012c1212091102188250412660939005682fc419420bef04868057c02c6041b05b882d040a6e0d7505758002c0c0e0a9505ad8049c1f5a034f0963402561212091102188243c12820939049982fc4015a004b048682c9401ea006d065082fbc04ee009505b8814dc057e0163020d82d041aea0aeb02b4815bc152a0d0106ab83eb40aae03b1009380e72057f0b250484810c4121e0941049c824cc17e2091100568012c121a00f500368025416e2053705f7809dc18020ca100c480ec400ae05b902d78340c09a60f5b05f18049c2361005785f883284031203f301d882fbc04ee0ab705d082c0c14ce0b5b01a783f4c1ed602fd018180d9c080e03e3063a8333408960057071740a7e1a9205b902ad4025617de0277065082c9417460ab9053482c1402be036f00c483dac0322019901d880d34069e039d05ed82d6c024e0d49004a816e4053e02bf008a803140aae0e93022982a540583009f004440afe19c20b25053483bcc00ea0be303af8080c0ea60d0502ab40a7e0322015f0670829a41afa0d75054a82d04013e001b004483bcc00ea0be303af81d4c0caa0bd101968085c03bf0031027d40256164a034f05ad83524069a0bdb013b832841e6e0d6106be8403c152a04b90803401b619420bef059282e8c15720a69058283b1c04f2015f01b780624033203b1003682d6c1a9205cf004a82edc04ee039d07b583c34069a0d6101514025617460ab9059282c1414d20ec705f781e0c04060f5b02ad8049c1ac202a70a41401b61942015f00c480ec417de036f01a780af41ed60bb7012f8520a009709090488810c40095) (ReplayFast.packedGroup 3 0xd2e003603b100c7809ac1fa6039d01cd83fa4178a0b5b01b680d4417b60be30193c1e840685025f8592829a415720ba305828014c19de0d4b0025824241222043104a0824cc127200ad05f883284059a0a9506468097c1f5902cd86be83a4c0aad025f80c780ec40322043104a0824cc17e20ca1048482444127200ad0025829a415720ba305828014c19de0037010982fbc04ee0b2506a582a54013e001b013582f1404be0459067b80224059a0bdb03d080c9c0ab2034b05ad80d3c06ca0367820d80e7a06cb0bf105f782d6c069e0a95000d8027c04ee0ca1002b8304c1ed6004f0203831ec1edd034b85ed81e8417de05b905b884d8400ea))
def a15 : List (Nat × Nat) := [(27,0x10107f83c01c207f0380120082028), (37,0x10107f83c01c207f0380104050018), (41,0x10107f83c01c208703f81c0082028), (43,0x7f83f01f00f006002d010007f038012408203e01c00c0032006), (54,0x7b03781b00d706302dc10e056), (71,0x17c07e03c01920c504281e40e0041), (74,0x2020ff07803841920a603f81c0082028), (97,0x110078033812007002680bc040011), (110,0x11007803841a20c9038010405e019), (127,0xf806002000fa07903b01600aa04101f00f0070030), (239,0x50415c090037014009e03e01800bc040011), (265,0x3c018008d04282000e004902080f0070019), (303,0x2020ff07803a01c20a603f81c0082028), (309,0x88024009a0490180080022008), (317,0x7b035c17c0b805b829806c017), (335,0x2dc16a0b00548298110028), (351,0xa003c01c20c906002000e004101f00f0070019), (352,0x11804c016008203800c8058022008), (354,0x15606b01d80bc05802b811806e019), (358,0x1d00c205482981480a20490244114028), (362,0x90040014009e04101f00f00700300178080022008), (391,0x3b01b80d0066831010a04c), (403,0x7a03841ae0d506682d410a054), (417,0xf407083701ae0d506682d410a054), (421,0x5041f00f0070824010a08003f81f40f207003401600920380180080032011), (434,0x2200ff07e03e01e00c005a024010007f038012408203e01c00c0032017), (435,0x2f00ff07c02000fe07903a016007e038)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55003780bd417d200a505928243412220ba305d082bc417f60bf908448421c21360ab9055b82c0c14ce0a690582835f4053e0b5b009a832741dee0183020f8058c01ea0b4109a3833bc0ade04730236811c417fe0d4f042b82f4420d60215086c826ac040d006f85f4809bc014a0b2505d182ae414d20b05096f80b5c178a0227010a808a4152a0bd106be83a4c1a360f35014f82d0416b60c8500b1832741f35005585f4809bc014a0b2505d182ae414d20b05017780ec425be02d705e28089c042a0229054a82f441afa0e93068d801dc092e029f069e811a416b60cef009a8352c0aae055b0464813a417de052b0093838f41a6a100105ed400f6006e0be9013780294164a0003021882e8c15720a690582804ac02be0085077b80bbc25be02d705e28089c042a0229054a82f441afa0e93068d8125c08d20cef06a5800f4059a055b046482fbc024e12c4801ec00dc17d200a50137804ac010a000304878243408620909001e8015400dd008580af800dc164a0003021882e8c15720a690582824d41276060f03058183417e20bef065080dbc00ee02ef01dd80634073a0c8506468049c16820fd1054a401de17d20ba3055c829a4160a12df016b82f14044e0229054a83a4c00eb0d1b024a401be00ea0be3003b82c94018a015f009582fa404de00a505d182ae414d20b05095d83bdc05de12df016b82f14044e0215011482a5417a20d7d07498346c1e6a04970684833bc0a860d4b06df8374c1bb60553004f81b4c0ea208cb034781c7c0e3a0bef09b0808dc17b50055801e801bc00e20b2500628057c0256003705f4809bc014a0003021882e8c17420af105fd82fe421121087084d82ae4156e0b030533829a4160a0a17029b814bc13e20ef706778434c168202ef00ca84364190a12df016b841ac178a0a1b0113808541a3e0a9505e8835f41d260ea1024b834f4239e052b0876803ac1a521071062c82afa007b0b2500628057c0256003705f4809bc014a0003021882e8c15720a690582800f4142e053702a2814e413e20a19095d83bdc19de02ef00c88352c25be02d7077a8022c178a022700128070c13ce0d1f054a8484c20020d7d031b82f6c1e42028904148014e125e0bf0801ec057c006e0be905928000c08620ba3055c829a4160a003d096f80b5c178a0227010a808a4152a0bd106be83a4c1a360ea1079a8125c0c1e0b4108e783bdc190a019900ca80454009704150071400f602be0431017680bbc022a0ef701b7824ec17dd003785928000c121e0431048882424120e0ba3055c82adc17420b030533829a4160a09410499824e417e20bef0650802b40096005306778352c006e027701098015407ae003d0630831ac18de0c71063e83214191a0095082082d04152a02fd0181814bc0a660e9305b880fac06de02bf077b8024c014e009900ea825ac14f6049b080f81f940e160bc505e88157c08da103d015783fec21e20bdb0833844142222105f082c8449420a6105108858440c06c2034f05ad83c340966009f026c843ec21f20085081f4027e00ea007700f64015e07f203e2801ec2c9400aa03d702188250412660bf10650824241222093900568012c14d20ab905d182c1400a60cef001b8084c17de027706a582ffc156e0ba105818299c1f36019101d880654031e03f3002b83a4c08b20cf70012833cc0a960a9501a58401c013e02fd0044809ac06ca01bf05b8814bc0a760b4101c880e7c080e0415001e40e46178a034d01a88403c17b60d6f03d081ad40fca073c80dfc027c1942103509b08453c22f2102d066680f04188203de802bc012c164a005501eb810c412660bf10650825041f3603b100cc82424121e09390488802b400a6003701da829a415720ba30582833bc04260bef013b80e4405fa005705b880fac06de00c5008a8376c073e0177003b80d3417c60bdb00a5c1d7c0ea50057859280f5c17e20ca107cd8063c032a0a69055c82e8c160a0cef06a582ba40a8a052f029d8154c16820d7d054a8027c0036026b05e28052c00ae03650014844bc037e09c680a5c2fc419420f9b01f9806540762021305f7809dc081e014b025a8401a081f0b4106a582ffc17de0bf1080783f1c073e0bdb02038105407eb0ecd01f6c31a401d103eb81d8806641a960bff05f782e8c156e0ba105818299c160a0b7101b780314073e011500bb80d34069e0071003b82f8c17b60b5b08bc812cc0ebe0cbf090981d5c0c720e9a81c8c2fbc04ee0b2506a580d2c0722124281dac0f5c14d20ab905d182c1419de0ca105f78049c0a9e0dd3004a80ed207af015f00b180f1607d60b7081dac2fbc024e0277065080ed41f360b5b01dfc0ec41fa5009585f7809dc190a009505a080e740a5e11fa81dac2fbc024e0ca101a583e6c07620fe905ed80ece096613d9095f80ebe1b9a0828812fc2c9402be016305b88002c1681009581d883eb4152a03af053482ae417460b0506778084c17de0277064282d040a5e053505b88057c06de12c5015f8045402ee00a7003b82f8c03aa0a7b03f282f441ff60752802ac10c41282093305f88328412120911049c802b400960a69055c82e8c160a00530677800dc04260bef013b82c941a960bff048682e8415e20bfb05fc84224210e109b0840841ec20e60ab705818299c012a025f009380ecc18d60c71063e83214191a0b4109a382a540ade046d023883a4c1ab20bd102ad80e4407f2005502dc82dc406de12c500498029c013210ef00ea825ac0e1602b305ed812cc1f0212bf086f818ec21b209ab076d4015607f203b101d682fbc024e0bf1065082adc17420b03053382d6c22f6034f08088041c00aa0bdb01f18239c242603c1020880f14077e0dcd031d83bdc105211470049832f41c4103b385f7809dc164a0d4b05f88328417460ab9053482c1406960d7d07498156c072203b101fc83e6c1f5a018300af81044014e0b7104b580a7c1fda0b5b01d4c0d3c07c5039185f783f4c073a0b5b01b7816e416e1034b85f7809dc19420a9507d68027c0695) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbe9005282c940006090d02188244417460ab9053482c1400aa006f01718006c1d260025054a83234044e00450023831dc1f36016305a084d1c1e86003505e84006e08620003001b800f416e20055003780b8c17d200a505928022c152a0c8d000d8089c008a0c7707cd8060c02c6013505a082d6c01270d7500054022e08620003001b800f416e2) (ReplayFast.packedGroup 1 0x1be082a005505ed80a2417e2092f05f78051c0ae10055868f8352c17fe0fc70559812c40a5500358052810c41c220f6705f8824bc17dd001b801e82dc4006e))))
def a16 : List (Nat × Nat) := [(13,0x4041fe0f006002980fe0700248104050019), (26,0xa004041fe0f006001fc0e006102080f8060019), (27,0x8083fc1e00e103f81c0082028), (30,0x2020ff07801fc0e004902080dc050019), (37,0x25c0ff05701fc0ee03e01800bc04c00e), (41,0x2020ff07c83c00f8070), (42,0x1c00d506683001520a104f022010a020), (43,0xbc83f010007d03d01d00d803c), (55,0x1780b004041fe0f0070033c19a0c0054828413c08c044021410007f03801bc0c205d0248104040019), (58,0x34019a0b00500244110010), (59,0xb003c01c00b0054828010007002f0160092020), (66,0x10107f83c018207f038016009204101c00dc050020), (73,0x16e0b505782a4110028), (79,0xf607803781b00c603800dc032017), (165,0x7b03841bc0d706a831812c056), (303,0xf005a82c011007f038010407e028), (468,0x17c07e02000fa07a03c81b0078035), (471,0x3e01e00e9073032018a068), (473,0x1f00f007483981aa0b5048822010a068), (479,0x14107c02000fa079034016006a019), (482,0x1e00a905381c006c02e), (491,0x3c01520a703f81c008203f), (502,0x9702b80dc06d01f00c005e026), (506,0x2f812e07e02b810007d03d01b80aa03e01e00c005e026)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa501d880b6c15be091104848241c125e093506f981ee417de025b01ec81224046e0bda812dc2fbc178a0ba3055c829a4160a025b035a8188c19de02790132c04b426c1025b85f782e8c15720b05053483b1c1ac60d1f0677809e415da1360811bc2fbc178a0df305db82e8c15720b05053483b1c2746061f041381ad41ada08fd04438221424b6039a8117c2edc15be0be90055802c4152a00b7068c83fc40de6070705e280b7c051e028705f88089617b60213825283fca014b0ba3055c82c94160a0a69000d82b7c1d8e003705f48000c121a043104888242425be02d7016d82f140dea005b001280294032201bf049782fbc24b6012d09db8080e04f20cee80dfc2e8c15720b05053483b1c17e20953070882084266d0191856f824d41276060f05f882fbc0512013705ed82d6c0293077d0a18402961dee0935030782fc403aa006f86508063200b705d702e08177c16e2003580af83bda0037003705f482c940006090d02188244417460ab9053482c14014a001b05db83cac00de003500a48016c1dee015f00b18106c07ae0b7105a08181c268e05c302dc835d4104e0bef04a982d6c0ade0271064e835741ab60d4f01ce83eb4030603bb054a803d425be02d70383811b419de0bc503cf802560c4606b4802dc00d40292006f000d800dc17d200a505928000c08620ab705d082c0c14ce02ef00c880ec4032e009505ed80994025612df016d82fc4178a028d0497837cc17de048901cd80e7c26c2012701b582dc40b7205c105ad8327400b60ff9057382abc18a6115b01894025605de003500a4801bc0036003705f480294164a00030218806fc04ca009480dfc0ec405de0ab9053482c1417460bb7079582fa425be02d7016d82f140c3e07b3037a806fc17de095306f981ad41a360d1f054a833bc04360bd1032383bfc0d0a076100938070e237a0be280dfc2ae414d20b0505d182edc1e5608210465806fa012b003500a482ae414d20b25058282e8c00360bb70795800dc17d200a500018243c121a04310484809c404b6027505f782f8c125e082102e18230417e20b7100af80254014e0bc5014780b640422022505e8804d60c8611948053c187c0de6067e804ac328417c60bb705f48029415e20bfb05d182ae4156e0ba105818299c14d20b05054a8010c05b20297013f80a54051e0bc5030f83f5c1faa073d03a382f4419de04b1038a82ffc21260bf707d58426420fe10790838843a421be10d903e480004113d00438111808bc0436046f05e2400d600de0ab9053482c94160a0ba3000d82edc1e56003705f4802940006090f0486810c41222090900128010c125e082105f883d6c1e760b410642800d405de019900cb804ac17b6077b00df809c411aa087f05ad804d4012a0d7d0053406fe176e0be9096f80b5c178a061f037a819fa025702650056c0a2405b500a7854a8066416820bb7041082ae414d20b0505d183cac0ef6020306778189c0cfe068301178198c17a2032d00ef4025615720a69059282c1417460f2b041083d6c2476055305ad8315c1a96117b067782f6c0ef602028021c2444121a0ab9053482c94160a0ba3000d82edc1e5600250037800dc17d200a50001810c4120e0bef04a98051c04e20043077b84aec05de03b1096f80b5c178a06f506f981ee4012a0099024482f6c0c3e0887096781ad201330bef059282e8c15720a69058280e6c26c2008b80938022a012b00370037810c412a60bef00a382fa404e20003005282444121a0ab9053482c94160a0ba3000d82edc1e560025095d83bdc05de12df05e281ee41be602d7037a8010c121e090906b1835f40d6a0a9503118187c04360cef05ed82f440c8e0489032684d841a120d07027e40096164a01630012802261aea0b408021c2fbc028e006f055c829a4164a0b0505d18006c176e0f2b001b82fa4014a090d0218824441942004301d883bdc03060c7d00124010e006e0be905f7809c4028e006f02188254c014a000300218049c0736039d01ec8106c25750043801b801bc086209530044823cc11da0b2505ad83e1c13d60d4904fd8328417d20bef01388051c15720a69058282e8c00360bb707958029400060f5b079d8154c07ae0a0105a0831f41afa0ef7095d82a5405de019501ec8401405ae039f00218012a0113003705f482fbc04e20147003782ae414d20b25058282e8c00360bb707958029400060431055b82e8416060a6701a783f4c073e136100938106c082a0b7107ad83cec1dee12bb0790814dc0a760b4100ca809fc052a0c7d06be833bc01d200e3054a82ffc09a1006f855c829a4164a0b0505d18006c176e0f2b001b82fa4014a090d021882444126a093b03058183417e20bef06508051c04e200250037806340762008905ad80d3c1fa6039f009380dbc01170f2105b840226006e0be9049a82fc40862093b05f7809c4014a000304888243415720a69059282c141746001b05db83cac0c16060d00128051c1942006f00c680bbc05b6028905ed80ec40332060504878242414220d49092e8154c144a039b08de80d4417c60ea903b08080c19dd006f801b82fa412760bef01388051c126a0bf103058183c15720a69059282c141746001b05db83cac014a00030486810c412220c850646803d403aa0b41054a833bc14460f3b068b8352c05ae0a25033780eec1fa613cb090982d6c007b04b305ed40096164a016301eb82d041f2a055a800dc00dc17d200a505928000c08620911048482e8c15720a690582809bc007a0b71000d824d41276060f0305827cc0c1a0bf105f7801dc19420147017280bbc0776006f074980094152a00890646827b4031a03d702d7401be17de0147065082c9417460ab9053482c141e420a2507e980e7416b6041b00058509c0319001b801e82dc4006e0be9013780294164a0003021882e8c15720a6905828006c07ae05370297814ec19de0b410642800d405de03b100ca84b7c05ae02db05e28089c042a0229068f82a5417a20d7d074983a84092e0d3d08e7801bc01c5) (ReplayFast.packedGroup 2 0x13901d140646176e0adf03be80134286204ed008e82d6c191a127100c640296176e0ba3055c82c94160a0a69000d82b7c1d8e003705f48000c0862022f096f80b5c05b600a505e280ec40dea023705f880a2417b613a303be82084104e0bef04a98183c0c16019107ab8070a046f0bb70218800dc00060be905928006c045e02d7096f82f140dea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x60d05f7804e417b6077d0a188064416b60bc507f680a3c14f9013985f782fc4194203f701dd80bbc17460ab9059282c1414d20ec7014480d341ea20ecf06388101c031a) (ReplayFast.packedGroup 0 0x3230ca1049d8183c0c0a))))
def a17 : List (Nat × Nat) := [(13,0x8083fc1e007f0380104050019), (18,0x1e00ee05f02e011007f038010407e028), (26,0xa0030010007f02080e006e020), (30,0x1e00b504a82140e0054), (33,0x7c83d81e00ee06f02200e006102b0144090011), (45,0x2800f005c82a413208003f81c0082020), (55,0xa002000fa04101f00e0060020), (68,0xf005882a40e002e), (69,0x1e00c205c02c01520a2049022811007903801a406c028), (74,0x7603701a00cd064823010a04c), (76,0xbc03e01e00c005c02c011008003f81d00e005802080e0050020), (82,0x2c010107f83c00fe07002c0120082028), (83,0x7403601aa0cd0648244110048), (86,0x16007002000fa06102f01600aa020), (149,0x16007002000fa06102f0154040019), (154,0x74035c1aa0d00678324110048), (156,0x2c20ff07e03e01e00c1058026410007f03801840b005502080f8050020), (164,0x6a83241820b50500264110018), (200,0xbe058428010107f83f01e00c906082e013208804001fc0fa070030816009004101f00a0040018), (223,0x5002020fc07803801920c0054826410007f038010407c020), (257,0x7b03c01840be054828813209204502100e0036), (265,0x1fa0d5050027413208c), (274,0x7e83c014009d04c82300e0054), (306,0x1f00c004001fc0f207402c010406e020)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2db0307813fc042a022905e282f441a3604970234833bc1a96005505ed80a24051a0bf10497837cc270e0bef0244818dc04ca0b7102e083c840ab601270045c374c10510085859280634152a0d7d00358029417460ab90582829a400360adf07638243408620911048480bbc00b6002500a782fc402260b5b004283bdc1c2201210642803d416e20b4106778352c12ed0085808982d6c1212091102188006c15be00a500358063405de0b25002d8243417460ab90582829a41d8e002500a782fc407760a9506be824ec17de013701a7802140116039a8089c242412220431000d82b7c014a006b00c680bbc164a005b048682e8c15720b05053483b1c004a014f054a835f4006e0be906a48154c0ab60dd30089824ec0c0a013905088289417b6082900e0c12b4037f0dcb02c84044e164a018d054a835f417460ab90582829a400360adf0763810c405de005b06a48156c0aa6090904888029400d6090d00128053c17e202f5017880bb4006e0be9000182e8415e20bfb05fc84224210e109b055b82c0c14ce0ef704a983844118e08bd04128321401ea0b410677839c40016053505ff8129c26be04ff028482dc409de0121090383f3c1cb60d5906c7815ac0902047302388436417a207c9010a806cc040e01d9020a8283c0225014f859282a541afa0ba3055c82c1414d20ec70497824d417de0ef7009b804b424b6014f05b8809e41b360f0d00e080a7a031b006b005282e8c15720b250582829a400360adf0763800dc17d200030486810c41222090906468089c05ae02e301778016c004a018d0497824d4037e0bef077b8061c1afa013700968496c18fe0b71013c83c34053e0f2100e0c33bc1ba60ead0441820a2031b0911048682e8c15720b250582829a400360adf0763810c4006e000305f480294044e02d701778016c004a0c8d05f8832841c22018d049d8183c0c0a060d009c82fbc17b60137009682d6c16e20d49092e84f540b420a5880dfc3234139a0ba305d082bc417f60bf908448421c21360ab9055b82c0c14ce0a690582824bc126a0bef077b8061c026e012d092d831fc18ee0c9f064b82dc404f20045067780014094e07c904b4843640aea106b08598439c20f2106f0838841dc21d210b1086f842640133062107b4401ae014a0ba3055c82c94160a0a69000d82b7c1d8e003705f48000c08620911048482adc17420b0305338288400d60c7d06b0835f41aea0a9505a08089c01560163016b80b8c05de02f304e6806fc00b60ef700c3824bc18f20c77064e8327c192e0bef092d80124008a012d078d8070404f20cef07af84edc17b60bc5014083d3a00d700a5051082e8c15720b250582829a400360adf0763800dc17d2090d0218824441212006b06a48173c1f760a13012f8154c17de0953033e819d40cf60d9b0137808bc05de02f3004c83bdc18f2012d013c833bc1ebe13b709af82f6c178a0a950138c0a1c1fc9026f856f82e8c15720a690582802ac0162145f054a408be17d20003021880b5c25be02db011382f14144e0a9506f9807161a3606b4804cc2b7c0b9e0ba3055c82c1414d20ec7001182a5428be135f0058833bc01ea01868035c029414420ba3055c82c94160a0a69000d82b7c1d8e003705f48000c121a0431048882d6c193a006b0113802ac05ae02ef00118016c0049006b85ad83274014a0a2105d182ae4164a0b0505348006c15be0ec7001b82fa40006090d02188244412120a950035802c4013205dd0410828b40f161281094d8154c266608d500cb8315c1a960a2b0083833bc1a1a09e902774026616b60c9d05d182ae4164a0b05053483b1c17de125b01178071419de0d4b097e82f6c06a6026505b881704004a12c3004c4071617de0be9007a809e4030612c501778071405ad022f85f482e8c15720a6905828346c1a2e0bc5067784b7c01ea0fca8035c2a5416b60c9d00528288417460ab9059282c1414d2001b056f83b1c006e0be90218824441212006b00ea839a4152e049505a0835a41a2e01630677809e41a12083f00908155c0bba122f051482fbc044b03b100c8c0dbc0219006b853482e8c15720b2505828006c15be0ec7054a849ac014a067b033c801ac0bba019107f58126a00d700a5033d800dc17d20a6905d182ae4164a0b05000d82b7c1d8e0a95093582f44042a0b5b064e82884121a0431048882424120e0bef04a98496c145e006b06b8835b41ad20d1702ab833bc07ae0531007a809e41682036f0924808941ed5006b80528288424b60bef054a81bcc178a0671033d800dc17d20a6905d182ae4164a0b05000d82b7c1d8e126b05e88085416b60c9d0117833bc1a961429090982f6c00d6028700cd8096e06a6124c8117c2a5417460ab9059282c1414d2001b056f83b1c093600a5001b8288408620953051782fbc17d2126b05e880854121a091104848241c01ea027907328342402be036f05a08155c1ed6124906b58359c044b0a2b0513823f203230bd105d182ae4164a0b05053482b7c1d8e05dd099983cec09da0d0d08f74029617460ab9059282c1414d2001b056f83b1c006e0be9021882edc014a03bb01fb80644015600b1054a802dc1afa126b068c83fc417a206f3038382f14045e0b5b011282fc41fda028f0320829f417b60bef03be812941f4102258218824bc126a025b0112408be0b9e022e812dc2fbc17d20b2505d182c1416b6125b01a98495407360b71009383f9a045f0d4902518154c0cee04ea80c8c029405e602ef05db82e8c15720b250582829a400360adf0763800dc17d2090d0218824441212005b001280644125e093505f783bdc24b6012d009b8366c16e20279067783d7c276e04a7075682f6c178a096901aa80a1c045e0c7d093f825fc030e0c1f0111808de18f20e8a8117c2c941a920bef05d182ae4160a0a69056f83b1c17d2029f02a981684104e04ef02498070e0ede0be280c8c2444121a0ba3055c82c94160a0a69000d82b7c1d8e0431005280bbc00b6002501fb82edc006e0be905f880644037d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd1b0a0c833ba010b0b25054a835f417460ab90582829a415be0ec705b8809e41e420cef06a58345c23da055b024d82d040a76048506428473c17a211f10196813b409ea0a5900718231c0f2604a700ca8254c072e11b705ad401de00d600a505d182ae4164a0b0505348006c15be0ec7001b82fa40006043100c682a541afa0085003b80b5c25be) (ReplayFast.packedGroup 1 0x53e04520494809cc2a5415be0be905d182ae414d20b050a2f813ac09da0229016f83b2c051e0bdb05e2812a40227))))
def a18 : List (Nat × Nat) := [(53,0x10107f83c019207f0380160082028), (59,0x10107f83c00fe07002c0104050020), (66,0x4041ec0f007003201800be05c028010007f038016008203e01b00a0030010), (69,0x3e01e00e9072032014e068), (76,0x1bb8d125d22d3828813a022), (82,0x10107f83c00fe07002c0120082028), (137,0x6683081600a2050025c1240910450220108010), (156,0xb003c01c00d805c02c014008804001f40e005e02c0124030010), (167,0xb005002441180880308144092010), (200,0x17807c02000fe079034016006e035), (223,0x7483941780b805a8290128034), (224,0xe907283541780b805a8290132034), (225,0x1e00d906482640e0056), (226,0x3b01b80d0066831012204c), (274,0x14107c02000fe079034016006e035), (283,0x2980c906282140b8055028013407a00c), (301,0x1a80cc05a01e40b805802a814009a04401e00e006a014), (312,0xa603300d806102a8134092011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1093069982fdc1f561099058a800bc168205f707a18211c1a22064c810ac1784026e0121009982dc41f3e0b248108c065c07e6146300834083e1aba0d6502b54082e176e0ba307fd82f42016304ed0277802c41a6a1435010d8047204130d0707a640446022205ae8103c2fc403e30bc507f6807ae051e03de80eec13bc0397072b03ab40726043e0223010882a54016e0bd100e3c34640a1201b3823481262035f12d307ef406361aee046702b7833bc1ab60d5709934033e01a201c70067405fe1942073d03a080a5c0e9a134f0058813ca019b01c900e58033202730bd105d1829a425620bc48055c2edc17460ab9053482c1400d703cd03418006e0cc6070e8001c243c0862090905d182ae4156e0ba105818299c14d20b050592800dc17d2001b056f83b1c00d600030497824d417de026d012c8098c04e6007705db82f8c17b60cef02548189c17fe0d4b090980a14184a0d1f068e82a54178a0c8d00558088c01ea005b00c780124008a0c0d0793403d61eae00a582778025e1a7605288001c01ac17460ab9059282c1414d2001b056f83b1c006e0be9021882fc400060bef04a98096404c6027303078182c17c6004387ab82f6a00070b25053482ae417460b05004b833bc1a960ca100358006c15be0ec7001b82fa40006090f0486810c412220909049d817740f1e0025005282edc10420feb02a984bf41afa0bdb054a8093c015600230021803ce05de0e2a8052c352c19420ba3055c82c1414d20adf076382fa404c2025700ee82f6c17c604a907ab813bc01620d3b002a82f14051e02d9017780bcc1c220023097682a54013b0d1709f34025e1942006b05d182ae4164a0b0505348006c15be0ec7001b82fa40006090f0486810c4122209090483803d404f2015f003b82fbc127605dd03c78021404c2025700ee82f6c17c604c50547829e409de075703a9802c405de020f038b81cb40e5607270685834440cba0655016c82354268e0bd1014780c5c065a020b05e2832fc1bce0695035b8356c10590085859282b7c17de05dd067082e8c15720b05053483b1c176e08210999823541a1a0d11027781a0c0d02073b031f82f6c23ee0bc4803bc09b404b2148305db401ae17460ab9059282c1414d2001b056f83b1c006e0be900018243c121a091104848029400ee00ab005882a541afa00f3017480bd407ee0097024a8126c0452048505e88027417e2006b0677803d404f20e650685811ac1a0e0b4101968405c040e0c6900d782f8c0ea20753038f81dc417b60fa905f7401ae013a0bf10650800dc17d200770055802c4152a0b2506be82e8c15720b0505348006c15be0ec7004b81254014a022900358126c090a0713007980fdc05de090d02188244412120d4b055982f6c0272093b02ee8009403b20085046384dec058e0b5b0638819020273003705f48027417e20097000d82b7c17460ab9059282c1414d20ec7003b802ac01620a9506be81254014a022900358126c090a071306a582acc17b602890001810c417de095301a6805fc28660a2508cb40276006e0be9003b802ac01620a950592835f417460ab90582829a400360adf07638025c092a00a50114801ac093604850389803cc077602ef017582434086209110484824bc126a0df305f78027419de0d4b055982f6c031a034d009c4063617de0ba3055c82c1414d20adf076382fa4031a0cfd02ca817040bbe11fc80cec0dbc073d018d85f784d7c16b6125b064e80e7c2856041b0917404e606a6048905ad81ab426bd009d85d182ae4160a0a690763803d402720278804bc03cc077602f3017782c94006e0be9003b802ac152a0d7d004e802c4012e00a505d182ae4160a0a69000d82b7c1d8e090f0486810c41222090905d082bc417f60bf908448421c21361081083d841cc156e0b030533830941a360d19068b82f1419de021f0600803d404f2122108778437c21b207c900ce8062417e2092f049a804e20313028f07f6807c20273015f05f780dbc025a039d00c483c3426f100f3801b82fa400ee00ab054a8029400360adf05928000c121a043104888241c17460ab9053482c14027205d702e08173c0bba05df04a982dc416b60bef00af80dbc193a00f306b8835b41a360d1705e2833bc043e0e7d007a80b7c17b60f6b014784a9201e7001b056f82c94027205cf05ad832740bba0bef02e082dc406de015f001b810c40bae095302ef82fa400ee00ab054a835f40162006b005282e8c15720b05053483b1c0006090d04888241c092a049b01148121405be071303dc803cc19de00f50684848bc239a0f6b01d882f6c07b208870086818a4024e05568079c00dc164a001b056f804e40bba043102eb8254c17d200030052801dc015600b1054a835f417460ab90582829a41d8e0495011480b7c00d6049b024281c4c0f720df305e88173c16b60c9d05f78170416e2036f00af8177c013a0097055b82e8416060a6705ff8352c15660bdb0144839f404fa048908e680e7c18d60c8501d680edc02160b410a15803cc08e606a10720845a403660207010480c9403d501398592800dc17d20077005582a541afa00b100358029417460ab90582829a400360adf07638000c08620215024a8126c031a02290242824d40e260bf1009c83b2c17b604bd027a840041f1502158592835f417460ab90582829a415be0ec705f4835a41a360d1702ad82f1419de021f073e8343414b20bda80c6c10c400060037000d8029417d200770055802c4031a0bef04848244400d6090d05d182ae4164a0b05053482b7c1d8e00250042804b406de0a9500ec8049c073a03b101d680eac12a60d7d024a8126c04520485016f82f440e260df303dc8085419de00f50732811ac245e0b410117c3194202d021585f782e8c15720b05053482b7c1d8e0be906a582acc17b60595014481224094e0cfd05ad83274285611cc80ecc35f41fd6055307ad84c740935018d859282a541afa0ba3055c82c1414d20adf076382fa4125e0bf1009c81dfc118e0bdb07f58053c1d95) (ReplayFast.packedGroup 3 0x9be028a014305ad824cc17de026d844d8098e10ee08d6812cc2e1c17460ab9053482c14128603ff0221811041c2a0bef05f882d6c1c6e087702e884e6c04af08d1046b837242655024f85a082e1c02520b710261817e40a7e1347048c816bc04f204e505a082e1c049e012905b8817e409860f3f0761824640b5a05af02e2816242966130105ad404a602be0129077b4093e16820ba3055c829a4160a0b250763835d40a62005b08f3808a61aae055a8001c1f0414ce0a69086a82ae417460b05067781e5c152a0c8d036d811ec0d1e0229051c801040ff2080b0001408a6152a06cd0368824340c8e07f905db8087e044e09cc8017c2f4408f60af105fd82e8c15720ba10581829a4160a))
def a19 : List (Nat × Nat) := [(1,0x2aa04401fe0f0070836c1b00cf066824010807f038010404000f), (13,0x7803801a20cc064831c120050), (23,0x169c1fe0f006f036819a09e04e021c0e005a02700e802200f), (33,0x1e00d806b83081700a2050026412408a04401c00a8018), (53,0x1e00e807003601ae0d506603241880c2051026412409004502200a0048), (59,0xf6078037813208703c81c00c2059), (66,0xf6078036010e0780380120050018), (75,0x3801800a104e025c120020), (78,0x354148099048822010a045), (82,0x7003601800b805082701320940480220040018), (85,0x1e00e807003601ae0d5066031013209004401c00a0048), (88,0x1c00d806002e013209604402000fe070030817009e04802080e006e018), (102,0x12806482a00b204901c00c0052024), (103,0x128054016409203801800a404c024), (121,0xa0838010006102f01540a0020), (122,0xe006c035c1aa0c206002e014409c04c82501240900450220040018), (136,0x7b02f81700b70530258066027), (148,0xa0030010007f02080dc052020), (156,0x1e00da0670330196070), (191,0xf407003601ae0d5063831018009904a022010007d03081780a805002080e0060018), (196,0x14c07803300fa061028013408800c), (198,0x3b81aa0c406102f815e0a60510264124091047822811002e), (206,0x17807c02000fe07903a0160070037), (215,0x7b03781ae0d506483141840a204c8248114056), (217,0x68033c140091046022010e010), (227,0x68033c13a099048822010e010), (228,0x1e00d004c822010e070030814409a018), (229,0xf606f03601ae0d5062825812a056), (236,0x7403081700a905102801240910450220050010), (238,0x7b03781b00d706a831417009904b02200ac018), (245,0x17c07e02000fa07a036018409a03c), (248,0x2f80fc078033010007d03d01c00c203c), (259,0x17c07e03c019808003d01c00c203c), (260,0x35816c097049023c0ae037), (261,0x3c019c0c8063829c10c070), (263,0x1dc0ed05f02bc11c02e), (264,0x5041f80b404001f40e805c01e00e006a014), (266,0x4001fe0f907803601920990380104072035), (271,0x8802400c20490180080022005), (276,0x2e01600ab0548298110028), (279,0x12e05701fc09e03d01b80c005e00e), (295,0x5001fe0f0060028413208e04382000fe07001800b8052020), (299,0x4001fe0fd07c83d01da0d806102e0144078), (300,0x5001fe0f0070836018009e04e026410207f03800c0052020), (305,0x8003f41f20f606c02e016a078), (310,0x10007f83f41f20d805c02dc16a078), (311,0x3fc1fa0f0070836016e07002080e4068029)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35f01ae82d6c03ef096f0756400b614d20a67054a82e1c191a0bb7000882f440f8e000505928177417460ab9058283b1c13ee022704e680114063a004703e484354184a0b41001683004182e0d4b0559835d41e7611ed04238193417b6055b04128201c16e20661013080f5c058e01e104a34066e0db60a45007bc1e9c1f81001180028004201870b2502ee82e8c15720b05053483b1c0a320b87001b803bc0a2a0a9506468140c0a1a051d05d082bc417f60bf908448421c21360ab705818299c17e20e370061835bc1ab20d9109298248c09020e1f040382edc21b20f150744832fc000a026b05e284e9417a20011810b800aa000b0005000881f220187050d028182ae414d20bf1071b82c940bba015705d182c141d8e051905c3800dc0a2a0a950646813e40a3a0f2305e28030c13f200f704818240419020d6506b581e8c0f5a055b02a982f6c07ae082105db83f9403f60187077b83274025a0b5b0090c0a1c16e100f7806181464170e003705f8814340a060ab90534838dc1e460bc505928177417460b050763803bc0a2a0a95028e822dc118a1333079d827fc16820e0d05e881f1c01ee0e89042283c4411fe07dd03cc83b541462069c807bc1f1c1b7a084100fc824b40fba0e1f02fa8150c1a120d1103654030e0a2a0a95028c82e1c006e0bf102868140c15720a69071b83c8c178a0c1f05928177402ae00ef0646813e40a3a0ba3058280a5416b602df0433821e410ea0bdb00908234c10420807018b82edc03f20cbf06f280884033607e3070f81eb4009200c306a982dc402be103900ca8065c03f600f700fb80cbc0402082d034d82f4202430bf1043982e1c193a0b2502ee82e8c15720b05053483b1c006e091d01c382464113608970459848b4004a0b7100fc84ccc030e0121070f8031403320d5309b98046205bf0903046b8234405b70de5016bc224c062d0157828c82e1c006e0b25007781454152a0c8d02818143409f2051d05d182ae414d20b0501fd80ff407fe044702218110417de0bf102ee838dc052a0b5b00ab8226c112e089305b8840e4032a019700fd8063c03f207dd016b8240c11a202d986f280c5a05af0bf1058282e8c15720a69071b8225c031e01f903d182f6c11360b710592817741d8e08b3043c83a2426660f3b007b803140a860bb7014dc34440d0101f9878a823fc1bca0e8880c7c2fc417460ab90582829a4164a0ec706c88494c1c3e018b845983c5202af051905c3813e4164a0bef02ee814340a060ab9053482fc41c6e029505ad8327417460b05076381454152a0c8d028e82e8415e20bfb05fc84224210e109b055b82c0c14ce08d704698219c10f20875041080c5c17b60bb7006182dc42072012100cc80654032e01fb0573803dc1ac20d6706c8823d40ab6048107a581fe4018a10d90116804540f92014786078042e18260046807bc2d6c193a0121057382fc41bca0ab90534838dc152a0c8d05d182e8415e20bfb05fc84224210e109b0840841ec20e60ab705818299c160a0f23047f82f141c3e07ad01358354c1fca00050634831d40f92010b00838436401ee0061071a8437c0bee10ef081b82d0201870bf106f2814340a060ab90534838dc0a2a0a95028c82e1c191a04f9028e8051c1e4608ff05e281f4c1c3e05f504968210c108200c305a04051e17460ab90582829a4164a0ec7054a82e8415e20bfb05fc84224210e109b055b82c0c14ce0d6106b38364411ea055b04bb812041e9607f9029b82d0421b2022d086980014063900ef828a82a540a320b8706468140c0a1a04f9028e82e8c17420af105fd82fe421121087084d82ae4156e0b030533829a4160a00ef00c7807e402ae0b25001b83b1c028e03fd01ff8110c08820bef05f8817741c6e029505ad832742072018b05b88085411360bb7046b8234c10ce0875018b82f6c05360d6106b3836440ab609770240814dc0a760b41086c8038c057f0029086940a6e17e20de502868140c15720a69071b81454152a051905c3832341e4608ff05e281f4c1c3e07ad02fa83f94125a0c69042182104168200e5001882f42052b0bf105f782e8c160a029b01394051e17460ab90582829a402ae0b25076382e1c006e018f01d38016c052a091d048a80e1c12320025070883bdc030e0bf1063f8327416b6014705b8804b417de029b899684e6a028f0b5b05f882e8c15720b05053482c941d8e089b045282fbc17c60147014383d6c053e012706b282ab41eba0bdb044480a5e04a603a2814ac055c164a0b8700c78016c17460ab90582829a41d8e0037014a83274030e018300ba8057c02c603d700128097c026e0b7105a083d6c1086125b046b816d41bf60316814ac055c164a0b8700c78016c17460ab90582829a41d8e003705ad8097c1c220ef700c382fc418fe0e370139804b4028e0b71014380a7c051f0d650146c355411fe0e1f0144c17d402cd028786a483b1c0a6e0cef025380a0e24da04ee8139c098c17dd025f85928058c0112025e80abc063c170e02590094809bc16e2028105ad809cc0b7601568139c2e1c05020b5b00b182d0402ea012905b882e8c17420af105fd82fe421121087084d829a414ce10d1055c82adc21ae0b0305828245411360bef00a18060c18fe0c9f01398437205030c9d013fc04cc0305015785c38063c04b2026f00b182d0402ea012905b882e8c17420af105fd82fe421121087084d829a414ce10d1055c82adc21ae0b03058282d6c02ae0bef00a18060c18fe0ca1064f82fc421ba0e370139c4d5c10ad016782ba838d202af0b5b05c38063c04b2026f00b182d040822016700ab805d4025203e705d182e8415e20bfb05fc84224210e109b05348299c21a20ab9055b8435c16060b05049c809cc1942018300a18235c10ee0881043f80f8417b60283014d8437410ae0b15013ec34c404ef1099013ac424c1ed1027385ad82dc417460ab9053482c1417e20e370998821dc27360cef046d837bc1bca04c3029f84eb204df0b87009482dc41c220ef7070a809bc17e1) (ReplayFast.packedGroup 3 0x8bc04dc022d025185db819540cb60be300e9c094403a5003380198013c09060c1d040140b7e04c2064d001983424090502c785348299c000a0c5706a48352c16b610d5060e8019603420065089440986018e0d110869808860052021789e78013a04030a69055c82f140f2e0d3303d082f6c0f520bd1036d81f1c170e0ca105928177417460b050763800dc152a0c8d06ba83cec108e0d4f02fb8204c100e0025070880fcc04020217032681b340ae60a0b0688819840d5206a70348815241f0a0d7306c3824b2042f0d75023b8159424dd0201853482ae41a660d4f06ba82f140db60a9505d182c141c0e056b0298811fc19de004f068f831ec07b6))
def a20 : List (Nat × Nat) := [(2,0xaa808a0248044014009), (8,0xaa8110048022809e049018008002200a), (22,0x15502200ff07c83c01c20d8066832018009904802000fe07003080f0050020), (25,0x55408802b813c090047822806002f0100044014008), (50,0x14104201540920350120030010005), (97,0x1fe0f9078038414209903f81f00e0028), (119,0x8883fc1e00e105082640fe070), (123,0xff07e83e41c20d8068033c19a060), (133,0x8802400a002000b8044010007), (139,0x26c0b603c81d808203e01b80d4064016), (144,0x7803601840bc05c02d41520a7051026412408a03800d8068018), (163,0x440120050010005c022007), (171,0xff078038414209904081fc0e0028), (179,0x3e817c0bc05d82dc16a0aa), (197,0x8003f41f40f907b83a41b807c), (199,0x8003e81f20f7078038417a09e04c81f00e0028), (205,0xff07e83e41c20d806783340fe07d), (233,0x14806401a00ae0550248118088008), (251,0x7a03841a00cf06682e016a09e04e026412408c0450214098034), (252,0x2000fd07d03e41cc0dc06102f014407c), (256,0x4401fe0fc07c83c01c20dd064030015e09e04e026412008003f81f40e004e02600a0040008), (267,0x97044015c09001f00c005e026010004401c008), (272,0x97044015c09001f00c005e0260100044010007), (296,0x5201e00cf064031c10e0700340154088008), (303,0x7802d411007f038010407e028), (304,0x2aa04b82200c705702a414e09004500f806002f0100044014008), (311,0x14007f83c01c20d806002000fe07001f00c0052020), (313,0x10007e83d81e00d805c02d40f0070), (314,0x3771a241b405a), (315,0xddc65f06d03080b4042), (318,0xddc65f06102ec0b4042), (319,0x140060020008203c01a80c0052020), (320,0xa0030010004101a80c0052020), (321,0x6c02f01700b705a829c14809904a0220068018), (323,0x1b00c205e02e016e0b5054829c1440990490228068018), (324,0x3fc1f40bc05d82dc16a0aa), (326,0x2000ff07e83e81d80e105e02dc16a0b104f024811407c), (327,0x10007f83f41f40e105e02dc16a0b104f024811407c), (330,0x2000ff07d03c01b00b805a81f00f0070), (331,0x17807c02000f207603a01a00ae055), (333,0x7403601a00c9053822010e048), (351,0x1550114086017804401e00a), (355,0x5540a083c01520a50380154092011), (363,0x7f83e41ee0ea07483081520a2), (364,0x7e83e41e40ed07483081520a2), (365,0xff07e83e41ee0ed07483081520a2), (367,0x55409704401dc0de067833415c0a9053827812008a02700f806002f0100044014008)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55b0093835ac1ace0d4901d083d7406ae0b5a80c2c2e1c14ce0a6901eb814bc030a0b7100cc8061a04370ba3055c82c1414d20b250763800341aea0bef05c38299c1942018300cc80ec4032e010701a782d6c1a9205cf012f8002c0ab6018705b84041e164a0d7505f782e8c15720b05053483b1c14ce03a1009383cec0b9e05c105ad82dc402be018702ab8315c1a960107060184352030f0531029a84db421a5004981b880dbc06da0b7105f1817040a5e05f909d840036164a0d7505f782e1c025a125b000582dc200030a69053382a54156e0ab9058282c0c17420ba3057882fec01d210d9000282edc17de0b25076382e1c006e0c8d05a08058c00020bc50377800340d02068704be8049c0c460bdb06778435400920e1101a680ec4022e0be303e284b4c070e08a501d0804b416e1011781b680a5a00930bef05c382ae414d20bf1071b81e9c1e460df30244831fc1b36018705ad8496c0063019705734003614d20a67054a82adc15720b05058182e8417460af105fd803a421b2000505db80004178a06ef05c382d0402c60b250763800dc191a000d05f8838dc0f4e0f2306f9831fc1ac20d6706b68061c0d6a019503348045c0aad000d85348299c152a000505db81bbc170e0b4100b182fbc17460ab9058283b1c191a0e1101d88065407e6007706008191c1a1e064b03e482f4417c60c1d06028300c001a0031019680db4009200e5010d831a403f607f904908246c04f2012d010082f6c27c6044b05ad40806069a144880fdc1e9c0f4207a907a882f6a00ef0b4105348299c000a0bb705f782e8c15720b05076382e1c191a0cef08698352c0c460d1f09db800a41822121305ad8496c01d604ab06318112a00030b8705a08058c14d20a67054a82adc15720b05058182e8417460af105fd803a421b2000505db82fbc164a0ec7001b832341c1a0bd103e38000400ee0ca1070883364032a03f300fd8191c04020cef086983fbc1a960029060882f6c01c612fd0205835b4284a03e280fdc2e1c16820163054a832341c2203f300fd829a414ce000505db82f440dc207c705d182ae4160a0b25076381a040d0e0815040480a8419de0253004740a8619b20ca105348299c000a0bb705d182ae4160a0b250763800dc18020ce103e480034180e02e507f782f6c12fa022303fc80a8414fa03db05ad8173c05210223860f8088c031102e5852280ba40ff100778000829a414ce0a95055b82ae4160a0b0305d082e8c15e20bfb007484364000a0bb705a08383417a206e103e382e1c02c60bef059283b1c006e0c8d05f8838dc0402068103438049c102a080901298300419c207c9000680b94030a03b1017483c540ff20a4301d080e6c06e200768174c2edc0f4e07a3094b40b9617e20bb7037082fbc170e012d092d82dc41b3613e107918519a04a70bd105c382d0402c60ba3055c82c1414d20b25076382a54191a0a6706778434c1a960cfd001483044090602490365806541082005b00c383bdc1b8e055b064e804b425fe0b708100c29a414ce0a95000282edc16820e0d05e881b84183e0b8700b182fbc164a0c8d05d182ae4160a06470321833bc21a60be300148303c1822036d00248088c0ff20e1f03d18364417b6025301008016c0b8205df00cc8174a04030b2506a582d0417de0ba3055c82c1414d20ec705c383d6c0ab611d303348358c2396121302538496a00030a69053382a54156e0ab9058282c0c17420ba3057882fec01d210d9000282edc16820e0d05e881b840f8e0c1f05c38058c17de0b250763800dc191a00c7010082fc41c6e02e506888376c0c860cef08698150c17c6002900008170406da0049011181fe41c3e07a306c882f6c23a6025308e5804dc050e125a8172c2fc414d20a6705a08031c152a000505db82f440dc207c705c38058c17460ab9058283b1c191a06810343815341ba60549040a80b9419de10d302a18092419fa000100ca813bc030e0ef702d0831fc193a0597092d40b9618020ce10684834340f9206d100068301c0d4a04ef031e81cec049b07a3078a4080614d20a6705a082c94018e0a95000282edc1c1a0bd1037081f1c170e016305f7800dc191a0ca1070880ec4032a024d01f9808040d02054d0093809241802053703e482dc4001a012d01b780a44074102498869800a4090600e3019781b2a04030cd905348299c152a000505db82d041c1a0bd1037081f1c183e0d1103218192421a60be300148303c06da004900718088c0816041d03fc809240542025301ef8030e0f460bda8016c055c17460ab90582829a4164a0ec7028c82e1c006e00ef055b82c0c17420af105fd814340a0600e9086c81454152a0c8d027c8147414ce05dd0061800b40336000505db8208426660f3b07f580f5c16820e11070680fcc17a20fcd037081a040cfe0d1106778434c1a9612fd000082f6c26720a4701594066e152a0c1f05928177417460ab90582829a41d8e0a67013580114009e0bb70380820840d021333079d83444057e0b408016c2c940bba0ba3055c82c1414d20ec705c3800dc156e0b0305d082bc417f600e9086c82a54191a0a6705e2800b40dde0821099983cec07ae0b41070880654022e0681051680014002208d3001982f441236091903264045e04c20d11000283b4201d30bf908448421c21361081083d841cc090205610698841c420f2107f084c83eac17ee06fb0849400b6176e0bc505c383284164a05dd001b82a54191a0ab90533829a4000a001105e881f1c0db6019b001683f040f4207a903cb82f6c1a66020105a08058c1c22019900ca8078407e602c70019803a4022e10d300148013c18f60c6707668102c01c9011785db8299c14d20c01008b806840f9100e980b183284191a00c7016f82464065e00e9063483d4407b602e381af8235a022f0bd105928177417460ab90582829a41d8e0f5b02ad8204c104a0d6506b083554274e031709168237c04a2064d077783cfc123e04c7026282dc41c6a0be306fd815ec0b06037f046b8045c16b5) (ReplayFast.packedGroup 2 0x2028061c041c170d000185f782e8c15720b05053482c941d8e0b87001b82adc16060ba1057882fec01d210d9054a832340002000d00248086c17e20e3700c28030c020f0183077b8327404be0b5a8061c2fc4164a0d7505f782e8c15720b05053483b1c033203b100cb8061c0b9e0b5b064e8041c06ae0353006183c52030f0bf105f782c941eb6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc1d00228013c0082047905e88479c0f8e08470375828340ae606cd03fc817dc28a500258592835d417460ab90582829a41d8e017500af82dc40b82097700128352c1232) (ReplayFast.packedGroup 0 0x8b))))
def a21 : List (Nat × Nat) := [(0,0x11007f83e01e00e106c030013c09c04c824010007f03800a0040009), (6,0x7c03c01800af04401c0072028), (18,0xff07802bc13207f038010407e028), (22,0xff07c83c01c20a104c81fc0e0028), (24,0xa082d00e805501e00e006a005), (34,0x55408804001fe0f007083601600af055029813c09c049024011408703f81c00600200088028010005), (36,0xff07802bc15209903f81e40ee070), (59,0x155025c0f807803341800ae054826410c07d03800f8022009), (97,0x5001e00c004402000fe07001c00c0050020), (116,0x37715fc1840a204f0270084022), (139,0x17807c02000fe07903a01a00ae055), (205,0xaa811007c83c01c20d804c82400e004d01800a0040008), (253,0x2f80f0070837419a07d03c81c00d8041), (256,0x17807c02000fa07903b015c0aa038), (273,0xa603c019807d0308134088011), (292,0x2aa04b81fe0de068033c18c0ae04f024011408603f813807c030017809802200a), (294,0x4001fa0fa07a03841aa07c), (369,0x10007c83d81b00b803e81e00ea055), (372,0x3f41e00e106e83601a00c604402100e0048)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xbd1036d81f1c09f20bef02218050c0616026f008a8064c07620909048882434126607df04b182fc414060fe9001983b5417b6064d0347834cc004a0b5b062580d3c01a602bd005a809e421a5002585e282e8c15720a6905828281c1a9205cf02568363c0b2e0f870153837ec0d3e0be28000c03bc156e0ab9058282c0c17420ba3057882fec0a1a05030074843640a2a0a95028c82e1c191a04f9028e8299c14d20b25001b83b1c02ae002d05f780004004a0b4100b180c74006600e506a48173c00f20b71007e804b4176e00110113809ac022a0bd105e28049c1e1a07c707ad83fac15d20d6503fc814dc1e3a07a70677834cc17e204a702ba838440b2e03b100ca804dc0089012d85d182ae4160a0a69076382a5414ce00290600814dc0f920f3f060e8191c009e004105e8400a6152a0ba3055c8299c14d20b0506778434c276e002905e280466183e004e808ac2a5401fa0bef05c38323414ce0a6900088089c04d60bd105e281f1c0ff207a103d381ea417b60bf1013483284069a0e1101d880fcc0746040701f0403f60e02022d05db401e6164a00e502e78352414d20a67054a82e1c191a0001055b82ae4160a0b0305d082e8c15e20bfb007484364004a0b41018e8058c17de0ec7001b804b406de00c300cc80ec4032a0079009384b14074202d301228030417b604ad0446816441b360d8f05f883d2c1da607f90380803f200f30bef01b782c940b9e0d4905348299c152a0ab7055c82c1416060ba105d182bc417f600e9086c82d040066031d076383d6c0aa60feb0063809841aca0d6106aa803ac0022026b011682f44178a07c70124801e405be0f1d008c8247c122e02050699403ae176e070103404039614d20a67054a82e1c191a0ab7055c82c1416060ba105d182bc417f600e9086c80004004a0b41001980c7402c60bef059283b1c006e0b5b092d8030c076201950022833bc21aa0c1d00278010417a206eb003c82dc406de00c101d080af4024e128f05db4030606a6015f05ed401e617de0ba3055c82c1414d20b250763817040986053707ad83bbc20560127032382f8c176e007181b68012604ba039c8022c2d0417de0ba3055c82c1414d20b25076382a5414ce0bff06a581f240052004f06128319c183e00e5007582f14082a00c7006082acc16e20bdb02e080d4c1eb6012701d04009600020bef05d182ae4160a0a69059283b1c170e0037055b82c0c17420af105fd803a421b20a9506468299c001a0049006180664076200250022814c40a5e053506778434c16e2011506a5801c4240e0c13003c8013c008e0be306128307c178a06f9055982f6c02ea0b5b01a980e84057a0127042c82eda02eb05cf074640116164a0bef0024835d417460ab90582829a41d8e004502ab8049c073a03a1012282f6c02be055b02e782d6a02bf0ab9053480d3c06ae0bf10083c38dc0499004586ba82adc15720b05058182e8417460af105fd803a421b20a950533829a41aae0d4b06778011421a9) (ReplayFast.packedGroup 3 0x4502e881f2421a60bff060e831340342004f08948017c21ba002f080e851fc1102034d01888235c04a2091903654018607e6019505f88110414d20ab90699830dc02c60a95053382adc160a0b0305d082e8c15e20bfb00748436410160c8d013582f14002210d1086b8280c006e0d8f002281f2421a60bff060e831340342004f08948279400be1187086e84074005d0045805a80882006f03f300cb8065417e2044106508058c191a0ab705d082c0c14ce0a6905ad804cc06ba02110573840741d9e006103e48102c1e36002d805a8038a004b0a69053381454152a051905c38323400020ab7055c82c1416060ba105d182bc417f6050d0281803a421b2080b007781474063a0163013582f140022))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3f300f08065417e20441053482ae41a660c3700b182a5414ce0ab7058282c0c17420ba3057882fec01d210d9040583234176e026b05e28004417a210d1086b800cc006e) (ReplayFast.packedGroup 0 0x13e0c9a00df0034834141a1e00d100a2813ba006f))))
def a22 : List (Nat × Nat) := [(0,0x7f83c01c20a104c81fc0e0028), (18,0x1fe0f8078038414209903f81c009202f), (20,0xaa8110078032416a099048022010c07001800bc040008), (22,0x12e05701b807c03001780a401c007), (27,0x14108804001fe0fc07c83c01bc0da06c03401900ae04f027013209003f81c00b805502080bc052020), (34,0x97044015c09001f00c005e0290100044010007), (36,0x17807c02000f2076034015c092038), (39,0x4a01dc0de06c033c19a0af054026411c08702a813808203001780a404801800a803c010005), (48,0x14108803fc1f80f907803781b40a904f027012007f03801700aa04902080bc052020), (56,0x17807c02000fe079034015c092038), (96,0x2000ff078038413c09c03c81d40e0035), (117,0xf007403841b00c604401c00a2048), (126,0x1e00e106881c00a2011), (131,0x4001fe0fd07a03841aa09e04e024811407c), (140,0x88024009a030010004401c008), (150,0x15502200f006482dc16a0a904c824011c07001800bc040008), (186,0x6c02d415209904b022010a018)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2661 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2661 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2661 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2661 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2661 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2661 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2661 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2661 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2661 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2661 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2661 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2661 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2661 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2661 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2661 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2661 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2661 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2661 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2661 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2661 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2661 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2661 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2661 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2661 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2661 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2661 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2661 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2661 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2661 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2661 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2661 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2661 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2661 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2661 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2661 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2661 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2661 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2661 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2661 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2661 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2661 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2661 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2661 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2661 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2661 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2661 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2661 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2661 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2661 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2661 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2661 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2661 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2661 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2661 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2661 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2661 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2661 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2661 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2661 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2661 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2661 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2661 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2661 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2661 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2661 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2661 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2661 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2661 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2661 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2661 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2661 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2661 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2661 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2661 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2661 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2661 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2661 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2661 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2661 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2661 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2661 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2661 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2661 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2661 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2661 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2661 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2661 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2661 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2661 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2661 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2661 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2661 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2661 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2661 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2661 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2661 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2661 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2661 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2661 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2661 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2661 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2661 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2661 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2661 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2661 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2661 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2661 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2661 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2661 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2661 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2661 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2661 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2661 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2661 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2661 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2661 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2661 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2661 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2661 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2661 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2661 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2661 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2661 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2661 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2661 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2661 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2661 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2661 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2661 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2661 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2661 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2661 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2661 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2661 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2661 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2661 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2661 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2661 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2661 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2661 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2661 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2661 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2661 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2661 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2661 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2661 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2661 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2661 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2661 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<2661 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<2661 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<2661 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<2661 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<2661 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<2661 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<2661 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<2661 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<2661 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<2661 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<2661 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<2661 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<2661 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<2661 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<2661 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<2661 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<2661 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<2661 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<2661 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<2661 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<2661 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 47, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<2661 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10927) : outRef i%2≠0 → outRef i/2<2661 ∧ newAt (outRef i/2)=i := by
  by_cases he0_85 : i<5440
  · by_cases he0_42 : i<2688
    · by_cases he0_21 : i<1344
      · by_cases he0_10 : i<640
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
          · by_cases he5_7 : i<448
            · by_cases he5_6 : i<384
              · have h := routePg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
              · have h := routePg6 ⟨i-384,by omega⟩
                rw [show 384+(i-384)=i by omega] at h
                exact h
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
        · by_cases he10_15 : i<960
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
              · by_cases he13_14 : i<896
                · have h := routePg13 ⟨i-832,by omega⟩
                  rw [show 832+(i-832)=i by omega] at h
                  exact h
                · have h := routePg14 ⟨i-896,by omega⟩
                  rw [show 896+(i-896)=i by omega] at h
                  exact h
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
      · by_cases he21_31 : i<1984
        · by_cases he21_26 : i<1664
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
              · by_cases he29_30 : i<1920
                · have h := routePg29 ⟨i-1856,by omega⟩
                  rw [show 1856+(i-1856)=i by omega] at h
                  exact h
                · have h := routePg30 ⟨i-1920,by omega⟩
                  rw [show 1920+(i-1920)=i by omega] at h
                  exact h
        · by_cases he31_36 : i<2304
          · by_cases he31_33 : i<2112
            · by_cases he31_32 : i<2048
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
            · by_cases he33_34 : i<2176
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
          · by_cases he36_39 : i<2496
            · by_cases he36_37 : i<2368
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
    · by_cases he42_63 : i<4032
      · by_cases he42_52 : i<3328
        · by_cases he42_47 : i<3008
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
              · by_cases he50_51 : i<3264
                · have h := routePg50 ⟨i-3200,by omega⟩
                  rw [show 3200+(i-3200)=i by omega] at h
                  exact h
                · have h := routePg51 ⟨i-3264,by omega⟩
                  rw [show 3264+(i-3264)=i by omega] at h
                  exact h
        · by_cases he52_57 : i<3648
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
      · by_cases he63_74 : i<4736
        · by_cases he63_68 : i<4352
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
          · by_cases he68_71 : i<4544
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
        · by_cases he74_79 : i<5056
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
              · by_cases he77_78 : i<4992
                · have h := routePg77 ⟨i-4928,by omega⟩
                  rw [show 4928+(i-4928)=i by omega] at h
                  exact h
                · have h := routePg78 ⟨i-4992,by omega⟩
                  rw [show 4992+(i-4992)=i by omega] at h
                  exact h
          · by_cases he79_82 : i<5248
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
  · by_cases he85_128 : i<8192
    · by_cases he85_106 : i<6784
      · by_cases he85_95 : i<6080
        · by_cases he85_90 : i<5760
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
              · by_cases he88_89 : i<5696
                · have h := routePg88 ⟨i-5632,by omega⟩
                  rw [show 5632+(i-5632)=i by omega] at h
                  exact h
                · have h := routePg89 ⟨i-5696,by omega⟩
                  rw [show 5696+(i-5696)=i by omega] at h
                  exact h
          · by_cases he90_92 : i<5888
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
        · by_cases he95_100 : i<6400
          · by_cases he95_97 : i<6208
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
          · by_cases he100_103 : i<6592
            · by_cases he100_101 : i<6464
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · by_cases he101_102 : i<6528
                · have h := routePg101 ⟨i-6464,by omega⟩
                  rw [show 6464+(i-6464)=i by omega] at h
                  exact h
                · have h := routePg102 ⟨i-6528,by omega⟩
                  rw [show 6528+(i-6528)=i by omega] at h
                  exact h
            · by_cases he103_104 : i<6656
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
      · by_cases he106_117 : i<7488
        · by_cases he106_111 : i<7104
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
              · by_cases he109_110 : i<7040
                · have h := routePg109 ⟨i-6976,by omega⟩
                  rw [show 6976+(i-6976)=i by omega] at h
                  exact h
                · have h := routePg110 ⟨i-7040,by omega⟩
                  rw [show 7040+(i-7040)=i by omega] at h
                  exact h
          · by_cases he111_114 : i<7296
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
        · by_cases he117_122 : i<7808
          · by_cases he117_119 : i<7616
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
          · by_cases he122_125 : i<8000
            · by_cases he122_123 : i<7872
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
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
    · by_cases he128_149 : i<9536
      · by_cases he128_138 : i<8832
        · by_cases he128_133 : i<8512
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
              · by_cases he131_132 : i<8448
                · have h := routePg131 ⟨i-8384,by omega⟩
                  rw [show 8384+(i-8384)=i by omega] at h
                  exact h
                · have h := routePg132 ⟨i-8448,by omega⟩
                  rw [show 8448+(i-8448)=i by omega] at h
                  exact h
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
        · by_cases he138_143 : i<9152
          · by_cases he138_140 : i<8960
            · by_cases he138_139 : i<8896
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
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
      · by_cases he149_160 : i<10240
        · by_cases he149_154 : i<9856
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
              · by_cases he152_153 : i<9792
                · have h := routePg152 ⟨i-9728,by omega⟩
                  rw [show 9728+(i-9728)=i by omega] at h
                  exact h
                · have h := routePg153 ⟨i-9792,by omega⟩
                  rw [show 9792+(i-9792)=i by omega] at h
                  exact h
          · by_cases he154_157 : i<10048
            · by_cases he154_155 : i<9920
              · have h := routePg154 ⟨i-9856,by omega⟩
                rw [show 9856+(i-9856)=i by omega] at h
                exact h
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
        · by_cases he160_165 : i<10560
          · by_cases he160_162 : i<10368
            · by_cases he160_161 : i<10304
              · have h := routePg160 ⟨i-10240,by omega⟩
                rw [show 10240+(i-10240)=i by omega] at h
                exact h
              · have h := routePg161 ⟨i-10304,by omega⟩
                rw [show 10304+(i-10304)=i by omega] at h
                exact h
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
          · by_cases he165_168 : i<10752
            · by_cases he165_166 : i<10624
              · have h := routePg165 ⟨i-10560,by omega⟩
                rw [show 10560+(i-10560)=i by omega] at h
                exact h
              · by_cases he166_167 : i<10688
                · have h := routePg166 ⟨i-10624,by omega⟩
                  rw [show 10624+(i-10624)=i by omega] at h
                  exact h
                · have h := routePg167 ⟨i-10688,by omega⟩
                  rw [show 10688+(i-10688)=i by omega] at h
                  exact h
            · by_cases he168_169 : i<10816
              · have h := routePg168 ⟨i-10752,by omega⟩
                rw [show 10752+(i-10752)=i by omega] at h
                exact h
              · by_cases he169_170 : i<10880
                · have h := routePg169 ⟨i-10816,by omega⟩
                  rw [show 10816+(i-10816)=i by omega] at h
                  exact h
                · have h := routePg170 ⟨i-10880,by omega⟩
                  rw [show 10880+(i-10880)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10927 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10927 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10927 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10927 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10927 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10927 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10927 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10927 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10927 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10927 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10927 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10927 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10927 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10927 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10927 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10927 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10927 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10927 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10927 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10927 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10927 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10927 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10927 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10927 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10927 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10927 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10927 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10927 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<10927 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<10927 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<10927 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<10927 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<10927 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<10927 → wantedMask (newAt (2112+i.val))=get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<10927 → wantedMask (newAt (2176+i.val))=get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<10927 → wantedMask (newAt (2240+i.val))=get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val)<10927 → wantedMask (newAt (2304+i.val))=get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val)<10927 → wantedMask (newAt (2368+i.val))=get4 s23 (2368+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val)<10927 → wantedMask (newAt (2432+i.val))=get4 s23 (2432+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val)<10927 → wantedMask (newAt (2496+i.val))=get4 s23 (2496+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 64, newAt (2560+i.val)<10927 → wantedMask (newAt (2560+i.val))=get4 s23 (2560+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg41 : ∀ i : Fin 37, newAt (2624+i.val)<10927 → wantedMask (newAt (2624+i.val))=get4 s23 (2624+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2661) : newAt i<10927 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_21 : i<1344
  · by_cases he0_10 : i<640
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
  · by_cases he21_31 : i<1984
    · by_cases he21_26 : i<1664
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
          · by_cases he29_30 : i<1920
            · have h := newPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := newPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
    · by_cases he31_36 : i<2304
      · by_cases he31_33 : i<2112
        · by_cases he31_32 : i<2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
        · by_cases he33_34 : i<2176
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases he34_35 : i<2240
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := newPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
      · by_cases he36_39 : i<2496
        · by_cases he36_37 : i<2368
          · have h := newPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases he37_38 : i<2432
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
        · by_cases he39_40 : i<2560
          · have h := newPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases he40_41 : i<2624
            · have h := newPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := newPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
