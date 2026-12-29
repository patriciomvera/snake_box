import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0xf703da2cecb342c88b072cccb2e2c84b192c44b0615f4b202c141da063c5b6063418c16d0b1f2c10149051c109042057b041857a15c4b162c40b032c0842f060c18210b042b05fc14505083d703e00f70f4c3d203d03bd04f428109d01d4074816c05a41670598165050414004fc0d8 else 0x2d40b462d00b382c9cb0c187c6291d4861d18a87532cb05dd17985e41c8c5a61bf8b4f2d14b3f2cdcb312c98b1c2c50b0b13384ca13604cc11bc46d1c784131be832d0cb07410ca03291c60b3e2c94b0a0a1c6db1c2828906541941b78111043c10e0434b2410c8b3c2c8cb130f6c3d9) else (if page < 3 then 0x105c3e00f0033b0a301e0054011229dcae029d8a7b2980a632964abb2bac9ae2608980230c8c22a646ee2304a9329489f6284ca1122e09f722dc9eb26508ab229895a235c8932238b592d58b512d34b4a2d08b2a2c38b552d04b292c3469f1a887941a8c79619dc67819e878819ecb53 else (if page < 4 then 0xae42b70ad82b40acc2b20aa02a60a8c2a10a7829d02ec0ba02b00a8029c0a1027c09e0248091023c08e023408c022c087021408401f007b01e807901dc07501d081920408011fa47e51f8c7dd1f707c41e9879d1e5c78e1e2c7651c046ca1a90652193062b16f05ab16084dc11c4437 else 0x151454414fc53c14ec53914d844f113444b1120447110c441110043f10f83f90fe03f60fc03ee0fb43ec0fac3ea0f8c3e10eb43a60e943a40e8c3930e3838c0e243880e083800dfc3790ddc35e0b942e10b802de0b742dc0b682d00b3c2ce0b342cc0b2c2c70b102c30b082be0af02ba))) else (if page < 8 then (if page < 6 then 0x27007101bc372062010503cc0df026c08101b8b7120207aa1dcc7711a586951a506921a3c66a19a46681998665198c653180c60218005fe17f45fa17e05f717d85ee17ac5d017305cb17285c9171c5c5170c5c116fc5941648591164058f162c5881578555154455015285491520547 else (if page < 7 then 0x10d84331c3843510d07921c343df0f746e30f787850efc7761dbc76d0eb03a21e543a11e247861dd476e1db01df077872107741dc1c1815d053c14e1bf014d1b440ce02f00b81dd00af1c880ae1bf454d14e853514d038d0d543510d40187061016d05ac168042c0fb03e40de03700d9 else 0x174c0161bc40031dec32e073024a06b86b6259c6b91b081cb272c3bb159877d1d282ca1be07d9230018902200730a2c968275428a15d8513004ca152bc89fa2bb4abe2b4cad22b508df22e48941944807201480416e05bb16e85811b9c5801b945731f3c56415885611f685601f307ca)) else (if page < 9 then 0x177850506682481df87400a207d3082875418847430d000580018530013c0050d3834d0d283490d2034701a00670198065003400c002c00a00243e611403fc0ff47ed1fb8802200c7fc1f787d4204881120948201e04b701bccb6a1834b68165cb672d94b64206c8151eec7bc1cf0656 else (if page < 10 then 0x1ab8a572934a2329c097a24ac9dc27787ff1ef47fd277ca4e2a0081713047c027a070c196c5d6118465a102865719b44bc10344ba183c9a324c4a5d28c89a024fca5f29c45d8175031a175c5d510245a31688319167859a16807be20588211a647bf1ff831d0c909c72774a6a2930625 else 0x8bc10103a87610440515142856301440c4254c7f41d08755167461e14a45db11b06b728e08ef06a063f18ec617190004606a463600dc24b09401eb20ac31c029094125f845c118c6b31a0c68c27f897c297097f25009431914644192c94728049ff287894528c4a3019c04bd1b20646)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x17485851dac66117a066b1a5cb6f1d9c3e503080e709507630c3820d19246c00fc44d22a0c68e1ab035f186005214c88710c082fd05d03261c204c4130c120001036e1a70027240c5060ec821b106c4fe14106f62dac3b404f826e23204cf08dc8eb1060565247cb721ec44110c1c4d5 else (if page < 13 then 0x10208ce14900360578057149805b20b07122be095922fc05627a8a9204cc4d11a740c026c090e11e422001d8114099462202f411b24444a2025423d0ffc27906d49c9246025908f0605015019f143c4d4131420820a86850c2033a1b68b6c1fb07d21d984101700716183065514cc596 else 0xbac7f81f086e802680b42ad04a002589351d3c92c24b47c124f86bb1cc07fb28a448b253c452159c62e0c9c47612b8a4600606320bb060b0c9479e1e9c0021f149240d3c7c71f1829112589c1249cac52b18a452b1cac428dcac3273c94d2b209c52ba4ad027884c927842bb162401f)) else (if page < 15 then 0x8a030b00b866f19cc7380ec481f0c3402f26e8a030a485f52a3c6710b202a209f828414c42c10004439010c64a1b0479f1ae85a116284e20a9c2300890225088c4f9125421c097c23a16644de08747b808c462f014c7f32278400209c74409c46471fa880a1dc05140ebc2351fac9d7 else (if page < 16 then 0x8586a508641e72470639152c07d2738956279c9512598a7e27589e6263c990255495723a88e823b48cc231c88c1a4098c2638a0f091891d292c84e2b8c983216883623148d521c8ad10a0c95829409e92be86a10e58a410cd445a01fc760047c164103011317bc035015427a20747ba else 0xfec3ae1de4a74222092e24f40be2078a1f2944a53202c3b313e04f513d04f113c04ef13ac4ea13b46cd2a4466c1a60b692a8425d096011806bc63c071c6a916c84221aa06ad0edc1b41af84240ee01c104c456b04c83cd0f283b604b06bf18f8641091424e066c12214405160814206))) else (if page < 20 then (if page < 18 then 0xc245410288a78103c50b08486a612bca87248892a24eca36119ca0411b8a4713344b31e882f30cc86b106dc4db032415817100cc24840ca032c15b28b87f026f093c276c8a2024c7f129cca882628a0923985432800a201fc87b00ce42e320687b2157c948239498b29207a117eca58 else (if page < 19 then 0x6b04530bf07b72448178079033607fc21024505a811906bd0f187b909b0185119833109b450204dc61923e44b50c289ac1ad469e18581aa067450812b46061af02f6091c5da1770a431ed860805841cf034c13a05809b20c8c32f038867609ac33327447b42424211104856e16107b5 else 0x958032093415f09c003800f04e0082421a07cc218118066e038c4e809a84b810a44e900b01fb06b43d804f023600d04c8090030608ec262051823308d01a513fc2f80bec2fa0be41a6065c910137c22c07f817a14444fa05e44b906781f408e0613119431b0490310093045428bc028)) else (if page < 21 then 0x211c8fb21f08452a9c89a22ec8861c988652224846222ca28210c87621d483e210087821e4ab320dc8f5065899b2a989a8218084426988ae22f088a23f0aac286c1f90cd064804d81f824c82d60f10330149c02d0a3828d0a406f2081004e18c04c000f40331670423098c26801707c8 else (if page < 22 then 0x1d30961213473d2dd4b742dcca080ee48980c6093425080f2251830c25e03fe0bd0620010852117804da008c170107441c04989a9148c7801cb48220eac2522454b6d2be403008a8b660ed40c11c5083a0fe8507261c35607548a111d47f5112486a27808ca1810a3f212c0211c54954 else 0x2dd810318381210400a440408104132c20c18980e91d1401c26ac12d03900e503c087403f894e087c21e215c1e1197c5010898856089c7c3271859821ac72b1cd0a82131c4c613f01ed04e03052204662105458608c8583297832010b87b321bc59b1bc012e07440ef20cc4b40f2c962)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x7800b62c2c0b22c2c28d12149682c2c10a299455f2998b0b1018b0b0bf8a6723b8b0b2c2c4a002d00202c2c9d929a0b0b25b076a17c4b0b0b88b0b00e440702f007e02dc0af07f83d50bfc2e32a245d0276870f29c09cf0b8000112005450fdc01313f09ea0b7848301d848812080ed else 0x2c42f723bc0b32c2c9822c2c3bd0b848b814d405021a02ec2c2c22b0f743682c2c48107181d02c2c4842c2c6560b981e92c2c8c807242062c2c2df1aa8b0b0050b0b2c2cb0b2c2cb0b2c2c4902c2c8ed090c2040d38b0b2c2cb0b2c2c01621a84621580b0b09b88c42c2c3c72c2c76e) else (if page < 3 then 0xb0b0b2c2cb0b2c2cb0b2c2cb0b0c0c80e2014b0b2c2cb0b2c2c5c52c2cb0b2c2cb0b01dcb0b0b3c80b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2c7f72c2cb0b2c2c4af0008b0b0f58b0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2c8f0 else (if page < 4 then 0x2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2c1fa2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2c2162c2cb0b2c2cb0b2c2cb0b2c2cb0b0054b0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2c3172c2cb0b2c2cb0b else 0x2c2cb0b2c2cb0b2c2cb0b24a8b0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2c7a02c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2c79f2c2cb0b2c2cb0b2c2cb0b1eccb0b2c2cb0b2c2cb0b2c2c7c0080895911fcb0b))) else (if page < 8 then (if page < 6 then 0x2c2cb0b2c2cb0b2c2cb0b1f04b0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b1f24b0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2c1072c2cb0b2c2c2142c2cb0b2c2cb0b1cc8b0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b else (if page < 7 then 0x2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b1e48b0b1e207b2 else 0x2c2cb0b2c2cb0b1720b0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b1ba8b0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b22e87872c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b0e20b0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b)) else (if page < 9 then 0x1d78b0b2c2cb0b2c2cb0b2c2c9ec2c2c2d31788b0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b1680b0b2c2cb0b2c2cb0b0b5cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2c2d62c2c2d50b50b0b000c70e279876b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b1db0b0b2c2cb0b2c2cb0b else (if page < 10 then 0x2c2c9322c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2c5fb2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b015cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b else 0x2c2c8e32c2cb0b2c2cb0b2c2c5302c2cb0b2c2cb0b2c2c7102c2c5df2c2cb0b2c2cb0b2c2cb0b2c2c75526a060017fcb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2744b0b2c2cb0b2c2c4792c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2c7a41f28b0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b17ccb0b17642c72c2c5cb0b742d82c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b0c24b0b2c2cb0b2c2cb0b2348b0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2c5342c2cb0b2c2cb0b2c2cb0b else (if page < 13 then 0xf7cb0b2c2cb0b050c05b2c2cb0b2c2cb0b2c28b0b2c2c05a2c2ca340180b0b2c2cb0b255c8b61114b0b2c2cb0b2c2cb0b02a4b0b22e446e2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2c31e2c2cb0b2c2cb0b2c2cb0b2c2c6ad2c2cb0b2c2cb0b else 0x2c2cb0b22c4b0b02380a22c2c97d0228b0b2c2c4412c2c7771e9cb0b2c2c41b23908e62604b0b2c2c9871a88b0b0b18b0b1dbc7a211b09311eb047b27284572c2cb0b2c2cb0b2c2cb0b23e45ee2c2cb0b0c2cb0b1710b0b1108b0b11e8b0b26909c127a48ca2624b0b26202982c2cb0b)) else (if page < 15 then 0x2c2cb0b00cc62c18c06f22c2cb0b0bb403425849a709bc5b628c462e2c2c27f096c261140429d2c2c40f012060919ec7562c2c56815544b51590b0b0804b0b2c2c4cc11841f82c2c2192c2c4b107e4b0b2c2cb0b01607a52c2cb0b1f58b0b2c2cb0b1e78b0b2c2c4e42c2c213258c84b else (if page < 16 then 0x2c2cb0b2c2cb0b25dcb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b0f38b0b1360b0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2c3332c2cb0b2c2cb0b2c2c03a22f0b0b1f30770 else 0x2c2c4f12c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2740b0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b))) else (if page < 20 then (if page < 18 then 0x2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b else (if page < 19 then 0x2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b else 0x2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b)) else (if page < 21 then 0x2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b else (if page < 22 then 0x2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b else 0x2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b2c2cb0b)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x7701c80dc02fc80dc04e0179a84be6a12d9a847e6a1119784b65e12997847e5e11d9784665e111de02f015809e5a11f968447d01680ac01bac05e02b005eb01d80bc057ac05a02b005f602d015802fb01780b40572908fca4223a4072029004f20290128027380bc04e007dc05e027003e701780a404f780a404e007dc05e029013ea02d01480963e11d8f84663e1118e8446d80ec03e01bb601f00d802fb00f806c0176c03e01d00df601f00e806fe01d00d802ec80e4032009e4032017004d701b807c02f5c03e017003ee01f00b801eb807c032017dc03e01900bfc032017003ea01d00c80568804401a0099e02f00f803e7807c02200f9a02d0088036d00e804401b3405a00d005da01d006802e6804401a00bb402200d005f402200d005c9014804401324032011004d2019008802648044012007,0x9b70989095c09460930091a090408ee08d808c208ac089608800852083c082607f907cb079d076f0742071506ff06e906bb068e06600633060505d805ab057e05680552053c052604f804ca049d046f0442041603e803bb038d035f0332030402d702ab027e0250022201f401c60199016b013e011000e300b70089005b002e0000) else (0x5c429f7109adc425f71096dc423f71088ff037813c05ffc0de06b017ff03781ac09fc40de04f017ff03881bc05ffc0e206f027db424fc40da04d016fd03881b405bc40da06b016f103681ac09bc40d2049014f1034819c093610a7d8426b61097d8425b61094d8423f6108ed8423361088ff02f813c03f7c0b604f00fff030817c03f840be04f00ffd030817403b840ba05b00ee102e816c09b840b205700ce102c815c093c40a204f008e1028813c023c40c2051027d102781240234409e04d008e1028813c09b4f097d3c23f4f088e7813c08e00fcf02f813c08f9e05f027812f3c0a204f007eb027812c0176c09e04b005e7831c09e047c7033811c00f8e04f023801f3813c08e007c7024811c00f3b08ffb01e80ec03737097cdc23f3708cf701b809c02fb80cc04e017,0x95f09490933091d090708f108db08ad087f0851082307f507c707b107830755072706f906cb069d06870671065b0645062f0619060305ed05d705a9057b054d051f04f104c3049504670439040b03dd03af038103530325030f02f902e302b402850256022701f901cb019c016d013e011000e100cb009d00870071005b002d0000)) else (if page < 3 then (0x1320199700bca8056440231e00f8d006c480261c00ffe0fb06d82effc1f60eb06dfe83ec1b60bbfd07d83ac177ee0e706b82dfe41ee0e705bfe83e41ea0b5f1074839c193f20f1074839ff41ba0db04efc8364192099d906b8324133ce0cf063821f5c19e0c7043f3835c19e0c7e7064831c08f9e0c9063821f5c19e0c9063dd82dc16a0b3b105782ac14fd60bb05782afac15e0ad055f382dc14e087e705b82bc14f6e0af053821ed415a0a9052ed82ec13a09bd705b825c10f6e09904b821ed413a09904ae48264122089c904c822410f32091044821efe171bf8586fe14fbf84eefe137bf84befe11fbf8446fa161be84befa11fbe8447f81ec0b603bfe07b03580eff81ec0d605bfe07d03d80eff81f40f605bee06702b80dff81dc0ae037fe07703380dff81dc0ce057fe07903b80dee2161,0x9a1098c09770962094d09380923090e08f908ca089b086c083d080e07df07b007810752072306f406c5069606670638060905da05ab057c054d051e04ef04c0049104620433040403d503a603770348031902ea02d402be02a80292027c02660250023a0224020e01f801e201b401860158012a00fc00ce00a00072004400160000) else (if page < 4 then (0xfc04801f0046010f004801c0046010e00480180046010ba04800e8046010b604800d8046010ae04800b80460109c048008c038010fe04c02400fc0180084c02400460180087f02400fc013008480194026010e00480180026010fe07001f80c0005f007001c00c0005fe05d01f8074005fe05b01f806c005b603980d800bfc0ac03f00b000bfc0a803f00a000b500730140017f813807e00e0017c013807000e0016e813803a00e0016d813803600e0016d013803400e0016b013802c00e0016a013802800e0017f813007e00c0016d813003600c0016b013002c00c0017f812007e0080016400e6010002f802400e0010002f002400c0010002db024006c010002ce0240038010002cc0240030010002fd81efdc0efe2071ef037f681b7ac0d7d2069e7033f081877c0bfba05ddb02dec81675c0afa2051c9024df80feec07766033b1018d780beac05752029a7013cf807e7403b3601b,0xabc0a800a440a0809cc09900954091808cf08930857082807ec07b00774073806fc06cd06910655062605ea05ae0572053604fa04be04820446040a03ce03920363032702eb02af027302370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x5d02b807402e011db02b806c02e011f002b00c002c011db02b006c02c011d702b005c02c011f002a00c0028011d702a005c028011f802700e607000e7f038013807e0300073c01c009c0380180039fc0ae04e01f805c01cf005702700e002e00e7002700c002300e5d027007402300e5b027006c02300e57027005c02300e56027005802300e7f02600fc07300c7f038013007e03000638013006002a8063f815c09803f00b8031c0098030008c0317409801d008c0316c09801b008c0315c098017008c03158098016008c031fc09c04c01f80380189c04c008c038018fe07c01f80f0013fe07001f80c0013fc07001f00c0013f007001c00c0013e00328180027c00ba03000e80276806501a004ff815c07e017004eb80ca02e009f002b80c002e009ff02b00fc02c009d60194058013e00560180058013fe05401f8050013e00540180050013fe04e01f8038013fe04801f80e6010f004801cc0e0010fe04801f80ca010fe07002400fc0600087e038012007c0300043e01c009003c0180021e00e004801c00c0010fe05d02400fc03a0087802e812007001d00438017409003000e8021fc0b604801f806c010f005b02400e00360087002d812006001b0043f815c09003f00b8021fc0ac04801f8058010f005602400e002c0087002b01200600160043c015009003800a00216c0a804800d8050010fe04801f8046010,0xff70fbb0f7f0f430f070ecb0e8f0e530e170dce0d850d3c0cf30cb70c7b0c3f0c030bc70b8b0b420b060abd0a810a450a0909cd09910948090c08d008940858081c07ed07b107820746071706db069f0670063405f805bc05800544050804cc0483043a03f103a8035f031602cd0284023b01f201a90160011700ce0085003c0000)))) else (if page < 8 then (if page < 6 then (0x25002e8016400b1804e3005c60079801ec00f180166005e005e046effe07e01f80f8073f007001cc0e0060fe07001f80c0055f007001c00c0055fe05d01f80e603af005d01cc0e003afe07002e80fc06001d78038017407003000eb3817406502700ebf816c07e03980dbc016c07303800dbf81c00b603f018006de00e005b01c00c0036e005b01940c0036e005b01800aa036f007002d00e006001a7f03f015c07e03e00bbf81f00ae03f01e005dfc0ae03f01cc05de00ae03981c005dfc0ae03f019405dfc0e005701f80c002ee005701cc0c002ef007002b80e00600177002b80ca0600177f02e815c07e01d00bbf816c0ae03f00d805dfc0ac03f01cc059fc0e005601f80c002ce005601cc0c002cf007002b00e00600167002b00ca0600167002b00c00550166702b00aa04e0167802e815807001d00b38016c0ac03000d8059fc0ae05601f805c02cfe05401f80e6028fe07002a00fc06001478038015007003000a38015006002a80a33815006502700a38016c0a803000d8051fc0ae05401f805c028fc07001f00c0023e005d0180074023f005b01c006c023e005b018006c023fe05701f805c023f805701e005c023f005701c005c023e0057018005c023,0xe120dff0dee0ddd0dca0db70da40d920d810d6e0d5c0d4c0d340cf80cbc0c800c440c080bcc0b830b3a0afe0ac20a860a3d09f409b8097c093308ea08a10865082907ed07a40768071f06e3069a0651061505cc05900547050b04cf0493044a040103b8037c033302ea02ae0272022901e001a40168012c00f000b40078003c0000) else (if page < 7 then (0x1ec0b601bb604b00dfb02d812ef816c037740b601bf605d02ddd02d812fb815c02f5c08e017ee057023d902b805fb81640af5402bd40ab740ab640abcc0276c027cc0b75c027cc0af6c0afcc0ab6c0ab5c0abb409a00dba04d006ed02e81368813401b3409600dba04d025d2819406a02d013009600ad2049004d902480274816409344092009b2049023d1818c06602b012008e006ca005aa005ca0559a005ca04d92005ca049cc0475808e7011ca023cc027b009dc0275009cb00d802eb00d802e5803401758034017b006802e3809c00f1c02e0079c02e0078e009003ce009003dc012007,0x72d070c06eb06ca06a90688066706460625060405e305c205a1058d057905650551053d05290515050104ed04d904c504b1049d047c045b043a041903f803d70380035f033e031d02fc02db02840270025c024802340220020c01f801e501d201bf01ac019901870175016301420122010100e100c200a100800060003f001f0000) else (0x5f805600b2aa021800c004d3404c0246402a0130090022009002800c004d8a0fe07901f80c805a02b69a028813c0232c03d81ac07803001680325c06e01f00c005e02600747007802000e804c0197e04001fc0e604f01f7b02f81700b7053025afc08003f81e80ec05701f5f810007f039817807d2c03280f006002d0064001c20dc06b831c1413403980f007003500a554011eee36281680adbc0be04fb404800d0021c40a2049fe06f033f3833c17c0b0057821e5806c01e00c005a024005dd004c006000be005de04f007fb02f81700b7059025a000e106f03601a00a0be04f007cd80ec03e01c00dc064026b002000c205e02e014004155001400600275832c157f60ed075fb839c14fd60e7dd06d832fdc1b20d7df06c835f6c1afb20c9044e3829c10f4e089043f3019fb039f7039f5039eb02580afd81ac057bc0d602bee067013f7033811f4819c04fa40ce047ca025ea065e6023d6023ce023e6067ca023d6065ce065,0xb3b0b160ae40abf0a5009f709c5096e091708cd0883083a07e30799074f070506bb06a3067106500621060005df0596053f050d04fc04db04920448042703d0037903470325030302e102cc02aa028802660251022f020d01eb01d701c301af019b017a01590138011700f600d500b400a0008c007800640050003c002800140000))) else (if page < 9 then (0x74108083c80e406d02680b6c008003081700b6050027808220050017808002200e0064b807602f016809801dbb00b4056be051027cf025803fa01c5c0d40668f017807c02000f805801dd00e2e071037813fa01c5c0de04f017ef028813f901a80cc06402d01580a80220097203501980c80540260120044004e406a033019004401200500180096d03901a80cc0640117203201680ac0540260120024004e405a02b015004401200500180097b03901680ac0540095b40e405a02b01500254b03901680ac05400951c0e405a02b01500251b03901680ac05400945c0e405a02b01500254b032015009804800251c0c805402601200092b032015009804800245c0c805402601200094701100480140060024ac044012005001800927011004801400600246c04401200500180091701100480140060025a804e0260038018b5057f04e0072d415fc130018b4c09800c76a39f83c81e007203874107903c00e4070ed474107901cba183c80e5da8e820f003874038b83a80d5d00e2e0e603376907f03e00fc078ed20fc07c01f00f1dac1fc07eed60fc03e6ee36283580adbb0d8ba68190048d34673c400ae0176202fcdf805400a2fc1746e816a6d315ffb483f81f807e03e76b07c01e3811bb41c0060dde0e00306b034d833809d880168034,0xf030eaa0e460def0da50d800d5f0d3e0d0c0cb50c760c370c160ba70b380ac90a7f0a1009a10957090d08c30879082f07e5079b0751070706bd0673062905df0595054b050c04da04a80483043703f803c603a1036f033d030b02cc028d02680243021101f901d401bc0197017f015a0142012a011200d300ae007c005700250000) else (if page < 10 then (0x7e03dbd05d82d6f41637a0bb056fe82f41774209d04cd08264123620a1bd050c081fc0e302071030c081e40e37e0a1bf058df82f6040fe079fe03f00fc081fc0c3e80bf05a82c81499e0cb027812fe80f406be80d405be80d403be80ec06bc80d4033c80dc06be4072037fc06e01ff203900cfe02f00ff101880bef417609da104e8246fc1760b7bf05d82bf8414209de10508247fc17e0b7ff05f82efe80f405b880bc05b880b4023e80ec05bc406202de4052019e406e029e406a029c4052011c405e029c405a029e2031014c081e40c30207d03cc081fc0fbf407a03b8103e8186040fa071c405e011e2031008c0017c0bc05c02c0141720a1bf05cdc82c7b585f81fc07603701840bc02f,0x8630850082e081907f707d507b30791077c076707450723070106ec06d706c206a0067f065d062105f205d105b10591057105510531051004f004cf04af048e046c044a0428040603e403c203a0037e035d033d031d02fd02dc02bc029c027c025c023c021c01fb01d901b70195017401520130011000ef00a50090007b00660000) else (0xb081b80bc057028013c09403e010007c01d1e02f00dc04001f003fc01e007b802000e206e0328142b811c00f6004001840bc0550105800c205e02a8140041c5c1e00eb038008ed3027010e01f00d8013281680ac012005001b701780a004e8268129fc0f003f01c34d01840a204fe8071703f81bc09f3407f02d00fc07301680a78b83f81f807c037813c05f38056026808ae007f038813c09a02db002000c205e02e014003bdac2fc0fe07c01cc09e03e8003c41dc0e806802bef01600ad055029011910027813405e0200088033b51cfc2e00f207802000e406e0340140061d042e010107901f80dc06702800c3b585f81fc076037018409e02fe8217007903c010007203701a00a0030afc09000800122005002780bc0400110065c00fe071032813c06155025c11e037017806002f010007c01c0049701fc0dc030017809801d2e03f81b806002f015003a20050016807402200eed60fe07c0206e007f03e81c409e02d008cd007603701a8017b819e0be05782a8123720b704cfa02d00efd01e80760407be80e604073620ad054dc82a4133f20b905bfc82e4133620a9048d882b4123e80c79018c080c7c4162091f105882a6c415e0a9b105782b6c415e091bf05b82bfc41620affc076037fc07601f8101ffe031,0xebc0e310de70dc80d7e0d5d0d130cc90c8a0c3e0bf60bad0b7e0b4c0b0d0ab60a5d0a2e09e4098d093408ea08a1084a07bd074a06e40664063205db0591050404ad0456040c03da0383034602fd02db02bb029a02850272025d023b021901f701d501b30191017e016b01560134011200f000ce00ac008a00680048002800130000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0xba20ac0165602a0058028d8869b02a5d02d8074036b405700d005d88416c036c420ba01d6ee358eb106b01580a95fc13809800e00636200177017806e030017808003e00e003c001c40dc06b02f014009e04601800ac01db10d34071028ff03d01c40dc05b028013c09804a00f80471084781740b601f008003e01d00c803ae882b0150071018f6b0bf03f810007a037017807d74015c0980170062fc08003f81e80dc04f00fc001fe0fa073831c17d7406602d015809c04c02400eaf808003e81cc0d803c8e017007802000e804fb485f81fc0fc04001f00f406102780befc04001fc0f2056028012004f018008803a004ba05a70117302b81500a70435f807f03c81620af0278074023fc0f2058813c05a01d008e782b809e03001780b404001f00e8038017880176031008d1027812ec009103881840ac050027813403f6004001840ae050023807eb812007f030813c07c03001780980400110070023201840a8051027808802400a00300123c05e01f008003e013bf02000fe06e02d813c0775f8220090038813c0600200070030009920c705f824411d6003e81840b60500278083771a6c02774023c09e02f00ec04401d0074780bc04f017808003e01a8f83f810007f03701840ae05001f0082c007d03081780a004d0106102881276219cf771b140274e037017809e04a02480380134e03701a40bc04f025012401da00bf0488238111bb8d8a05f027807ff80fe07103081780ae05002780f803e00edc05d828013a09a0464e807c03b0118074035c0c1e40238003c41d60d005f02bc11dd00e07b141fc0e003f0182c0080030815c0a004f00cc4009e049014807c0237c0ae01f,0x132c130712d812b3128412551230120b11f311c11182116a10fb1071103f0fb60f360ef70e910e520dfb0db10d4e0d040cba0c3a0ba00b7b0b3f0ad90a8309f909c709a6093508de083a07be0774071d069d0661060a05e5057f052804aa04530432041a03f50391032d02f102b2022801df019501700119010100c2006b00210000) else (if page < 13 then (0x7b83c81cc0d606502a80f2071030814006002900cec02e014009904b02233812202c01157e07f02000fe07a037017806002f010007c01c004bf25a82aa83f81e40f0070035819c0c805d02b8138050027802bc819c0ac04301a80b404e02400b0044004f106700b0045bb819c06a0270130044004ed60fe07e020777035819c04e02676a38183cad0130095ee06382f81600af043eed0b003c81cc0e003901a80cc06402f01400980480110080009680a8052ff83c81e20e106b032018f2801a80b40520260045f80fe07d03d01b809e01fbf01fc0f407102f013c0775c005f206782dc14009ff206f02dc14009f0475d0079033c1760a0011007b771b142e20fe04001fc0dc05e01f00bc04001f00747817409e04801780b602000800162002f010004401c00c0045841e008003881b80ce05001f00bc01ddac2fc0fe03981c409e02fbf03c81be0db04f81cc0dc005afc110048013c0600200090030011fe0f2063828013e08ef2070834019e0b1050027c0c001e8e01f40b802000e8016e20e004001b80c205b028013c08c0200076b10b001c40c2054027807c03a019ae027808803e012007c700aa02000e806801900070835c1a00c70507702f81600af053023afc84b815c06e01d80b401d0007103701840ae04f02680b404000ebf20ee05f02a814c08e0175540a7047813c06e02f015c0a004f01f008003e004afc11007802a012007102780c00400120070032c007103081780b005001058010006102e016c0a001fb001c40c205b026807e3c05e017808003e0160077803741b609d040dc00e206e034014007300071037014009e04d016807c023d042e00f203901c40dc06803080477719cc19005a027811f761a6fa083c81d80cf05f81c80e1b100cbac40b405602a6c40b001c40c205e0260066e883b817608e01700b35c0b404e026df905700bafc82d00696a4045744150028,0x15a314ff14b6148713e0131212881259120011ce118f116a114810ff1031100f0fb90f6f0f180ec10eac0e700e270dce0d270cb60c5f0be10b880b240ab10a6809f809ae092308b00867081d07d3078a073106b4065b05b4051a04c3046c042203cb038f034502d50262021601fe01a5018d015b010200b600870062003d00250000) else (0x8003c81e20ee06782c01400910084001f20f107703ac19e0b003876b08003c81b60cf05f02040c3dac2000f2076037018e0bb03e011ee804001e40f1068031c17c0bc05d82c015809c04801c0074030016808000bc0c1e40d606701a809c005e10688327c81c20cf050027c13a06000f79038419e09c030008403c005cf0580274123d08e0607f037819009f9e0a904c82473c160099048f6b38183c819e0b00408187c819e0be0578280123d08e0617e07f02000fe06e03681a40c805e01f75838019c066030013b8183c81e00708003c81e20cf056f9033c17c0ae04e823805c01e8003c81c20dc0678246e802700395f8047b142c20fe07903c010007103201780b4056028013c07c030c40101079033c062011ba00f206782f814009a047008803de40db06782f814009f04e807a000f207883a019e0b0afc12e08f01b806002f010007c01c00a00480136285c01fc0f207801b00c805a02b014009e0308003c81e20cf0648280122010bf20f206782f815a02eba20f206782f8160031008f030bf03f81f00f203f81e80e406a032017b7683c81a20cf03901c00c8060f206381c80cc06402a012008e022009002800c004e8470303501980c99e091047d7e2aa804ba11c0c1d406a03274238183980cc064afc0900090042000f2070837019e0a0038018009e01ef206f833c13f9e0af047f903841be0cfff079037c19f0007883b81d00cf0587903c41de0cff1068833fc81de0cf057f0834419ffe0e106e033c141a20cf048ff83c81de0cff2070837c13fe40ea0737903681adfe0fd079033c143dac2e0160078028410007b03b81c40dc06102f014009e01fff07903c419e0a1f206782f814009101700a00217441e40cf05f023805c028e606d83381380860270088014004,0x145013df137b131512a211ad1154113210cf106c103d0ff10fc20f930f3a0ef10e570e0e0ddc0d9f0d3c0cf20ccd0cb50bf40ba80b350ad20a8809ee095408f008a4084b07be075806b406750653062e05ef05b0057e050004d104af04800451040703d803b6038703650329030702d802a90287026502290168012c00c900700000))) else (if page < 15 then (0x37604780bc04f01f00ec06e02000f803b771b141fc07f037018409e03e01d807c0237e0aa811007903c419e0bf04801400400110070013a01c5c2fc0fe04001fc0bc04f01f00ec06fc5cce617e07f03f01e40bf03f81f0076037fc07901f009dbb8b4e013e060fc03e6c509783c817e04f024807c023698aa812f079033817e06e02f013c06002f00f806002400e0027903c419e0bf04ff903c419e0bf054dd007903c419e0bf0090043c81e00ae03f81c80e006f02780bbf41e40e106f033c17fc08dda6730bf03c817e09f03f81b80c804f01d80ded382b812002e00879033c17e0a004f8240026010c420f2067828013e04f01800bc05a02200d003f1084601e40cf05f028013e09002780bc04400fb4e0f206782f814009f04c808b1097441e40cf058028013e09103700bc054010d0054828012208e046dd0079033c17c02200f00737784001fa0f2067818004401e0080012e883c819e0be03880c73985f81f00f2078039810007f038017807d7e42fc0fc07c03c81dc0cf05f02c013c08003f81ec0dc06a02f74233985f810007f03c81b80d405e02d00fae883c819e0be01880a6e883c819e0be01700a3b59b141e407f03e81c40cc064030813c07c02d0105a605080600213c08003f81b80bc05d02d813c07c02000f803b5883f81e40e004f01fc0e206403081780a004f01f00c004001f0076730b803f81e40e004f01fc0e206102f014009e03e018008003e00ed8a16107f03c810007f03881900bc056028013c07c030010007c01d9cc1fc0f207002000e607103681a40c806102f01580a004f01f00c00415501fc0f207703801a00cf065031814209e04701fc0c205e028013c03d9ccaa817007f03c81c00ae05081fc0e206102f014009e03e01800bc05201e00774238185c01fc0ae03f81c40da06603201780a004f01f00c005e00ece655407f03c81c00ae03f81c40c205e028013c07c03001780b405202000767307f02000fe07303881b80bc05001800b4053c0c1e408003f81c80e206e02800f807803801800b40540290106ee2aa03f81e40e006782b814209e03f81c00c205e028013c07c01e00755406f833c142060ddc6c508f02780f607702f00f804001f007742381847c1fc07f03881900bc05002780f8061d00e2e5540a704b813c05e028013c06002f015808003e004fe079033c1520a103f01c3b816e0af050823810fbb82c00e004e02000c205e028008804001d00cf6907e03e010207fd34071028813f4d83f81e40ee070034019e0a104f02380e006e030017809e00ee005702b0150060018f41079034019e0a103e01c80e1bb8d36073e060fe07e03c81dc0cf05081c00dc06c03081780abc0c1fc0fc07902000dc06c03301840bc05501050804fa11b142fc12e07f03c80dc06403081680ac04f01f00c005e01f00776a39f83f41e40cf05801c80e1fa0f207083781a00a0,0x20b620361fa91f021e751de81db91d941d6f1d091c3b1bff1bc31b6a1afa1ab11a0a19cb196818ce183417ce173416eb1692161215c61539146b13de13921346129f126d11d610fb10200f450e5d0d750c730b980aa30a09093b08530814078706ed062c05d6058d04f304b4048203b4036b030502e00239019f018a00af00490000) else (if page < 16 then (0x8f017807c02000f806801d7c04001f40f405501e4780bc03b00f807401d1002800a40320110077903b817c0af054823ae007103701940a00309701b807c030017808e200f005400800220058003841bc0dc0678283d01780b805a8290129e80bc05c02d41640a4d805c028013209604a5f02e016e0b2053025a000fd07d03b01b80bc8003841bc0dc0680283b01780b005682a8149f40be05e02ec16409afa06f03701b60ca04d5e02e016a0b20520253d01780b805a82c8129b80bc050027412808cbc05002741340940466e02f014009d04d0232e014009904b0250111a00b0050024411c088c6053025811c088043de80f807b03501680757c0bc05d82c815409afa05f02f01760aa04d7d03b81d80eb06502aa5c06e01780a804c00eee05f02c015e0aa0474001e20ee07603401619c0ae04f024011e086ff07d03d81dc0de8003841ae0cf04ceb02781300970436402a013008904368024411c08c0446402a0130090044f302d81500a70437f03e01ee0e606b554027807c01f3809804adb02d0167580a8052fe03e01ebdac2fc0fc03f81b80bc03b9d01fc0fa03b009fc83c41dc0cf06482c2c008003081780b0050008cb00e204d01800b405401d880140022005b801c40dc0650308142400aa02d010007402200e0045601fc0d804f01e00c005e02d0070030017fc0d604001fc0dc05e02c015c09e04601b8066e802700fa05b028007c02200e0058022e883b811c07d01e80bba01c5caa814e09702b813c05e028013c07c030017808003e00e00274037719ccaa817f04f02000dc06102f013c05e01f0027e02b80f804f00f804801ff80f205f82bc0f9c08dda0f206e033c17e060,0x133812e11297124d120311ba1170112610dc1092104910000fb70f6e0f240eda0e910e480dff0db60d6d0d240cdb0c920c490c000bb70b6d0b240adb0a920a4809ff09b5096c093008f308b7087b083f080307c7078b07590737071506f306d10678063b05f2059b0544051404ca046703dd034602c6027a019f00eb009500590000) else (0x2e803f813007e00c69b07f03c80fc013e003281800b40568003fc1dc0d705df3035819c0c804378833c132091cf0568280123f807c002fe03380f9760af056dd02d0167740b6059eb1039eb1009dfc10003e01e00e0060020b8820007c03c01c00c00416104000f807803801800826a08001f00f00700300104bc10003e01e00e006002096820007c03c01c00c00411904000f807803801800822208001f00f007003001047c10003e01e00e0060020ce02367031b3902d806d9c817403ace4621db067832c1912e033811c07c030017803a5c06e03580f805e02d00744009e03001000440180088e00f004001d00d00500197003881b80d806802800c25806c01e00c005a02a0065f010007d03d01b00b803c9d01e807c03c01d80c80553a03d00f8076032015006af808003e81d00d805c01e5f010007d03d01d00d803c8e017007802000e80680291c02e00f004001d00d0032fc08003f81d80dc05e01f4e80f403e01e00ec05401a9a00f007003501900900292c01e00c005a02a01200325003801800a404c0240044b00d803c01800b40540249401a006002901300900113603b00f8070037013005a6c07601f00dc06402600b4600b0038010006402c0148c016007002000c80580117e04001fc0f406e02f00fae008003881b80d00500185c010007103701b00a00309700f806002f015009801d2e03700f806002f015003a20050018008002200e0064400a0030010004401c008b002000c205e02c01400416004001840bc05c02c00823c03e010007c0340160074780bc02000f806802c00e,0x121a11db119c1160112310e710b8108910671045102310010fdf0fc70faf0f580f010eaa0e530dfc0da50d4e0cf70ca00c8b0c760c510c2c0c140be50b8e0b370ae00a890a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)))) else (if page < 20 then (if page < 18 then (0x88013c09a02d00f80465806c01e00c005a0239601b00780300168016000fd07603ac1b80bbb002000c205e0248066c0079030815c0a00208f015c07c01f00c803af808003e81940b803cf206782f813e09d00f4001fe0f606f033c17de40f106f032818c08ef206782f813e096048f9033c17c0b004f8246000f1076034019e0afb001fc0c204f0268076000f2078833c1920a9be02000fa07302e0076000f107703b019e0b0d8a0fe032017c09e01ff206782ec14009f00f5f80fe07a03b01b80bd1e03f813c03e01a008dc00fe071036013c0237e03f81d80dc05e01ec700b803b00f80740197e03f81d80dc06100fc580ac03600c005c00d1a02d00e803801b0055b00f806d03501300592603300d805c0270037703781a00ca063023a4c06601700a004e00693019806c028013801a5406a01d00b005600af206782ec1600afdda0f807801e00e1e40f1065031813ffe0f2063827c123e40f106782a4143a00a9050024410f7807601f00e80179f83e01e00780384001fe0fb06782ee000ff07d033c17de40cf058827c135f20f1077033c153c20cf05802441192c03e81c405a023f206782f815e0a9f206782f815e0ade7e0fc07801f00e1d041f80e003e0182e00710328184023d041e009003800439f83f81f807e03e74107f03800fc060e846ed0700180047dc0de06503181239e0b0050024411901079033c13e09afd07903c419e0b0bf01fc0e606e02f5a707002b80c002efd07c83b01b80b5,0x10f810ae1064101a0fd00f860f3c0ef20ea80e5f0e150dcc0d830d3a0cf00ca60c5c0c120bc80b7c0b330ae90a9f0a550a0b09c10977092d08e30899084f080607bc0772072806ec06ad0671063505f905bd05820543050604c9048d0451041503d8039c0360032102e202a50266022701e801a9016d013100f400b8007b003c0000) else (if page < 19 then (0xaa8110028013c06002000880323c05e02d813c05e02000f8076000fe079028009e02d00e8046000fd07903841bc0d00500183c81e20d6067032015e09f0474b80fe04f01800bc05a00e005d54088014006001d00c804401d6003e81840bc05b0280047881b80c205e024804401d7806e032013007c03200ef207883b819e0af050823ae008003c81c40dc050014e2007d02ec16e09a01e8076fc07f03b01c40dc05e01f47809e03e010007c034016ff07903841ae0cf05881829c07b037016c0a00460074b00d803c01800b403600bb002000c205b027812403b7004001c40dc06c02780469c07b03581780a004600758010006102b81400920209402a00d003501680a40117e04001fc0f406102780be000f2070835c19e091046d800e206102e013c04001fe2061027813405e01f008c001fa0f107583701b609dbf01fc0f407102f013c07d7e04001fc0dc05e02d80eefc08003f81e80bc04f017d54088014005e020008803220071028008002200e0065800e206102e016c09e020f206782f814009f04d007bc41d60d0057829811c02ebf02000fe079033817807d1e03f816c09e01f00e8047d00ec06402f016809801d7003f81c40a004f02680b6e007f03881b80a004d016c001fa0f2078834019e0b0fd07903841bc0d00500183c81e20cf057828013e02e8f812805401a00700300176103601700a004d02500325e046013005801c008003d840d0058028012408c00888812805401a00700300170007903841b80d0050027ee007f03881a009e030008d8010006102f017009e011880140052020008803800f7e04001fc0dc05702780de9c06e02f01400940460075800f206102b81400230007c83c81c20cf05079038419e0b104c8183c81c20be04f825811d1e02f00dc03e0190075800e206102b813c0333402a80f007003501267832414009101600a2000f2070833c132060,0x159c153614d2146e140a13a7134312dd1286123111dc1186112f10d6107f10280fd20f7b0f240ecd0e760e1f0dc80d710d1a0cc30c6c0c170bc00b690b120abb0a620a0b09b4095e090808b1085a080507ae0757070006aa065405fd05a6054f04f804a1044a03f3039c034502ee0297024d020301ba0171012700dd0093004a0000) else (0xfe04001fc0f405e02780f807602f016803aaa05380dc057028013c03e01b00b80380095c08003881b80d805001f00c005e02a0075701b809403e01800bc05401a0070030017bb8d8a14e03f81ec0ee067028013c01d5f82fe06e02f00c005e02000f8038009bb8d8a55408f017806e02000f80380090007903881b80d803e01e00c00520208002f00f8078038018008003e01600757e2aa044012004f02480c004001d0075fc0dc05e0278128092030010004401d7407a02f00f807803b019007c03a00e8003f81f40e206e03581700a003000eeec0bf02000fe06e02f013c07c03b01bc7c09e03e01800bc054020008803800f0006102f01600a003e01e00e0060020e847030a701c40bc04f026812808c00eae04001fc0ec06e02780c005e02600fc001fc0f406e02f01700b604a01f006a000fe07a037017807c03c01c00c004155022009002800b40520200088038009c008003081780a004902380c002200ee004001840bc050024811c0600110067f02000fe06e030815c0a003e010005f4d058010006102f013c02200d004c7c10007f035813c06002f00f803aaa04780ae02f010007c03a00e0027f03d01b80c205e02e014009e01fb882000dc06102b813c09a0200074001c40dc050027812405201f008c001b807603801800bc05a02000758410007f037019c0bc030017803b881b80c205e0280124060020004d841fc08003f81b80b602000f803ae20fe04001fc0dc05b010007c01dfc07f038816c09e02000f80440197104001fc0dc06102b814007c0208003f81e40a0030013c05a01d008c001fc0f205001fc09e02d00e8046000fe07901fc0e404f01680740230007901fc0e406402780b403a0118003881b8092030014808002200c8001f00f005202000c804401c00cf207083741b20cf05f028013e08e8003700f006e03001780a80520208003f81b80b603b010007c01dc40dc06102d813c0920110075380e206b02f014008c00e005dc40fe07603701840b60500107103701840bc04902380c00412e05701b807603001780380173a05d01f40b603e01d80a803fc40c205e02e013c02200e0067f038818409e049010004401d1104001840ae05001f007c01d7e03f81e40ec05e02780f805f0007f03e81cc0bc05c01f00773c0e206102e013c09a02d008c4012007103080c002200e0045c410007f037016c09e01f008ff03d01c40dc05e017809801d60038818409e04d010007c03be40e706f034019e0be05802beaa04400e204f0100044018004,0x1ca41c1a1b8d1b031a7919f9197918f9187c17ff177f17011684160715871509148c140c138f1312129512151198111b109e102b0fba0f470ed80e670df70d870d160ca70c360bc50b550ae40a730a020991092008b0084007d0076006fd069b063705d30571050d04a9044703e50381031d02ba025701f3018f012d00c900660000))) else (if page < 21 then (0x32c11a086cb06402372c156086ab046821bb41960c8c9056024011a087ea05702b0156087db065832010d9004dab04d821b6c19e0cb0436402b411a086eb06d832c10dfa0ed06402b6b413a08d0435d82b4156086af05682ac10d3a091046821b2012208d0435d82bc156086eb05782ac10dfa0f107683232815409a047023010dd80dc068032819008c86005fe03741b40c904e6e832c191fa0dd0640276ec13a09b04364027411a086dd06d832013bb409e04e026c10fd40ba05602ac10fd60cf065821b4419008de106e836c191f80ed07503241592e03f813c05e02a008803ac007f03081780b0050008d602a00e2031ba212805a02b00520260044b80fe06e017809802200ecf0568274123e20e1067824409e0108f81d80bc0570278124032016b002000fe06102e013c0235fc15009801c808b4d15f8aa811002800b40400110070012aa827012001c0090042aa82601200180090042d415541200120086b03398320091b102e014e08c02600e206e02f013c09804a02480800320160075f810007f03c81b80c805e02d015009e04c02400f8024004e847030bf05c00fe07103201780a004f01f00c3771b142fc0fe04001fc0dc06102e816407c01faa812f03701780ae05002780f804001f0070012d3155023c09c02f00f804001f00c8038009c0c2e00f207802000e406e032014005a029ba04001fc0f406e02f00f807803b015006ba11c0c25c07f03d81dc0dc06401800bc01d7104001fc0dc06b02f014009e04601f003afc03f81e40cf05f02bc14009f0278088009bb41f80f2068033c16008103f81c80e0064,0x126a12481226120411e211c0118411481119110410e210b31084105510260ff70fc80f990f6a0f3b0f0c0edd0eae0e650e1c0e070dcb0da90d7a0d4b0d1c0ced0cb10c750c460c240bf50bb90b620b0b0adc0a830a2c09fd09b4095008f908ba083a07ee07a207630731066305a4050a047003d6034902bc023201a5011a008d0000) else (if page < 22 then (0x36283c01c006f032018009f0007883b41d20bf058028013a09a04c825a000f106782f815e08e04367813bb473ee2d00078838419e0a99a01d006a0320120052d415809d04c823010f2803280dc052026008e782bc13a091cf05782b41232803280a404c011003c001c20cf06402c01238801ae0cf05d81c80c8050027812407e01f008ee02d413a09a04cdd02d40260031780b604f017808c03e01d008ff03c00de04f017df82aa04b819e0ae05002440dc03e0178038009cfc1fc0fd05801f80e4070016008be81e80e206e02e014005bbb00be01fafc090037014007c02f010006c01c00b00255404381b809403e01780b4034011007002e3c0ce02700f804001f00d4ec10007f02f016c09e03e01d808003e01abc03700f806402800e0046e833813b7e01ae0ce0550218058022d620ce06481980add081b40ce033016809db141fc0e004081f6680bd04e8194027fc0e607102780bc05400eee05782a814c08eed474134df9dd009704780dc05e01f00c005e02000f804801c0048f016c09e03b010007c01dc0cb53bb0027a6800bac0ce60c90266e02ec14009d046021b8197401e40ec06f033c1900bf05481f80f807800c73f36285801e40f006e832013a070028013c041da0c805f8274135e40cf06482f809801e00e004eaa021c05a011006f9036819e09f04e024410f7401e40db06782f8140086011007a000f207883b81900c705802440e1e40c806382c015a0a004e82681180860238073e817c0bb055027410df20f2078833c1900a1cf0640274122088c400f206782f815a08e04300ba000f1075833c1900b0ee05f02bc15a08e0435540438028009a6819204cc80588274134094,0x134612ed1262120b11f611eb11e011d51198114e110510bb108c105d10130fc90f2f0ef30ec10e5f0e230d890d160cc10c9c0c0f0b820b2b0aa00a4b0a2909d009910945090608c9087408380813080b0764070d06f506dd06c50693064a05a3050904cd046a042b03d5036202f1025a021101c8018c012600dc00930061003c0000) else (0x23e10007f034019e0c905702b0140091047023411206e030017807c02f011008003e00e005001e000fe06782400c005e010007c00fc00cf05f82400c0031017c401e00e0030013c06002000880380111e05f827013005e017808003e0078003c41ba0d906782c2000fe06781bc0c005e010007c00f0006782f80c002000f801efc0fe07e03c00e006e033017809e01fb5010007f03c419e09e04881b80c005e00c003bf819e091037818005fd00ddc6c50a704b80fe07b03b81b80bc05002780bc01c007ce60fe07801f80a204faa817e0b8053825c0fe078033c12005e028011806002f011008003e010007002800900070833c13b1802a808003201600447c1c00ba05602a00de06002780f805e020008803800f1f037014007c02f010004401c007ba006e02f014005e02000f804400f00078833c1520868000b804001f003c001c20d806782463e0fe07802b80fe070030813c07c02e010007c01dfc0f005701fc0e006102b013c07c02e010007c01d0007f833c17c0910434001fc0f106782b813c091030017805c0100076782f81600af04300e806d74423e100078833c17e0af03080f80419cc23e0fe07801fc0c205702780f806002000f803b7819e0be05b02bc122086ce617007f01fc0e206102780f806002000f803bf81e0081030c001c20db067832815e0a0e066b033985c01e007f039013c06002d014c001c20cf05f02bc13a086fe06701f80cc056027673067019809d0007f839c1bc0c705f4001fc0ce04e826810c06002f813803fc00ce03f81800be04e00fc4410007103701840bc05002680c0041fc0ba04001f80e206102780e805a02000f804401d8802500ee05f02f01760b7057827411c08601680a4011fc0e004001f80e206002780b405201f008e782f816e0b0057821a000ff06782f8074036ddc6730b002000c205e02e81640339e0be05780b0051bb8c4211e05d015809e02000f803afc03b81600af04e826811c08601600a2000ff06782f816fc0c23e0fe078033c16006102f00f8060011ddc6c50b004001e00cf05b81840ac050010007c03700078838419e0af04301838419e0be057828410ddac2e0100070833c140071030014005a029d606730260123b584602000e106f033c14002000c8058011bb8ce614e037014009e048023007c01c00d8f033c0a003e018009804001f00c804400f700b60500278132094044021b6217402380b504c82540ac04801d808804001f9b00f807603701a809802d0005f02e016a0a004e8268132096,0x1caa1b761b051aaf1a3119c01976190518ae18301796174d168c16401531150114b714051394132112e412a7126a11c5112110d7103f0fe90f690ec20e6c0dd20da30d4c0cbf0c680c1f0bed0ba30b250acf0a5109ad08f9086f082607dc0769072d06ba063a05fd057004c904720429039c036a02dd025001c5016200c800710000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1472 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<2934 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x800000014000000000018200000050010002620000004001400000004000800580004480
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<2935 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<2935 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<2935 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<2935 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<2935 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<2935 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<2935 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<2935 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<2935 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<2935 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<2935 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<2935 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<2935 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<2935 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<2935 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<2935 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<2935 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<2935 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<2935 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<2935 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<2935 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<2935 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<2935 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1472) : refAt i<2935 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_11 : i<704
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
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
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
      · by_cases he8_9 : i<576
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
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
      · by_cases he11_12 : i<768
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
    · by_cases he17_20 : i<1280
      · by_cases he17_18 : i<1152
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
      · by_cases he20_21 : i<1344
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<2935, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1472) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<2935, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1472
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x858175802160af60085857c802160002008585ab802160182008583108021606020085826280216060e008580b8802160afa008582d3802160302008580358021607e2008580348021600da008582a480216081a008582e58021608220085820a802161092008582cf802160c060085800f802160872008580918021601f60085806a8021600e2008580138021602fa008580c6802160a66008580428081e0112020785a08081e0142020781748081e07ba0207858b8081e06fe020784a882d9a01430ab30050c19ac014306dd0050c2d0c084500898559802260db6008985ac802260c0200898517802260296008983f3802260792008981dc81722010b0ab30042c0bd4010b06030042c2d5c010b0af90042c0004010b00c10042c15ec010b06210042c007c010b04390042c14cc010b040d0042c172c010b04110042c1054010b05a70042c0604010b00270042c05f4010b05f30042c2c7c010b07fb0042c0ba4010b043b0042c19ac010b04f50042c2c04010b054d0042c21ac010b01b301e4401b6016608088035c2bcc00d70ab30035c2be400d704690035c03cc00d7046b0035c2b6400d704230035c10c400d706db0035c2d6400d70ab50035c0e9400d703a70035c089c00d702d50035c0ac400d7029d0035c106400d709330035c202400d7084b0035c01a400d700750035c203c00d705630035c062c00d704fd0035c052c0f910001857c8000616ae0001826280006031a000182bd8000605ea000181798000605d6000185b88000609ce000181038000607b60001823a80006014200018568800060b02000180638000600d60001820280006080e000182ca800060b12000182cf8000611220001842480006096a0001825980006082a00018425800060822000182e580006081a00018359800060002006d8037801b616ba006d856b81522000302f50000c167c000308490000c1054000304110000c172c0003040d0000c2134000300250000c012c000304e70000c1394000304850000c2be4000304c50000c180c0003057b0000c0bac000301710000c0614000309630000c00c4000306d50000c1bb400030b7b0000c1524000303f10000c2c240003006d0000c0224000309230000c2b7400030b030000c05cc000300010042c1004010b0b050583401ae1566006b857c801ae040e006b823a801ae07b6006b80d1801ae16e2006b8273801ae09ca006b8271801ae090a006b85ab801ae098a006b82bd801ae0d32006b8480801ae16c6006b8487801ae0fde006b8495801ae078e006b83d4801ae0f46006b80ce801ae16ea006b8149801ae096a006b8259801ae10d2006b83ec801ae0b2e006b8042801ae00d602a1801f80a8616ba06c68035c2be400d702a1003540216091a00858261802160d8e0085804282c3200d70af90035c11d400d703db0035c131400d7057b0035c0fc400d700690035c01ac092f049703634165e0d32059782728165e0d6a059785718165e075a05968363c0bd40d8f06030363c0bac0d8f05490363c0f640d8f04390363c10ec0d8f001d0363c007c0d8f04cf040c4125e15f20497817a8125e0c06049782bd8125e1012049785848125e06020497856e8125e087a049784b18125e0822049780188125e0be604148150c13140543004b0150c0c1c054305f50150c17e4054309630150c1054054300310150c10440da90293857b80a4e15660293806380a4e07b60293826280a4e05ea0293830180a4e0af60293817580a4e05e20293821180a4e084e0293820580a4e0ad20293833580a4e09d20293826180a4e05d2029382ca80a4e0b3e0293842480a4e082a0293820880a4e0b960293856e80a4e0daa0293820680a4e003e0293826380a4e0a5e0293842980a4e10ae0293842d80a4e0d8e08168103c2acc040f0b710103c139c040f0af90103c2d5c040f04c50103c15ec040f0b730103c1a4c040f04b50103c12cc040f04970103c1014040f06970103c081c052702930150c0a8411bf04af046fc130c11bf0b7b046fc21cc055502a1857c80a86080a02a1834b80a8600de02a1801e80a86098a02a182bd80a860bd202a181f880a86101a02a182fc80a86060602a1802b80a8616f202a181508237e10e6020e8149c2acc0527057b0149c2d5c052704c50149c2dc405270b730149c1a4c052704b50149c12cc052704970149c2be4052704050149c1a5c052702070149c01bc0527018d0149c1b6c052707690149c1c44052705e90149c0fc40527004701494081e15e6020785598081e15f2020780768081e08d6020781038237e05ca04328103c2acc040f006f0103c139c040f04e50103c2be4040f06db0103c1da4040f0b5f0103c1bfc040f020f0103c0854040f0207046fc012c08f1069782bd81a5e0c42069782be81a5e004e0697842681a5e0bf2069782cf81a5e155e03dc824bc2acc092f0b71024bc2dcc092f04b3024bc12d4092f0869024bc1a8c092f04e7024bc1394092f04e3024bc1214092f0af9024bc2d5c092f0699024bc2404092f0b63024bc1a5c092f090f024bc24ac092f03c7024bc1ea4092f0b77024bc0684092f07a3024bc2dd4092f003f024bc01bc092f0087024bc0464092f07d9024bc125c11bf08df05bec123416fb049f05bec12bc16fb04c305bec2c3416fb0903057142c36098a0b0d810882c3607b20b0d810b82c3600960b0d801282c0a11bf0af3046fc2d5c11bf04c5046fc0bd411bf0603046fc15ec11bf05e9046fc0fc411bf080d046fc17d411bf084d046fc17e411bf0303046fc013411bf0307046fc105411bf0419046fc017411bf0411046fc11c411bf0add046fc2c341569049785798125e15ea049785598125e01da049782358125e115a0497844d8125e08660497824b8237e11be027085b9c2dc416e704e705b9c139416e70b5705b9c131416e7018d05b9c15ec16e702f505b9c05c416e702f105b9c2dcc16fb0b7d05bfc1ad416ff069505bfc1b9c16ff06ed05bfc222c16ff087305bfc1f3c16ff0b7705bfc2dfc14b5) (ReplayFast.packedGroup 3 0x25d832f809760802025d8580809760daa025d84be809760b52025d8425809760b3e025d80508097605d203dc8103c2124040f0b1f0103c028405d1008985598022602f20089834f802260a2a0089843a802260dfe008983768022615ba0089824380226087a00898208802260112020780188081e0be604148042c2bcc010b0ab30042c2be4010b00f30042c11ac010b0ad90042c108c010b04310042c21d404b9006b85ab801ae15f2006b8000801ae0182006b82d3801ae0302006b82bd801ae0c42006b8183801ae0602006b82be801ae098a006b817a801ae05d6006b80b8801ae00d6008581f88021600d200858036802160a9200858206802160b960085820880216082a008582fa8021605ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x25d857c809760002025d8060809760b4e025d82bd809760c42025d80be809760602025d800f80976060e025d803580976098a025d80428097607e2025d8038809760112025d807d8097602f2025d80c080976004e025d80c280976040e025d820a809760822025d82e58097615ba025d839f809760a66025d83748097610e6025d82098097607fe) (ReplayFast.packedGroup 0 0x97602e2025d817a809760c06025d85ab80976031a))))
def a0 : List (Nat × Nat) := [(0,0x2000cf030008003e007), (53,0x23c10007f033c17c090018008003e007), (54,0x88018409e030010004401c008), (66,0x1fc0cf04881bc05e018), (68,0x2d404a02000f106782f816e0ae04b024410c02600f806c030008), (80,0x38199cc2e00fe078018409e03e018008003e00e), (259,0xc4217008f03f81e00ba030815809e03e018008003e00e), (302,0x4782000fe06782f81740b7018008003e007), (715,0x2000e106c833c17e091), (843,0xddc11e05d02d80bc04f017808003e007), (1414,0x4d81e00ba05b02d0120070017807c020007)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91823480242008f004b0023c0c0c008f00470101c01b4040500918559802460db60091817a8024605d6009180b880246012203b9848b80ee60a9203b9820680ee60b9603b9820880ee60bfe03b9820a80ee608f205f28048c2d64012302a10048c104c012304790048c17cc0829004d857a801361566004d85798013600d6004d809080136019e004d80538013600de004d857c801360002004d80608013616ae004d8262801360af6004d81798013605d6004d80b880136030a004d811280136031e004d828b80136091a004d824f80136095e004d8261801360aea004d812e801360dce004d8376801360542004d856c801360ad2004d836e80136110a004d84a8801361056004d817480136086a004d8219801360366004d82f8801360122004d83e180136030e004d802580136009a03b9818580ee608e203b981c180ee6022203b984ab80ee60b4203b9805580ee6161e03b9822f80ee6142a03b9842680ee6033603b9820480ee60a4603b983db80faa01230af30048c0484012308850048c029c01230af90048c0bd4012302f30048c0bac012301710048c0bc40123039d0048c11c40123042b0048c0e040123009101dcc041407730a3d01dcc157c077303b90225c16840897044b022bc117c08af05b3045e40ee6122603b984af80ee608ae03408150c2acc054306db0150c2d640bf9025d8559809760242025d80538097600de025d857c8097605ea025d81758097602e2025d82a480976081a025d82e5809760822025d830080976082a025d85ac809761092025d856c809760ad2025d836e80976112a025d82cf8097612a2025d84158097605d2025d82f88097616d2025d82d08097601560b0e8112c03dc044b00cf0112c029c044b006f0112c2be4044b00010112c0304044b0b570112c1314044b057b0112c0bac044b02f10112c089404bb025d0150c2d0405430ad90150c15d4054303f10150c20340543004d0150c0c2c0543029d0150c02c40543094d0150c1e54054306270150c204c054305e70150c244c054303730150c0d0c0543033b0150c13640543044f01a040a761566029d857980a7615b2029d809080a760ad2029d844280a76139a029d8219811c204bb0ab3012ec2bcc04bb0695012ec048404bb0119012ec033c04bb006f012ec00fc04bb0af9012ec0bd404bb0603012ec0bac04bb0171012ec145404bb06db012ec2d6404bb0875012ec24b404bb06ed012ec0974053b03f1014ec0c0c053b004d014ec0c1c053b0047014ec104c053b0601014ec17f4053b0415014ec2b74053b06d5014ec210c053b0849014ec2d84053b0531014ec11c4053b0419014ec2ad4053b054d014ec108c053b0421014ec19bc053b03a3014ec238c053b00bf014ec23c4053b08f702324097615e6025d857c8097608d2025d80798097608d6025d8042809760ac2025d8211809760922025d82d180976156a025d847b80fea044b0af30112c0484044b00f70112c029c044b006f0112c00f4044b0af90112c0004044b00c10112c2d5c044b04c50112c0bd4044b06030112c15ec044b02f30112c0bac044b01710112c0bc4044b0225012ec2d6404bb0b41012ec2b6404bb03f1012ec0c0c04bb004d012ec0c2c04bb006d012ec286c04bb0b65012ec02c404bb0569012ec225404bb09cd02384089600de0225801e8089605ea02258175808960112022581f8808960606022580238089600da02258300808960a92022582e58103201130af30044c2acc011304690044c03cc0113046b0044c108c011304310044c089c01130917014e401ae1566006b857c801ae0002006b8060801ae16ae006b82bd801ae05ea006b8175801ae02e2006b8310801ae0afa006b8180801ae060e006b80358022611520089858d80226169e00898592802261156008982fa802260d2e0089820a8022605d200898208802260b9600898206802260a9200898246802260166008980368022616b6008980348022601da0089823c802260dba0089836d80ffa00d70ab30035c2d5c00d70af90035c000400d700c10035c15ec00d706210035c009c00d7001f0035c169c00d702f50035c180c00d702f30035c0bac00d701710035c01ac0113018f0044c145c0113048d0044c127c011304c30044c01c4011306e70044c1bb401130add0044c10f4011304110044c18040113097d0044c105401130b590044c2124011306dd0044c167c011302e901ee401c615ea00718559801c615f200718060801c6098a00718301801c6030a007182a4801c6143600718206801c60b9600718208801c60c020071820a801c616b200718424801c615b20071836e801c6112a00718112801c60b3e00718174801c6086a007181ee801c60f0e007181bf8177200d70b570035c2be400d700010035c030400d705a70035c060400d7057b0035c188400d703070035c009c00d7001f0035c0c0400d7017d0035c15f400d704c50035c0bd400d706030035c01ac00e301790038c021400e303f10038c01c4011300fb0044c022404bb084d012ec17d404bb059f012ec105404bb0411012ec172c04bb0add012ec1cfc04bb06e7012ec21d404bb06e9012ec21cc04bb0483012ec028404bb0413012ec0ffc04bb02e9012ec197c04bb03dd012ec100404bb097d012ec2c040da9008985ab80226098a008982bd8022615f2008980008022601820089831080226060e0089800f8022600d6008980428022607e2008980918022601f60089806a8022600e2008980bc802260602008980be802260b4e008980c68022605ea008983018022602e2008980448097604ba02a1814980a86109202a1820a80a86082202a182e580a8615ba02a1839f80a860a6602a1837480a8610e602a1820980a8607fe02a1832f80a86080202a180a580a860fce02a181e480a86077205c88149c000405270b410149c2d5c05270af90149c03040527057b0149c1884052700270149c169c052704c50149c167c052700a10149c0ba4052703dd0149c2c5c0527037f0149c254416cd) (ReplayFast.packedGroup 3 0xb4f0048c06cc012300910101c14640407048d0101c127c040704af0101c130c040702a10101c08440407004b0101c009410390091855980246009a00918454802461156009183518024611da009180d98024602e2009185a7802461636009180358024600de0091801e8024615f200918000802460182009185ab80246098a009182bd8024605ea0091817580246008e009180338024607e2009182f4802460606009182fa8024600da0091820a802460a9200918208802460b96040c8033c2bcc00cf0ab30033c021c00cf003d0033c03b400cf046b0033c225400cf04330033c278c00cf006d0033c0e9c00cf02d30033c019c01230301040d4011e15f2004780b88011e16b2004780238024607e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5490044c1044011304390044c105401130afd0044c17d40113043b0044c12f4011307fb02f9401ae15e6006b8559801ae01e6006b8235801ae0112006b82b0801ae0846006b808b801ae0922006b8218801ae0562006b82588174a009b0ab30026c2d5c009b04c50026c05c4009b006b0026c021c009b004d0048c1a8c012308ed0048c2c6c0123) (ReplayFast.packedGroup 1 0x1130ab30044c13940113069f0044c2374011306a10044c139c011302f50044c180c0113057b0044c0bcc011302eb0044c1d9c0113))))
def a1 : List (Nat × Nat) := [(35,0x4b8220100078833c1740b6048018407c030017808001c007), (38,0x2000cf05f008003e007), (51,0x23e0f005b02400ec06f030813c07c030017808001c007), (53,0xfe07e02b015009003781b00c204f017808001c007), (56,0x10007f033c12008604001c00c205601780a004401f00d8048020004), (68,0x23c100078833c17e09a04b02400bc03600f8060020007), (274,0x8f84001fc0cf018008003e007), (302,0x47c2000fe0678240100070030817807c02f014004001c007), (329,0xce617e0b8058023c10007f03c019e0b7018008003e007), (334,0x8f83f81e008003801980bc04f01800bc03e00e), (336,0x2000f10678218058028)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d50152c219c054b0ac10152c183c054b02170152c1e4c054b0abf0152c0a94110f0a710443c2984110f0a690529421f615aa0af483c4c1e2415e50783855981e0a0f030ab303c041dee1566077a83bcc1de415e50777857981dde15660776842bc2acc11750775855981dd20fef0ab3048741eee15660aa283b7c2acc0edd07b7855981ede15420af483b6c2acc0ed9076b855981daa0ed30ab303b441d9e1566076683b2c2acc0ec90763855981d8a0ec30ab303b041d761566075c83adc2acc0eb50759855981d620eaf0ab303ab41d561566075483cac2acc15390751855981d420e9f0ab303a741d361566074c83a5c2acc0e950749855981d220e8b0ab303a241d0e1566074283a0c2acc0e81073b855981cea0e730ab3039c41cde15660736839ac2acc0e690733855981cca0e630ab3039841cb61566072c8394c2acc0e5107878559825aa0e4f0ab3039341c7e0e3e0af2838ec2acc0e390717838b82bda0e270ab3038941c3e1566070e8385c2acc0e150709855981c220cef0ab3033b41c1615660704839fc2acc141507038559822da0cd70ab3033541b96156606e48380c2acc153106418559819020dff0ab3048641bee1566090a833fc2acc0cfd06f5855981bd20def0ab3037b41bbe156606ee837cc2acc0df30703057a41bc6156607008342c2acc0d0906758559819d20dd30ab3054b4195e156606568371c2acc152906658559819920cab0ab3032a41b7615660a928329c2acc0ca5064385598190a0db70ab3045a41b66156606e2836bc2acc116506d1855982a3a0d9f0ab3037c41a0e156606828330c2acc0cc106cd855981bea0c330ab3030c41b2e156606fe8364c2acc120106c78559825820d8b08ad057a4191e156606468361c2acc0de1068b855981a2a0d0f0ab3034341b06156608a682e7c173c15ed06bf855981b720d7b0ab3047741aee156606da82e3c2acc0b8d06b9855981b620c270ab3030941716156605c48355c2acc0dad058d8559816320d530ab3036841a961566094e8351c2acc0d9d069f855982a2a0d370ab3036641a5e156606ca8349c2acc113d06918559822720d1f0ab3036441a36156608ea82b8c15c415e5056582b282bca0cbf0ab30501417a611360af482b0c158415e505e7844982bd20ba70ab3036241736156606c282e4c2acc0d8105af855981afa0b470ab30474415f6156608e682a8c2acc0d79054f8559823820a970ab302a54153615ea054d8559815420a470ab304c1414661566093a827ec2acc111104b585598153a092f0ab302e6411fe156606ba8238c2acc110d046b823582bca08db0ab304da4115e1566047e8225c2acc12f504358559826ca08670ab30500410c6156609b08217c2acc135d042b855981ae20853046d05794109e1566092c8212c2acc1255040b8559825e207ef0ab3049440eee1566097681dcc11c415e503a38559821f2060f042b057940c0e08520af28180c2acc086102f3821382bda05a7040b057b40a4e156603f6812ec2acc04bb0435057a4089615660432810bc2acc085d0209821282bda040b0ab3048e4080e156608d88076c2acc13510091855981aaa01130ab303fb401c6156606a88035c2acc0d490067855981a8a00bb0ab3034f401361566069a8025c2acc0d250047855981a42004f0ab303474007e1566068c8000c2acc00030b570000c05c40003004d0000c1394000304e70000c007c000300010013c1ad4004f088b0013c296c004f0a7f0013c16bc004f00250013c0894004f06a30013c1a4c11190025824f80096095e09028000c2acc00030af30000c007c000300870000c01bc0003003d0000c0134000304e50000c138c000300010012c2be4004b0b570012c1314004b057b0012c009c004b06a30012c1a4c004b04b50012c12cc004b00470012c019c004b05190012c1234004b049f0012c12bc004b04c30012c085c004b02050012c0844004b02090012c2c34004b08950012c012c004b0025002ec04f400bb046b002ec207400bb07c3002ec06cc00bb018b002ec017400d707bb0035c1f8400d703bb02154019e00de0067801e8019e0182006782628019e0af60067817a8019e05d600678033801ae0bd2006b81f8801ae0bea006b8181801ae082a006b8036801ae0822006b82a4801ae0b96040c8033c2bcc00cf0ab30033c03b400cf046b0033c019c00d703a302194011e02e200478023801ae093e006b825780a82004f001f0013c2be4004f00010013c0304004f0b570013c1314004f057b0013c0894004f05170013c1234004f049f0013c130c04b9001f85598007e009a001f857c8007e0002001f80608007e16ae001f82bd8007e05ea001f81758007e0c42001f82be8007e0602001f81838007e004e001f800f801ae096a006b8259801ae0bea006b834b801ae0bf2006b820a801ae05d2006b8208801ae0b96006b8206801ae0a92006b8246801ae0166006b8036801ae16b6006b8034801ae01da006b823c801ae0dba006b836d80ffa004f04e50013c1b9c004f06ed05bb4007e0002001f800f8009e1682002785ab8009e15f2002780608009e0af6002783108009e004e006b82d3801ae05ea006b8179801ae05d6006b80b8801ae00d600718246801c6093e00718261801c200d70af90035c2d5c00d7001f0035c2b6400d700010035c030400d7057b0035c188400d703070035c0c0400d7057d0035c131400d702f50035c0bac00d703f10035c01a400d700d50035c03ec00d701230035c01b400d705490035c103400d705cb0035c104400d704150035c212400d7029302fa4007e1566001f80268007e09ce001f82728007e0d3e001f800f801ae02f206fe800fc2acc003f004d000fc1394003f069f000fc2374003f01ad000fc1a74003f092d000fc1da4003f06db000fc2d5c003f0af9000fc0004003f00c1000fc169c003f0181000fc15ec003f0621000fc0c1c003f001f0035c0c0400d7017d0035c15f400d704c50035c01ac011300890048c12340123006d0048c01a407e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3fb00a8c19b402a3003100a8c0edc02a3015100b5c100c02d702e900b5c175402d70a7100b5c28e402d7086700b5c183c02d7066b00b5c1f7402d7021700b5c0cbc02d701b500b5c05ac0dbf06b1036fc21bc0dbf066f036fc03c40dbf052f036fc1ff40dbf011b036fc28b40dbf0843036fc19ec0a910609800f81826157e0609830481b7e042e06df81fd81b7e10ce040280b6c299c02db016d03ee412e6166a04b980a8812e609c604b98273812e6148a07d281f1c2b1407c7084f01f1c009c07c706df01f1c12e407c703e30379c1f8c0de706f3043b41e4e16720793806182cca054b01810152c2cdc054b08490152c1054054b04110152c157c054b06d50152c0fec054b00310152c100c054b) (ReplayFast.packedGroup 2 0x54610a20151842780546158a0151825c8054602da00268061c0de4018706090061c0ebc018701a30061c060401870b370061c2124018704150061c1044018705cb0061c1034018708510061c213c018704c50061c2ce4018707930061c030c02a30b3100a8c157c02a306d500a8c1a0402a3))))
def a2 : List (Nat × Nat) := [(0,0x100067808003e007), (15,0x1b40d6), (18,0x19e0c9050024406202f), (19,0x1d40e6), (35,0x3841be09f), (37,0x3fc1de0cf), (38,0x3bc19e0af), (46,0x3c41de0cf), (51,0x3fc1be0cf), (53,0x3841be0cf), (56,0x37c19e09f), (68,0xee05f02bc15208e), (72,0x100070837019e0a0038018009e01e), (97,0x10007f033810c06602f815809c048017809804401f00d8038014004), (118,0x7083741b20cf05f028013e08e), (168,0x8003fc1bc0db0670274134086), (182,0x3fc1d60de06e036c134086), (257,0xcf05d828013e01e), (258,0x2000e106e034014009f), (260,0x7e03e00f8078), (267,0xe86072), (274,0x3a083c00e4070), (302,0x3b503c00e4070), (329,0xd8a0fe03f01900b4056), (338,0xce04e024011c08603301680ac04e024008804001f00d804401c008), (361,0x7f03f00fc07c), (377,0x7f03e00fc078), (384,0x1da8e82072), (385,0x1d001cc066), (387,0x1d001d406a), (465,0x34d83f80fc013), (476,0x1d000d4066), (477,0x3c41ac0ce06402bc13e08e), (497,0x100073037819c09d04301980c004e), (507,0x1e20cf057828013e02e), (517,0x4001fa0e106f0340140060), (530,0x1fa0e106f0340140060), (531,0x2000fd078834019e0b0), (532,0x3a001c40de04f), (533,0x6381c80cc06402a012008e022009002800c004), (535,0x8001fc0e406402780b403a011), (536,0x8003f80fe07202780b403a011), (537,0xdda0fc068033c16008103f81c80e0064), (538,0x8003f814007f02780b403a011), (549,0x4001fc0a002780b403a011), (555,0xe8210103901b409a02d), (565,0x3a001bc09e02f), (566,0x8003f814006002780b403a011), (568,0x7e83c419e0b0), (575,0x1bb41a20cf03901c00c8060), (587,0x17e02000fe056028012004f018008803a004), (602,0x3a085c020207e037019c0a0030), (638,0x80833c13e09a), (652,0x19e0be050027c13401e), (657,0x39c1bc0d006782f81600af), (677,0x7410b803c010007203701a00a0030), (678,0x76a0b803c010007203701a00a0030), (679,0x100078833c1920a9), (680,0xe0617e07f03e00fe07a03901a80c805e), (688,0x1fc0fc03e01bc09e02f), (690,0x3a001fc0de04f), (696,0x7803ac0e0023), (702,0xcf05f02c013e091), (710,0xe06023), (721,0xcf05f027c12c091), (727,0xba20cf05f02c0062011), (738,0x1fc0b102780b403a011), (739,0x17e01fc0b1057813c03a011), (740,0x5f906782f815a02e), (742,0x4001e20cf0648280122010), (743,0x17e07f03f010007c03d018409e02f), (745,0x1b142e00fe07801b00c805a02b014009e030), (755,0x7f03f00fc07c), (756,0x7e03c00f8070), (772,0x1b40ce033016809c048), (777,0xe820ec06782fc0e4070), (780,0x3a085c00e407103701a00c2011), (800,0x70834019e0b1050027c0c001e), (801,0xff063828013e08e), (803,0x5f81be0db04f81cc0dc005), (809,0xba00cf05d828004401e), (810,0xde05b828013e08e), (811,0x6782dc14009f), (815,0xbf00fe06782f815e0a004f813c044004), (816,0x1fe0f107083581900c7), (818,0x1bb42c00e607001c80d406603201780a004c0240088040004), (821,0xed4703), (826,0x19c0ac04301a80b404e02400b0044004), (827,0x17e4b5055507f03c01c00d606703201740ae04e014009e00a), (831,0x7b83981ac0ca05501e40e206102800c0052019), (833,0xba20cf05f023805c028), (834,0x33c17c0a004880b8050010), (835,0x7f83c419e0a1), (837,0x7f83f419e0a1), (838,0xf106f032818c08e), (839,0x10007883a019e0b0), (840,0x6782f815e0ad), (841,0x6782f815e0a9), (843,0x36c19e0be050027c13a01e), (845,0x2e8033c17c0a004d023804401e), (847,0x188019e0be056823810c02e), (849,0x620080833c062011), (850,0x2000e106b833c12208d), (852,0xd8a16107f03c010007103201780b4056028013c07c030), (853,0x100070837019e091), (860,0x33c17c0ae04e823805c01e), (861,0x8003c419e0ad), (862,0xcf05f027c13a01e), (863,0x1c0c1e0070), (864,0x6782c413e09a), (865,0x38419e0a004f82740c001e), (866,0x7c03c00f0070), (867,0x1fe0e106b833c162060), (868,0x100070833c132060), (869,0x8003c41dc0cf0580280122010), (870,0x1dac2000db06782f8102061), (871,0x3b584001d80dc06382ec0f8047), (872,0xf9078833c1900a1), (875,0x78833c1520a1), (876,0xcf05f02bc140091), (877,0x7f831c13e091), (878,0x32018e0b0056828013a09a046021808e01c), (881,0x8003c41dc0c806382c0122070), (882,0xed670306782c0102061), (884,0x2e8036c19e0be050021804401e), (887,0x38419e09c030008403c005), (888,0xfd07083781a00a0), (890,0xe060d606701a809c005), (891,0xba0100078834018e0be05e02ec1600ac04e02400e003a01800b4040005), (892,0xed40fd06782c00e4070), (893,0xe105f027c12c08e), (895,0xe106782c4132060), (896,0x1b40cf04f8270122087), (897,0x78832818c09f), (898,0x3a11b142fc12e07f01b80c806102d015809e03e01800bc03e00e), (900,0x1c0c1fc0fc04001b80d806603081780aa020), (901,0x38183f81f80ee06782840e006e03601840bc055), (903,0x1d041a00cf05081f00e4070), (905,0x1a6c1fc0ee070034019e0a104f02380e006e030017809e00e), (907,0x7e03e010207f), (910,0x1fc0cf05482840fc070), (911,0xe805540a704b813c05e028013c06002f015808003e004), (915,0x6ee2aa03f81c00cf057028413c07f03801840bc05002780f803c00e), (916,0x1c0c10007f03901c40dc05001f00f007003001680a8052020), (918,0xce655407f038015c07f03881840bc05002780f806002f01680a404000e), (920,0x19ccaa817007f038015c0a103f81c40c205e028013c07c03001780a403c00e), (921,0x55407f03b81c00d0067832818c0a104f02380fe06102f014009e01e), (922,0x67307f038010007303881b40d206403081780ac05002780f8060020), (923,0x36285841fc08003f81c40c805e02b014009e03e018008003e00e), (924,0x33985c01fc0e004f01fc0e206102f014009e03e018008003e00e), (925,0x35883f81c009e03f81c40c806102f014009e03e018008003e00e), (927,0xe0617007802000e406e032014005a029), (928,0x3b59b140fe07d03881980c806102780f805a020), (929,0x5d106782f805c028), (930,0x5d106782f8062029), (932,0x17e42fc0fc07c03b819e0be058027810007f03d81b80d405e), (933,0xce617e07c03c01cc08003f81c00bc03e), (934,0x5d106782f80e2031), (935,0x6ef08003f419e0600110078020004), (936,0xba00cf05f008803c01c), (938,0x1884ba20cf058028013e09103700bc054010), (939,0x169c19e0be050027c132022), (940,0x18842300cf05f028013e09002780bc04400f), (941,0x188419e0a004f813c06002f016808803400f), (942,0x33c17e0a004f8240026010), (944,0x3811bb4ce617e05f827c0fe06e032013c076037), (945,0xfd070837819e0bf), (946,0x7802b80fe07203801bc09e02e), (947,0xba00f106782fc024010), (948,0x78833c17e0a9), (949,0x78833c17e09f), (950,0x1698aa812f06702fc0dc05e02780c005e01f00c004801c004), (951,0x1b1425e0bf027812403e011), (954,0x3f00f804e), (955,0x6730bf03f81f80bf03f81f0076037), (956,0xe8017e07f02000fe05e02780f8076037), (957,0x2fc15502200f106782fc120050010004401c004), (960,0xe046ed06e033c17e060), (961,0x7e02fc15e07c), (963,0x1e20ee06782bc14208e), (964,0x3a0155029c12e05702780bc05002780f806002f010007c01c004), (970,0x33c1920be0260078038013), (987,0xd8a160078037419009d038014009e020), (989,0x38197401d80de067832017e0a903f01f00f0018), (1019,0x10007c838419e0a0), (1067,0x6782ec1600af), (1086,0x7f03f416007e03901c0058022)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b00e5c1b240397076300e5c1fdc039707ef00e5c1ea40397087100e5c1e8c039701a100e5c1f640397063f00e5c073c039701d100e5c14dc03a501a9832c806a6009a01a98199806a605fe01a9817d806a615f201a9834e806a60d7601a982ab806a616b201a980d48072e103e01cb80ed8072e0bfa01cb80ec8072e085e01ca80e6c2be4039b02fb00e6c0bf4039b084100e6c03d4039b003b00e6c1964039b06a700e6c1a44039b0afb00e6c05c4039b006b00e6c1a64039b0b1300e6c1fbc039b06f100e6c0684039b087100e6c18fc039b01d700e6c0754039b053900e640a5603020295832c80a56009a0295835380a5615f2029585b180a5602e20295834e80a560d760295857d80a560a12029582ab80a5611ca029585ac80a56084e0295828580a56153e0295851b80a5602c2029583d7824e202e302fb00b8c0bf402e3084100b8c047c02e300f500b8c032402e3033300b8c17ac02e308db00b8c05bc02e3037700b8c05c4052b0b41048c405c605fa017180f3805c6137201e480b7c0f7402df029300b7c0ba402df040500b7c137402df06bf00b7c02cc02df03ed00b7c085c1425009383018024e15f2009380008024e07fa00938049805be01d6016f8273805be01e2016f8063805be0182016f802a805be0846016f8364805be0cd6016f8174805be0b2a016f82cf805be1092016f820a805be082e016f8208805be0a16016f825d805be0daa016f856e805be109a016f8425805be0042016f80188258a01e306030078c16d401e306b30078c103401e3043b0078c172c01e307fb0078c112c01e304110078c17fc01e304150078c181c01e3086d02f9403ae000200eb81fe803ae15f200eb8061803ae018e00eb802a803ae084600eb8335803ae05d200eb82ca803ae0b3e00eb8424803ae082a00eb820b803ae082200eb8348803ae162600eb824b81b52018706030061c2be4018705b50061c1acc0187040d0061c10ec018705cb0061c1fec018704110061c1054018706070061c1724018705f30061c17fc018705c5042b4024e0002009381fe8024e0c06009385278024e15f2009385b18024e00aa009382da8024e08de009383ff8024e0d66009380be8024e0302009382068024e0b96009382088024e082a009383038024e1092009382cf8024e012600c382728030e0a1600c3825d8030e0bea00c3858f8030e0be600c384848030e05d200c382028030e155e00c3821c8030e0cd600c380598030e0dca00c382b68030e084600c3804a8030e0d7e00c380508030e01d200c383548030e025a00c384428030e0ae6045c804ac139c012b04e5004ac0134012b069d004ac155c012b0afd04724024e0002009381fe8024e15f2009385b18024e00aa009382da8024e0d66009382068024e0b96009382088024e0c0e009383538024e082a009384248024e149e0093821f8024e0882009383ff8024e08de009380c18024e0026009380c98024e1192009381a88024e06b6009381bf8024e06ee009383a18024e0b92009382ff8024e15f6009380478024e0166009385a08024e0c4a009380648024e01a2009382c18024e11fe009383fc8024e07f2009385758232a011f04190047c1854011f059f0047c1014011f05870047c101c011f05f10047c2cf4011f06bf0047c04b4128d0055856880156018e00558060801560846005583358101a002700010009c0ff400270a4f0009c2be4002705b50009c1acc0027040d0009c172c002704110009c1054002706070009c1724002708490009c2c7c002705f30009c1a9c002705ff0009c167c002702e90009c101400270aaf0009c2bec0027066b0009c02cc002700a10009c15b400270b410009c1afc002704230009c1cdc002705730009c04b4002703ed0009c03a40027096f0009c186c08bd000180c28000605e2000180b88000605d60001817a800060af6000185ab80006098a000180008004e109e001384288004e0126001382bb8004e011e001381858004e060a0013804a8004e166e001384248004e082a001382088004e0b96001382068004e01860013801e8004e00aa001380378004e002600eb859c803ae01d600f182a4803c60cf600f18257803c608f200f181f8803c6109600f180d7803c6096600f1843c803c602d600f1800f803c60d0200f180b78175a01d70b370075c212401d704150075c123401d708090075c193401d703f10075c203c01d703470075c06bc01d7018b0075c0e6c01d703fb0075c19c401d704030075c0ba401d708670075c085c01d706b70075c0cbc01d705ef0075c21e401d70ac30075c11e41095001384278004e10a2001380498004e012a0013859b8004e0616001380478004e0aee0013817a8004e05d6001380b88004e002600eb833d803ae095e00eb823c803ae07e200eb8425803ae035e00eb8078803ae01d6029580b580a560abe029581fd80a560ce20295820180a5605d20295856080a560d7e0295828a81b8a02d70ac500b5c12fc02d70a5d05524004e05ea001384278004e10a2001380498004e012a0013859b8004e10920013820a8004e0822001382e58004e081a001381828004e0616001380478004e0aee001380c68004e05d6001380b88004e0f7a001382a48004e091a001384048004e0c9a001385168004e101e001380cc8004e02ea001381a38004e035e001380788004e01d6001380c58004e07f6001383388004e0806001381748004e10ce001385608004e0d7e0013810b8004e0ce60013835b8004e08f200138009805ae15ca016b814a805ae05ae016b836a805ae0a26016b8523805ae0f7e016b853b8294a018700010061c213c018708510061c024c018700950061c2cdc018708490061c1054018704110061c0c240187030b0061c023c018705770061c2d5c018704c50061c15ec018702f50061c0bac018701710061c0bc401870acb0061c1884018701810061c068c018703790061c1824018700c300b5c054402d7055f00b5c1b5402d7068100b5c00c402d70b3500b5c12cc0ba9) (ReplayFast.packedGroup 3 0x1d180e78074600a201d180c98074614b201d1854880746036a01d184e48074606c601d1839e8074608a608c88028c25bc00a300b50028c17c400a30b1f0028c105400a304130028c0ffc00a3061b0028c2c3c00a3084b0028c2abc00a304ab0028c117c00a303610028c15d400a309e10028c032400a301010028c187400a3005104044073e016a01cf81c68073e042e01cf84478073e04ea01cf813d8073e0c2a01cf84e28073e0c3603fa80e5c2be4039702fd00e5c0bec0397033300e5c17ac0397065900e5c2104039708db00e5c00ec0397005300e5c01d4039707ff00e5c0a54039701cd00e5c1214039704e300e5c139c0397050b00e5c12ec0397086900e5c06a40397017100e5c06940397))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc900e9c1cdc03a70b5100e9c1aec03a70b5900e9c09dc03a7027300e9c23fc03a7058305874074616c601d180c18074615f201d1846a80746018e01d182c68074605d201d181c480746071601d181dc80746071a01d181c28074605f201d1852780746030a01d18353807460d2601d183488074615f601d181128074601d201d1827680746016a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc700e9c163403a702e900e9c17c403a706d300e9c103403a7038500e9c105c03a7088300e9c212403a700b300e9c137403a7059f00e9c0f7403a7037700e9c11f403a7) (ReplayFast.packedGroup 0 0xe9c2be403a7038d00e9c0e2403a7038b00e9c0ee403a7030100e9c108c03a7))))))
def a3 : List (Nat × Nat) := [(0,0x80008003e007), (9,0x4782000fe070033c17c0ba04301780ac03e01800b804402000f804401c004), (40,0xddc11e05d02b015008003901c40dc06403081780ac04f01f00c004001f009004401c004), (42,0xfe070017c09e01f), (71,0x67307f03c01c007a03901800bc04f01f00c005a029), (73,0x11e08003f819e090043015807c030017009804402000f804401c004), (74,0x100078833c17e0af04e8268132096), (97,0xaaa11e07f033c17c09c02f00f805c022010007c02200e), (117,0x11e08003f819e0be04e024010c03e01800b804402000f804401c004), (120,0x155423c10007f028013805e02780f805c022010007c02200e), (181,0xce05d8274122086), (183,0xd8a17e0b803f81e00e003201780b405602780f8060011), (184,0x7f03c01c005602780f806002000f806c022005), (212,0x4a02000fe078833c1380860180098022005), (229,0x4782000fe06782180ac03e01800b804c02000f804401c005), (230,0x2000fe06782f813808602b00f806002000f806c022005), (231,0x3801580a804001c40dc060027808c03e011), (232,0x11e080033c17c0af04e82180fe05601f00c004602000f804401c004), (233,0x8003f81c00cf05702180ac03e01800b804602000f806c02200e), (330,0x2000fe067827410c05601f00c005c02000f806c022005)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d003ec2adc00fb0a57003ec009c00fb01a7003ec29e400fb0a6d003ec297c00fb0a59003ec0c8400fb0603003ec024c00fb0a4f003ec2be400fb05b5003ec11bc00fb00f1003ec110c00fb06b3003ec2d8c00fb0161003ec1f5400fb08c5003ec230400fb040d003ec05ec00fb0909003ec01f4010300810075c172c01d704390075c104401d705ff0075c04d401d704150075c181401d708490075c2c7c01d705f30075c010c01d704d10075c209c01d702e90075c101401d700fd00504004e01260013803f8004e06420013857c8004e01d6001385b18004e00aa00128049c12b4012704a10049c122c012702a10049c024c0353038900d4c0e2c0353038d00d4c089407710093857c8024e095a009382508024e0542009382458024e0ad2009380638024e08de009382da8024e0d7e009381748024e031e009385278024e000200938049806a6033601a981ab806a6005201a9800f806a6044a01a98535806a60aca01a980d48072e0cb201cb83038072e07fa01cb82088072e0d6601cb82e581032035306bf00d4c0ba40353056900d4c2be40353085700d4c2c84035304e700d4c142c03530b3f00d4c2134035305f900d4c0b3c0353077d02cf4024e0be2009380c78024e15f200938049806a60b9601a98206806a60d6601a981df806a6065201a98196806a60bd601a9832c806a6161e01a981ee806a610ae01a985578212a0127018f0049c2be4012704110049c16bc012704150049c181c012704bb058f401fe0002007f803f8024e0336009381aa8024e06b2009382c08024e11e60093800f8024e08de009383ff8024e0052009381b58024e06e2009380c08024e0352009381fe8024e012601cb83598072e081a01cb80ec8072e03a201cb80e58098e0a160263825d8098e0bf2026383fd8098a03a3024f00e8c074404e701a503644072e033601cb800f8072e14d601cb80e5809ce16260b3e80ecc0d5c03b3038900ecc0e2c03b303b900ecc0c0403b3042300ecc00a403b30af900ecc2d8c03b301d100ecc072c03b3050b00ecc058403b3028900ecc0a2c03b300b300ecc137403b300e904e84074606ae01d181c480746071601d181dc80746060201d18211807460b1a01d18174807460be201d182c08074615f201d1820b80746110601d1842480746016601d1826e807460b2601d184c980746044a01d1835d8074616b201d1813b8074604e601d1847f807460b060b0e80e5c0d5c0397038900e5c0e2c039703b900e5c0c040397042300e5c2be4039706a700e5c1a4c0397069100e5c2bec0397022500e5c03a4039704ed00e5c02d4039709d100e7406a614d601a9857c806a605fa01a9817d806a60cb201a98420806a600a601a98064806a6023e01a980c1806a6035201cb80a48072e167e01cb827382c4a0307065900c1c1a9c03070af900c1c2d8c0307014900c1c058415f5014980a48060e03ce018382b48060e0166018382758201a0293014900c1c02cc030704dd0403405260bd6014981998052615fe014984b280792012706030049c1ffc012701810049c11bc0127017d0049c007c01270a6b0049c293c01270af90049c0004012703fd0049c1104012706b30049c1034012704390049c172c012704110049c1054012706070049c17d4012706a70049c01340127050b0049c2c9c012705330049c2a1c012706830049c030c012704f10049c17fc012701830049c2c04012708c90049c1814012701930049c128c012700430049c21ac012707e70049c0f24012701490049c050401270a530049c1eb4012701750049c29140127015b0049c19f4012701730049c208c012700530420401fe15f2007f80e5801fe0126007f81c4801fe0716007f81c6801fe0b1a007f81dc801fe05d2007f8180801fe0846007f8063801fe11aa007f803f8074603a601d180e880766097601d9858f80766082a01d98208807660daa01d983fd80766006601d984258076607ba059e80e9c163403a702e900e9c105c03a7026100e9c212403a7003300e9c0f740b3d01d1857c80746071a01d181c480746071601d181dc80746060201d182118074611aa01d180c080746018e01d182c68074605d201d181c28074605f201d18353807460d2601d183488074615f601d181128074601d201d182768074603a201d380e78074e00a201d3842b8074e14b201d382788074e09f601d383e38074e031201d380da8074e082a01d384a38074e109201d3809682d0a03a30af900e8c0e2403a3038b00e8c0ee403a3038d00e8c1a9c03a30afb00e8c089403a300b500e8c0c0403a3042300e8c03a403a3069100e8c235403a3058d00e8c0ba403a301a500e8c01ac03a3069900e8c2c4c03a3042500e8c1fbc03a3042100e8c068403a3018900e8c105403a3084900e8c167c03a303dd00e8c24d403a3037f00e8c2b4c04bd018982088062607fe0189822581b5200ff0af9003fc0e3400ff0389003fc0e2c00ff03b9003fc0c0400ff0423003fc235400ff0181003fc031c00ff058d003fc0ba400ff05f1003fc0e1400ff02f9003fc2d8c00ff01d3003fc1a9c00ff004d003fc074400ff04e3003fc139400ff04e7003fc142c00ff04bb003fc2c7c00ff0415003fc058400ff0225003fc03a400ff04ed003fc02d400ff01d5003fc25bc00ff007f00c4c212c0313059f00c4c2c3c031303dd00c4c1cdc0c45007f8074801fe018e007f84b7801fe0822007f8207801fe11aa007f80c0801fe08de007f8557801fe0efa007f82cf801fe109a007f8484801fe15ba007f803f8062607fe0189858e8062614be0189853180626031201d982aa807660faa01d9809a8198a00ff00b5003fc13b400ff00e9003fc031c00ff061b003fc12ac00ff045f003fc0d8400ff0575003fc278400ff012b003fc01fc12c901d581c680756042e01d5844780756051201d583bf80a3202c3050b00b0c139402c3004d00b0c1a9c02c3069d00b0c1aec02c3055700b0c239402c30b5900b0c109c02c30a9f00b0c28dc02c3016100eac1ebc1271) (ReplayFast.packedGroup 3 0xb3f00a4401f60cb2007d8303801f607fa007d8208801f60b96007d8206801f60d66007d818d801f611aa02388009c024c0027007f0009c061c00270af90009c1a9c0027004d0009c2adc00270a590009c297c00270013003ec0ca400fb032d003ec0cc400fb0333003ec17ac00fb08db003ec1ffc00fb0295003ec073400fb04e7003ec062400fb0415003ec212400fb05f3003ec2c3c00fb0aaf03074004e01260013803f8004e030e001383538004e009a0013855b8004e14ae001380138004e14f60013852c8004e15f200138009801f609ce007d803e8020603460081802a802060d320081859f802061186008180a98007a00fb04e7003ec138c00fb0001003ec0ff400fb0187003ec1a9c00fb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x81852f8020614da0081852b80206003e0081823780206004e008180148020606d6008181b880206034e008184628020608860081817e8020605f6008184208020601920081808f80206030600818040803ae09ce00eb8285803ae031200eb82fa81052010306a70040c013401030ab70040c29ec01030af90040c18cc01030afb0040c13c40103) (ReplayFast.packedGroup 1 0x4e149e0013857c8004e0002001380498004e00fe001380c38004e06420013803e8004e0d4e001380268004e00260081855b802060336008181ac802060b02))))
def a4 : List (Nat × Nat) := [(9,0x8f04001fc0cf048021807c02e010007c02200e), (62,0x23c0fe057021809e02e011007c022006), (164,0x17e0b003f81e00e003b01780b004f01f0080022005), (176,0x100078833c17e0af04e826810c02e), (196,0x2fc04001fc0ac050027009e011), (233,0x2b8138056017008c03e01b), (234,0x8f03801740b6030017809e03e011808003e00e), (313,0x80038419e099)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53820c8014e0b3e0053855a8014e0e1a005382ca8014e07ba005382148014e0ffe005380618014e06ee005381bf8014e16c6005380478014e1346005384c682c3a000f02e90003c2be4000f00b50003c122c000f01a70003c0154000f07ff0003c0604000f030d0003c00d4000f00370003c060c000f080b0003c11dc000f03dd0003c014c000f00c90003c101c000f059f0003c2534000f05730003c2124000f084b0003c0684000f05fb0003c1054000f08570003c1044000f03ff0003c104c000f04f10003c1644000f0a750003c29bc000f041b0003c1834000f000700d4c037403530add00d4c254c03530adf02004069e009a01a783538069e15f201a785b18069e04e601a780c18069e0ffe01a784018069e0b2a01a782cf8069e109201a7820a8069e082201a780c48069e15ba01a7838d8069e0042084c80c1c00bc0307003700c1c1b54030703dd00c1c10440307059f00c1c2124082900fd8049803f60d2200fd8301803f60d4e00fd803f803f615f200fd80c2803f6018e00fd846a803f601fa018383598060e0186018382068060e16c6018382e58060e0822018383418060e0bfe0183820a8060e0e8a018384248060e0832018382cf8060e02a6018380748060e09da0183805a8060e0c36018384e28060e161e018382f88060e05d2018382028060e01420183839d8060e1312018381978183a02a7061500a9c031c02a706bf00a9c0ba402a7040700a9c0f7402a7070d00a9c02cc02a7037700a9c0dfc02a7022500a9c1594139100fd857c803f611aa00fd8049803f60d2200fd8000803f6077e00fd801a803f601fa015380a98060e031e018382568060e09160183842b80a8a02a70af900a9c235402a7000100a9c0efc02a7003700a9c00d402a7030d00a9c031c02a7009300a9c1a4402a7017f00a9c0ba402a703dd00a9c167c02a7084900a9c212c02a7041500a9c215c02a704f100a9c062402a702e900a9c0f7402a7059f00a9c212c02a7085700a9c13c402a7048300a9c1a4c02a7084900a9c105402a7041300a9c1a4402a703ff00a9c104402a70af900a9c11dc02a7040700a9c02cc02a7080b00a9c137402a700c700a9c11bc02a7017d00a9c235402a7018100a9c01fc02a7000100a9c054c0307090900c1c2b74030704a500c1c2c040307085500c1c13540801017f835f805fe09da017f805a805fe1302017f807a805fe023e017f82a2805fe07da017f810b8284a02a7047700a9c05f402a7004d00a9c1a9c02a70af900a9c0ba402a7040700a9c0f7402a700b300a9c137402a7059f00a9c202c02a7084b00a9c213402a700c900a9c047c02a7085700a9c130402a7013f00a9c1c6c02a70a2500a9c15cc02a703ed00a9c120c02a701a100a9c114402a707e700a9c15ac02a708cb00a9c052c02a7017f0334403f615f200fd846a803f6006e00fd8186803f6005e00fd8063803f6009a00fd8353803f6034a00fd8035803f60d3200fd85b1803f604e600fd836a803f6087a00fd8208803f60d0600fd8484803f6082a00fd8424803f60bea00fd82cf803f60e3600fd81ee803f60fee00fd8212803f605d200fd838b803f60ee200fd83c5826aa012706a70049c1a74012705090049c162c012703d300134004e0002001380098024e09be009382118024e01d6009383018024e012600fd80e1803f603da00fd850d80ff2012704df0049c108c012700eb0049c19ac012702e90049c17c4012705050049c1324012705030049c065401270af90049c00040127007d0049c1a9c0127004d0049c1a4c012706910049c2d2c01270afb0049c13c4012704fb0049c15a401270093007ec03f402a703fd00a9c1acc02a7040d00a9c020402a705cb00a9c066c02a7035700a9c160402a7041100a9c1a0c02a705ff00a9c007c02a7030100a9c105402a70a6b00a9c2cfc02a7042900a9c212402a70b2900a9c18bc02a7096f0587403f6084600fd8335803f605d200fd82f8803f605f600fd8194803f6065a00fd80ee803f603c200fd80f1803f60fe200fd80ed803f6161e00fd8225803f600a600fd8424803f6165601d68075c0e2401d7038b0075c0e3401d7030101dc4024e0d220093857c8024e06360093818c8024e0466009384008024e08960093802a8024e167602288040c180c01030af90040c02d4010304df0040c108c0103066b0040c0ba4010305f10040c140c0103040d0040c172c010304110040c17fc010304150040c112c010308490040c10ec010304190040c167c01030b630040c2ad4010303dd0040c161c010304290040c268c0103061b05874004e149e0013857c8004e0002001380098020600fe0081835680206081a008183af802060d4e008180408024e0b02009384798024e08de009380148024e012600eb81df803ae038600eb80db803ae037600eb8139803ae0a1600eb80de803ae15f600eb80df803ae016205928049c1604012706a70049c2be401270a1b0049c2874012706030049c09cc012702010049c07dc012701fb0049c142c01270afb0049c07f4012700b102c94020600fe0081857c8020601260081850d80206081e0081855680206010200eb8208803ae05d200eb80c7803ae082a00eb842b82c7a012706a70049c01fc012706ad0049c103401270a4f0049c2be4012700010049c0614012703df0049c0efc012705cb0049c0ca40127032d0049c0cc4012703330049c17ac012701c30049c0704012704110049c236c012702170049c1054012707ff0049c212401270b0f0049c17c40127060f0049c0ba40127037f0049c0ddc012700330049c193c012706eb0049c06e4012704bb0049c2d8c01270afb0049c1014012701bf0049c02c41391008183538020615f200818207802060c0600818556802060822008181008020605d20081820a80206018e0081842480206163e008183ff802060b3e0081825d8020607ba0081857d802060066008180fe8020603e6008180748020609da008185b1802061376008185a1807ea00ff031b003fc0c641005) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7803f8001e15f2000780008001e030a00078003803c609ca00f18273803c60a1600f1825d803c601fa00f18359803c6081a00f182e5803c6082200f1820a803c6109200f1858f803c60be600f182fa803c60b3e00f18174803c6155e00f18335803c6084600f18063803c611aa00f18237803c601e201a784848069e030201a7801a8069e02fa01a785b18069e087201a782b68069e080a01a7804a8069e016601a783728069e0d7e01a782458069e0e7601a783548069e132a01a780508069e144a01a785878069e01ea01a781a5824fa01fb04bb007ec142c01fb0af9007ec000401fb03bf007ec03f4034f005500d3c11bc034f07ff00d3c05f4034f018100d3c00bc034f030d00d3c00d4034f05f900d3c17cc034f084b00d3c2424034f041500d3c167c034f041100d3c27cc034f06d500d3c2b74034f02e900d3c0254034f066b00d3c1afc034f042300d3c122c02fd00fd857c803f616c600fd8139803f600a600fd8063803f6084600fd8335803f605d200fd858f803f6030600fd82ca803f6082a00fd8401803f60b3e00fd8208803f6109a00fd801082b7200a707ff0029c00bc00a700350029c10f400a7090902fc4001e0c06000783538001e00fe000780098001e15f2000783498001e0d22000780498001e01fa000782b48001e0846000782458001e0cd6000781748001e0be2000780038014e150a005383598014e081a005382e58014e0822005383418014e0bfe0053820a8014e1092) (ReplayFast.packedGroup 0 0x1e0c06))))
def a5 : List (Nat × Nat) := [(3,0x4782000fe06782bc12005601f00b804402000f804401c004), (9,0x23c10007f033c120086017008003e00e), (41,0x2d404781740b604e02600bc03e010007c01c00b), (63,0x23c03e010007c02600e), (64,0x57f08003f819e0ac05001c40ac03f011007c02200e), (73,0x2000f106782f815e087), (117,0xed4023), (169,0x1b14d360f007001fc0e0056027807c036011), (191,0x38195501e007f02f013c07c0300100044018004), (193,0xddc09c02b007c03600b)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x158271800560302001580268005615f2001585b180056002a0157834e8055e0d76015784728055e084e015783b48055e012a0157854f8055e0f4a015783ce8055e14ea015783d18055e0faa0157826d819a2011703330045c2be4011705eb0045c236c011707ff0045c024c0117008b00abc15a402af029300abc122c02af003300abc05c402af0b6300eb4022e0126008b83488022e0666008b857c8022e0bd6008b846d8022e0ffe008b81988022e065a008b81948022e05fa008b80268022e0d4e008b800a8022e16c6008b81398022e01160157820a8055e1092015785878055e0be2015783078055e05d2015784dc81afa011703330045c17ac011708db0045c1044011701890045c0ffc011703cf0045c1b540117071b0045c2424011701df0217400561552001582f58005602e2001582458054a000f00130003c2be4000f0007000ac0bdc002b0323000ac0c94002b0385000ac0e24002b038b000ac0e34002b00eb000ac0ee4002b0423000ac031c002b046f000ac0054011703550045c0d3c011700290045c0dc40117036f0045c0144011702250045c1a74011705090045c109c011700930045c215c011707830045c19bc0117050b0045c17e4011704930045c043c011703e90045c049c106d0051857c8014609160051807480146016a005184b280146023e0051809480146025a0051849f801461012005184898014612360051826c80146068a0051819f80146089e0340800ac2be4002b00eb000ac108c002b08d5000ac031c002b058d000ac0ba4002b00150028c12ec00a30b1f0028c105400a304110028c0144011706d50045c1fec011700330045c212c011703dd02cf4014615f2005182c68014605d20051825d80146163e0051828580146018e005182378014602fa0051846a801460302005181c4801460716005181dc801460da6005181c680146070a005181928014606420051818f8014600fe005185b18014603aa005180598014600a2008b820c8022e0b3e008b81ee8022e155e008b81bb8022e06fe008b82fc8022e1392008b84b68022e01d2008b81298022e012a01528028c137400a30af90028c02cc00a304150028c104400a3040f0028c12ec00a3050b0028c139c00a304e30028c235400a301810028c031c00a3084b0028c213400a30aaf0028c25b400a304390028c025400a302250028c122c00a300e90028c265400a300510045c05d40117080b0045c265c01170b2f0045c0d8c08bd0051826e801460166005180c080146018e005183e9801460faa005180d08014602f60051809a80146144a005184e48014608020051806b801460116005182668209a002b0af9000ac03ac002b0423000ac2354002b058d000ac0ba4002b0389000ac0e2c002b03b9000ac0e34002b0691000ac024c002b0225000ac03a4002b00b5000ac0144002b00fd000ac1054002b0849000ac167c002b03dd000ac24d4002b09b9000ac0df4002b037f000ac097c002b001502f1403f601d600fd8211803f6071a00fd8208803f607fe00fd821881b5200a300eb0028c108c00a303890028c0e2c00a303b90028c0e3400a300930028c089400a304ed0028c2be400a300e90028c122c00a306910028c1a4c00a300c70028c11bc00a3017d0028c235400a301810028c163400a302e90028c17c400a306d30028c0e1400a303250028c0c8400a3007f0028c2d8c00a301cf0028c265400a30051007ec215c01fb0483007ec13c401fb00fd00abc212402af059f00abc2d0c02af098901ee403f6098200fd805a803f609da00fd8074803f6091600fd8063803f6082a00fd8208803f6082600fd81ff803f6081e00fd830d803f6161e00fd807e8055e109a015784b68055e094a0157821c8055e1602015783d38055e0802015783ef8055e09aa015780da8276201fb04ed007ec04fc01fb07e7007ec0fac01fb014b007ec06cc01fb0401007ec259401fb04d5007ec128c10c50007803f8001e002600078003803f60b0200fd8237803f60ffe00fd8014803f601fa015782858055e0976015782fa8055e0bf20157820a8055e006a015782088055e150a015782e58055e081a06b2807ec001c01fb0581007ec1ffc01fb0181007ec11bc01fb0029007ec05f401fb019b007ec007c01fb08f3007ec180c01fb004d007ec1a9c01fb007f007ec004c01fb0691007ec03f402af06b300abc030c02af040d00abc10e402af05cb00abc13d402af041100abc1a0c02af05ff00abc105402af074500abc17d402af013f00abc14cc02af0ab700abc18cc02af07e700abc2c0402af018b00abc064402af086b00abc181402af014700abc010c02af04d500abc128c02af002700abc055c035307cd00d4c04c403530a8100d4c290c0353017b00d4c16440353082700d4c05d4035300790412403f6012600fd80c0803f6005200fd80be803f60b0200fd8301803f60d4e00fd857c803f6000200fd81df803f6006a00fd8186803f6062600fd8017803f601e200fd80d3803f601fa01a9836a806a6082201a98341806a6082a01a983a2806a6109201a980bf806a6083201a9830a806a6080e01a98059806a6168201a984c98202a034f035700d3c108c034f056900d3c0c04034f00b500d3c2604034f042900d3c029413f900fd8049803f60b0200fd857c803f601fa01a784248069e0be601a7820c8069e10ae01a7830a8069e031e01a780bf8069e080e01a780598069e168201a784c98202a01fb0093007ec1a4c01fb0581007ec180c01fb0af9007ec105401fb0411007ec104c01fb05cb007ec2b7401fb04a1007ec103401fb017f007ec03f4034f041900d3c1854034f040700d3c02cc034f0b4100d3c264c101500fd827a803f60d2200fd820a803f607fe00fd8349803f6082600fd8026803f60d4e00fd857c803f6109600fd8426803f6027e00fd8299803f6156e00fd8580803f6028e00fd8200803f6004e00fd8021803f609aa00fd80ab803f6104a00fd83e6803f600c600fd80b98191201e30b630078c09cc0879) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8af004ac1044012b05f1004ac1014012b06d5004ac0ba4012b00b3004ac025402930593035f4022e05de008b83018022e0666008b857c8022e0d26008b83488022e0126008b83f88022e0192008b808f8022e0292008b81398022e01e2008b80e48022e085e01c4800ac0ccc002b0af9000ac17ac002b08db000ac11bc002b017d000ac1ffc002b0331000ac0cb4002b0329000ac0bbc002b008b000ac12ec002b0157000ac1054002b0411000ac05c4002b06d5000ac00540353029300d4c2abc03c5017180c2805c60b5201718019805c610960171830782c3a02af033100abc0cb402af032900abc212402af05f300abc2c3c02af0aaf0307400560a160015825d8005610d2001582738005609ca) (ReplayFast.packedGroup 2 0x3c004c000f0af90003c001c002b0329000ac0cb4002b0333000ac17ac002b08db000ac11bc002b07ff000ac05f4002b0181000ac0054011703570045c23cc011700290045c0dac011703710045c022c012b050b004ac12ec012b05f5004ac0784012b084d004ac071c012b05f9004ac1054012b0b0f004ac09cc012b))))
def a6 : List (Nat × Nat) := [(3,0x8f04001fc0cf057824007c02e010007c02200e), (40,0x6781fc0ec07103501900bc05a02a011807c0200088038014004), (120,0xb50100070833c038018), (126,0x2fc04001fc0ac04e013c046011), (171,0x62108f02e80ac04f010007c01c005), (184,0x5d008f02e80bc05602a013009002200f807403600e), (211,0xaa80fe07801f80ae04f010007c0360170088038018004)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x149820880526082a01498424805260b3e014980098052615f2014980a4806ee044601bb8100806ee11b601bb8149806ee0c0601bb83ff806ee006e01bb850d82a120293007f00a4c001c0293008b00a4c10440293041500a4c1ab40293040d00a4c1d7c0293001300a4c2be4029300c700a4c1ffc0293014900ddc12ec037705f300ddc2c7c0377003500ddc0ba403770a8500ddc2ab4143501498000805260352014985b18052601160149835680526081a014983af805260d4e0149834880526012601498341805260bfe014983a2805220353008b00d4c10440353041500d4c21240353059f00d4c069c0353060300d4c2ab4035301f300d4c0ba40353003301ee4069e0d5a01a7850d8069e087601a7801780efa02930af900a4c031c0293008b00a4c10440293041500a4c21240293059f00a4c0614029300ff00a4c2a1402930a1b00a4c180c02930aad00a4c07f4029301fb00a4c0ba4029300e900a4c13b4029300b100a4c1ce4029309bb01ee403fe15f200ff8063803fe0b3e00ff818a803fe006e00ff81ee803fe05d200ff8202803fe0d7e00ff8050803fe09ba00ff8074803fe016200ff8096803fe01fe01498080805260e56014984b2805261226014982b98052608aa0149804b80526072e014984ce80cd2011706ad0045c10340117040f0045c172c01170a1b01ef4001e00fe000780098001e15f2000780008001e000e008b832c8022e0c0e008b820b8022e0822008b8045805260b02014984798052608de014983ff805260bb6014980be805260052014980c08052604e6014982fa805260a66014980a48069e050e01a7815e8069e0b9601a780598069e081a01a782b78069e0d6601a7827a8069e077e01a7801a8069e061a01a781898069e0be601a780d3806a6097a01a98260806a60d7601a98580806a6091201a9814f806a60bee01a980c7806a60a2601a9826a806a612fe01a98148806a600c601a98021820920293041700a4c00a4029305f500a4c14cc0293027300a4c06040293036f00a4c0dc40293036b00a4c05f40293058100a4c0d3c0293035700a4c0d540293060700a4c10440293065900a4c2be4029301a900a4c13d40293014900ddc1394037704bd00ddc17cc0377003500ddc2a14037706b300ddc1034037705cb00ddc220c0377038500ddc0e240377038b00ddc02cc037704dd00ddc0ee40377005100ddc27440377022500ddc184c037701af00ddc2bf40d4101a98208806a615f201a982b7806a60daa01a982e5806a6005e01a981c2806a6071201a981c5806a601fa01a981dc806a600a201a9835d808920293027300a4c06040293019b00a4c007c0293058100a4c0d3c0293035700a4c0d540293041700a4c21240293060700a4c10440293065900a4c2be4029304f500a4c2c04029305f700a4c0524035306b300d4c1034035305cb00d4c220c035302f700d4c0e140353038900d4c0e2c0353058d00d4c02cc035304dd00d4c28cc035303b900d4c0144035302e900d4c264c035300d300d4c0894035305f100d4c1a74035306bb00d4c0ffc035304ad00d4c1354035308ff00d4c202c035308fd00d4c2a9c0353017500d4c06b40353084700d4c290c14a1014982c08052610920149820c805260c2a0149857c805260002014981df80526006a01498186805260626014982f98052609820149824480526031e014980a4806a602fe01a98203806a6016601a9826e806a61326097e80a4c063c02930af900a4c1aec0293051300a4c0ffc0293041300a4c010c029304d500a4c128c0293082500a4c018c0293085900a4c23fc0293058300a4c137402930b0f00a4c10140be1008b83038022e0822008b832c8022e15f2008b80528022e11aa008b804580526029201a980e9806a60b96056e80a4c2be4029300c700a4c11bc0293017d00a4c139c029304e500a4c23540293018100a4c105c0293084900a4c167c0293060700a4c10440293065900a4c01fc02930b6300a4c0054029306b300a4c1034029305cb00a4c220c0293038900a4c0e2c0293038d00a4c1634029300b300a4c0ee4029302e900a4c0f7402930b1f00a4c0ddc0293037f00a4c12f4029309c900a4c09f4029301af00a4c03a40293076500a4c24240293061300a4c1a8402930afd02ed400560b3e0015820c8005615f20015800080056002a014981ff805260d76014980a980526091600948052c105c014b08490052c167c014b06070052c1044014b06590052c01fc014b02870052c0afc014b05cb0052c236c014b02930052c1034014b07ff0052c00dc014b06b305424022e0c0e008b82088022e0cb2008b857c8022e11aa008b80458029603a600a582e5815ba01170af90045c2354011700c70045c105c011708490045c167c011704190045c181c011704110045c19640117007f0045c0004011701850045c2d8c0117008b0052c054c014b048b0052c03a4014b04ed0052c02d4014b00950052c1acc014b040d0052c172c014b08830052c1634014b07390052c0ba4014b098901ee40256018e009581df80256061a0095801b8025602fe0095817480f7201170b630045c2be4011708d50045c105c011708490045c167c011706070045c1044011706590045c01fc011700010045c1aec011703ff0045c12b4011700150045c1acc0117040d0045c172c011708830045c1634011700b30045c1374011702e90045c17c4011703dd0045c2c7c011703770045c130401170a250045c0324011708090045c23fc01170b0f0045c160c011700050045c104c011705db0045c1494011706d70045c144c0911001582568005615f200158063800560b3e001581df8005615360015818a80056006e001581ee8005605d2001582028005601660015826e8005612fe001580528005601920015808f800560ae6001581f6800560c1e0015810b8005608aa0015800a8022e0dd6008b81938022e06560b0e800ac1374002b0af9000ac02cc002b00c7000ac2334002b0913000ac025c002b0397000ac274c0669) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x16580c5805960a16016580c0805960d5a0165850d805960872016581df805961602016581868059607b201658435805960946016580218059609aa016580a380596104a016580138059610b2016580b2806e609ba01b98270808720293007f00a4c001c0293008b00a4c10440293041500a4c21240293059f00a4c1ab40293040d00a4c1d7c0293001300a4c2be40293014900dcc0ca40373032d00dcc0cc40373033300dcc070c037301c100dcc055c03730b0f00dcc236c0373021700dcc12ec0373085700dcc17c40373060f00dcc1ffc0373009300dcc063c037302e900dcc00cc037301bf00dcc1bac037301b900ddc13b4037709bb00ddc2d8c037700a100de4052600fe01498003805260116) (ReplayFast.packedGroup 2 0x5960b020165857c805960002016580b2806ee034e01bb8301806ee03fa01bb80f7806ee037201bb8139807ea02cb008b00b2c142c02cb074500b2c1a4402cb05ff00b2c160402cb0af900b2c000402cb0b6300b2c05940377060300ddc07f4037701fb00dcc02c40b25))))
def a7 : List (Nat × Nat) := [(3,0x4782000fe067824007c02e010007c02200e), (10,0x6732fc15502000e0067821c0fe05601f008003e01b009004401c004), (69,0x2e80240024010), (74,0xd8a55407801fc0ac04f01f00c004001f00d804400c004), (82,0x8f03f815c08703f015809e03e017008003e00e), (127,0xce60fe078038019e07f02b00f806002d014808003e01b0090038016006), (164,0x4782000fe06782400ac03e017008003e00e), (178,0x10007f03dc1e00cf05c02dc1660af055828012c09003f815c07c029010007c036018009004001c004), (211,0x5a804e024003e01b009004000c004), (212,0x9c048015803e01b009004000c004), (220,0x1fc07f03881840bc05702780f803e00e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb009dc181c02770411009dc172c0277040d009dc1acc02770417009dc212402770505009dc0ad40277019b009dc007c0277066b009dc0ba4027705f1009dc140c02770501009dc0dac02770023009dc1e6c027705db009dc03240277097f009dc05d40277000d009dc002402770aa7009dc09ac02770a43009dc04ec029304c100a4c13d40fa500df85b18037e04e600df82b78037e15ba00df80118200200c704230031c0d5c00c703010031c066c00c7001f0031c0d6400c7066b0031c0ba400c705f10031c03ac00c70af90031c1a9c00c7004d0031c1a4c00c706910031c024c00c700d90031c15a400c700b50031c10a400c700810031c037c00c704150031c104400c704130031c0ffc00c705cb0031c271400c70b290031c2cb400c7061b0031c103400c70b0f0031c1acc00c7084d0031c2a6c00c7013f0031c18a400c70ab70031c018c0293018b00a4c051c0293083b00a4c0384060d00df82118037e06ae00df81808037e085200df83358037e05d200df82f88037e109200df82fa8037e0be600df82cf8037e027e00df82c38037e156e00df84b78037e028e00df85878037e060e00df84e38037e01be09588040c01ac010306990040c1f8c010303b5059f40016002600058003800160992000582828001609be00058211800160cd6000581748001600b6000582f8800160a020005827f80016032a0005857c80016000a0081817e8020605f60081819480206065a008182f5802060cb2008180f08020603c60081842080206161e0081820f802060d4e00818026802060d26008183488020610ae008180318020610920081809c8020603b6008180ee8020609060164802dc2be400b70055002dc165400b70b63002dc167c00b70849002dc212c00b70415002dc105c00b7086d002dc03640311000580038001609be00058211800160cd6000581748001601d600058009800160002000580028016e0636005b802d802060c0e0081820b80206082200818424802060b96008182cf80206081a008181ee802060d660081801b80efa00b7031b002dc060400b704df002dc108c00b7066b002dc0ba400b700eb002dc141400b704c9002dc140400b704ff002dc065400b70af9002dc000400b706a7002dc013400b70693002dc1a4400b70093002dc036400b70569002dc020400b706b3002dc0efc00b7030d002dc060c00b70037002dc16c400b70b63002dc11dc00b703dd002dc018c00b700c9002dc101c00b7059f002dc253400b70849002dc212c00b7084d002dc068400b70415002dc215c00b704c1002dc1f4c00b70411002dc104c00b703ff002dc120c00b70a75002dc059400b70a6f002dc04dc00b7060d043f40016000e0005826f800160846000583358001605d2000582f88001601d60005828280016099200058281800160a020005827f80016032a000580098001615f2000580008001610020005818c8001602920005830380016082e000581618001605660005815a80016082200058424800160602000582e5800160b3e000582068001607ba0005835980016077e000580028016e057a005b80598016e00b601b782b4806de085201b784d1806de161e01b78597806de001a0980802dc2be400b700b3002dc026400b70423002dc0b0c00b70301002dc105c00b70849002dc19ac00b702e9002dc17c400b706bb002dc0a7c00b70a9b002dc25fc00b700c9002dc247c00b70919002dc25c400b7005b00dbc0684036f00bb00dbc0b1c036f030700dbc2a9c036f0a55047c400160846000583358001605d20005820b800161092000582cf8001607ba0005857c800160132000580cf8001601d600058303800160822000582e580016081a000582f880016030a000585b18001604e600058135800160abe000585208001604ae0005800480016161e00058002806de0c8a01b78057806de0f1a01b7801d806de123e01b78163806de107e01b780c5806de09ee01b7800e806de0f9201b780a5817da0293031900a4c05f4029304df00a4c108c0293066b00a4c0ba4029300eb00a4c1414029304c900a4c06540293000100a4c1a9c0293004d00a4c1a4c0293069100a4c024c0293056900a4c03640293008100a4c1acc0293014900dbc06dc0377084900ddc17d4037705f300ddc167c0377013f00ddc215c0377041f00ddc2adc0377048300ddc051c037703eb00ddc059c004d01b7857c806de016a01b780ca806de0d2201b78349806de009a01b78353806de02fa01b7826f806de084601b78335806de05d201b78282806de099201b78281806de0a0201b7827f806de082a01b78209806de07fe01b78594806de13ae01b7854d806de165a01b784cb806de00c601b78064806de10ae01b781b1806de07ca01b783cd806de090601b780b2806de109a01b7816a806de0b3e01b78591806de07ba01b7820f806de119601b7805d806de15c2044880b2c04fc02cb0ab700b2c1f9c02cb018b00b2c052c02cb082500b2c010c080101498353805260be20149857c8052616c601498139805260abe014980c480526082a01498424805260bea014982cf80526154e0149809f80526083e014983d88052602aa07cc806cc013401b306a7006cc13c401b3071b006cc215c0bf1000780098001e15f20007803f8001e000e00d9835680366081a00d983af803660d4e00d9802680366011600d9820880366082a00d980a4803660b0200d984798036608de00d980be80366005200d982fa803660a1600d9809f803660e3600d98049803660d0600d9855b803660c6600d98241803660fce00d981f58036601b2016580e180596036e016580df8059604e6016580dc806f201b3007f006cc022c01b30411006cc105401b30581006cc11bc01b30029006cc17d401b3036b006cc05f401b307ff006cc23cc01b30357006cc212401b30af9006cc061401b30165006cc108c01b30201006cc07c401b30569006cc2d9c01b30301006cc180c01b30273006cc10a401b30a1b006cc088401b3062b006cc03640c4d) (ReplayFast.packedGroup 3 0x95d002dc208400b70801002dc010c00b7017d002dc0f6400b7014b03f340016000e0005826f800160846000583358001605d2000582f88001601d600058301800160a0a00058264800160a06000582808001609fe000580ca8001600260005857c8001600020005802d80016000a006381ac8018e00c600c9832c803260c0e00c9820b80326056600c9820880326109200c982e580326081a00c9835980326077e00c9806f80326057a00c9805980326027600c98400803260ade00c9818680326101600c98064804c61222013184aa804c60f36013182c2804c6058a0131850c804c6033a013182ed804c60a4201318098804de026e0149827a819f2027700b3009dc0d64027704df009dc108c0277))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8b002dc083400b70227002dc070c00b70213002dc086400b70a1b002dc104400b70743002dc1a9c00b7004d002dc024c00b70301002dc04fc00b70857002dc0efc00b70415002dc182c00b70569002dc2adc00b70483002dc212400b70429002dc062c00b70147002dc167c00b70b67002dc0c1c00b70595002dc038400b70811002dc03e400b7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x130002c001c000b01950002c13fc000b05010002c140c000b04df0002c1324000b05050002c108c000b066b0002c03ac000b02e90002c180c000b0005002dc07b400b7) (ReplayFast.packedGroup 0 0xb0af90002c0004000b))))))
def a8 : List (Nat × Nat) := [(2,0x11e08003f819e090017008003e00e), (64,0x2000e106d833c15e0a0), (108,0x19e0af050821c074036), (111,0xba05a82d304782000e1067821c0bc057010007c01c004)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b82cb81b6200a7050d0029c215c00a70ae90029c2be400a707ff0029c014c00b7058d002dc0ba400b70b1f002dc105400b70411002dc1b5400b707fb002dc00cc00b7084b002dc0f740b3d005383ff8014e0a1a0053842b8014e0dce005385748014e00fe0053857c8014e0c06005380038014e00b6005382858014e00a600c981df803260d6600c9821d80326087200c983fd80326121205f8802dc2be400b70ae9002dc143400b70857002dc1ffc00b70007002dc180c00b706e7002dc013400b7007f002dc1ad400b706d9002dc016c0193071b0064c014c01930a850064c15bc019306b30064c172c0193043b0064c10e4019304110064c17840829000781948001a00b7004d002dc14d400b70693002dc180c00b7050d002dc215c00b706e7002dc2ba400b70695002dc1ad400b70af9002dc2c9c00b70a79002dc1ecc00b707b5002dc065c00b70007002dc0ff400b706b3002dc10ec00b70439002dc1fec00b7090902fc4001e0abe000781988001e02ae0007820a8001e0822000780b881b52000b0af90002c0014000f07ab0003c005c000f0007002dc137c00b701ed002dc080400b70603050d4001e15f2000780028001e002e000781e68001e0a92000782068001e0ebe000781e58001e0f56000781e28001e0b6a000780458001e1436000782088001e0c060007820a8001e0642000781928001e0402000780648001e03360007800f8001e000e005b82738016e0a16005b80408016e0bea005b80fd8016e0052005b80848016e09ba005b840d8016e024a082a8003c0014000f0af90003c005c000f07ab0003c0f14000f05b50003c286c000f06030003c0804000f00c90003c066c000f001f0003c05dc000f03cd0003c0f2c000f009d0003c001c00b70aad002dc0ba400b705f1002dc022c00b70411002dc105400b70849002dc152400b7040d002dc1d7c00b70691002dc024c00b70743002dc17fc00b701fd002dc1d1400b704ed002dc016c01b30963006cc036401f301fb007cc26dc01f3055d007cc204c01f300dd058740366143600d983018036616c600d9804080366143e00d9827880366006200d9842b807e201930af90064c005c019303c50064c16d40193008b0064c1044019304150064c21240193059f0064c1eac01930a1b0064c180c019303890064c0e2c019303b90064c2ab4019302e90064c03ac019303250064c0c8c019303cd0064c15240193040d0064c1d7c019303cb0064c0f74019300c9006cc139401b304bb006cc17cc01b30039006cc045401b30835006cc049c01b307a1006cc196c01b30471044a4032602ee00c981e68032615f200c981e2803260f5600c9800b80326079600c9804e80326000e00c982da80326143600c985568032605d200c9804580326082200c9820a80326109200c982cf80326083e00c980aa8032607ba00c9830180326064600c982a480326081a00c983af80326009a00c9834880326012600c983a1803260bfe00c980fe803260e8a00c9827680326019200d980fd8036600c600d984b180366002600d980be8036603f200d9842b80366090600d982788036601b200f982fa803e6004200f98252803e6143a00f98070803e609aa00f981ec803e601f2013182988287a01f30135007cc2bb401f307e9007cc29d401f30a3b007cc29f401f303b104614038609da00e181e580386078a00e1842f8038613b200e181ba8253201b3013f006cc2adc01b303eb006cc051c01b3016700134032609da00c982da80326011600c9820880326082a00c98424803260b3e00c9850d80326155a00c981748032607ba00c983018032601d600c981918032615f200c9800080326034a00c985b18032604e600c980d480326143e00c980f78032612c600c98009803260a6200c9801080326094e00c9806c8032610c20b108003c16d4000f0a1b0003c2ab4000f02e90003c17c4000f06030003c0c94000f03210003c022c000f04110003c1054000f05490003c1034000f075f0003c001c0193019b0064c007c01930a6b0064c032401c304e70070c142c01c30b3f0070c17d401c301fb0070c00a401c301090070c137401c3081b0070c0494105500c980cd80326003e00c9820880326082a00c984248032615f200c9857d803260d2600c98348803260e8600c980fe803260bbe00c982ff8032609da00c980648038603f600e184db80386126200e184098038601ba0b0e8064c2c4c0101005b850d8016e0c06005b81008016e0046005b84e88016e143a005b8139807ea000f05b50003c022c000f04110003c1054000f08490003c167c000f0a1b0003c2ab4000f02e90003c180c000f03250003c0c8c000f05490003c1034000f075f0003c2be4000f03dd0003c001c00b701fb002dc137400b70063002dc016c019304bb0064c17cc019301150064c2b241069006381bb8018e06fe09c8802dc16d400b70a1b002dc180c00b70389002dc2bec00b701fd002dc03ac00b70385002dc2be400b7008b002dc104400b70415002dc212400b7059f002dc1a4400b705ff002dc1d0400b701ff002dc1a4c00b705df002dc1d0c00b704dd002dc0c8c00b7004d002dc258c00b7017d002dc004c00b701f9002dc296400b7062d002dc016c00c708570031c13dc00c700270031c120c00c704f10031c050400c705f50031c008400c704a50031c287400c700630064c287c019300bd0064c14c40193085f023e4018e148e006385808018e0f4e07c8802dc286c00b70603002dc0c7c00b70323002dc28f400b70169002dc2a4400b707c5002dc287c00b701ad002dc14c400b70811002dc03e41041001380c98004e022a0013825582822000f0a1b0003c180c000f00eb0003c022c000f05490003c1034000f075f0003c2be4000f00010003c0694000f0b630003c09cc000f0b150003c06a4000f0a1f0003c07bc000f01fd0003c258c000f00210003c13b4000f01f70003c142c000f06910003c1d0c000f0b130003c1d34000f05ff0003c129c000f0b110003c14c410c1) (ReplayFast.packedGroup 3 0xf981c6803e60b1a00f98143803e603a600f9810b803e605d200f98376803e616c600f98447803e607ba00f9828a803e616a200f98058803e601d200628052c0014014b00d90052c105c014b08490052c181c014b06590052c01fc014b01790052c2be4014b00010052c1034014b06b30052c0ff4014b03bf0052c15bc014b00a5007cc1bb401f30a2b007cc12fc01f30b63007cc139401f3018f007cc145401f303ff007cc03fc0d0900d9857c80366000200d982868036615d200d983738036610ae00d9802d8036600aa00d982378036600a600d9801180326019200d98124803660ff602528064c10dc019306030064c172c0193043d0064c1044019307fb0064c17cc0829005b85aa8016e096e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x313003cc2c0400f30a8d003cc1f4400f3067d003cc17dc00f3014f003cc05ec00f3015b003cc128c00f30043003cc135400f307cd003cc209400f30143003cc01e401f307ad007cc209c01f3019101e4402960ffe00a580028029601b200a5820b80296109200a5820c802960c2a00a582cf802960c0e00a582088029615f200a58052803e60b96) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4e5003cc05e400f304f3003cc1a1400f3018f003cc14cc00f30181003cc196400f306b5003cc103400f306b3003cc0ff400f303bf003cc15bc00f3012f003cc0c3400f3) (ReplayFast.packedGroup 0 0xf30607003cc1b9c00f3051d003cc0ffc00f3))))))
def a9 : List (Nat × Nat) := [(2,0x8f04001fc0cf04800b804001f), (3,0x8f02e813805e02b013c04402000f806c01c005), (9,0x10007f03701780b603e01d80b405401a), (41,0x47819e0af04881780ac03e010007c01c006), (45,0x100070833c15e091), (49,0x7f03701840bc05b028013c03e01b), (60,0x16982000fe06b033c16e0ae04c825812202e00f806c024006), (82,0x4782000fe06781780ac03e017008003e00e), (100,0x8f02e813809802f007c03000e), (108,0x23c10007f033c15e09101f008003e00e), (112,0x3f81c40c205b02780f8078038018008003e00f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8168080c1a54020306b50080c2d54020304b70080c2b8c020303ad03e7403e6033600f9800f803e60b1a00f98174803e60be200f981c5803e6071200f981dc803e601d600f981c6803e6082e00f98424803e60c0e00f980bc803e60dda00f98515803e6097e00f985b1803e609ca00f980c7803e60a2a00f981ff803e60d0a00f98441803e60d9a00f98141803e6136e00f982a5803e6125e00f9806e82c3a01c3019b0070c007c01c306070070c104401c300230070c176c01c306e70070c09cc01c304e50070c220c01c306cd04e84034615f200d1803c80346078a00d182da80346000a00d1805180346079600d183d5803460d6600d18019803460c7200d182c68034605d200d1820b80346109200d182cf80346050e00d1804e8034607ba00d180688038603a600e180318038616c602808068c2be401a300790068c0f1401a305b50068c001401a300a30068c0f2c01a307ab0068c1acc01a300330068c18e401a3058d0068c0ba401a304170068c212401a3059f0068c107c01a303dd0068c17c401a3038b0068c0e2401a303b90068c0a1c01a3038d0068c0c8c01a306070068c104401a3040d0068c027401a306950068c05e401a309630068c03e401a302610068c049c01a3027f0068c034401c305db0070c1ee401c306e70070c13cc01c308750070c220c01c304e50070c063c01c3051d0070c1a1401c302830070c02f401c304dd0070c0ffc01c3047d0070c034c01c301010070c1e6401c3054b0070c0374161d00d180be80346082e00d18424803460b3e00d1857c803460c7200d182c68034605d200d181ee8034601d600d1830380346013a00d180bc80346004200d182fa80346097a00d180688038609e200e180c7803860a3a00e1828a803860d0a00e181ff80386050600e18253803860a6200e182768038610c200e18070804be162202808068c2be401a306390068c163401a302e90068c105c01a308490068c167c01a3041f0068c0f7401a307ab0068c1acc01a3040d0068c04bc01a308830068c137401a300bd0068c12f401a30af90068c18e401a303250068c0c7c01a3009d0068c0f2c01a304730068c0f1401a3047d0068c276c01a3012b0068c0344026300d70098c04340263082b0098c1e14026301b30098c11c4026302830098c04c4026704870099c0f240267014b0099c17dc026704cf0099c134c0267001d0413404c606420131818f804c60d2a0131835a804c602f201318342804c60f9e0131824d804c6094e013180b98208a025f06a504514049e0716012781c48049e0772012780758049e050e012781c68049e15f2012782c78049e022a01278093804be1592012f832d804be0cba012f829d804be09ba012f8387804be0fee0280807cc05f401f30af9007cc18e401f3058d007cc0ba401f30417007cc212401f3059f007cc107c01f303dd007cc03ac01f30287007cc0e2401f30385007cc0c8c01f30607007cc104401f307ab007cc1acc01f3040d007cc027401f303cb007cc0f1401f30695007cc1ad401f30179007cc1bb401f30a2b007cc12fc01f30b63007cc120c01f304e5007cc13ec01f3018f007cc147c01f30515007cc0ffc01f30685007cc220c01f307a5007cc0a0c01f30b41007cc004c01f30741007cc09fc01f30785007cc03e4025f05db0097c0494025f012f0098c2a3402630159033e40496097e0125852e804960f66012585528049602660a48807cc05f401f30417007cc0f2c01f30021007cc129c01f305f5007cc038401f304d5007cc17dc01f3014b007cc1fac01f303c9007cc058c01f301b3007cc0a1401f3099f04b4400ce15f200338286800ce15d20033802d800ce0dce0033842b800ce014a0033806c800ce01d600338211800ce006600f980cd803e601f2012584b180496024a01318208804c6082a013182f9804c60bea01318018804c604ce013182f6804c601720131826e81e3a024b019b0092c03ac024b04230092c103c024b06d50092c2b74024b00310092c0a34024b05f90092c02e4024b04dd03c7403e6005200f98011809420067058d0019c0ba40067050d0019c215c00670ae90019c03e4006700390019c1054006704110019c1b54006700330092c00c4024b03dd0092c167c109500398424800e60be6003982cf800e6007203dc807cc163401f302e9007cc0e2c01f30389007cc0ee401f3038d007cc0c9401f3031f007cc0c8c01f3050d007cc215c01f300a5007cc21a401f30ae9007cc1b9c01f307a9007cc2b9c01f3004d007cc1a5401f306b5007cc05e401f30af9007cc258c01f30125007cc121401f304e3007cc139c01f3088b007cc1b2c01f30753007cc089401f307a5007cc13b401f30a31007cc1f6c01f300f90098c2124026305f30098c17d40263059f0098c0084026303dd0098c004c0499012582c68049605d2012581c5804960712012581dc80496071a0125819280496063e01258191804960a1a0125842b80496014a012584348049615d201258373804960f520125857380496009a0125835a804960d260125836c804960f4a012582438049609de012583c3804960fb6012581128049609da012585188049601f201258424804960be6012582fa804960b3e012580108049607ba012580098093201f30415007cc100401f30411007cc0ffc01f30413007cc128c01f304d5007cc103c01f306d5007cc217401f30add007cc0074104d00d98206803660c0600d982e580366087600d9821c80366082200d9820a803660be600d982fa80366006200d980108258a014b050d0052c0134014b06b50052c142c014b0b270052c1c6c0db100798002801e615f20079806c801e6082e00798424801e60b3e0079803c80296018e00a5815f8236a00f30005003cc036400f30607003cc104400f30417003cc01fc00f30af9003cc000400f3046f003cc1ffc00f3017d003cc029400f3019b003cc23cc00f30029003cc176c00f305f5003cc21d400f30273003cc01e401f305cb007cc220c01f30287007cc06e40505) (ReplayFast.packedGroup 3 0xcb006bc139401af04f1006bc063c01af051d006bc145401af0685006bc0ffc01af0283006bc14c401af04ed006bc035c024f09b70093c152c024f092f0093c0374161d00d780c78035e09e200d780758035e050200d7837f8035e162200d781278035e094e08608065c0a1c019700f90065c09840197019b0065c03ac019703250065c0c7c019704170065c2be4019706e70065c093c019701010065c220c019704dd0065c02e4019705850065c1e3c0197012b0065c032c01af00d70093c17d4024f05dd0093c12f4024f01b50093c049c025f04ef0097c1f7c025f014b0097c17dc025f04cf0097c134c025f001d04134049e0d2a0127835a8049e02f2012783428049e0f9e012782538049e02e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaf90018c01e4006303c50018c1eac006300a30018c0f2c0063009d0018c16d4006306b30018c1034006300330018c181c006304170018c18e4006308490018c0e240063038b0018c0e340063058d0018c0a1c006300eb0018c0ee4006302e90018c17c4006300d10018c0384006309630018c0604006300f90018c0984006300310065c09fc0197) (ReplayFast.packedGroup 0 0x6300050018c05e40063))))
def a10 : List (Nat × Nat) := [(24,0x8f04001fc0cf01f00b804001f), (28,0xddc62105d015803e01b), (82,0x6782dc15e091), (108,0x15fc23c0ba05b027013004f01f008804001f), (128,0x100070833c160091), (146,0x7e834017609d04c824411c086)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1857c8034601e600d182d380346098a00d1800c8034600fe00d180c6803460cb200d18000803460d6600d182a480346077e00d1824680346159e00d1801b8034613ea00d182a180346033200d1805680346015e00d1805a8034608ee00d1843d80346110a00d1808d8034608be00d1858780346080e00d181b18034606ca00d1817080346109200d183358034600ba00d1835d80346084e00d1846e80346082a00d181ff80346086600d1821080346035a00d18258820ca019b06030066c0014019b0af90066c03cc019b05a70066c0604019b04c50066c0064019b007f0066c0634019b06590066c0004019b0b630066c09cc019b055f0066c069c019b00cb0066c1034019b043b0066c10e4019b05cb0066c00bc019b097d0066c2424019b04110066c15b4019b04150066c2124019b05f50066c167c019b03dd0066c0ba4019b00d10066c035c019b00cd0072c17fc01cb04ed0072c1aec0d7d00d1857c80346015e00d1805a8034607f200d1835f8034606a600d1835d80346086205fe8066c19ac019b04bd0066c1034019b05cb0066c1044019b04150066c2124019b06030066c09cc019b04390066c2d8c019b043b0066c1234019b0af90066c03cc019b00cd0068c1afc01a300d10072c13bc01cb00e10072c062c01cb07c90072c037c01cb014b0072c134c0c0900e1835f803860b1200e1807980386031a00e1829f80386157200e184fd8038601f600e1809180386042e00e183708152a01bf04bd006fc1f2401bf07c7006fc052c01bf01b5006fc181401bf04cf04ec4035e085e00d7829e8035e023e08848068c1a6401a3006b0068c109401a307f70068c1f8c01a304210068c102401a301a10068c14bc01a304c70068c263c01a309e70068c218c01a3021703a340336081a00cd82e5803360c0600cd85b180336087600cd8139803360d7600cd8578803360bfe00cd8511803360a6200cd842a814f2019700010065c0634019706590065c131401970af90065c00640197007f0065c180c019705a70065c2d8c019701a70065c1234019706b30065c150c019703fd0065c0efc019700690065c15bc01970acf0065c0c340197002f0065c060c019705cb0065c02d40197064d0065c03c4019702e90065c1afc019700030065c2bc40c0100b78002802de15f200b78079802de0b4e00b78262802de003200b7803f802de031a00b780c2802de016e00cb81918032e064200cb82c68032e0f8600cb81748032e00d200cb806a8032e024600cb801c8032e082a00cb82088032e011600cb82468032e017a00cb826e8032e0b7200cb82ba8032e12a200cb84668032e016600cb83918032e08f600cb82fd8273a017b0af9005ec169c017b058d005ec0ba4017b0039005ec1054017b0411005ec103c017b06d3005ec0064017b00bd0065c212c0197028d0065c167c01970b630065c0f7401970adb0132402f615f200bd8557802f60ff600bd823b802f6087600bd85b18101a016f0005005bc2be4016f00f3005bc169c016f04c5005bc0064016f007f005bc0634016f0659005bc0004016f0603005bc0054016f0aaf005bc00d4016f0011005bc15b4016f03bf005bc0694016f04dd005bc1acc016f0a1b005bc1034016f048d005bc02cc016f05cb005bc1044016f0415005bc2124016f0b1f005bc1064016f059f005bc0ba4016f066b005bc028c016f0153005bc1aa4016f094b005bc25bc016f057301fc4028e15f200a3834e8028e0d7600a382138028e0bfe00a382108028e021e09fe803cc2be400f300b3003cc069400f30097003cc275406690031826e800c6031a0031832c800c6070e003184e0800c60ae6045c800ac0004002b05f3000ac212c002b0415000ac1044002b008b000ac172c002b040d000ac1acc002b03fd000ac15bc002b0b63000a400460c06001183fd80046006a001181df800460d6600118206800460876001182e58004616c60011820880046080a0011801c81052000b0af90002c0004000b00050008c05e4002300310008c0654002304ff0008c1404002305030008c137c002304c90008c1414002304230008c19ac002300eb0008c0ba4002306030008c17c4002300330008c1964002306070008c105c002302390008c0b0c002302b30008c0ad4002304110008c2124002306390008c0c04002305cb0008c167c0023040d0008c1654002306b30008c0ff400230011003cc0d5400f300df003cc0af400f300790051c13c40147051d0051c1454014706850051c0a7c014705690051c2d9c014704290051c18bc01470aa70051c2c3c014706170051c02dc014709550051c0374014709bf0490401e615f200798211801e60cd600798174801e6082e00798424801e60b3e007982ca801e601d600798303801e60822007982e5801e604720079831c801e60cb200798373801e60dda0079812b801e60ade0079801182002002306590008c0004002302390008c108c002300eb0008c181c002304110008c172c0023040d0008c1acc002303bf0008c0ff400230af90008c19ac002302e90008c105c002308490008c167c002305950008c0b0c002303010008c18e4002305f10008c05e4002303dd0008c107c002300370008c01e4002304830008c13c40023051d0008c1454002306850008c0a7c002305690008c2d9c002304290008c028c002302bd0008c0044017b0b0f005ec0374017b099d005ec18f410250011804c800460b7a0011805d80046002200bd807282492014701390051c1a54014706b50051c2d54014706a50051c0ecc014707b30051c0ea407d500798211801e60cd600798174801e6082e00798424801e60b3e0079820f801e60272007981ee801e60be200798075801e60d2a0079835a801e60dce00798376801e602020079812b801e604d6007982af801e6057a00798587801e6017a0079847b801e6019a00798416801e6105e007980ba801e6003a007983d9801e61116007982fb801e6075200798243801e6029607e68019c1434006700a50019c215c0bf1) (ReplayFast.packedGroup 3 0x1ad008fc12c40f21011b82208232201f3018d007cc196401f306b3007cc152401f303bf007cc02cc159d00d1830180346016e00d180028034615f200d18079803460b4e00d1826280346003200d1803f80346031a00d1832c80346000200d1806680346080a00d182f88034601a200f98206803e60b9600f98208803e6082a00f98424803e6083200f982cf803e60c2a00f981ee803e6083e00f98203803e6006e00f981be803e606fe00f98335803e6077e00f98223803e6143600f98072803e6128e00f984a1803e602a600f98337803e60d3a04268072c123401cb0af90072c048c01cb01290072c27ac01cb0b0f0072c286401cb00ad0072c053401cb09130072c2114066900d18202803460be2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x310094c15b40253011b0094c01e4025300d70094c17fc025306bb0094c0284025300e10094c28141179012783358049e15f2012780598049e091a012782088049e082a012784248049e098a0127800c8049e061a0127808f8049e0a8e0127807a80282023f0af9008fc0174023f069d008fc1aec023f0427008fc2374023f05ff008fc1084023f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf30093c169c024f04c50093c0064024f007f0093c0634024f06590093c0004024f048d0093c02cc024f00630093c0f74024f02e90093c049c025304450094c111c0253) (ReplayFast.packedGroup 0 0x93c1044024f04150093c2124024f059f0093c1374024f00050093c2be4024f))))))
def a11 : List (Nat × Nat) := [(2,0x4782000fe06780b804001f), (8,0x4782000cf05d01800bc05601d808803e01b009003800c004), (10,0x40019e0ba04801fc0ac03e01d008804001f00d804801c004), (24,0x3f81b80ce06102f01680ac05001800bc0440200090038014006), (25,0xcf0578244074036), (60,0xa3033c10006603081780ac047018004401c006), (81,0xed65d108003f81e20cf05802000fe05e01f00ec05e00e), (91,0x8f04001fc0cf05d02c012007f02f015804001f), (94,0x8f040019e0ba03001780ac02f011808003e011), (101,0x57e08f04001c20cf04801b80bc056017808804001f), (102,0x23c10007f038419e0bb04801fc0c005e02b008804001f), (104,0x11e08003f819e0b004801fc0c005e02b008804001f), (107,0x4000fe06e03201780a004f016807402200e), (111,0x17e41780bb05b82a813408003f81b80bc03e01e00c0040019), (112,0xe060fe07802000fe06402f014009e03e01800bc05400e), (114,0x35819cc2fe14606b833c0dc05e02b012807c02f010004401c006), (124,0x2bf02400dc06102780f805e02000d804801c006), (141,0x5a01d008803801b009002800c004), (143,0x3b597442000f106782c00fe030017803801800b), (147,0x174423c10007f033c16007f03081780ac03a011008003e011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5783f98015e01d6005781908015e09e2005782d38015e0302005780c68015e017a0057802b802de036a00b781bf802de08ee00b781ee802de111e00b782cf802de00d600b7834c802de16c600b78139802de084a00b783fb802de109200b78337802de081200b7820a802de13ba00b78081802de082200b78426802de081e00b7836a802de15ba00b784b3802de098e085a802bc063c00af04c5002bc2be400af00f3002bc1fcc00af0123002bc01a400af038d002bc085c00af0389002bc0e2c00af03b9002bc03ac00af04f1002bc250c00af0947002bc14ec00af0225002bc1fdc00af06bb002bc144c00af088f002bc09ec00af0275002bc185400af08ff002bc160c07f50015801580056031e0015827d8005609ca001580028005615f200158079800560b4e001580c08005600320015831080056098a0015803f80056031a0015832c8005600020015830180056016e0015826e8005601f200158206800560b960015820880056082a00158424800560b3e0015802b800561436001581fe80056077e001582a180056006a0015818980056006e0015806a8005601f60015809180056002a00cb81ee8032e0aea00cb85a18032e110a00cb84a88032e05d200cb82288032e08b600cb835f8032e036a00cb835d8032e0a2600cb83e38032e0bfe00cb83008032e14e600cb80d58032e0f9600cb82588032e10b600cb84d38032e094e08ca802bc063c00af0005002bc2be400af00f3002bc169c00af0019002bc02cc00af00570065c0c34019703130065c11ec01970069029f4015e00ae00cb82088032e082a00cb84248032e0b3e00cb857c8032e000a00cb80798032e0b4e00cb80598032e00c600cb81ee8032e05d200cb826e8032e031e00cb82628032e003200cb803f8032e031a00cb832c8032e000200cb82228032e088e00cb82b68032e023600cb80188032e00f200cb82e28032e0bfe00cb835d8032e014200cb80708032e140a08bc802bc2be400af0005002bc03cc00af05a7002bc02cc00af0063002bc104400af0415002bc212400af059f002bc106400af04dd002bc069400af018f002bc006400af0621002bc131400af007f002bc063400af0659002bc000400af0185002bc00d400af043f002bc15b400af00570065c054c0197094b0065c1cec0197096f05874015e031e0057835d8015e0a26005782ff8015e0c020057802b8032e138600cb82558032e134e00cb82538232a016f0603005bc0014016f0af9005bc169c016f04c5005bc0064016f007f005bc0634016f0659005bc0004016f00d1005bc0334016f0405005bc02dc0197008b0065c286c019704110065c0efc019704150065c00dc019708490065c0f740b3d00b7857c802de000a00b7800c802de098a00b780c6802de0cb200b782d3802de01a200b78066802de080a00b78015802de016e00cb80658039607ba00e58206803960b3e00e582e580396109200e5820a8104201a3007f0068c000401a30011000a4032e08ee00cb80c78032e09e200cb82728032e090600cb857c8032e01e600cb82d38032e030200cb800c8032e0c4200cb80be8032e098a00cb803f8032e031a00cb832c8032e000200cb83598032e019600d184fa80346077e00d182a180346080a00d1843d80346080e00d1844280346159e00d1818680346030600d180348034600f600d181ee80346015a00d180578034602fe00d18326803460b3e00d1822f803460d7600d1828980346109200d1815380346052e00d180018034604b200d1858080346080200d182518034609aa00d1802182412016f002b005bc063c016f0005005bc2be4016f00f3005bc169c016f0019005bc1884016f04c5005bc01fc016f018d005bc1964016f0001005bc067c016f0037005bc2abc016f037d005bc0dfc016f001f005bc0efc016f0447005bc0054016f06b3005bc0334016f040d005bc1014016f05cb005bc17c4016f0411005bc1054016f0849005bc1064016f00e5005bc1854016f0947005bc235c016f0407005bc1afc016f06bb005bc144c016f05ff005bc1804016f0083005bc1504016f0069005bc23fc016f058305874020e0366008382728020e0906008380be8020e030e00838041802de07d605f48015c001400570af90015c03cc005705a70015c1314005700190015c01fc0057018d0015c0344005703230015c0c84005703890015c0e2c0057038d0015c1634005700eb0015c1f0c005703b90015c085c005702e90015c01a4005700d50015c048c005701270015c0dfc005704770015c0f740057059f0015c2124005704150015c10440057002b005bc022c016f088f005bc1234016f00b3005bc1374016f05b9005bc15d4016f0547005bc17ec139d002b8068800ae0b1a002b8174800ae000a002b857c800ae0b4e002b800c800ae0642002b81c6800ae01d6002b81c4800ae0716002b81dc800ae0646002b8079800ae0f86002b8091800ae024e002b81bf800ae07ba002b82cf800ae1092002b820a800ae0822002b8207800ae036a002b8034800ae016e002b80c0800ae0c42002b8262800ae00fe002b80c6800ae0cb2002b8000800ae16c6002b8139800ae0352002b82e0800ae01fa002b836a800ae15ba002b835d800ae1212002b8112800ae109a002b8276800ae016a002b84b3800ae1012002b80158216a024f0af90093c03cc024f09430093c261c024f066f0093c11c4044900d1805b80346032600d180028034615f200d18079803460b4e00d1826280346003200d1803f80346031a00d1832c80346000200d183018034601a20127807c8049e081a012782e58049e08220127820a8049e1092012782cf8049e024e012b850d804ae077e012b801b804ae07ba012b8174804ae0b12012b8094804ae095e012b8261804ae0bfe012b835d822520253066b0094c001402530af90094c169c0253018d0094c1964025300010094c0efc0253030d0094c1044025304150094c2124025300f30094c1314025300190094c150c0253011f0094c03ec0141) (ReplayFast.packedGroup 3 0x43b0015c172c00570b630015c1044005705870015c10540057059f042440056000a001582628005615f20015800c8005600fe001580c680056030a00158079800560056001580c780056002a005781908015e0b1a005783f98015e05d2005780348015e01aa005780918015e00ae00b7826e802de0aea00b784a8802de119a00b78391802de0b3e00b782fd802de109200b782b3802de082a00b78208802de011600b782dc802de139e047a802bc005400af002b002bc001400af0af9002bc169c00af04c5002bc006400af007f002bc063400af0659002bc000400af0057005bc06a4016f0b6300fd4015e0b1a005781748015e071a0057810b8015e031e005780028015e098a0057857c8015e01e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b8000800ae00560057823b8015e07ba005782038015e0b3e005785b18015e1092005780c18015e082a005781df8015e0822005782e58015e081a06b28015c108c005700eb0015c180c005700050015c2be4005705a70015c1314005700190015c01fc0057018d0015c1964005700010015c00dc0057097d0015c0efc005706b30015c10340057) (ReplayFast.packedGroup 1 0x2b8211800ae0cd6002b8174800ae01d6002b8002800ae15f2002b82d3800ae098a002b800c800ae00fe002b80c6800ae0cb2))))
def a12 : List (Nat × Nat) := [(10,0x23c10007f033c12007f02f015804001f), (21,0x23c10007f033c0fc06002f015804001f), (65,0x62105881dc04e017), (147,0x76b3a085f81fc0cf05801fc0f407202f00bc04c00e), (148,0xe065d12aa04782000fe06782c00fe06102f00c004001f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x458479801160b4e0045803f80116031a0045832c8011600020045830180116008a00d1826e80346119a00d1807c8034613a200d1809180346081a00d1821c80346016600d182e580346143600d180d380346082200d181df803460a8600d1827a80346082a00d1801a80346031e00d182fa803460be600d1829980346098200d1825e81222008b06030022c0014008b0af90022c03cc008b00150022c066c008b001f0022c0064008b06210022c0dc4008b05a70022c0604008b04c50022c01fc008b018d0022c1964008b00010022c011401a304e50068c13ec01a3018f0068c034401cb0a1b0072c069c01cb03fd0072c0efc01cb05430072c2d8c01cb00350072c048c01cb02150072c235c01cb09650072c20ac01cb01b50072c086c01cb04950072c1f1c01cb06bb0072c087c01cb0a730072c0574129100d180c78034609f600d18272803460c0600d180028034615f200d1807980346003200d183108034606e200d182628034611e600d181ab8034606aa00d182d38034600fe00d180c6803460cb200d180008034601a200e5820880396082a00e5842480396083200e582cf8039600ae00e5830a803960d6600e5821c8039604e600e5820280396080e00e582f88039601ca0117835d8045e0a26011782ff8045e0c02011782e28045e0196011780348045e12ea011783188046a01a306030068c001401a30af90068c03cc01a3019b0068c007c01a300190068c188401a303710068c131401a308f30068c0d3c01a303570068c169c01a301810068c01fc01a3018d0068c196401a300010068c061401a305cb0068c2b7401a30ab10068c103401a302730068c02a401a301230068c1acc01a304050068c18ac01a308d70068c20ac01a309cb0068c0ff401a303bf0068c015c01a303f50068c06d401a304950068c1b5401a300350068c185401a305fb0068c212c01a304070068c1f1c01a300e50068c1dc401a306bb0068c057401a309490539401160c06004580028011615f20045800c801160c420045800a801160052004582628011611e6004582d38011600fe004580c6801160cb20045800080116008a00d182a480346143600d180d380346087200d181df8034616c600d1827a80346006a00d1810780346042a00d1829980346098200d1825e81222008b06030022c0014008b0af90022c03cc008b00190022c1884008b03710022c1314008b08f30022c0d5c008b03550022c169c008b007f0022c0004008b048d0022c011401a304110068c105401a308490068c106401a3059f0068c185401a300570068c1acc01a304390068c09cc01a304050068c101c01a3066b0068c039401a300d1008bc0c34023d00e582c480396091a00e5807980396042e00e5826280396003200e580c6803960d7e00e5827680396016a00e583288039613ba00e582a58039611a600e582a280396072a072e8068c063401a306590068c2be401a3069d0068c1aec01a304270068c17fc01a3066f0068c10c401a300a3008d4015e091a0057857c8015e0032005782628015e11e6005780c68015e0cb2005784e58015e0a86005785078015e01e2005780568015e015e005782028015e0be20b0e8022c1234008b06030022c2be4008b00190022c1884008b00290022c1314008b08f30022c169c008b007f0022c0634008b06590022c0004008b01850022c172c008b0add0022c2ac4008b040d0022c09cc008b00a90022c1acc008b04050022c18ac008b09cb0022c0efc008b05f10022c02b4008b00af0022c1b54008b00350022c2c3c008b04f50022c212c008b084d0022c1304008b04bd0022c14cc0911001580028005615f20015800c800560c42001580be800560b4e001582628005600fe001580c6800560cb20015800080056002a00458211801160cd6004580758011605d2004583018011600560045805b80116091a004580598011600ae004582418011609ca004580688011607ba004582cf8011610920045820a801160822004582e580116081a004583598011601f2004581df8011608d60045856c80116006a0045818680116062600458180801160d76004582898011605be004584a0801160562004582098011600d20045803a80116101e004582b180116030e0045802280396109a00e580a581f9a01a304230068c19ac01a302e90068c17c401a300eb0068c063401a306590068c2be401a300190068c0d6c01a300370068c0c0401a303bf0068c11ac01a306b30068c103401a305cb0068c104401a304150068c212401a300cd0068c15a401a3094b0068c268c161d00cd820880336082a00cd84248033615f200cd823580336091a00cd826280336003200cd835d803360a2600cd82ff803360c0200cd80658033600d200cd81f880336108600cd802480ee2019708ff0065c160c161d00b78045802de143600b78208802de077e00b7820a802de006e00b78424802de07ba059e802bc108c00af066b002bc0ba400af00eb002bc001400af04c5002bc2be400af0019002bc01fc00af018d002bc196400af0001002bc123400af00b3002bc015c016f03dd005bc167c016f0849005bc1054016f0411005bc172c016f040d005bc1acc016f00f9005bc0efc016f01af005bc11ac016f0ad9005bc0c34016f0301005bc1a74016f06bb005bc109c016f08dd005bc25fc016f03a5005bc0e84016f02b1005bc0b9c016f01ad005bc045c016f04b1005bc124410610057857c8015e0166005782118015e0cd6005781748015e0be2005780758015e000a005782628015e00320057803f8015e031a0057832c8015e0002005781ad8015e006e005781bb8015e06fe005781808015e077e005782358015e0d66005782068015e0b96005782088015e082a005784248015e00ae00b782b4802de129600b784d182c3a00af0411002bc105400af0849002bc167c00af01a5002bc2be400af005d002bc1a7400af06bb002bc109c00af08dd002bc17fc00af05e7002bc06b400af04b1002bc2af400af05ad002bc04741071) (ReplayFast.packedGroup 3 0x5782118015e0602005782358015e01d6005783018015e0032005782628015e11e60057803f8015e0b3e0057802b803460b0e00d183598034604e604388022c0054008b03570022c085c008b00050022c2be4008b00190022c1884008b03710022c1314008b00f30022c011401a303230068c0c8401a303890068c0e2c01a300eb0068c1f0c01a303b90068c01a401a301230068c264401a308cd0068c259401a3082b0068c102401a302250068c125401a3005d0068c1a7401a306bb0068c1c3c01a308a50068c1fdc01a302750068c223c01a301fb0068c09ec01a305830068c185401a308ff01fd40116000a0045857c8011601e60045800c801160c420045800a8011606e20045801480116098a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5002bc0d5c00af0423002bc0c0400af046b002bc03ac00af0019002bc131400af08f3002bc0d3c00af007f002bc063400af0659002bc061400af048d002bc015c01a308490068c105401a304110068c172c01a3087f0068c2ac401a3040d0068c09cc01a300a90068c1acc01a305870068c18ac01a305fb01fa4015e15f2005780028015e06ae) (ReplayFast.packedGroup 0 0x2bc2be400af))))
def a13 : List (Nat × Nat) := [(10,0x11e08003f819e09002f015804001f), (34,0x11e08003f819e09003f817804001f), (43,0x4782000fe06781f80c005e02b808003e011), (91,0xddc5a8048015803e01b009004000c004), (101,0x35819cc22004f01680a403e011), (102,0xe806b02e884001e20cf05880bc03e011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa128017c00dc005f04dd0017c180c005f00050017c2be4005f00f30017c169c005f00150017c1a54005f04c50017c0064005f007f0017c0634005f06590017c1b9c005f06ed0017c00ec005f00430017c293c005f002f0022c060c008b043b0022c0ba4008b06b30022c04a4008b049f0022c130c008b06010022c1afc008b06d704584010e15f2004380028010e0032004382628010e031a0043832c8010e002a004383738010e0dda0043801d8010e08220043820a8010e1092004382cf8010e0c060043803f8010e0002004381df8010e0d660043821d8010e12fa004381ee8010e05d20043802180116093e0045825780116098600458300801160bfe0045835f801160dae08728021c2be4008700050021c0064008704c50021c0634008706590021c0054008706e70021c1bb40087003b0021c1044008704150021c21240087059f0021c180c0087007f0021c0004008703bf0021c1acc0087043b0021c25f4008703dd0021c0ba40087066b0021c15b4008700430022c0284008b06bf0022c03ec008b012d0022c1924008b021703824010e0c06004383768010e077e004383598010e0876004383738010e0d2a004380bc8010e15f2004380d88010e00ba0043835d8010e084e0043846e8010e0d96004382ff8010e0ee2004380d68010e0dae004383858010e0a620043805f8010e1446004382db8010e10be055a801dc180c0077007f001dc172c00770add001dc1034007706b30506400de0c0600378002800de15f2003782d3800de002a0037834a800de098a0037800c800de006e003b8208800ee082a003b8424800ee0b3e003b801d8010e0906004382788010e09f6004380c78010e0a3a0043828f8010e0a2a004382ff8010e0f4a004383008010e008a004380358010e16c6004381398010e0fee004383788010e0086005783d48015e0f460057838b8015e005e005784ba8015e0fda005780788015e0c0a005782538015e09aa085a8022c167c008b04190022c1014008b03dd0022c1c34008b037f00474010e098a0043857c8010e00320043803f8010e031a0043832c8010e0002004381df8010e0d66004383018010e01e6004380358010e16c6004381398010e0fee004383788010e0876004385118010e0e2e004384be8010e0a62004381ee8010e0ada004384318010e10b6004384ec8010e05d2004384428010e10560043810b8281a00770af9001dc169c007704c5001dc00640077007f001dc063400770659001dc0004007706ed001dc040400770405001dc0f7400770183001dc25f4007703bf001dc10ec0d6500378002800de15f200378079800de0b4e003780c0800de002a00378262800de00320037803f800de031a0037832c800de0002003782e5800de081a00378359800de07fa003781df800de0ade0037801a800de06260037801b800ee0dda003b8515800ee16c6003b823b800ee09ca003b827d800ee031e003b828f800ee0a2a003b8202800ee10f6003b8203800ee1562003b84fa800ee07ba003b835f800ee00f6003b8442800ee0b3e003b8276800ee12ca003b84a3800ee042e003b8424800ee1096003b8070800ee036a003b820a800ee0e2a003b83e3800ee0fbe003b81ff800ee0826003b82fd800ee14e6003b80c8800ee06ce003b81b2800ee076e003b8357800ee020e003b8165800ee0296003b8200800ee00860aee800ac0014002b04c5000ac2be4002b0019000ac01fc002b018d000ac1964002b0001000ac0054007703db001dc11d40077009f001dc1604007700c7001dc031400770055001dc108c00770b63001dc09cc0077066b001dc03ac0077055f001dc0ba4007703dd001dc18440077059f001dc212400770415001dc10440077008b001dc172c0077087f001dc1b540077048d001dc1034007706b3001dc0ff4007703bf001dc25cc0077056f001dc170c00770009001dc00ec008b00690022c01d4008b00f50022c200c008b03ff0022c27e4008b06370022c0fc4008b099b0022c0084008b06bb0022c062c008b005f0022c17ec008b084b0022c15a4008b03fb0022c2a0c008b04f90022c011400af00cd002bc26b400af00570069c149c082500cd829680336091e00cd827480336107e00cd84168033605a600cd817980336003a00cd80d08033614ca00cd84408100200af0387002bc105400af03ff002bc256400af09ad002bc06b400af0413002bc22fc00af07e1002bc039c00af013d002bc231c00af0401002bc135c00af04cf002bc007407c10045822c8011608ce0045806d8011610260045841e80116091e08c6800ac0014002b04c5000ac2be4002b0019000ac01fc002b018d000ac1964002b0001000ac1884002b05a7000ac0054008b03570022c23cc008b00290022c0dac008b0045002bc108c00af066b002bc03ac00af0301002bc0ba400af0603002bc11ac00af05f1002bc015c019b00f90066c1034019b04390066c172c019b04110066c1054019b08490066c17d4019b05330066c033401a70a1b0069c069c01a703bf0069c13d401a700350069c086401a704c10069c12f401a704890069c063c01a700d10069c168401a700ab058740336082200cd820a80336109200cd8211803360cd600cd8174803360be200cd857c8033606ae00cd81808033608d600cd826280336003200cd80c680336091a00cd8072803360ad200cd835d803360bfe00cd80668034e0ad200d3802e8034e15f200d380598034e082a00d384248034e0b3e00d380d28034e084600d380758034e06ae00d381aa8034e0cb200d3837c8034e11ba00d382f38034e035a00d3855e8034e096200d383cd8034e132600d3806a8034e01a60117829e8045e0c62011784ae8046a01cb00190072c252c01cb096f058740346031a00d1832c80346098a00d1800c80346141e0542802bc011400af0423002bc03ac00af0603002bc005400af0005002bc2be400af05a7002bc131400af0019002bc01fc00af018d002bc196400af0001002bc015c01a301a70068c2d8c0441) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x378002800de15f200378079800de003200378190800de0f8600378091800de01aa003782c6800de05d2003781c6800de042e003781c5800de0712003781dc800de01d6003782d3800de002a00378262800de00fe00378376800de020200378093800de06fe0037823b800de07ba00378447800de0b3e0037826e800de0aea00378424800de08b6003782fd800de082a003782b3800de0822003781e0800de0daa0037805f800de0ff607ca8017c0014005f0af90017c03cc005f05a70017c0064005f06210017c0054005f04c50017c01fc005f018d0017c1964005f00010017c00dc005f01a50017c00bc008b018f0022c1474008b051f0022c1454008b0045002bc104400af05ff002bc180400af0415002bc212400af059f002bc03fc00af0057002fc0f7400bf02e9002fc028400bf06bf002fc03ec00bf012d002fc259400bf008302a04015e09ba005781a88015e06b6005781bb8015e00c6005784de8015e127a005782db8015e044a005781c08015e070603b88022c1374008b0af90022c03cc008b05a70022c1314008b00190022c01fc008b018d0022c1964008b05cb0022c2ac4008b040d0022c02a4008b00d50022c03ec008b01230022c1acc008b06790022c15d4008b08850022c2334008b03bf0022c0dfc008b04550022c085c008b03150022c010c008b02e90022c0f74008b05fb0022c159c008b09130022c201c008b00970022c0e5c008b0337019a4010e0d7e004380588010e0a8a) (ReplayFast.packedGroup 0 0x378017800de0646))))
def a14 : List (Nat × Nat) := [(10,0x4782000fe067824004001f), (23,0x23c10007f033c0fe05e02b008804001f), (27,0x23c10007f033c16007f02f015804001f), (29,0x174023c09c04c017807c022010007c01c004), (33,0x1d08e0617e0b803c00fe06102f013c07c030), (104,0x155023c06e02f015c0a004f01800bc04001f), (114,0xd6067303881b80c205e02780bc03e011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5cb003ac103400eb0549003ac0bb40115005f82568017e0942005f81ff8017e0bfa005f83038017e0ed20692802bc2be400af00e9002bc159400af03cb002bc137c00af0225002bc0e9400af03a7002bc0b0400af02e5002bc0fb400af0857002bc2d8c00af052d002bc0b7400af09e901384005615f2001580778005607aa001582b280056035e0015826f80056000a00158090800560232001580468005600ca00158000800560d3a0015835d80056084e0015846e80056035a0015800a8015e0822005782ff8015e082a005783038015e10920057842b8015e0832005782f98015e156a005782558015e0842005783378015e11f6005783cf8015e021e005781f38015e0ffa005784188015e071e005782318015e08ce0057802c82662002b069d000ac109c002b06bb000ac2be4002b00ef000ac0f54002b0565000ac0f2c002b0469000ac137c002b0005000ac0234002b05cb000ac1034002b0015002bc0bb400af035f002bc152400af0217002bc0c0400af0421002bc1e7c00af002b002bc212400af05f3002bc106400af0857002bc16ac00af0237002bc1bac05d1002b8383800ae15f2002b820a800ae082e002b80c4800ae10ae002b85b1808f2002b05cb000ac1034002b069d000ac109c002b06bb000ac0234002b003d000ac0004002b008b000ac1acc002b0797000ac202c002b03fd000ac0efc002b0a9b000ac0024002b030f000ac0ffc002b06d5000ac1054002b0607000ac2d8c002b0857000ac2264002b02a9000ac0ab4002b02a7000ac17cc002b099902334001615f20005800280056098a0015800a800ae02f2002b834a800ae0056005780d18015e07b6005780638015e01820057802a8015e0846005785b18015e14520057825b8015e04e6005780808015e0fee005783358015e0ad2005784398015e084a005783d48015e09060057827d8015e031e0057828f8015e0f46005781798015e05d2005782f38015e0f4a005783f68015e09d2005782ca8015e0b3e005784248015e082a005782008015e07fe005782098015e09aa00578071827c2005700150015c0014005704c50015c2be4005700190015c18840057002b002bc0d5c00af08f3002bc0dc400af0085002bc015c00bf018f002fc145400bf0073002fc017c00eb0389003ac0e2c00eb00eb003ac1fcc00eb03b9003ac108c00eb0123003ac259404490073800c801ce0c42007381b5801ce06ae00738262801ce168200738039801d60846007582b4801d6060200758058801d60c4e0075806a801d60c96007582bf801d6101a007581cf80ee200e70b410039c006400e706210039c0dc400e704c50039c01fc00e7018d0039c196400e708cd0039c06e400e709d10039c048c00e706bf0039c168400e700ab0039c2ac400e702e90039c104400e705f10039c105400e70b0f04244017e000a005f80158017e0c06005f80398017e002a005f802b8017e0a2a005f80c78017e15f2005f800c8017e098a005f84798017e010a005f81a78017e00fe005f802f801d60ad2007582c3801d60b3e007582fd801d61092007582f2801d6082a00758068801d6082200758359801d60b96040c802fc001400bf002b002fc180c00bf0073002fc005400bf0057002fc145400bf051f002fc147400bf018f002fc2be400bf0019002fc131400bf08f3002fc021400bf0621002fc0dc400bf0357002fc017c00eb0411003ac17fc00eb0601003ac105400eb00690424401ce15f20073800c801ce16c600738139800ba00d304190034c185400d304050034c101c00d305f10034c1afc00d30b3d0034c04b412c9005f83018017e002a005f802b8017e0a2a005f828e8017e031e005f827d8017e000a005f857c8017e0032005f82628017e0056005f84798017e010a005f80cd8017e003e005f83108017e06e2005f81ab8017e0b4e005f803f8017e031a005f832c8017e0002005f82e58017e1562005f856e8017e081a005f80398017e0246005f81398017e0d66005f84b28017e1056005f846b8017e11a2005f84e58017e077e005f812e8017e04da005f81558017e0cde005f830f8017e036a005f84ae8017e035a07e4802bc001400af0015002bc2be400af0019002bc131400af002b002bc23cc00af0085002bc188400af0371002bc1b9c00af06ed002bc040400af002f002bc180c00af0323002bc0c8400af00eb002bc095400af07c3002bc048c0901002f8262800be11e6002f803f800be031a002f832c800be0872002f821e800be0d6609ca8015c001400570af90015c169c005700150015c1314005700190015c01fc0057018d0015c1964005700010015c00bc005704230015c00ac00af066b002bc03ac00af02e9002bc00dc00af018f002bc147400af051f002bc145400af0ad9002bc15a400af0b41002bc015c00bf03f1002fc2ac400bf0411002fc17fc00bf0601002fc105400bf0843002fc012400bf0849002fc0ee400bf0ab5020c4015e01620057806a8015e01f6005782ba8015e0b7a005784a68015e0c4e005783fa8015e1026005781bb8015e05260057819d8015e0bf603fa801bc180c006f0af9001bc169c006f04c5001bc0064006f007f001bc0634006f0659001bc1b9c006f06ed001bc00ec006f0183001bc1044006f03bf001bc1054006f06b3001bc2124006f043b001bc167c006f097d01ee400be000a002f857c800be0b4e002f800a800be0d2a002f8262800be0032002f803f800be031a002f832c800be030a002f8079800be005e00378191800de0642003781c2800de0712003781c5800de071a003782c6800de01d6003783e1800de077200378174800de00e60037806a800de01f600378091800de006e005782788015e031e0057828e8015e0a3e0057828a8015e044a005782768015e12ca005784c38015e0e46005781bf8015e0b3e0057823b8015e10920057820a8015e07fe005782098015e1142005782ae8015e0842005780228015e0aea005780588015e08be0057806e8152a008b04070022c01ac0849) (ReplayFast.packedGroup 3 0x6bb0041c137c010700050041c048401070af90041c0004010703fd0041c0efc0107004f0041c21240107007b0041c0ffc010706070041c215c010700930041c17cc010707830041c043c0cb9007b8359801ee15f2007b800b801ee000a007b801e801ee11fe007b8218801ee1536007b836a801ee0c8a007b8405801ee16c6007b819c801ee080a007b82f882c3a009f06b30027c1aec009f00650027c00f4009f0af90027c1054009f04170027c0ffc009f00930027c2a6c009f07690027c1e0c009f06450027c104c009f04950027c12c4009f08530027c013c07a1001580028005602420015802b800560d760015800a801ee00be007b803a801ee0bfe007b824e801ee0e86007b83b48180200eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b80158025e10920097820c8025e0b56009782028025e00d6009781e38025e16ea07ee8015c1c1c0057069d0015c109c005706bb0015c2be4005704150015c00ac012f0189004bc1e7c012f0b6301214020e000a0083801e8020e15f2008380418025e05fa0097817d81912010706b30041c0174010708dd0041c06b40107069d0041c109c0107) (ReplayFast.packedGroup 0 0x2b834e800ae000a002b8046800ae0b96002b803a800ae081a002b8041800ae0e0e))))
def a15 : List (Nat × Nat) := [(2,0x23c10007f033c04001f), (10,0x2000fe06782c012007f03781800bc056017008804001f), (21,0x2e804001fc0f106782c012007f03901b80c0030017008804001f), (23,0x5a808f0270130057017808003e00e), (27,0x377047819e0b004881780ac02f011008003e006), (34,0x1c08dda0fd068033c140060), (39,0xc4057e08f84001f80f1067824010e07f03600f806002e010004802200b), (43,0x5f82000f006782c00fe06f030017805c01f), (47,0x1e20cf05600c405c011), (52,0xce60f007001fc0ec07203701800bc04f01f00c005a029), (57,0x8f03f81e006e03081780ae04f01800bc04001f), (58,0x2e80240044010), (61,0x6732e815f82000fe067824010e07f039018006002d010007c024011), (65,0xba057e08003f81e20cf05802400fe072037018006002e010007c024011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81006ac1fbc01ab0425006ac007c01ab0a4d006ac18d401ab0a4b00624034e0aca00d380748034e112a00d381128034e10ce00ca8063c0054018f018f0063c13c4018f04df0063c0014018f01210063c2be4018f05cb0063c01d4018f040d0063c031c01a708850069c085c01a700d3006ac035401cf00db0073c105c01cf02b90073c0adc01cf08490073c02d401cf07210073c106401cf0407030a4036e15f200db80028036e09be00db80c78036e042e00db806e8036e0a1e00db82888036a01bb0405006ec2aac01bb05ab006ec167401bb0241006ec08fc01bb0407006ec17940e4100db857c8036e002e00db80028036e007a00db85bc8036e05f600db810b8036e09be00db80008036e0d6600db81fe8036e01b600dd820a80376109200dd820c8037600f600dd830a80376055600dd815480376080e00dd805a81c8201b70b79006dc0bec01b703ff006dc104c01b709d7006dc2a6c01b703f5006dc05fc01b70407030a4035615f200d5803a80356002e00d582e580356081a00d5826f803560c0600d5800280356024200d5801e8035600d600d5834c8035616c600d5813980356013e00d583fb80356084a00d582af803560daa00d5856e803560d6600d5838b8035613da00d584b98035607f600d5805a803560c2a00d5845c80356126e0b6e8069c13c401a700050069c00f401a70af90069c1aec01a705090069c006c01a706070069c105c01a700ad0069c02bc01a701890069c212401a70b0f0069c2d8c01a7040502f84031e09e200c7826f8031e000a00c780908031e007a00c7857c8031e08d200c782b28031e01d200c7800d8031e044a00c782168031e05ca00c783fb8156200370797000dc2be400370017000dc1aec00370509000dc144c00370607000dc105c003703ff000dc104c00370849000dc275c003700cb000dc21940d65001580028005602420015857c80056002a001b800d8031e0a2e00c780698031e082200c7820a8031e0c0e00c784248031e10ae00c782cf8031e0be600c780548031e128a00c781ee8031e080a00c78063803560e8a07428069c137c01a700150069c001401a701210069c006c01a705170069c205401a7082b0069c146c01a706030069c2be401a705cb0069c01d401a704ad0069c128401a7048b0069c00ac01a706bf0069c034c01ab0407006ac0ae401ab0477006ac215c01ab05b3016c4034e0d7e00d381748034e081a00d380028034e024200d380208034e000200d385b18034e013e00d3836a8034e0d6600d38069803560cb200d5820b8035607fa00d581df80356109200d582b780356001200d582cf80356105a00d581ba80f7201a7006b0069c221401a7025d0069c2be401a708570069c2c8401a7050b0069c1d8c01a707a10069c2dbc01a7010702fc400ae0d76005e800dc005400370005000dc048400370af9000dc00ac0037001b0069c104401a704150069c181c01a708490069c1a9c01a7004d0069c215c01a704190069c167c01a705f30069c185401a700a90069c033401a7006b0069c1a6401a700c70069c1f0401a705230069c009c01a70a570069c0ef401a70667006240336080a00cd82038033607ba00cd835f8033609da05b28063c01ac018f076303c14006e0056001b80028006e0242001b800a8006e110a001b810b8006e09be001b83018006e15f2001b803a8006e003600c785558031e013e00c781208031e047e00c782038031e016a0720804fc1c1c013f0319004fc0c5c013f0041004fc00fc013f006b004fc1a64013f0b63004fc09cc013f03c7004fc1fbc013f06d5004fc2b74013f019d004fc0684013f0819004fc14ac0ba1001b857c8006e00ea001b800b8006e0b96001b82068006e0056001b80028006e0242001b800a8006e110a001b810b8006e09be001b801e8006e0002001b83598006e006a001b81df8006e013e001b800d8031e082e00c784248031e083200c7830a8031e018e00cd85b180336057200cd820380336056e00cd805a81c82018f05cb0063c1034018f00750063c157c018f06d50063c27b4018f00090063c2c3c018f017f0063c0ba40be1001b842b8006e00360690804fc0004013f040d004fc1acc013f0af9004fc0014013f003d004fc00d4013f03fd004fc005c013f0121004fc2214013f009f0063c2124018f007b0063c0ffc018f06070063c1a9c018f004d0063c215c018f05f30063c006c018f06330063c1f04018f06670063c04fc018f0a3f0063c17d4018f03bd0063c0314018f02ab0063c13b4018100c58035803160d3208c2804fc1054013f0417004fc0ffc013f0857004b400d605fa0035817d819120037050b000dc2be400370017000dc001400370121000dc221400370217000dc137c003700f7000dc01040037003d000dc0004003703fd000dc0efc0037009f000dc2de400370035000dc106400370615000dc101c0037017f000dc1afc0037001b0062c1fd40e410035800b800d609be00358090800d6011a0035801e800d6109600358426800d6006a00c58060803160a5a00c58276803160d7e00c58203803160c2a00c5823b8031607ea00c5808a80316101600c58187820a2018308850060c085c018304df0060c20ac018308150060c2694018309e50060c041c018301130060c21ec018306b70203402a6021e065c804fc139c013f006b004fc2d8c013f0763004fc1fbc013f06d5004fc15bc013f0783004fc0684013f052f004fc00241059009783598025e15f20097800b8025e000a0097801e8025e0002009782188025e0daa009785b18025e16f20097817d8025e07fa009781df8025e00f60097854d8025e1096009784058025e006a0097802c8025e0b7e09268015c0014005701210015c0054005708850015c2be40057005d0015c1a74005704270015c00ac012f0411004bc1054012f0607004bc2124012f06a7004bc215c012f0787004bc1064012f059f004bc17cc012f0615004bc1e84012f066b004bc0ba4012f0407004bc0f74012f07f7004bc1c5c0b65) (ReplayFast.packedGroup 3 0xd3801e8034e15f200d3835d8034e005600d380638034e16c600d381398034e013e00d385788034e0abe00d3836a8034e15ba00d3801a8034e0d6600d384f68034e077e00d385878034e001200d384248034e0c8a00d3820a8034e000604128063c108c018f066b0063c079c018f02450063c101c018f02af0063c1acc018f06150063c0fd41441001580028005602420015807b80056007a0015857c80056002a00c782728031e09e200c780c78031e018e00d382088034e0e8600d3820a8034e0c0e00d382e48034e109200d382848034e0bfe00d3820c8034e0c2a00d3806980356110a00d5804080356080a00d58203803560be20b3c8040c0134010306a70040c01ac010306990040c2d8c0103))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe7805a8039e127e00e784048039e0f2e00e7806a8039e048a00e782038039e112200e783598039e0c2a00e7823b8039e085200e781df8039e013200e780068039e0b3603fa806ac00f401ab0b63006ac09cc01ab009f006ac1b5401ab0add006ac1acc12e500d382e58034e081a00d3803a8034e084600d383358034e05d200d382f88034e0c06) (ReplayFast.packedGroup 1 0xd3800a8034e084600d383358034e0c0600d380028034e014e00d3801e8034e15f200d380008034e0b9600d3803a8034e081a00d3800b8034e01a600e782b48039e0916))))
def a16 : List (Nat × Nat) := [(10,0x8003f819e09003f81800bc056017008804001f), (13,0x2bf04402000f106782c4120050017008003e011), (21,0x2000f106780c405c011), (26,0x2bf044012004f0180080024005), (64,0x2000e106782bc140060), (75,0x5d02bf04001fc0f006782e812007f039018006002d010007c024011), (79,0x2e816a023e100070833c040013), (84,0x5f80fe07d037013c07601f), (96,0x2fc0e004001fc0dc06002f015809e03b01b808003e00e), (98,0x1dc0e1067832818c08e), (99,0x15f82200fe07002b00fc060027808002200e), (102,0x1bb4d8a17e07803800fe06e030015809e03b), (105,0x2e804001fc0cf04801800bc056017008804001f), (106,0x2e816a0afc11f080038419e050018008002200e), (109,0x5d02bf04001fc0f0070033c1620af04801fc0e406002f008003e011), (110,0x3a1047c1fc0f007001fc0c005e02780f8060013)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10781ee8041e0bf609ce800ec0054003b01a5000ec0014003b00f7000ec033c003b003d000ec2be4003b0185000ec137c003b04dd000ec0074020f06590083c181c020f04170083c1044020f08490083c172c020f00750083c1034020f00170083c02cc020f079b0083c03a4020f0b510083c122c0e7100e9857c803a6016600e9800b803a6000200e9835d803a6005600e981ff803a600da00e98405803a611fe00e9819e803a6001600e98587803a6077e00e9843281aca003b04df000ec0014003b0121000ec0054003b04dd000ec0f9c003b0217000ec03dc003b00cf000ec00f4003b0af9000ec007401d300210074c205401d300e90083c063c020f00430083c0ba4020f05f10083c03bc020f00750083c1044020f04150083c2124020f059f0083c0f74020f03750083c0f04020f05a10083c02ac161d00ef826e803be0aea00ef826f803be002e00ef8059803be0f3600ef8512803be00da00ef8405803be142200ef82fd8273a01d304df0074c137401d301210074c2be401d303e70074c008401d308150074c233401d302170074c03dc01d308570074c03a401df00750077c104401df04150077c212401df05f30077c167c01df01150077c044c01df03dd0077c0ba401df00430077c1afc01df074d0077c02c401df05790077c142c01df06b70077c041c0be900e9842b803a615f200e9826f803a6024200e9826e803a607ce00e98010803a6019e00e98059803a60f3600e98512803a6007e00e98256803a6094200e98245803a6164200e98112803a60d7e00e98285803a605d200e98508803a60b3e00e98425803a60ef2084c801fc2be4007f04dd001fc033c007f0a25001fc02cc007f079b001fc005c007f04df001fc0484007f03e7001fc0084007f0575001fc00f4007f006d001fc2c64007f080b001fc273c007f02e9001fc28440bf5002182b28008601d20224800ec0134003b06a7000ec137c003b0015000ec0014003b069d000ec1424003b0427000ec2374003b0857000ec06b4003b001d0010c01d400430b490010c024c15f5001d800280076019e001d800a8007609ba001d82ba8007609be001d80908007607ce001d801e8007615f2001d80c280076002e001d8059800760f36001d8512800760056001d8405800761012001d83cb800760696001d84e780076067a001d82fd80076003a00218508800860e7a00218174800860c1e0021833580086161e002183d08212a003b04dd000ec0464003b00cf000ec1594003b03d5000ec03bc003b0ab5000ec1194003b0421000ec0e3c003b05ad000ec183c003b0b0f000ec212c003b0493000ec043c1061001580028005601ee0015857c8005600020015800a80076003a00218211800860cd60021807180086057a002181718008603ce00218122800860b0e0021844880086080e002182868008615d2002180528008601f6002182cf800860bf60021823b800860dce002182af8008605a2002182b4800861092002181fd8008604b600218010800fe0852003f820a800fe007e01118208804460d66011182e581032007f00f7001fc029c007f003f0088c1eac022303bf0088c0264142d00e382118038e0d2a00e380bc8038e15f200e380358038e145200e3825b8038e00b600e380808038e084a00e382b48038e10e600e3820b8038e058600e3814f8038e058e00e380c78038e109200e381808038e091e00e380718044616ce0111821482042003b0015000ec0014003b0121000ec2be4003b001d0088c1044022304150088c181c022308490088c14340223005b0088c215c022300fb0088c10640223059f0088c17cc022300570088c03340c29001d826f80076002a001d80bc800760c06001d8002800760242001d80538007615f2001d800080076030a001d82e580076081a001d806980076080a001d82f880076003a0111832c80446082e0111811a80446056e0111815d8044610920111831c804460d660111810b804460832011182cf80446169a011181df804460c2a011181ee8044615fe0111815c804460132011182038044612ca011184a3804460222011d835b80476072e011d84fb8047613be011d81eb82c3a003b0005000ec137c003b00d3000ec0484003b0041000ec1434003b0ae7000ec2ba4003b06e7000ec1b54003b0add000ec03ec003b0057000ec0474003b001d008fc139c023f0693008fc28c4023f02ab008fc12740531001d828d8007615d2001d8286800760dce001d83d48007610ae001d80528007610d2001d8573800760d2a001d835a8007615f2001d8445800760f9e001d836c8007602ea001d83a98007602e6001d82428007609c6001d81f7800760f4a001d8518800760d66001d83ed800760f56001c808ec0484023b0885008ec085c023b050d008ec215c023b00a5008ec2b9c023b004d008ec137c023b0695008ec1ad4023b0af9008ec0374023b06b3008ec1eac023b011d008fc139c023f0725008fc18cc023f07c1008fc2d14023f03ab008fc28fc023f03bd04614047615d2011d8286804760dce011d83d48047610ae011d80528047610d2011d85738047609be011d834a804760d6a011d80908047615f2011d8445804760f9e011d836c804760ea6011d80b980476090a011d8271804760f4a011d83ed80476003a011d827680476022e011d820a804760bea011d8060817ca022f03ff008bc104c022f0531008bc129c10a5001d8167800760592001d800e82b1a01f7050d007dc013401f706b5007dc05e401f7078703654034e0d2a00d380bc8034e00d600d385b18034e16aa00d3825b8034e04e600d3802d8034e020200d382128034e0daa00d382cb8034e10e600d383fb8034e15ba00d383038034e031e00d383428034e0e2e00d382538034e07fe00d382988214a002b00150069c034c01f70411007dc105401f70607007dc212401f7059f007dc161c01030081007dc139c01eb0b13007ac13c401cf06910073c013401cf06a70073c215c01cf07c10073c199c01cf0a3f0073c0ef40189) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9985a08026615f2009982b480266016200998403802660aea009984a6802660846009983358026605d20099800b8026609160099844b8026613160099849f802660f2e0099819e802660696009984e780266089a009981d1802660e1a0099855a8026607f20099822f8026608520099804c804761026011d848980476072600788088c0074022304230088c19ac022302e90088c0054022306030088c0014022300010088c1a74022305090088c215c022304270088c179c022301070088c01d4022301ed0088c070c022302190088c286c022305050088c0ff402230b4900494041e019e010782488041e0aea0107801e8041e15f20107800b8041e0166010780158041e12e2010780368041e1016) (ReplayFast.packedGroup 2 0x1330423004cc19ac013302e9004cc17c401330603004cc2be401330569004cc2d04013300b1004cc253401330807004cc026401770075005dc07b401770227005dc104401770a1b005dc0c0401770415005dc1eac01770429005dc21240177059f005dc0f74017700bb008ec0dcc023b0b0f008ec0cdc1225))))
def a17 : List (Nat × Nat) := [(10,0x2000fe06781800bc056017008804001f), (14,0x4001fc0cf04801fc0bc056017008804001f), (16,0xf003f81c80de04f), (31,0x8f83f81e00cf05801fc0c205e018008003e011), (64,0x100070833c15e060), (76,0xb8058029c11007f03c019e09003f01840bc056011008003e006), (105,0x2e816a023e100070833c12207f03000f805c020), (113,0x17008003f81c20cf04881f80c002e), (115,0x1c20cf05f02c015e087), (116,0xce65f82bf04402000f106781840b202e010007c022004), (119,0xddc17e0b004401fc07f03701840bc04f018008003e011), (122,0xe106782f815e0a1), (125,0x100078833c15e091), (131,0x6ee08f84001e20cf03e81840bc056017008003e011), (136,0x8003f81e20cf05782400bc056017008804001f), (139,0xbf011f05602a010003e018008003a019)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41502084008e06b2002383018008e00ca002380208008e0b960023836a8008e15ba002382068008e0046008383598020e077e0083802c8020e001e0083841d8020e119e008385138020e069203fa8014c0294005304df0014c0d5c005302170014c2be4005305d90014c20ac005309150014c0414005300330014c2134005302cd0014c044c005304190014c1adc00530407030a4002e002a000b81ac8002e0c06000b80028002e15f2000b8005800a60052008383038020e082e0083831c8020e0822008384248020e0b960083803a8020e081a008380418025e0a2e009782768025e0d7e0097815c8025e05d20097806a8025e0be2009780568025e015e0b0e8041c1964010700010041c0d640107040d0041c1acc010703bf0041c0ff401070af90041c0d5c010700210041c137c010701210041c029c0107003d0041c17640107082b0041c0db4010701050041c020c012f00b5004bc24fc012f031104894020e0cb20083857c8020e044a0083815c8020e0772008385b18020e073a0083804d8020e04d2008382b78020e001209268014c002c005300150014c0d5c005300050014c03dc00530af90014c0204005304050014c17c4005300290041c13940107018f0041c143c01070083004bc1044012f0743004bc17fc012f0415004bc2124012f0419004bc2cf4012f0407030a4020e0102008382e58020e00ea008382068036a005300810014c2be4005303570014c0084005304df0014c0014005301210014c0074005300290041c1044010704150041c2124010705f50041c1064010701090041c1854010709650041c1afc080d0029800e800a610ae00298040800a6009a00298353800a615f2002981ab800a600420029826f800a606b200298002800a6024200298043800a60b960029803a800a6081a00298041800a60a2e00298294800a609da0029804b800a6044a0029816c800a6059e00298155800a60052010780848041e11ae0107840e8041e0226010780c38041e060e010780a282ada01070af90041c01d4010700170041c172c0107040d0041c0d5c010700210041c137c010703590041c0014010701210041c03dc0107003d0041c17640107082b0041c2454010701050041c0b3c010705f90041c0b340107048b0041c02d4010708d30041c24fc010700a90041c044c010704610041c025c0107034d046340076009a001d8353800760a16001d859380076027e06328005c0054001703590005c0d5c001700010005c1aec0017000b000ec1964003b0607000ec105c003b0411000ec0ffc003b0849000ec172c003b0075000ec1034003b002b000ec1acc003b007b01fe4002e0d76000b834e8002e002a000b81ab8002e042e000b81ac8002e000a000b80908002e0232000b857c8002e0102000b82848002e11ca000b842b8002e084e000b80d68002e0016001d8208800760bfe001d820a800761092001d82f9800760832001d8255800760c2a001d8203800760cd6001d83b8800760f42001d8087800760dd6001d81c7800760cde08308005c0204001704050005c17c40017069d0005c2394001701ad0005c1424001704270005c1aec001704df0005c00140017003d0005c2be4001700010005c172c001700750005c1034001700170005c00ac001706b30005c00d4001700830005c0ff4001703bf0005c11a4001700930005c013c0017080b0005c1da4001708490005c00340017000b000ec17f4003b0583058740056000a0015806780056014e0015857c80056002a001d800e8041e020e01118211804460cd601118174804460be2011180888047e0ad2011f85a08047e0162011f84a68047e0c4e011f82de8047e023e0123820b8048e0472012381618048e10920123831c8048e0602012382cf8048e161e012382148048e07ba0123819b8048e06e60912808fc108c023f066b008fc0ba4023f05f1008fc2be4023f050d008fc2ba4023f06e7008fc0474023f0411008fc1054023f0849008fc167c023f0b23008fc2c3c023f03dd008fc256c0495011d8211804760cd6011d817480476034a011d843f804760e3206d48088c108c0223066b0088c0ba4022305f10088c1a54022305150088c21d4022300fb0088c1bb4022304270088c095c022304170088c157c022305e70088c212402230b0f0088c124411ed0107800e8041e002a010783018041e000a010780908041e01ee0107857c8041e09be0107826e8041e07ce0107810b8041e01320107808380446082e011184248044608320111808880476031e011d80218047605d2011d82d5804760c72011d85a182d4a022301070088c105c022308490088c181c022304110088c033c022304dd0088c15d4022304df0088c180c02230af90088c1b9c022306ed0088c2b740223055f0088c1b54022308f70088c2c3c022308650088c18ec0223063905a94041e15f2010780908041e09ba0107826f8041e07ce010780108041e0bb2010780678041e0aea010783018041e0a1a010785748041e0dce0107842b8041e0abe010780838044605d20111805d804460b420111847b80446100e011181e08044615ba01118508804460822011182cf8044610920414805dc0fec017700bb02fd4041e15ce010782868041e15f2010780908041e09ba0107826f8041e07ce010780108041e0bb2010784668041e042e0107834a8041e0d6a0107807b8041e019e010783358041e00860107835f8041e1462010780588041e0d12010783a98222a017705f1005dc0f7401770b0f005dc04541095009980bc8026600ba0099828a802660d760099843a802660d960099807d802660dda0099836b802660c0e00998209802660822009981ff80266093a0099856e80266022e06d4800ec0054003b0005000ec03dc003b00cf000ec029c003b003d000ec2be4003b0001000ec007401330423004cc19ac013302e9004cc17c401330099005dc1aec01770111005dc105c0177020d005dc0a7c01770849005dc041c017700cb005dc0b1c01770291005dc144c08e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd805380036011a000d803280036007a000d857c800360002000d80408003603ce000d82c3800360b3e000d82fd800361092000d820a800360822000d82e580036081a000d8359800360f56000d81fe80036077e000d80068003e00ea000f82868003e15ce000f85748003e014a000f807d8003e0dce000f842b8003e055e000f81378003e0ade000f81688003e0ad2000f816d8003e0952000f82988003e00b2000f80078008e0a0e00238011801061052004181f980106021603b88006c2be4001b00c70006c0fd4001b06bb0006c15a4001b048b0006c24fc001b04290006c2de4001b000d0020c0c440083059b01fd4002e002a000b81ab8002e042e000b81ac8002e0c06000b80028002e0242000b80538002e15f2000b80008002e030a000b826f8002e0016004180bc8010600820057832c8015e0c0e0057820b8015e0c72005782088015e1092005785a68015e0b96005780698015e0832005780108015e081a005782028015e056e0057815c8015e0c2a005783598015e0be2005784b28015e080e005781df8015e06da005780828015e0d6e0057804d8015e1342005784ef8015e07ae0b0e8020c048400830af90020c143400830ae70020c2ba40083005b0020c0294008300fb0020c1b9c008308570020c015c008300290020c145c0083052d0020c13b4008306bf0020c0794008302ab0020c0b3c008302d90020c101c008301090020c1074008306150020c167c008300230020c21240083) (ReplayFast.packedGroup 0 0xd81ab800360846000d818080036069e000d81ac80036000a))))
def a18 : List (Nat × Nat) := [(5,0x2000fe06781fc0c005e017008804001f), (6,0x4001fc0cf05781f80c005e02b808804001f), (10,0x10007f033c0bc056017008804001f), (14,0x6782dc1600af), (20,0xbf038019e0af04882000fe06e03001780ae01f), (76,0xb5011f08003c419e09104000f805c020), (93,0x37702e80fe07b02b0150098048), (142,0x2e805801fc09c04c02000fc06102f0140044020)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x418286801060b7a00418373801060c1a0adc8014c122c01dd0017826e8005e09be001782c68005e05d2001782f88005e019e0017801e8005e15f20017835d8005e0052001783038005e082e0017813b8005e0822001784248005e081e0017804c8005e03ea0017800b801060166004185198010600560041847f8010610120041819e82c3a005306bb0014c1a74005300eb0014c0c94005303210014c0c8c0053008d0014c021c005305090014c008c005308570014c109c0053001d0014c1024005304210014c0054005302790014c17e4005304b10014c043c106d0015826580056020603c28005c0024001700eb0005c108c001704df0005c1634001702e90005c0e240017038b0005c0ee40017038d0005c0be4001700050005c0484001700f70005c029c0017003d0005c2be40017000b000ac0054005300210014c0894005309650014c0db4005300290020c181c008304170020c0a04008304110020c21240083040f0020c034c0083008b0020c005c0083048b0020c02d40083091b0020c202c008308090020c0cfc16150029857c800a609da0029848a800a6010200298014801060512004180fd801060a1600418349801060d2201ce800ac03ac002b0423000ac0be4002b0065000ac2be4002b06bb000ac0054008306070020c0a04008304110020c2d8c0083040f0020c034c008300fd0045400560d760015834e8005601020015807d800560a12001584728005604f6001580fd8005610ae001580d68005600560015814680056095608fc8005c0024001700eb0005c108c001704df0005c1634001702e90005c17c4001703890005c0e2c001703b90005c0e34001700050005c0484001700f70005c029c00170af90005c002c002b0021000ac0894002b04ed000ac251c002b00150020c181c008304170020c0a04008304110020c21240083040f0020c034c0083059f0020c07d4008303dd0020c005c0083048b0020c25640083091b0020c26e40083037b0020c0d340083059905874005609da001581c680056042e0015817c8005615f20015804080056111e0015820e8005608ee001582cf80056022a0015842480056051a0015820a8005610da0015842b80056082200158286800560a22001580e78022a001700eb0005c108c001704df0005c00140017008d0005c2be4001706bb0005c002c002b0607000ac0a04002b0411000ac2d8c002b040f000ac034c002b00fd00fa4002e0d3a000b81c68002e042e000b81918002e0102000b82848002e111e000b842b8002e084e000b823b8002e051a000b84cc80a3a001300050004c033c001300a70004c00f400130af90004c0004001300150004c0d5c001303590004c00240017000b0020c108c0083066b0020c0c04008302e90020c17c4008300410027c1964009f06070027c105c009f06390027c1044009f08490027c172c009f040d0027c1acc009f03fd0027c013c00af0569002bc2d0400af0b67002bc253400af0429002bc255400af05bb002bc244c00af034305874013e06b2004f83038013e0822004f82e58013e081a004f83598013e0d3a004f80278015e0a2a0057843a8015e0dda005782138015e04ae005781358015e0bce0057805c8015e09220057805f82012009f06bb0027c0a7c009f04230027c19ac009f02e90027c17c4009f0af90027c0834009f000f0027c00ac009f0a9b04bf401060846004183358010605d2004182f8801060c060041800280106019e0041857c801060082004f82868013e15d2004f807d8013e0dce004f82b48013e1682004f80588013e120e004f84aa8013e023a004f821e8013e0822004f84c28013e082a004f858782122008304230020c19ac008302e90020c17c4008303570020c0c04008303590020c180c008300050020c03dc008300cf0020c029c00830af90020c00040083000f0020c23d4008302f30020c008c008305690020c2d040083094d0020c10a4008309550020c16ec008300330020c1044008304150020c212400830b0f0020c0d24008303430020c2564008309130020c286c0f5500338053800ce007a003382e5800ce00ea00338206800ce002e003383cb800ce127e00338359800ce12260033818880efa0047004d0011c1a74004705090011c00340aad000f80598003e0b42000f80558003e00ea000f85878003e0822000f842481052001b01b10006c1bf4001b015f00134002e0012000b800a8002e06b2000b83018002e000a000b80678002e007a000b857c8002e09be000b826e8002e0016000d832c800360c0e000d820b800360c72000d8208800361092000d80dc800360b96000d85a980036081a000d804c800360a92000d80598003601d20a328005c0024001704dd0005c137c001700150005c0d5c001700050005c048400170af90005c002c001b00fb0006c0084001b05a50006c2334001b05d90006c2454001b00b10006c0414001b00330006c0894001b011301dc4002e0012000b826e8002e09be000b800a8002e06ae000b80028002e0242000b857c8002e0002000b8005800360042000d82d280036122a000d804e800360166000d8058800360422000d803a80036003a000d820880036031e000d820a80036168e08488005c1a9c0017000b0006c2d24001b0093057d4002e0d3a000b84728002e035a000b82848002e084e000b842b8002e09ba000b81ac8002e0242000b80678002e007a000b857c8002e0b96000b803a8002e081a000b80598002e1466000b80158002e0d66000b83cb8002e06d2000b81fe8002e077e000b81f48002e0126000b80278002e0f06000b8087817ca001300150004c0d64001300050004c03dc0013003d0004c2be4001300010004c002c001304230004c19ac001302e90004c17c40013000d0004c1964001306070004c105c001302bd0004c1044001308490004c2d8c001300e30004c172c0013026b0004c08340013040d0004c1acc001303bf0004c0024001f09810007c15a4001f06bb0007c2bc4001f03ff0007c032c0521) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xaf90005c0064001700f30005c28b40017048d0005c085c001706bb0005c0634001706590005c1314001703ff0005c25d4001708430005c10c4001708ff0005c0efc001706d50005c1acc00170b630005c2aac0017023f0005c1014001704070005c16ac001706b70005c1ac400170a830005c012400170a890005c144c0825000980028002602420009806780026007a0009857c800260012000b817c8002e0712000b81c58002e071a000b82c68002e01d6000b81dc8002e05d2000b82118002e09be000b80058005e09ba0017800b80106004200418112801060162004184a680106100e004182d2801061422004182cf8010610920041820a80106082e0041820880106081e00418014801060116) (ReplayFast.packedGroup 2 0x17857c8005e0032001780378005e01e6001785168005e091a001780908005e110a0017810b8005e0d3a0017802e8005e098a001782138005e0d42001780068005e0e2e001784a18005e139a001784158005e0732001781dc8005e0602001782108005e08120017808681d1a0017))))
def a19 : List (Nat × Nat) := [(4,0x4001fc0cf02f00b804001f), (5,0x2fc1740afc12e08804001fc0f106781fc0e4060017807c022006), (6,0x4001f20f107703a419e0b0), (7,0xd60090030814409e022), (10,0x4d80fe07901f00dc064026), (11,0x19cc23e100078833c16007f02f00bc03e011), (17,0x10007c83c419e0af), (20,0xddc17e0b004401fc07f03881b80c205e027808003e011), (25,0xba011f04801c40dc05e028013c08c022010007c024006)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x380018005e09ba001784a18005e00160017800b801060a2a0041843a801060d960041837680106084e004183508010609ce0041836b80106001a004180208013e0e92004f82088013e07fe004f836a8013e15ba004f82578045a008300f30020c1314008300190020c01bc008309cd0020c210c0083049f02fe400b607fe002d82578045a002f00f3000bc180c002f018d000bc1964002f04c5000bc0064002f0075000bc1044002f05ff000bc1054002f04af000bc25d4002f0849000bc0efc002f059f000bc286c002f035d000bc0d64002f01eb03824002e019e000b826e8002e0aea000b80798002e0242000b84668002e110a000b810b8002e0c06000b80c68002e0cb2000b82628002e0032000b803b8002e00de000b801e8002e0002000b80c28002e091a000b80598002e146a000b85168002e144a000b85198002e00da000b80778002e139a000b823d8002e0b4a000b81cc8002e0342000b839e8002e067a000b81748002e02ea000b81a58002e061e000b83078002e0d6e000b85878002e08ba000b81c78002e0722000b84248002e062e000b818c8002e063a000b83838002e0462000b820a8002e15de000b80c48002e00c2000b82088002e0476000b855d8002e13de000b83eb8002e005a000b809a82b72000700090001c2be4000700f30001c1aec0007069d0001c0174000701b10001c180c000704c50001c00640007018d0001c0014000701850001c000c001701790005c1ad4001705150005c1b2c00170b6d0005c28a4001706ed0005c109c001706a10005c1b5c001707130005c0034001707110005c1064001707170005c2124001704150005c104400170117036a4000e000a000380908000e00120003857c8000e01e6000384428000e042e0003835d8000e0c06000380c68000e0cb2000382628000e0032000380378000e0002000380018002e00ea000b82a48002e0bfe000b82068002e095e000b84ba8002e1086000b81f88002e077e000b850d8002e0ee6000b80f58002e03d2000b81748002e15e2000b835b8002e009206008001c0014000701210001c002400070af90001c03cc000708850001c1aec000706030001c0634000706590001c00640007006f0001c00f4000700010001c1234000700030005c1044001705ff0005c1054001709750005c10c4001708490005c0efc001700170005c144c001706010005c032c001705f10005c2194001704050005c1acc00170b63021d4000e000a000380378000e15f2000380048000e00320003851a8000e091a000380908000e01e6000384428000e0d76000383018000e031a0003832c8000e007a000380008000e0b96000382068000e00160003820a8000e10920003800b8000e0a26000380208000e0d66000381fe8000e077e0003803d8000e061e000382fe8000e0aa6000383268000e0b06000380018013e161e004f856e8013e0be2004f8139810120083003d0020c2be4008308650020c027c0083022f0020c032c0455) (ReplayFast.packedGroup 3 0x1783358005e05d2001782f88005e0d76001780028005e007a0017857c8005e002e00418208801060bfe0041820a801061092004182cf801060196004182c38010615e20600800bc1234002f0423000bc19ac002f02e9000bc17c4002f0603000bc0634002f0659000bc1314002f0af9000bc0064002f0005000bc00f4002f0001000bc172c002f040d000bc031c002f0b63000bc027c002f00d5000bc1acc002f0469000bc16fc002f00ad000bc02bc002f03fd000bc0efc002f0b0f000bc15bc002f0acd000bc2124002f041501ff4000e0d760003834e8000e00ba000383018000e0012000382628000e000a000380908000e00de0003857c8000e0002000380c28000e01e6000384428000e042e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1780028005e00de0017800b800f6007a004185148010616d60041828a801060d960041815780106112200418421801060dae004182578010607720041814d80106009203f0801ec0634007b0659001ec2be4007b0019001ec0004007b0221001ec1524007b020b001ec07b4007b0b63001ec10ec007b04af001ec286c007b05c301df4005e0846) (ReplayFast.packedGroup 1 0xcc0e8c003309cf000cc0fec00330499000cc160c00330247000cc229404590017835d8005e00ba001783018005e098a0017857c8005e0032))))
def a20 : List (Nat × Nat) := [(1,0x10007f03c419e07f02f008804001f), (5,0x11f08003f815807f030817809e02f011008003e011), (11,0x2000fe078833c0fc060017808804001f), (12,0xb004401fc0f1077033c0fc06102f013c09801f009804401a009), (22,0xbf011f05602a010003e017808003a019)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s21 := by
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
  exact h21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1472 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1472 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1472 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1472 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1472 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1472 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1472 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1472 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1472 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1472 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1472 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1472 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1472 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1472 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1472 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1472 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1472 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1472 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1472 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1472 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1472 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1472 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1472 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1472 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1472 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1472 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1472 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1472 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1472 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1472 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1472 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1472 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1472 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1472 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1472 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1472 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1472 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1472 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1472 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1472 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1472 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1472 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1472 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1472 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 11, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1472 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<2827) : outRef i%2≠0 → outRef i/2<1472 ∧ newAt (outRef i/2)=i := by
  by_cases he0_22 : i<1408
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
    · by_cases he33_39 : i<2496
      · by_cases he33_36 : i<2304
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<2827 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<2827 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<2827 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<2827 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<2827 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<2827 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<2827 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<2827 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<2827 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<2827 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<2827 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<2827 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<2827 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<2827 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<2827 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<2827 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<2827 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<2827 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<2827 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<2827 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<2827 → wantedMask (newAt (1280+i.val))=get4 s21 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<2827 → wantedMask (newAt (1344+i.val))=get4 s21 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<2827 → wantedMask (newAt (1408+i.val))=get4 s21 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1472) : newAt i<2827 → wantedMask (newAt i)=get4 s21 i := by
  by_cases he0_11 : i<704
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
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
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
      · by_cases he8_9 : i<576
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
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
      · by_cases he11_12 : i<768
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
    · by_cases he17_20 : i<1280
      · by_cases he17_18 : i<1152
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
      · by_cases he20_21 : i<1344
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
