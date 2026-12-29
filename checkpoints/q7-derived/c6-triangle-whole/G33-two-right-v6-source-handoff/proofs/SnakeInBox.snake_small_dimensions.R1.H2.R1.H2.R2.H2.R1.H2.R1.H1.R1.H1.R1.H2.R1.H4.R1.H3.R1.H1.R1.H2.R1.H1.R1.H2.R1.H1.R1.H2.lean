import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x20701df078416d212c1ae2114828446510943d82f70c1c2fe43d428a0a2c51a0a4025417d425209445f2094024f17c45f009390f40754519075c52a153454c066852907101c509bc1cd071c1f30d6c24a09203540d4c24509102d10b242c808d823508cc23208c400207e81f907e017d else (if page < 2 then 0x11c8b7d11bc46e2f1846911acb782ddd15343f83450d283652c60b162c40b0f099c2650990b6009842602d68b592c64b0d06c8b082c1d15244ed0fd454512b43f08a817785d9443454014f89ed44a10f90c9c8330cd03290d7d12743e081e0ab02a9097825d22fc25c096c25a0965126 else 0x26a09a62f98be12f8cd2f236891b2490b8b248cb892488b8834b489c2280b502278b4e346117945b1167455114a44f512e448511143fcc001dd47801dec7771dd8c6a1b0873b1cd8bd01d147372f4c7382f5874431dcbd219c467b19c0b8419e067731d4b8217105ca170cb4b17245c8)) else (if page < 4 then 0x3a38e8c38f0e3b38391894621186460d17b45ad15f456114e4501132440cc952bb8aea2ba4ae84615182455d1022b48ad02b3cd3e2aecabd2b00c7b2af0abf31e8ac131f4d324611181459115644c112329a0a652990a5c297cc59296ca60286518045e916d455512f4400c0827309c9 else (if page < 5 then 0x3278c9b3de0f77420cc863d8cf6241b4c653198f423cf90514270ee03b7cee23ac4bb82ff50432dc103d2ab8aac2930a50282497c25dc90a3a4cfbf3ef8fbc3eec88f2234f9b1bd870f1be46f73b0064b17b4e35169c5a816b85a916acf2c3c9841f107441b0d3034d0d38ebf3adce92 else 0x31fcc6e3180c152e34b512becadf2b08a7926d092523148a1214878e1d3867d17fc5cc14504750db02db083cdf237bcdee40e103942e8ddf40a50b7372902340950dc3700dbd36acdac40310a1434cff435ecd7735e4feb34ecd383f4cfd241c4d233ed8fb54150d14338ccdd33710b6))) else (if page < 9 then (if page < 7 then 0x194063818d062e18b0625188861d184c60f0f303bb0e8c3a10e8039e0e503920e3c3880e18384103c408100842d0ff03f70fb83de0f603d00f243c00edc399056415105241610500134049c10303640b440ecb0637ecdf737a0dce3720db036a0d8f3538d3f34ccd283484ced32a8c90 else (if page < 8 then 0x32f8cb83350cb230ccc3030b0c262ec0ba52e78b942a7ca9b2a64a932aa0a8f2a28a8029f4a372920a3328bca1c27f4a0527e495d2564989254c94d251493f24cc92c23fc8f923d090c23c88ec23808d5233487f21e888e21e0874219c85b204080720587ff1fcc7e91f587c7191063b else 0x307c2da0b64b7c2d7820e2d3020b2c38b0c2c2817005c414404dcc2904b0b8704acb4d2d1cb3e1f687bf1ed87b5097c255094c24b092424608e023408c01a1067c18103c40a1027825606a418703c009f46f91bd46e91b61a7c5801578d963570d5a355cdd43424d063678d00331ccc3)) else (if page < 10 then 0x392ce4a4148e48410103f40f8e0441bd0534130f083bf0efb3be8e743964e6a38609f03660d94364c8c12308b682138b212c8084f2c7cd0333f480a2010d31200cd1e346c8023408cfc17f8b6717f4c7817f0c762d94c742c78c551568c5114c8c2f3088c2031f04f83168c5230b8c21 else (if page < 11 then 0x281021f3b080a240c0ff61bccf2202d4f850da016602e014125f87781df0b1d0718270360c195403c03d4324be22f450c82b20b7a299ca6342a50933d14fc54368fc34360fa43e9d04a41250484338f9743190c2433d0c343050ac3cc8ef73c50f123c44e9a3a6506e3a6106a41a0b54 else 0x14843b11684632b883002fcc9c12bb02840ac0f1e07686511cf4bab2f5c13a3440c3c3114bd940d0ef40f50eec3bd4a4a0c9042c0bbc6f4070033d1cf0f023c18ba83c0c8293c40dd31c20d6f367cb46295c9ce1f64d4c1c34021058c98a2d007043a94de91090f151c8c7051b25088)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x2cf4b7346e0a202948ab346d0a21294cab246cc99046c899146c489146c089246bd1ae46b51ac46ac02237e51a7465d1903710ce53398c733060bbc2dd0b3b2ad0a122444cf930751b541d0bc1336004b2ccccd611c0cd12b2432f09010773e410763b84f8107b81ed412c3371698332 else (if page < 14 then 0x1c400c1eb47a8019c00b1218009022401b005000d22cc8ad22ac83d17a45e7179054315082bc0ae01e408ac22808882243040af22754ca11748d4a152c566194c65516c05b20dc448e0018d52354cd913640d923444cf234a8cf13454db637d4de64700c433110c4e2cf0b7246dcb30 else 0x40650be3dcd0e11d80918244845f245c91f24545bc2264898117889a2254893225cce93714de72ad4cea361c46110fc45b10e844f1190f7e4050f8940410111c6c9ae1e7876f2ff826b09b80320be864c307898d35b8bc50d98d132fb0cab2f3c2ff4264b3a33bccd326a8b1a2cc847d)) else (if page < 16 then 0x3f410173cd4f363b34ed33e20f8a3624ce73618f713dc0f8b3fe50282adca59371872b33acf8e3fe902a40e90bb42f10df42f50e02af8a18285891619a0a1516f8a1716fca541c9c5c016d05b716e4995265899a1c909933d70f5f3b40f593f80f723ce0f5b3db8ed44018fe143a50ea else (if page < 17 then 0x1a9c2e2000c44a112475b09a46f20b741d20b9cee53b9027b37e82e111c481b1c18a783c1c6ff199823b37acdf3045833a4194eca3b58f331be097b0c10ffd3cec66319a466b29dcf393eb8fb0400cf3c43a09d8275c9e119606601e187871e20fdf1ca0af91e249d94000fff3f3cf60 else 0x19b03a23c00d500e94d681c002941c0470a1118ae70ad43312b8c65c27146791e48be00a58dff41582783d602b435f4d7c4230d7441ecdae0a0806b41e86c841349c4014cf8027187b2272c05c3f1830326fce8409b476d1d6427f3b9c2830acc443270044511209ba25c46ab0904335))) else (if page < 21 then (if page < 19 then 0x2924fdc108c70739381683c585bb0ea4b4a2f2875e16d4b2e381c7511e7079d115427e09c43063628efd0f10a950c48a943214cf81d84dd53d980590cec35e1e68aba2f7876a0c6041e115004e0a0471a196403019c8661305ceeb26f8ff333d07090a4827301402e0267cddc0a4c034 else (if page < 20 then 0x3b30bdc3a7c7960d107431c789af0ba431e1db0af51a047170da842e1d4c35d33a0c9236e81bc30e019027701ce0e0cc070e44c4a0cfc1b81dfc4741df4f0a1e30f093e60a2421b8efe3598f0e38c49e23c2cf0f359c70c1e2cf0c19d4a073bfcd6a356070b01a404c2620f0d2cb4f04 else 0x46e43392f243490c0509738ccc543ab0074393098e3c144402064ae046fc30a0dacd693680d0c31e4ca405bcca528185c6291ce362cdce4f2be0aa72aa4a4b171c9431d305bd0080c1b16e85b31c64ecb1cc45c52aa8ade2ee87401cbc3130c6472e1e5c81716b456d0c3070e1e7c99c)) else (if page < 22 then 0x42fc8b63fc447f39842420cb49a309344671ca8e341fe49811d08f4326cca0e3c4cd6b3b3847337f0749064816b0d5cc3a431ce9c1ac0bff2ae0d0e2688fca28740633604bfc0d2cbce3fc098f193cb6c229c77017550960c2c5db174444b2c48ec32f0cda4343c4621dac2743070b44 else (if page < 23 then 0x2f20c802fa8da20d0827209a823740ac30906e8a5d10f10982b442dc0d1cf7926e09ad1dc4bc040d477440bd0311a2c6fb3a90fef3ac84360e4c4351ab0985276cec710844323bc0eba1c5901a40b07023b2006c35c80071088d703ad47b41ecc68c3af10863bccfe2421c96f38088b7 else 0x11c33264747325c5c132047351bac713326065d2d086c5326831a0db43d33244cb43388c6f236074d19f03820000ea60d8caeb3384476145cd8e1d2d0752f0907f059507c33b02f03130c61260830d1d04bdb0e7cbd526ec772)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x1c9d1662dc116645991664598b82459916645991660c3819d45991662e8c6f54599166059870c4599166096d16617bca7945991660ca11664599166348116645991662904fe1459916607103522959166174d1661124abc000074b16dcd1d16f423a08bc2fe25587050bf4d2d1ba8ec2 else (if page < 2 then 0x4598fbe459916645991662d85166093116629b430945991663aed1663d6116610b024145991662dbcaf931c11661880ae53b18acf1964c8d09591660d451660be02592449166459830d459886e45991664598aa8459823d4599166459916645980ff323916645991662c491660968b95 else 0x4599166459916645991660d2d166459916634844594599166459916621a0a6a455916645611664598b2e45991664598d56459816145991662e00ba745991660d1916645991662ecd1661940d1e4598719459916645991660bed166459830c2cbd16645991660908964349115a39d8350)) else (if page < 4 then 0x4599166459916640b5166459916645991664599166459916645991664599166459916645991664598b644599166459870f459886045991664599166459916645991662e711664598308459916645986f232ad1664549166459916611991664551166007d1664598fc545991664599166 else (if page < 5 then 0x4599166459916605951664599166459916645991664599166459916645991664599166186d166459823745991664598e3c45991660ba11664599166459916645991664599166459816019511664599166348cebd4599166459916645982df3b1116645991660d6916645991664599166 else 0x45991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664598c62459916645991664598eae45991660994644093d166299cba645991664599166))) else (if page < 9 then (if page < 7 then 0x45991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166 else (if page < 8 then 0x45991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166 else 0x45991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166)) else (if page < 10 then 0x45991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166 else (if page < 11 then 0x45991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166 else 0x45991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x45991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166 else (if page < 14 then 0x45991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166 else 0x45991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166)) else (if page < 16 then 0x45991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166 else (if page < 17 then 0x45991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166 else 0x45991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166))) else (if page < 21 then (if page < 19 then 0x45991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166 else (if page < 20 then 0x45991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166 else 0x45991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166)) else (if page < 22 then 0x45991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166 else (if page < 23 then 0x45991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166 else 0x11664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166459916645991664599166)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x4a015006801c00c00520260124a015006801800a404c0240044a015006801c00c005202600449814c06601b00a004e0220036701b80bc04fb80bc04e007dc05e029013ea02d01480963e11d8f84663e1118f027807c02000f806802c00e8f02780bc03e010007c03400e8f02780bc03e010007c02c00e8e84463809c01e008003a01a00a00323809c02e008003a01a00a00323809c02e00f004001d00d00523809c02e00f004001d00d0032d80ec03600bb603b00f806ed807c03600bec03e01b005db01d80740376c03a01b005f601d00d802ed807c03a01bec03e01d00dfc03a01b005c642231804c016004001900b00500111804c016007002000c80580291804c016007002000c80580116407201900ad700f806402fb807c032017f806402e007d403a01900ac40120050010004401c00c004440120050018004401c00c004440120050018008002200e006440120050018008002200e004440120050018008002200c004620110068026780bc03e00f9e02f007802e7807c01e00b9e02f008803e7807c02200f9e011007802ef008803c0173405a01d006cd016804401b3403a011006cd00e80340176807401a00b9a011006802ed0088034017d0088034017080440120050010004801800924052011004c900c804401348064022009c8044012007,0xf2b0ec70e630dff0d9b0d6d0d400d130ce60cd00cba0ca40c400bdc0b780b620afe0a9a0a3609d209a409760948091b08ed08bf089208640837080b07f50791072d06c9069b066d0640061405e70583051f04bb045703f303c60398036a033c030e02e002b202850257022901fb01cd01a001720145011900b500870059002c0000) else (if page < 2 then (0x1c40c2051008f1030814409bc40a204f008e1028813c023c40c2051027d102781240234409e04d008f1028813c09b840a204f026d3c25f4f088d380dc05e028013c09404600753819c06e02f014009e04a00767813c08e00fcf037813c08f9e05f027811f3c09e04b023df027812c08fac0b604b005eb027812c0176c09e04b005eb02d813c0976c09a04b005cf026812c017ac09e04d025db02781340979e0c7027811f1c0ce049023cf024811c00f9c09e049023d7027812408f41097d0425341088cec25f3b08fcec2233a05d01e807c03c01d80c80553a05d01e807c03c01d80a80353a05d01e807c03b01900a80353708ccd816c07601f00e006e03200b4d816c07601f00e006e02600b7603701a80ce5e11f9784465c0ae01f00c005e02a013003a5c0ae03700f806002f015009a5c0ae03700f806002f015003a5c0ae03700f805e02a013003af015809c01f2d08fcb42232c05601b007803001680a80492c05601b007803001680a80192c05601b00780300168090019ac07602b005eb01780ac017ac07602f015f602f015802f580b405600bec05a02b005de02d015802e5211f,0xd250cf70cc90c9b0c6d0c3f0c110be30bb50b870b710b5b0af70a930a640a350a0609d709a9097b094d091f08f108c3089508670839080a07db07ad077f0751073b0725070f06f906e306cd0669060505a1058b052704c304960480046a040603a2033e02da02ad02970281021d01b90155012700f900cb009e0070004300160000) else (0xfe06f02780bf881bc09e02ffe071037813f881bc0ce04fe206f035813ff81c40de06bb603b00f806d035019009802ce206d02680b7e81c40da02dfa0710368137e81b40d602dfa06d0358137881b40d602de206d0358137e81c40da06be206902480a7c81c40d2029f20710348127881a40ce029e20690338127c81c40d2067b0853ec2141b084eec212fb084b6c2129b0847ec211db08466c2111b0038010006102f01700b0050b003800c205e02e01600a0020b0038010006102f01700b0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020c205f02e8166bc0de03f017c0b4056027007bf817c09e01fbe057027807ff817c0ae04ffe05f02d807ef816c09e01ffe05f02d813f0817c09e01ffe06102f813f0817c0b601ffe06102f816f0817c0b604ffa05d0268077e81840ba01dc205d0268077e81840ba04dfa05d02d8077081740b601dfa06102e816f081740b604df20590248067c81840b2019c20590248067c81840b2049f205902b8067081640ae019,0xc400c120be40bb60b880b5a0b2c0ac80a9a0a6c0a3e0a1009e209b409860958092a08fc08ce08a008720844082e0818080207ec07d607c007aa0794077e0768070406a0063c05d80574051004e2047e0450042203f403c60398036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0x19a0ad04882373413a091046e48264122089a904c824411392099044821efe17dbf85e6fe171bf8586fe14fbf84eefe135bf84befe12dbf84a6fe11fbf8446fc0fe04001fc0f4076037017afc0fe04001fc0f407603700fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafc0fe03f81e80ec06e02f00fafa171be8586fa12fbe8446f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f3e81ec0ea06df606b02d80eff81ec0b603bfe07b03580eff81ec0d605bfa07b02d80efe81ec0d603bfa07b035816ff81f40f603bfe07d03d816ff81f40f606bbc85c6f2161bc84def212fbc847ef211dbc03e010007903b01d00d0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038fe07702b80dff81dc0ce037fe077033815fc81dc0ae037fe07903b80dfe81e40ea035b88586e214fb88506e212fb8847ee2111b803c010007103701b00d0050b803c010007103701b00a0030b803c010007103701a00a0030,0xbd90baa0b7b0b4c0b1d0aee0ad80ac20aac0a960a800a6a0a540a3e0a280a1209fc09e60982091e08ba085607f207dc07c607b0079a073606d2066e0640061205e405b60588055a052c04fe04d004a20474045e04480432041c040603f0038c032802c402960268023a020c01de01b0019a0184016e01580142012c00c800640000) else (if page < 5 then (0xfe070037c1b40d6067017b801be0da06b033813c05eff06f833c13fc20df067827ffc1c20df067f003741b40d406602700b9fa0dd0668277841ba0cd04efe83841ba0cde006c83581a80c804c0163e01b20d606a0320130058f90708364133c20d90648267e41c20d9064fc83841b20d7f10688334123c20d10668247841a20cf048f703781a00cf065031811ddc0de068033c19408e0276f834419e04fdf068833c18fd80dc068033419408c02673833c1920c7fa05f02f01760b204d00ebe81780bb05902a813403abe05c02dc1640a604b00dbd817c0b805b82c812c036f405c02d41640a404a00d3b817c0b005782a811c02eee05f02c015e0a604700bbb01780b005682a811802cad055829411bd60bb05782afac1760ad055f582bc15a0abbb05782b4157d00b805802a414c0a40147402e01600a90530220051ce0af054829f7814009f04d025811c01ede05f028013e09a04b007b7817c0a004f825811c01ede05f027c134096047007b7c17e09f047de028013a09a04a0230039b40ba04e026c12408a00d6c02e014009904b0250111700a004c825812808800c6c028013209604a0220031b00b8050026412c09400c6c02e013209604a0220031b00b8050026412c08800c6b82dc13e097d704f826412fa00b0050024411c08c0086802c01400910470220021a00b0050024411808800857027812008f045021801d9c0ae048023c1140860076702b813c08f045021801d9e0af04f823f3c13e091047e682b413a08d,0x113c10e610901061103210030fad0f7e0f4f0f200eca0e740e450e160de70db80d890d5a0d2b0cd50c7f0c500c210bcb0b9c0b460af00a9a0a4409ee0998094208ec08bd088e085f0830080107ab0755072606d0067a062405ce059f054904f3049d044703f1039b034502ef02c00291023b01e5018f013900e3008d005e002f0000) else (0xdb02dec81675c0afa2051cd026e48126fc07f7a03dbb01ddc80e6bc05f5a02dab015d480a69c04f420219f00fce80766c0373201993009c880463c01f1a00d89004c001fe0fa07b03b817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1ee0df05fff83ec1ee0bf8083fc1f60df8003f41f40ec06e02f00f9fa0fb06e82f7f41f60f506efe03ec1e40ea06d02e80f5fe0fb07582effc1fa0fb05dff83f41f60eb8003e41ec0f407402e00f10007c83d01d00d805c01e3e01ee0f2073035816c076fe07b83c81cc0d605b01dbfc1ee0e705bff83dc1ce0d7ff07c83dc1cf0007883b81d80e806802c2000f107703b01d00b00387883b81d80e806802c00e10007883b81d80d005801c3fc1de0eb057fe03c01da0ea07203300d9f80ed07503901980ac0367e83b419a0adf1076833415bfa0ed0758337e01d20e60720320150068f9074839c153e20e907382a7c41d20e7064fb03b81d00e706302980cd0007083781b80d80680182000e106f03601a00a00304001c20dc06c03401400608083841be0dd,0xc500c3b0c260c110bfc0be70bd20bbd0ba80b930b7e0b690b540b3f0b2a0b150b000aeb0ad60ac10aac0a970a820a6d0a580a4309ec0995093e090f08e008b00859082a07fb07a507760747071806c1066a061405be058f0560053104da0483042d03d603a7035102fb02cc029d026e021801e901ba018b013500de008700300000)))) else (if page < 9 then (if page < 7 then (0xe504e024c0393809303280738013809303000727012605500e67027012604e00e5d027012603a00e5b027012603600e57027012602e00e54027012602800e4e024c04601cba057024007402e0085702a012002e0140042e813c09001d00780216c09e04800d803c010ae04f024005c01e00854027812002800f0042e813809001d00700215809c04800b00380109e04e024003c01c0085d026012003a00c00427813009000f0060021380980480070030010fc04982400f80109304801cc021e009304801c0021ca09304800424c12006500870024c1200600084982400aa010ba0498240074010b6049824006c010ae049824005c010ac0498240058010a8049824005001093048008c021380930480070021f809303e00164c0e6005f004981c000bca093002f0024c0c0005ce049813800b7409301d0016b012602c002ce024c03800593048004000bc706371c08d01040ff81fff40fbf607bf903cfb81dfd40ebe2071ef037f681b7ac0d7d2069e7033f081877c0bfba05d,0xbd00ba10b720b360b070acb0a8f0a530a1709db09ac0963091a08d10888083f07f607ad0764071b06d206890640060405d50599056a053b04ff04d004940458041c03e003a403750339030a02e802b9029702680239020a01db01ac017d01670151013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0xe004981cc0c1e00e004981c00c1ca0e00498183801260650307e024c0f8055f804981e00abe009303801578012606002ae7024c0e604ece049819409dc00ce049818009d9c09302a813bf017409303e00ebe017409303c00eae812607301d7802e812607001d7282e812603aba0498194075c00ba04981800757409302a80eb3817409302700ebc016c09303800db9416c09301b5b024c0ca036e005b024c0c0036ba05b024c074036f805a024c0f0034e505a024c069c00b404981800695c09303980bbc015c09303800bb9415c09301757024c0ca02ee0057024c0c002eae049815405d9c0ae049813805d740ae04980e805d6c0ae04980d805df80ac04981f00595809303980b3c015809303800b39415809301656024c0ca02ce0056024c0c002cce056024c09c02cba056024c07402cb4056024c06802ca804981cc051e00a804981c0051ca0a804980a2a01260650147002a01260600145d02a012603a0145702a012602e0147e024c0f8023f004981c0047ca093011f0024c0c0023ce04981380477409301d008eb812602e011d6024c058023fc04e024c0f801cf004e024c0e001c,0xd2c0cfd0cc10c920c630c340c050bd60ba70b780b490b0d0ade0aa20a660a3709fb09cc099d0961093208f608ba088b085c082007e407a80779073d070e06d206a306740638060905cd05910555051904ea04ae047f0450041403d8039c0360033102f502c60297025b021f01e301b4018501630134010500d600a70078003c0000) else (0x2b81576813401b7409a00dba051026ed026812f48124013a40b204992047004e9024811ec812408f44092047a301980ac04e024011c00d4606301980ac048023801b28016a80172815668017281364801728126a8126681273011d60239c0472808e580ac0172c03600bac03600b9600f005d600f005ec01e00bac01a00bd8034017e00d005c700b801e700b801ee009003ca005d002c80163005c6007b003c6005b002f16381f02377eb034ee5e325d702b013c02e016007bf015c09803e00b80313c09c04c0078038018f804981e00e7f80f004981f00e1f00f004981e00e1e009303981c3f01ca09303e7e024c0f8065f804981e00cbca093039f8024c0e0065fc070024c0f8060f8070024c0f0060,0x882086e084d082c080b07ea07c907a8078707660745072406cd06760662064e063a0626061205fe05ea05d605c205af059c0589057605550534051404f304d304b40494047504570436041603f703e403d303c203af039c038b03780367034f0337031f030702be0275022c01fd01c101850156012700f800c900a70078003c0000))) else (if page < 10 then (0xe9064822764192089e906c83272418e089e9064831f641920c7d1064831f981ac0ce064031c10dca0cde5064e68326cc1273609397049ca824f2c13608b9b046822e4c11726087e6033f6073ee073ea073d604b015ed03580af681ac0979c08e027ee067023ef033811f4819c04fa40ce047ea065da065e6023d6023e606bce023e6067d6067ca023e6065d6065f605b00dfb02d812ef816c037ec0be05bba05b00dfb02e816ee816c0977c0ba05bee057023f702f815ec815c02fdc0b2057aa015ea055ba055b2055e605bae013e6057b6057e6055b6055,0x6c0069e067c065a0638061605f405d205890574055f054a05350520050b04f604d404b2049d048804740460044c0438041703f603d503b40393037203510330031c030802f402e002cc02b802a40290027c026802540233021201f101d001af018e016d014c012b010a00e900c800b400a0008c007800640050003c002800140000) else (if page < 11 then (0x3f01c80bc05a8290126034ae04501b809403e01800bc05401a0070030017be0cf047f8016000ff07e83ac1bc0cf05f4001e20ee07403401617c0a004f824c11c01ef605f02e016e0b204b6d0358120010002c001c20de06c03401417c09e00fd38673002f002000c205e02e01400600200088017801b40d603000179c18e0be05802bc11c02eb002000c205e02c01400416004001840bc05c02800833815c08f10048013c06002000880300111002800c00400110070033c01ca0708c02600b0038010007c032011003c001f20e506c02e25c0ae03901b80c803e01d80dc06002f011004801c004d880e5e3819c09fc702b813f4e19cc1cb7c07e02000fa07a038816c09a03cb803c010007d03881b80d004f026de01f008003c81d80ca038bc03e010007903b0154071fc0fc07d83c81d40dafc07c03d41e40e406a7d02f81760b2055026bec1d60abfb07783afb41d60abfb07683af9c18e0a7f7073829fdc1ce0c7ef073831fa41ce0c7f7074839f9414bea0e5e9072f5839fac1cbce0e5fb06e836fdc1ae097f206d03581a8092f3049ed824f5c127da0cd046ee833411bda0dd066e8833411bda0d1066ee834419bd40da066032c11404a,0xdce0d780ce10cbf0cae0c570c0d0bc40b7b0b3f0af50ad40aaf0a3209f609a0094908f208d1086d081607f4078307460694067c06590636061105a0052f04d80481043803ef03a6038403620340031e02fc02da02b8029602740252023d0228021301fe01e901d401b201900154013f012a011500f300d100af008d006b00490000) else (0xaa804f00f803c0091c04e017007802d0100074034011b0038010006102f017009e020008dc010007f03881a009e030008df810007f039813c07d3c08003081780ae05001f008003e0190074081ef833c1940c6027dc01e00cf04001c40ca04f0185f810007f039817807dc008003081780a004902380c00400110064b00ca03c01800b4019bc0be050027c1340968c015c0700350100074032008d8809c049807377024c0be04f00ff8024c0e004eddc093030817c09fb40d602d015800ba680cba680abbb8d8a05a02b6f02f813e000ff07d03b81bc0bef2070837c1a80cf0495a0240068010f206f835019e09f0497f83c81be0d4067824bfc1ce0be05c02dc1260369702b807c030017808c01d9c093048004220090024811c060020008803af8140093047007b381260079702b80ce04701f00c005e00ed8a09302f813c03f6c0ae054029c127d40ae05602ac1279c093035019809d7c0b805b82b8150093c400bc05c024c05a029012f28338127f80ce04981f33c17c0a0049807a000f107703a019a0b00386c504981cf881440937e07f02000fe06e02b813c07c037b802000e206e03280c25c0ae03700f806002f011d7024c0fe071037e5824c03d2606a03301540140060026c406a00176202b812602ee3813c0933c09300f4001e20e406782f81600af049823bf812607e8003841a00cf06482c01400910460043771b14127c609701b80d602f016807f3c17c0a004f824c03da20cf050027c12604f00f71c1ce0cf,0x113810f9108810170fb30f690edf0e930e2f0de50d5b0d110cc80c640c320bf30bc40b850b490b310b190ae70ac60a7c0a330a0409bb0972091c08c50896083207f607d40770073106f506b9067d063405db05b9058a054e04f704d204b1044003f6039f0363034102eb02c602940271024f01de01bc013e011900c2007900230000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x69a06401234e19cc19804cd34673c420ba05b00e806d928c420b601b62305d00eb25188f2502e816c03a01b64805b00db25188417403ac90621c445f905700bb1117ef1002b805d880bf37e8ba20a80145fa2e9df805400a2fc1746e916aee816a6d41606d315febf022810c00a00300126b84001012b090bd00de74e193f6b07c01e3811bb41c0060dde0e00306ec06d016b5883581a805602a6b034d833809da6819804ccbe0c802464805d00eb1002d00697e015802ce2c6ed0720193621a6c1a8054ce4649e3033b8c04e8003f41c20de0680334140060c80540278130090022009004401e004d3404c0244001fa0e407083781a80d006382800c1a680a204f008c001e40e106e034014009f0490182f80fc04001f40f405501e4b80dc03e01800bc04c00e9701fc09e03e01800bc05a00e005f883901a80d1067d602a014bc80e106a034419fc80d4068833c1230007203841bc0dc06a033c141900a804c022410c008c804c02401120860047203501980c8fe04001fc0f405e02780f807603001780b401d700a004c824c1100189701fc09e03e01800bc05400e,0xce70cc20c900c780c390c070be20bca0b8b0b660b340b1c0aea0ad20aad0a950a630a4b0a260a0e09f609de09c609ae0962093d0925090e08f708d208a0087b0856081707e507c0079b07760751072c06fa06c806b0069a0684062005a4057f050104cf045e040703b0033f030302e102a50269020501bc0173014400ad00640000) else (if page < 14 then (0x3901a80cc06402a01300900220027203501980c8022009002800c004b681c80d4066032008a8e07203501980c8022e406402d01580a804c0240048009c80b405602a008802400a00300128e07202d01580a8012c80540260120044012005001800947032015009804800257c044012005001800927011004801400600242404401200500180097f07501e80dc06c03581280552f07501e80dc06c03581280551f07501e80dc06c03581280557f07301d80dc068033811804d7d06d01e80bc05c02d81280356106d01e80bc05c02d81280351f06d01e80bc05c02d81280356106b01d80bc05802b811802d1f06b01d80bc05802b811802d6106601b00b805002681280191f06601b00b805002681280191106401a00b0050024811801161045012805401a00700300173b045012805401a007003001711045012805401a00700300171f045012805401a00700300171188120d00287bc3a105f00fb781a782c006121088e0de02f64c2fb050026804001a9ac4ad07701bafa04b005ad4027013001c00c5a82bf827003969813801cb5057f04c0062d302600315f81240900090042bf1554124012b00090045021802000a0030013b51cfc1e40f003901c3a083c81e007203876a3a083c80e5da0e7e0f203974307901cba11c5c1d40e6035019ba11c0c1d40e40350193a01c5c1d406ae8470307303900cc064e80717073019bb483f01f007c03c76b07f01fbb583f00f9cf8e2fb141b40d602d015b7703681ac05a02b6ec06b015b4e19cc190048cbe0cc02669c32fe9c0660320098048,0x11ea117b110c10c2107810090f9a0f500ee10e970e4d0e030db90d550cf10c8d0c290bc50b610afd0a990a3509d1096d090908a5084107dd07790747071606e506b306680636061205d305a1057c054a052504e604b4044e040203c30391035f033a02ee02a20270022401f201b3018e01690151011200d300ae007c0057003f0000) else (0x3fc17e0bb8083fc1c3fe0bf04fc041fe0f1a0020007c03c01c00c0041f407a02dc405e02dc405a011f407602db803c010007d03881b80a002de2031016f202900cf2037014f2035014e2029008f901c80a7101780a7101680a7880c405302079030c081f40f30207f03efd01e80ee040fa0618103e81c710178046100e804708084023080640230807c023c40620118002f81780b80580282020b9b9050de82e6fc1738404201fed617e07f01d80dc06102f00bfb597402000f607701840be04f01158010006102e016c0a004f01071c19e04f88014005202000880380191002800bc0400110070032aa01b80bc050017808003e011007003000974023c09e02f008804001a00b003b7013a09a04a0230039ac41e6054c400f106782f81600aa05300ba000f107583901a80cf06682c00e17c0a204f9e04b007f4038b81a80cd00072833c160070027eed07903901a80d106781c80e00640307400e3839019206402b013e3c05e01f008003e0160076ee36283681ade20e706c034019e0c90440123a11c0c1c806a0330192000fd07903901c20de0680280124060e80717037813c05fd08d8a0e4070031c0cc064030015808fa70ce604c0247203501980c805a02b0150044012,0xe360e140df10dcf0dac0d550d340d140cf40cd40c700c4f0c2f0c0f0bef0bcf0bae0b8e0b6e0b4d0b2b0b090ae70ac60aa40a820a620a420a210a0109e109c009760960094b093609210900089a082707c307a0074906f2066505f205a90584051e04ad048c046b043903ef036f031602bf028d022a01de0160012100a1006f0000))) else (if page < 16 then (0x1fa0bd056fe82f41774209d04cd0827c13342099048d0827c123620a1bd050c081fc0e302071030c081e40e37e0b704fdf82bc13f7e0a1bf058df82f7f80fc077fc07e0378103f81e7f80fc03f0207f030c0414301058c0417b0105fc041e20e18083e41c30107c83c6020fd070c041fa0f1be03f010007f03e81d00b803bbe03f010007d03d01e40d8035fa03d01afa035016fa03500efa03b01af203500cde01f008003e81e40ec05801af203700cf901c80dff01b807fc80e4033080740330807c03384042019fc06e02ffc07602ffe03f017fe02f00ff101880bef415a09dbd05d82768413a091a104f8276fc1760afbf05d827f84142099e105082778414209fe10508247fc17e0b7ff05f82be020ff07cc041fe0fd,0x8bd089b087908570835081307f107dc07c707a507830761073f071d070806f306de06bd069c067a065906370621060b05f505df05bc059905760553053004cc046804470427040703e703c7036303430322030202e102c102a1028002600240021f01ff01de01bc019a017801560134011200f000ce00ac008a0068004600230000) else (if page < 17 then (0x38019e0a0049818005c01e8f01fc09e01f00d004401d900a804c02400e402a00900300123807b02d80b403a0118e015405a01d008ff02000fe079037017807c03c01b80c00410003e01e00c005202000c804401c00cf207083741b20d406782f814009f049023803d1002800a4040019008803a2005002780a403e0110044400a002d00e804401d0007083781b80cf048c001c20de06c033c1231c02e00f003a0140088033b583f81f00818f02780fe04f00f806802200eb803c010007f03881b009e0119402a00d003701800a404c024cf05c827c12601eb805a02a014009304800e6c41275e093048807bc010007d03d01c40dc06b02e014006001dbc05001f00c005a01f00d004401c00bff07d03b81ce0de05b81fbfc1f40f607703780fd3401d80dc06a0059702b80dc06b01f00bc05a00e8083fc1ba0da06a0332b413a093048f7033c17c0af0550247841bc0dc06b03501a00c805002638419e09f04d025811c01eee07382f815e0a904700ba000bc03e01e00e006002000f806801d720b705adc82dc133e80b403be80ec03bf407a01d8101cdc82a4133720b5054fc82e4153f20b905bfc82e41330107e83e7d018f203181018c201f00ee101080771010f2021f40437e0b7057fe03b00fc080fff010fe031fd05e82d6f41760b5bd05d82b7f417a09d,0xf3a0ee40e8d0e1e0dd40d970d0d0c900bf90ba20b4b0b010ab70a6d0a1609e40980091c08b8087c0826081107e2075806dc0686063d0600059c0552052304da046a041403be0341031f02fd02dd02bd029c028702650243022101ff01dd01ba01a70194017f015f013e012b0118010500e300c300ae009b00880066004400220000) else (0x1ca09301e80778019e09303000e803c010ff070827c127d042000eb07403401260720387f833c12606000f0042000f107603901a80cf04981c33c176093048807a700fa06102e016c0a004f010007403400cff067824c12201eff067828012601e8003f81e40d403f81c80c804f01680740237e07f02000fe079033817807d0007103701b00d005c028013409400cfe03f81e80e206e02f00bc04c00eed617e07f03e00e604f01f6480a002e816c08001c00c004001ded65a607803841b20c903f81c40dc06702800c2f80fc04001f40e605c00ee4807903b81c80cf05f02c00fe03f017008ba11c0c38e0e4064819009fc009c04001840b805002780ec03e01d00667027812008f045021b8e0e7064cf01780b803b010007c03a00e0067e03741b40d40660272000e206e035817009e04d0180032000fc07883a81ce0e406a033c1980708003fc1e20ee07383781ae0d006481c2000ff07e83b81c80e106f036c1a100072833c160070ff07d03e01e40f107303781ac0cf8003fc1d60e106d83581a80cf03b44009e04d017808002200cafc100079038419e093027808403a0048003fc1fa0eb07083701a80cf8003c81c20cf049824409e01ee3833c1937007801e40e206e03381400615f812604f017803c0090007203841ae0d40678324141d042e010107901f80dc06702800c34e169c1ca022e8217007903c010007203701a00a0030afc0900080012000fc078839c1c80cc06382c01591e04f017805e02000f806801dd08e06170078039010007103601900a004f01878833c1400910470233601700a004d02500bc0400110070032c007103081700b60500278083c00e206c03081700b605002780bc041840bc05c028013c05e02a013008002200cf107703a01c209188014009e02f0100044019e008003881b80d805c02801340940300064001fc0f206a01fc0e404f01800b403a011b801fc0e206502780c2000fe079028009e0300168074023840bc05502800b403a011b803c00fe0710338140092030f207883901ac0ce06402bc13e08e01778837819e0af050027c11c02e00f4b80fe04f01800bc05a00e005cb80fe06e01800bc05400e,0x18bd188e1838180917a3175a16f616ba163015f415b8152d14c9144c13dc138313101276121f1192113910af106610430fd30f8a0f1a0e9c0e1e0dad0d700d000c8f0c380bb80b540af00acd0a690a1d09b9094609140894086207f1078d06f306aa062e05ca054d04c40488043103a7031c02d20261020c01a8012b00bb00570000)))) else (if page < 21 then (if page < 19 then (0x1b1016c09301b4001fe0f607703ac19e0b0057f2033c15e0a00498244118010cf057828012601ecc056024011a08aca05a02b0048014006dc05e028013a09a04a69a04e01840b202200cda6072035019e0b0050024411c06101080438e057024e9a030814409fc008003081780b005001f00f00700300105800c2057027813403a019ce60da02b8130091ca0d6067021b801ac0cf02b0134044020e406b033c0ac04d0117903901ac0cf02b0134045c80d6067815809a0220100047f80fe07102d814009e02000f8044019f808003e81e80d805c02801340940200088038019e80bc05c02d812807c02000f806801df80f804982040e3fa0e104e824ffc13a09303e00e8058010ff07e83c017809303800ea3c05e02d80ec04001f0077f83e81e00bc04981c0075c00da06a033014009d04982300b9da8e060f207201932403f817e09f03f81f40f204f01f00e0060020e820fc079024c0f9fe0e4070836c1a80cf04ed80049024010007103601780a004f017808003e0100024001c40dc06b028013407c03b01800bc01d8801e20cf05802a814c04f00f803e700ac04d0115f81fc08003f81b80bc05b01df4238183900e206f032013ec0071030816c09e04d0105c41fc08003f81b80bc05b010007c01da00cf058027c1220880085c41fc08003f81b80b604f00f8046bf024c09e0110078012000e206c027813405e0200088032c007103081700a004f010007f8816c09e02f015007c03b5f819c09304300280096004001840bc05c0280076700b4056026808803bac41a805a02b0153681740ab04e026c125c0c2e00fe078039010007103601900a004f0184001e20eb0740340161c0c1e40f007201c00c9ca0be050024c03ddac2020f104e01700b604f025008003a01a006440120071028008002200e006580049024009e01f009003c009700a002d00e806802200ebf03f810007f03d017809e02f8003f41f40ec06e02ec0f93807a03081780b805b028012804001d00d0032bf0440114086038814008e02000f8044018004,0x1749171716b31650161415d81590154714fb146e144b1419138f133812f912ca1274122b11d5117210f510510fd50f990f6a0f140ebe0e670e110da10d620cc80c890c330b7f0af50a820a5309ef0996093f08c1086b07fa07ae073e06da0685063905e20599055a05110477042d03e103a5030b02a7024101ec01880131009a0000) else (if page < 20 then (0x72037819e0ca06302bc126091d8a09302f813f3c19a0b004e824411d9cc1c8093033815009e04701174238185381c8071032017809e04d025011801d7c0ae01f9c04c024c04201fe8470307201c40de064017d841780b8057027013009304801c40dc061028008804001100744015c09c04c024c120071030814005c02000758013809804981fc0c2057028013c0410007f02f016c09c049824009e03fe0616107f039012608003881780ae05002780f804401ed8a0fe04981840ae04f011008003f5f81fe0cf049813c01f5f81260900086c504981c00c205702780880415f812604f00f803fa0839019e09304081c80c37e07f033c14009304001d80dc06102f72836013209303c49818400fb14126055f803c00f5c09304801c40631004801c40c2030010004401c008cf05b028013e09301b0070030010b802000e206e0328142b812602e0160070021ac4126056ae04001ec0e206e035814007c02f00757023801ec008003081780aa020b802000e206503080477705801780a004982000c205e0280083f81f00be05c02dc1279e0be04981840430007f83e01dc0ed07582f816c093ee05f02c015e0aa0534001fc0b6056027012609002780da000fe05602a0138093048013c0510007f83d81c80cf05f027c12700078833c1520930387c03801b20c8049e802c01400910460222b81580a804980c7a41ce0be05b824ff01c00dd066024e000ff078833c17c0b805b824c0e10007c03b81da0e9072033c16e09300f6782dc126061010ff83e416e093ddc69a04981840ba05900ee2007e83e41260348003fc1fa0f9072033c13e0938003e41e20ee067824c0e10007c033c12607c03c01c3fc19e0be057824c03db14afc09300f807403601700257e049807c02200f00271c1cc0cd057024c05dcc0ce064024f39824c0a804c0245b82bc152093,0x151f14bc148a144113db1341132012e4128b11bf112710a910380f840f110ec50e930e2d0dee0d950d170cdb0cb90c940c750c390bc80b580b0e0ac50aa00a230a0209b8096e08ee08a5086907f807af073e06cd0669061f05e3059a055e052204e6047503f703bb038c033302f40290023901e20199013300e7009d006e002f0000) else (0xd886739702b80dc03b01780b401da70ce6061028813e9c06e034817809e04a024803a3c05701f008003e0190076ee35883534017e09104702230817c0afae0c705f028013e08ed4066032016c0980480110012b0138090046822aec15e0ad0175f02f01760aa049df809602b007802300e80478183c80477e07f01fc0f407102f013c07dd00e071e04f017807601f00e803abf022810c060007f41072838419e0930386ee04981cf6203500cbc0cd880e6072024c0cc05b97026012607f03881840bf74025c09303700f806002f013001b62824c0fe06102fe2007a02f017009301a58010006102b814009e019e4067032416c09301b7402e01600a905202233982701260560246602f417608d04572026012607103080ff981c80ce05d024c075fe0eb05f02f017609301d71c1ce0e405f024c06da682c007103081780b605000cf423819a7038e0e4057024c09e02e9804981c40c201fc9017e0a0039012608e03881840bc05b02700f806c02e00cf2024c0ac054027012004400a003001358824c0a9ca09303081640440199c040017007c03c01a80c004001d00d0067628580126071030816009c03e010007f7019a09d049824762824c0c205f023807f6205801a80710308178098019c900ff07d02f012603ac900eb05782ac07bb1019c0930274c024c0e2061027807f62024c07e01fa704780dc05e02d814009e04601f008003e00eb083f812608003701780b602000f803b24039c12603f00fe73073839012605602a0120045b141260239804980626012602100c74133983c019e0ae050024c0e406b02a013c09a02f00f003a020cf049807b6283c41ce0e4064824c0ae022cf049824407e02f,0x135c134412ed12ae124a11f311ce11921171112810c6108a105b101f0fc60fa10f3d0f250ece0e8f0e430e1e0df90da00d490cd60c970c4b0bf40bab0b620b230ae70a9e0a5509ff09b5094f08dc08a007df0762073d06f4066a05ea05ae056204fc04b00471043f03f603c4032c02ae026f020901e401c2019300d200a2003c0000))) else (if page < 22 then (0x1e40ea0730393a81740ac05582280550007883b81d00e106782c2e804b80fe06e01800bc04c012eb06782f81600af047022fb59d08e0617e097039017c0bc05d82680dc06402f00f807403001780380172e03380f806002f013003ba11c0c1c806f032013c05f88019e0ae02780c005e02d010007c03400bc400bb01880464c0b405601f807f6014009904982224c0b4056011f2833c12208f0175800e206102f01700a001ff90728384133d08e2e0e503881bc05f8801ca0bc05c0250069f00e5049ff8394126070e505802a4132091d380e50388144023900a8048022410db1412607f02f807ef007801ee804b80dc03e01800bc04c012003580049024009e02f009003f2f81572f8397901a80cf058028013a092048823b1102b813c02e00f58010006102f01540a17e04001fc0dc05b02780ef2f8196fc0fe04001fc0f406102780be000f207883901a80cf05802b72502fc13e03a01b74038b992825c0ff07802fc120072038019009e02200f0048009c0c1e40f007201c37719cc19c04fd386730a701c40dc06d03581a40bc04f00769c33981c40a204ffd07883901ae0cf05862005d82b405d74013809200e6b0072035019804e0264e80b603e01e00ec06402ab001f40c205b028013c0410007f02f016c09e03c01d80bc05401add869b06a5d008f02780bc03b011007401df40bc05c02d812807c03c01d80a80351e02f013c05e02000f806ac007d030817809e01d008ec406a0164098047ef067823f76013b7601cf4e19cc0cb6003881840bc050027813405e011b001f40c205e02801340412006c030816c0a004f026804401c00cdd80d606a03380a9840a2049,0x130112d21289123211cc11761081102a0fd10f440f120ed60e9a0e6b0e2f0dd80da90d5d0d110cef0cc00c840c450c090bca0baa0b370ade0ac60aae0a3e09ff09b5095e094608e2087e083f0771073207000673063405eb05b90587053b04e4048d041003eb0385030902b2025b021c01fa01e201ca01a5013400dd006000210000) else (if page < 23 then (0x65f030814409f7e0be03f81f808003f81f40f406e03601780b997c0fe06f027e5f039f4232f85c029c08003881a40bc050027812806000ee206102f01700a004f010004401c00ce003081780b805802800740340110070032fc039019e0be04f807401a00b8003fc1f40e706382fae813c07a02f00f807803b019007c03a00ee3812400f7807c02000fe079034016006ffc09e04001fc0f406e02f013c03e01a008eadf010007d03981b007955022009002800c004001d00c804401d4e03d81b80b6050027811801d0007f83d81dc0cf04ff802000fa07103281700a003c0185f81fc07f03d01c40c205b017d800e206102f017009e020d6069b073813a000ff07d03d81dc0beb002000f206102b81400410007f83d81e40e406f033c17d0007f83e81e40e4070833c17d7401fe0f206b035019e09d011007b7817c0a004f827413208e00f4001fe0f2072036c1a80d0067832417c0920474001e40f107403901a80cf0587903c41c80de06a033c1940c604772035c19e0be0578280122010f2072033c17c0b0056827012409004700b8038010e406b833c1600a004c8244021888bf20f2072037819e0b0050027c11c02e00f6222fc83c81c80cf05f02b412402ec445d1079039019e0be058024811c071018f703901bc0d4067832818c092048f2035019e0b0050024812208c0087903901a80cf05f02c013e0920488042000f207383901c20db06a033c18c0af04967827c12408fd706782ec14009f00f4001fe0e406b833c1770007f83a81c80de06b833c17d01079035019e09f04d024803d0007703841bc0db068033c18c092048df808003f81e40ac050024009e03001100740090007e83c81e20e406a033c160070f2072035018e07203301900a8048023808802400a0030012020f1067824812208c0084001fa0f207883901a80d006782c00e19e092048823ee916a4045740b4e022ba45a704f008803d9e0af049023fc81e20ef072033ffc1f60f707903901a80cb0497903bc1c80cf057ff83c81de0e4067f703ac17c0af054824811c02e9f04e826c10dd40ba05702ac11402a,0x17ff17cd1735170316eb164415c8153e14d8148e140413e1137d12f312eb12a1122111bd11731103109f104810160fcc0f750f110ead0e3a0dd70d3f0cdb0c6b0c080b640b010a6709f4096708f70887080a077f0750070706bd065905f5057704dd046c03ae035702d902aa02850260022101f201b60153011700db007800490000) else (0x1dac2000f606c035c1780bb05c02dc14009904801e006c018cbe17e0b0840013c08002f65f08002000bc01fcbe10004001e80bd6004001840bc05002480672f85fc13e09c04802000bc05c8003f81e80dc06102f01700a004f00fe5f09704001fa0f106b827812007f00f65f05f027c13a01ecbe10004882000bd97c2fc1700a704701fc0b004e023010007b02f017009802000ee5f2e885c01fc0f005602a0100050024d8013c09c04c02000e206102f01700a004f00f65f08003fc10005e8003701840bc05b02c014009e04601f007c01d97c15c09e048003fb01780b005702a812008c03880c402197c10006002f65f07f835c19a08003501832f83fc1b80c803065f02f016b2f82f813c09003f80fc05997c2fc08003f81e803fdac2f80fc03d01b00c201ddc05e02d414009e048023003c01c00c0043b584001ec0e806c02e00f197c14009f04d025811d97c13c090017803fb585f81fc08003d01b80bc03ecbe0ff06d83200c197c023ac402797c102071cbe05f00fe5f06765f02765f07f83e41c20d7067e5f002c001fe0fd07883ac1c80de06b833f2f84001e20da06b8334102061bf81b80bc0500278128092030010004401d97c2000e106783300ad97c2000ff07883840afe40f1072037819e0af050824805d6a023c0ae04e02600ae03e017008003e00ebf02000fe07a037013c03f97c0fe05f027e5f06782f813c09001700b003c010cbe10107f01a80bc04fcbe17007801fc0ce05002480c32f858010007d030817809e020,0x116110a0104710080fc90f720f0c0e8f0e0f0dd00d910cc30c430bab0b6c0ad50a960a1909e7098e094f092a08d10885082c07a2074906fd06be06580619060105e905c4059f0587056f0523050b049a043403a9035d031102a1021401bd018b011800cc00660000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1523 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4547 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010040000001800000198000010201000001000000000000000040000001000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4548 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4548 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4548 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4548 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4548 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4548 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4548 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4548 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4548 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4548 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4548 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4548 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4548 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4548 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4548 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4548 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4548 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4548 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4548 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<4548 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<4548 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<4548 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<4548 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 51, refAt (1472+i.val)<4548 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1523) : refAt i<4548 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4548, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1523) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4548, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1523
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9f010bc2f0c042f0b7f010bc2b1c042f0abd010bc2b24042f0683010bc107c042f0723010bc29d4042f0421010bc2514042f0a5f010bc2de4042f06a1010bc1a4c042f0779010bc1e04042f0913010bc1a44042f0933010bc2e04042f0817010bc22bc042f0183010bc058c0e1501f785b2807de03de01f780ad807de173e01f785e1807de16fe01f78182807de177a01f78563807de157a01f78564807de0d0601f7820f807de0e4601f7853a807de084201f784a2807de042e01f78489807de03ee0293839b80a4e17020293809c80a4e12620293834880a4e0d0a0293841180a4e09d60293832380a4e020a063880fbc2d9403ef0abd00fbc2b2403ef068300fbc107c03ef072300fbc29d403ef042100fbc2b1c03ef021700fbc244c03ef01ef00fbc056c03ef07d500fbc1f4c03ef0b9f00fbc2f0c03ef0b7f00fbc2ef403ef048500fbc18fc03ef0ba900fbc2e8403ef0a6300fbc28b403ef01f70149c2c5c05270ac50149c2cf4052709370149c2f34052706850149c0444052704eb0149c105c05270bdd031c4085e16ca021785638085e1592021783418085e083e021783918085e173e021780ad8085e063a021785c28085e06160217857f8085e177a021780de8085e03ea021780f78085e0fa6021785e18085e16fe021781828085e090a0217831f8085e17420217855e8085e14ea021782108085e128a021781888085e161a0217830a8085e1556021783e48085e0d22021783238085e021e021785c08085e0282021784098085e05fa021780828085e038e0217831c8085e0e1a021781868085e09fe02a080fbc2d9403ef015b00fbc1f3c03ef0ba900fbc2e8403ef068300fbc107c03ef0a7500fbc108403ef0ac900fbc1c8c03ef0ac700fbc2af403ef091300fbc07dc042f079d010bc1dac170d01f785b2807de157a01f78564807de0d0601f7820f807de0e4601f7853a807de084201f78563807de122601f785de807de173e01f780ad807de063a01f785c2807de01aa01f785bd807de03e201f780f6807de0f9e01f785e1807de16fe01f785d4807de174201f7852f807de16f201f78350807de115601f7848b807de16ee01f780b3807de175e0b8680adc2d9402b70b9f00adc2f0c02b70b7f00adc1a0c02b7041f00adc2b2402b70bbd00adc121402b7063f00adc2ea402b70ba100adc2b1c02b70abd00adc1c8c02b70a7500adc108402b7094500adc297c02b70b7900adc1a8402b70a2d00adc2f2c02b7069300adc2dec02b70bd300adc2f7c02b701bd00adc06cc02b704a900adc128402b701c100adc1a7402b7070b00adc1a4402b70be100adc0a4c02b701e700adc07b402b701ef00adc07c402b7055f00adc205c02b701f700adc0d9c02b70bd700adc244c02b708ab00adc2ddc02b7015b010bc0b4c042f0baf010bc2f1c042f0361010bc2c24042f07930582407de16ca01f785cf807de178601f785bf807de060a01f785de807de17be01f78250807de052601f780f7807de028201f7817e807de0abe01f783d3807de102e01f78170807de03e201f785f0807de158e01f7855e807de159201f78341807de083e01f78391807de14ea01f78210807de128a01f785e5807de0d2601f780d9807de0d2201f785bc807de0d4201f780de807de0e1601f780e0807de17a601f78242807de0c7e01f785d4807de174201f78516807de165a01f785ed807de165601f785ea807de06b201f7839c807de0fc601f78109807de155601f7810b807de176201f785c1807de160601f780fb818e205270b650149c2f8405270ac70149c2af405270ac90149c1a0c0527041f0149c1c8c05270a750149c1084052709450149c2f2c052706930149c2ef405270bdf0149c06cc052706910149c2de4052706a10149c06f40527070b0149c1a74052701c10149c1284052703190149c298c05270b9b0149c2ea405270bd30149c22a4052706530149c2c4c0527065b0149c198c05270b9f0149c2dec05270bc30149c2dfc052703050149c12140527063f0149c2e8405270a2d0149c0d5c05270b2d0149c0d7c0527013b0149c051c052701550149c0644052703650149c2f54052709370149c1a14052704eb0149c0a4c06bb063901aec031406bb0b5f01aec0dac06bb0b2b01aec241406bb07f301aec142c06bb0aab01aec2f4406bb091301aec2e0c06bb079d01aec1dac06bb0b3f01ae40dae16ca036b856480dae0d06036b820f80dae145a036b839180dae1742036b82e680dae165a036b853a80dae0842036b853180dae1736036b85d480dae1152036b832980dae1626036b832d80dae174e036b85cf80dae158e036b833a80dae0cce036b832f80dae162a036b832a80dae1596036b81b58221616720885858482216160a088585e782216171e088481b2c0bcc06cb079101b2c1fa406cb01d701b2c066c0cf1035f85b280d7e1592035f834180d7e083e035f851680d7e0e46035f85d080d7e06ae035f82e680d7e165a035f85f080d7e14ea035f821080d7e16f2035f835080d7e157a035f856380d7e128a035f85e580d7e0d26035f85de80d7e17be035f80de80d7e0e16035f80e080d7e14c6035f85cd80d7e1752035f85e980d7e1152035f832980d7e1626035f832d80d7e0cc6035f85cf80d7e16f6035f85e180d7e090a035f831f80d7e05c2035f840580d7e1032035f83d380d7e1656035f80eb80d7e06b2035f81af80d960336036585a480d960fd2067881abc2d9406af0be101abc2b1c06af0abd01abc2b2406af068301abc107c06af072301abc29d406af042101abc251406af0bcb01abc1a4c06af0bbd01abc2f7c06af01b301abc1a4406af0b7901abc1a8406af01bd01abc1c2c06af01c101abc128406af0bd301abc2e7c06af0b7b01abc2f0c06af0b7f01abc0c1406af048501abc18fc06af0ba901abc0d9c06af07fd01abc2f8c06af055f01abc050406af02e101abc202c06af07a701abc0bf406af08e901abc075c06af035701b2c191c06cb031501b2c066c06cb082501b2c2f9406c9) (ReplayFast.packedGroup 3 0x2ff0109c0b6c04270b2b0109c2f54042702230109c138404270b430109c244c042709330109c08ac042702150109c07dc0427031d0109c24d404270b850109c19d4042706790109c06f404270b3b0109c1e9403b101f785b2807de02b601f783ea807de0fa601f783e7807de173e01f785e1807de16fe01f78341807de083e01f78564807de177a01f78242807de0c7e01f785d4807de174201f7853a807de084201f78391807de14c601f78516807de158e01f780f7807de042e01f780fb8084e05be021385968084e0b9a021385988084e17aa021381158084e126e021385ed8084e04260293834280a4e0222029381aa80a4e09d6029385ee818e2042f0b65010bc07c4042f01ef010bc056c042f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa750109c108404270ac90109c1c8c04270a630109c2e6c04270ba90109c2b1c0427015b0109c1f3c04270a2d0109c2e84042707d30109c2cc4042708a90109c194c04270b130109c196c042706630109c2e7c04270b790109c1a8404270abd0109c1f5404270bbd0109c12140427063f0109c2cb404270a6f0109c1734042702df0109c2c940427) (ReplayFast.packedGroup 0 0x109c2d94042706830109c107c0427))))
def a0 : List (Nat × Nat) := [(173,0x32f840010005e), (251,0x32f85fc10005e), (265,0x65f04f82000fe05e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10584a2804161786010585bf8041602b6010580fb8041602ae0105818e8041616f6010585c280416037a010580ec804161016010580c9804161702010582b0804160abe0105834880416021a01058411804160d0a010583238041609d601058082818e203270b6500c9c055c0327031d00c9c07dc03270b9f00c9c2ef40327015b00c9c2e14032701bd00c9c241c03270b7b00c9c076403270bb900c9c084c032707d500c9c1f4c032707cf00c9c2f0c03270b7f00c9c1a0c0327041f00c9c2b240327048500c9c18fc03270ba900c9c2e8403270ac700c9c2af40327072300c9c29d40327042100c9c251403270a2d00c9c0644032701d100c9c064c033f0aab00cfc1a44033f010f00cfc2df4033f016b00cfc05a4033f0bbb00cfc1a14033f0b1b00cfc2d04033f01ff020d4064e16ca019384048064e063a019385d48064e1742019385cf8064e0d060193820f8064e14ea019382108064e1592019383918064e145a019385638064e157a019384898064e122e019380b28064e02ce019383428064e1776019385a08064e1666019380ff8106a02af0b6500abc056c02af0b9f00abc2f0c02af0b7f00abc2ef402af0ac700abc2af402af0ac900abc1a0c02af041f00abc1c8c02af0a7500abc108402af094500abc2de402af06a100abc1a4c02af077900abc1e0c02af078100abc244c02af064700abc1a4402af093300abc043c02af019300abc2b8c02af019100abc074402af019f00abc055c0347070b00d1c06dc0347016300d1c060c0347082100e34067e16ca019f855e8067e1592019f83418067e083e019f83918067e14ea019f82108067e158e019f80ad8067e128a019f83498067e0ef2019f84898067e1786019f85cf8067e16fe019f85de8067e0f02019f83488067e021e019f80c98067e15c6019f80c88067e035a019f85bc8067e0d42019f84998067e0f06019f83238067e145a019f85d08067e0b96019f85838067e0fa6019f83e78067e05fe019f85d38067e1736019f852f8067e14c6019f84558067e0a8a019f80c28067e1012019f840f8067e0d0a019f80b18067e09d6019f834e8067e0e16019f831c8067e020a019f80628067e1792019f80cf8068e034201a381698068e0e3601a382ff8068e038a01a3818a8068e0d5a01a3836e8068e109a01a383298068e00ae01a3815c8068e162601a3833a82cda03270b6500c9c2e7c03270b7900c9c2b240327068300c9c107c0327072300c9c1a8403270abd00c9c2b1c03270a7500c9c10840327015b00c9c25140327069300c9c1de40327091300c9c24cc0327078100c9c1a440327078300c9c191c0327021300c9c1f54032707d300c9c1f3c03270bc300c9c2dfc03270bbd00c9c12140327063f00c9c2ea403270ba100c9c28b40327021700c9c06dc0327070b00c9c055c032701a300c9c062c0327018f00c9c064403270b8100c9c064c042b080b010ac205c042b02d3010ac2c3c042b0b17010ac2d7c042b05bd01b14068e16ca01a385cf8068e16f201a385648068e0d0601a3820f8068e0e4601a383508068e157a01a385638068e14ea01a382108068e122601a384998068e0eda01a382a28068e042a01a3827581a1203270b6500c9c2af403270ac900c9c1a0c0327041f00c9c1c8c03270a7500c9c108403270ac700c9c056c0327094500c9c1a4c0327077900c9c244c0327078300c9c191c03270b7900c9c1a840327078100c9c1a4403270bbd00c9c085c032701b700c9c1c2c0327015700c9c2e8403270b0700c9c28b4032705cb00c9c0c640327084d00c9c0c54032704a900c9c2f0c0327010f00c9c2e7c0327093300c9c084c032707d500c9c1f4c032707d100c9c2dfc0327030500c9c0bfc0327048500c9c2ea403270a5f00c9c298c0327091f00c9c2e040327014100c9c20540327081700c9c1e9c0327010500c9c22bc0327063900c9c06bc032704eb00c9c068c0327068500c9c211c032701c500c9c064c044709370111c224c04470ac50111c0b4404470bb502e74085e16ca021785e18085e177a021785638085e157a021785648085e0d060217820f8085e0e460217853a8085e0842021784a28085e02b6021783c08085e0d22021780878085e173e021785bc8085e0d42021783bc8085e1226021784998085e0f06021783238085e0426021783ea8085e0fa6021783e78085e16fe021781828085e042e022385c08088e0282022384098088e102e022380828088e0c72022382758088e0d0a022380b68088e0a8e022380e98060a042f0b65010bc2e7c042f0b79010bc2b24042f0683010bc107c042f0723010bc1a84042f0abd010bc2b1c042f0a75010bc1084042f0913010bc24cc042f0945010bc1a44042f0485010bc18fc042f0191010bc0744042f076d010bc0854042f04eb010bc1a14042f016d010bc151c042f082100c14085616ca021585cf8085616f202158564808560d060215820f808560e460215835080856157a021585638085614ea0215821080856122602158499808561752021585d08085614be02158516808560c0e0215831c8085602ba02158455808560f3a021585c3808561682021585998085603fe041a8109c2d940427015b0109c1f54042707d30109c1f44042707cf0109c2e7c04270bc30109c2dfc042703050109c1a0c0427041f0109c2b2404270bbd0109c12140427063f0109c0bfc04270ba90109c2e8404270ac70109c2af4042707230109c29d4042704210109c251404270a5f0109c298c04270b790109c1a8404270a2d0109c0b7c04270b2d0109c173404270b250109c2cc404270b2b0109c2f5404270a6f0109c08ac042702db0109c088c042709190109c24dc042705170109c1384042704df0109c1a1404270b430109c13ac042709130109c18e4042709330109c084c042b0693010ac2c1c042b0783010ac1e04042b084d010ac096c042b0647010ac1a44042b0319010ac1414042b0105010ac0574042b010f010ac0aec042b0141010ac2bdc042b0191010ac2f141155) (ReplayFast.packedGroup 3 0x15b818f8056e0d06015b820f8056e1592015b85de8056e090a015b831f8056e1742015b85638056e157a015b83918056e14ea015b82108056e128a015b83218056e1726015b85ce8056e09d6015b83238056e177e015b83ab8056e04de069080abc2d9402af0ac700abc2e8402af0abd00abc2b2402af068300abc107c02af072300abc29d402af042100abc041402af0ba500abc244c02af061500abc0c7c02af0bbd00abc121402af063f00abc251402af0a2d00abc1a4c02af086300abc1f5c02af075500abc190c02af069100abc174402af0b9300abc098c02af026f01434041616ca010585de80416173e0105856380416157a01058564804160d060105820f804160e460105853a804160842))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xac70082c2af4020b0ac90082c1a0c020b041f0082c1c8c020b0a750082c1084020b09450082c28b4020b0bbd0082c1214020b02ff0082c18fc020b010500abc0c7c02af0ba500abc244c02af0b0d00abc185402af015700adc172c02b7015b00c9c1d4403270b9700c9c1a440327060700c9c2e64032708c9057f4056e16ca015b80ab8056e020a) (ReplayFast.packedGroup 0 0x20b0b650082c2e84020b))))
def a1 : List (Nat × Nat) := [(130,0xcbe05e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b100d1c2c4c0347065b00d1c198c0347002900d1c19b4034700a7052e4062609120189825d8062614ee0189803580626014e01898014806260cb60189858980626154e01898329806260d5a01898357806260e860b608014c055c005301050014c198c005306690014c19b40053079d0014c022c013d000980c98002616ca000981858002615fe000982c0800260c52000980bb8002606220009818c8002609760009858a800260caa0009813b800260c220009818280026160e0009818e8002605ee0009822f8002602ca000983038002604a2000980d180026035a0009816480026164e0009818a800260a4e000982978002612ba0009824480026025e00098004800a616160029828a800a6166a00298463800a6127e0029828c800a6165e00298485800a6053600298306800a6050e0029839e800a605c2002983f8800a60fe6002983c7800a609fa002980148062608f6018980e28062614ee0189803580626031201f78486807de030601f7849e807de0eb601f7811980da2038b047b00e2c117c038b06b300e2c1ae4038b06ad00e2c22a4038b011b00e2c1ca40831002980c9800a608be00298244800a609760029858a800a60caa00298485800a6025e00298067800a602ca002980bb800a6005201c585c68071614ee01c5849e80716113e01c5800a81ae2005301650014c0bdc005303110014c0c2c005301890014c1b4c005306e30014c060c005302d10014c0b9c0053074305e2400260326000985b2800260c22000983278002606160009857f800260b02000983148002602ee0009835e800260c9a0009825d8002612ba00098097800260d82000983638002605ee000983038002604a2000980678002602ca0009822f8002606320009858a800260caa0009826d800260a220009826e8002610ae0009815d800260a02000984a88002604b6000982f98002605a600098362800260c9600098014800260ada000983068002605fa000981338002606020009815f800261416000984f980026001201c5801d8071614ee01c58324807160da601c58371807160dae01c583618071605a201c5821f80716138201c583a1807160b1606aa8014c0b4c005308570014c1374005304db0014c0b7c0053030b0014c0b84005307890014c1e3c0053020b0014c282c005309b30014c29dc005302e703714002610ae000982728002609ce000982448002608aa0009822f8002605ee00098188800260ada000983a08002605fa0009827e8002604ce00098176800261416000984f98002600760009853b800260d760009803680026031200098369800260dae0009835f80026007e000980c180026087a000984e0800260052000983ad800260dd2000880d6c2d94035b02df00d6c0c2c035b0aff00d6c0bdc035b060700d6c0944035b058100d6c18a4035b00cf00d6c12ec035b027700d6c1844035b0b0700d6c1f8c035b07e500d6c1e14035b08b100d6c15b4035b060d00d6c2574035b04fd00d6c099c035b030100d6c1464035b012f00d6c1454035b04db00d6c1374035b0a0b00d6c1404035b003b00d6c1ea4035b025b00d6c0b4c035b020b00d6c1c44035b02d500d6c0834035b02d103694068e16ca01a3817b8068e0c0e01a3813b8068e034601ad83f2806b611da01ad8458806b60c1a01ad828c8145203470b6500d1c09dc0347061100d1c0c14034701a300d6c23ec035b078b00d6c1874035b0b2d00d6c21c40ad901a380c98068e16ca01a380ab8068e04ee01a381858068e164e01a385838068e063a01a381648068e15fe01a3817b8068e0c0e01a381288068e02ca01a3822f8068e0b0201a383148068e097601a385888068e0b2201a383298068e161601a3828a8068e166a01a3849f8068e165e01a384548068e0d6a01a385618068e0e9601a3800a8249a033f065900c9c197c02b7066700abc19cc020b041d0082c2d94020b06830082c2af4020b0ac70082c2b24020b0b790082c107c020b0a750082c28b4020b07230082c1084020b06a10082c2514020b0b9f0082c2e84020b0ba90082c041402af030300abc175402af071d00abc2e2402af0ba300abc1a4c02af0b0700abc055c02b7064300adc056c0327061100c9c1df40327019300cfc0bec033f049900cfc2e44033f051500cfc2304033f091300cfc2eac033f08c700cfc24fc033f0aff00cfc1a74033f04eb00cfc1a44033f025100cfc1a14033f0b2300cfc2cbc033f019f00d1c0b2c03470b4700d1c0c6403470b2d00d1c0d6c0347036300d1c046c0347079d04294067e16ca019f85638067e1742019f85648067e0d06019f820f8067e0e46019f855e8067e14ea019f82108067e128a019f85cf8067e020a019f85c48067e0d26019f80ab8067e0c86019f83be8067e0326019f817d8067e145a019f828a8067e0932019f84608067e15fe019f85d58067e04a2019f85978067e160e019f83088067e0606019f85918067e09d6019f83428067e16f2019f83508067e0d3a019f85c88067e1226019f80ad8067e1746019f838e8067e0baa019f82b58067e1752019f81798067e0ef6019f83bf8067e06c6019f81b38067e0f3a093a80c9c2d9403270ac700c9c2af403270ac900c9c1a0c0327041f00c9c1c8c03270a7500c9c10840327094500c9c2e7c0327010500c9c2e240327069300c9c055c0327064300c9c1df40327015b00c9c2e8403270b0700c9c0c0c0327091b00c9c18fc03270b9300c9c0bfc032704a500c9c2ca4032704eb00c9c2f0403270bbf00c9c0c2c0327026f00c9c2bfc032702bb00c9c0aa41099015b85b28056e0d06015b820f8056e14ea015b80ab8056e0c86015b85638056e157a015b85648056e0e46015b82108056e128a015b85cf8056e020a015b85c48056e0d26015b85d08056e063e015b85d28056e1226015b85c88056e0c7e015b85c98056e173a015b82758056e0c8e015b85df8056e0eae015b813781a4202af0b6500abc041402af0b9f00abc1a0c02af041f00abc2b2402af0a7100abc04741235) (ReplayFast.packedGroup 3 0x189817e8062604d6018982758062609fa0189831d80626153a01898318806260d1e0189835180626031201a380d1807de0cb601f78589807de154e01f78358807de038a01f783b4807de0eb601f78188807de02be01f7834a807de02c601f78418807de030601f780c681dda02bf031100afc057c03ef018100fbc06bc034101c5811981972035b010500d6c0b7c035b066d00d6c19dc035b004900d6c00e400d101a380ab8068e062201a382568068e0cc601a383348068e005201a383358068e0f3a01a380c58068e0c5a01a380c18068e14fe01a380b18068e0bae01a383488068e128a042080c4c064c0313010500c4c0b7c0313017700c4c12ec03130b1500c4c04bc0313018900d1c1ae40347))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x18980bb80626095a0189825c8062609760189813b806260c220189818280626160e0189818e806260e7a018983f28062605c2018983f9806260f12018983c7806260f1a0189816480626164e0189818a80626054e01898293806260a5e018982968062616160189828a8062604b60189817f80626118e0189828c80626165e0189816980626050e) (ReplayFast.packedGroup 0 0x18985b2806260012018981858062615fe018982c0806260c52))))
def a2 : List (Nat × Nat) := [(4,0x2000ff07d83c81c80e106782e8100071035814009a03e), (20,0x5f909702e815c07103701ac07c00e), (130,0x64b), (171,0x623), (173,0x5fb), (175,0x3e010007903b01c40dc05802800e0060029), (196,0x8003fc1f60f2072038419e0ba0508248100071035814007c01f), (201,0x5d3), (207,0x5ab), (214,0xc4211e05d02d807c02000f807403200e), (226,0x17e01d00b80580298110028)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a184f08068611f601a1817080686070201a183a6806860c3e01a181fe80686106201a182ef825a2015b010b0056c1eb4015b02d90056c1ea4015b05e30056c00e4015b07110056c01b4015b01a70056c00fc015b047500d0402a6082200a983d6802a60eae00a981ea802a60e7200a983f0802a60fca00a983bf802a6149600a98476802a607c200a983da802a6015200ad801c802b6035600ac80fbc2c1c03ef031d00fbc2d3c03ef084d00fbc1dfc0311012f85b2804be0616012f857f804be05ee012f8009804be063e012f8465804be0826012f83ab81042002704bb0009c143c0027095d0009c0c2c00270aff0009c1604002706290009c1394002704e70009c004c025f07cf0097c1f54025f0a050097c1df4025f07790097c17a4025f07a90097c04bc03ef03fd00fbc0f0c03ef00ef00fbc009c03ef079f02fa4004e16ca001382568004e0a220013825d8004e0a1e001384ae8004e090a001383208004e0c62001381858004e15fe0013817b8004e0c0e001381288004e09ba001382c08004e0c52001380678004e0a020013822f8004e160e001382718004e09b6001382738004e0972001384658004e1226001383538004e0826001381e18004e0842001383838004e02d2001382c48004e14fe001383168004e0cd6001383318004e0cb6001385898004e0ca6001380fb8004e1342001381fe8004e13aa001380778004e14920013808a8004e0ca20013836a8004e0026020d8168808360e4a05e480fbc2d9403ef062900fbc12ec03ef065b00fbc2c4c03ef065300fbc278c03ef04dd00fbc144403ef04db00fbc23ec03ef061100fbc164403ef025b00fbc1ea403ef012f00fbc00ec03ef079f00fbc082c03ef071100fbc21a403ef00a700fbc233c03ef058700fbc21140c650189818c80aea01430b650050c09dc014308fb0050c1644014300090050c2d34014307e50050c1834014303010050c18440143056d0050c0bf4014307850050c1ce40143030b0050c2bfc01430b070050c0c740143084d0050c14b40143052f0050c149c014302a70050c1604014306290050c05dc0143084f0050c0c14014308570050c12b4014309510050c189c014306070050c099c014304fd0050c282c014309f30050c0284031302d500c4c08340313020f00c4c0b44031302d300c4c062403ef075b00fbc07dc042b08cd010ac068c0c750189842b80626038a01898119806260cc6018980148062606de01898053806b201430b650050c055c014309510050c23ec014305910050c09dc014306110050c002401430b4d0050c1f940143056d0050c0c14014306270050c181c014302670050c27cc01430a0b0050c13f4014302f50050c0bf4014307850050c1ce40143030b0050c2bfc01430b070050c0c740143084d0050c14b40143052f0050c149c014302a70050c0c54014305810050c18a4014301770050c213c014308570050c12b4014304bb0050c273c014300a100c4c068c0313021500c4c07dc031301c500c4c08cc0313066900c4c0e5c03130027049d402860a1e00a1833d802860c4600a183168028612ba00a1833780286025e00a183d98069200130b650004c0024014303190050c0c2c01430aff0050c09dc014306110050c0c1401430b070050c0c74014301890050c143c014305110050c0aec014300a1010bc1f94042f02e1010bc1e24042f078f010bc0b24042f0315010bc0a9c042f0215010bc188c042f063b010bc0bd4042f026f010bc0a1c042f02fd01354085616ca021585058085612a2021582878085606160215857f808560b020215831480856095a0215825d8085604ee0215830880856060a021580d1808560f5a0215802e808560c5e02158516808560b760215820f80856034a02158316808560cfa021583818085609d6021581378085602160215813580a1a034b066b00d2c18dc034b066300d2c196c034b0b1300d2c194c034b06b500d2c278c034b09e100d2c0124034b083300d2c1d0c1075005d824980176091e005d81bc8017607b2005d82a0801760092005d841980176034a005c8050c2d94014301890050c0c640143030b0050c1444014302bb0050c2544014308570050c002401430aff0050c1604014306290050c12b4014304bb0050c09dc014306110050c0c140143056d0050c1834014306270050c1884014302fd0050c0c04014302bf0050c0af4014306070050c18ec014302f50050c13ec014302670050c099401430a0b0050c27cc014301a30050c07dc014307ad0050c0284042b0315010ac0aac042b02c5010ac1d04042b0215010bc124c042f0379010bc0f64042f0541010bc0124042f0833010bc069400b9021585b28085605be02158317808561306021582dd808560c5a02158335808560c6e02158337808560cc60215832d808560cba0215858980856105602158329808560d6a0215831a8085613c6021584198085601520b6c8050c0c2c01430aff0050c1604014306290050c05dc014304b30050c2c1c01430b4f0050c0a24014307390050c1e1c014307850050c0b8c014300a1010ac1e74042b0665010ac0eec042b066b010ac260c0c5900a1825680286097200a1825d80286042a00a184e980286130600a18316802860cd600a1831b802860cde00a1833280286149600a18045802860f7200a180548028601420217805d802d2042b0b65010ac0b5c042b0a7f010ac1654042b0597010ac18bc042b097f010ac1794042b062d010ac009c042b03d9010ac1544042b00c104704084e16ca021382888084e0a1e021382c48084e0c5e021382408084e08fe068a80fbc0c2c03ef0aff00fbc160403ef062900fbc05dc03ef04b300fbc2c1c03ef02e500fbc1d6c03ef076900fbc057c03ef031500fbc2d3c03ef028900fbc1e1c03ef078502dc4068e16ca01a382888068e0a1e01a381fa8068e0c8e01a383178068e128a01a3821081c3a03130b6500c4c0c640313030b00c4c09dc0313061100c4c0c140313018900d1c18340347070900d1c14640575) (ReplayFast.packedGroup 4 0x19f0b650067c2b64019f02f70067c181c019f05130067c0c2c019f0aff0067c0944019f05110067c1374019f08b70067c18a4019f00cf0085c140402170b070085c138c021704e70085c0c74021701f70085c2134021700130085c0c7c021707d10085c1f5402170a050085c1df4021707790085c211c021703190085c27fc021707a90085c0ff4021704130085c25cc0217034f0085c03bc021701150085c05a4021703810085c007c0217001504ab4004e0a22001381858004e15fe001380858004e0026012f809780686063e01a18153807da0217030b0085c2bfc021705810085c18a4021704e90085c1394021704ad0085c06840217073f0085c0c7c021707cf0085c28140217077d0085c1de4021707a90085c0ff4021709130085c0f0c0217010b00d3c0494034f042100d3c009c034f079f00d3c15c4034f021300d3c0f54034f062300d3c25ac034f003900d3c2f74034f014903884068616ca01a1842b806860a2201a181858068615fe01a180fb806860a4e01a185a28042e16ca010b81858042e15fe010b81558042e054e010b818a8042e0b02010b83148042e0a1e010b82568042e0976010b84898042e0826010b81e18042e0842010b82c48042e0426010b853f8042e0c46010b83168042e0cd6010b83318042e0cb6010b85898042e0ca6010b84f18042e0822010b81ea8042e0eae010b83d68042e021601a183d280686015a01a18477806860b2201a18476806861696))
def a3 : List (Nat × Nat) := [(4,0x2000ff07d83c81c80e106782e8100071035814007c01f), (9,0x3fc1f80f2072037819e0ae04981c00d6019), (46,0x3e017409c04982000f207602a80e004001f), (80,0x2000ff07e83c81c80e106782e812608003881ac0a003e), (84,0x18801fe0f807a03c019e0bf05b024c0fa076038016007c019), (86,0x6ee07c024c10007903b013c09203e01b807c03200e), (103,0x1fe0fc07b037819e09303801ac09a019), (196,0x1f80fb07903a81b40ba), (209,0x1a6c1f00f2072024c0f0064), (210,0x32403fc19e0ba04e024c120080038817809e03e01c008804001f), (251,0x2000ff07e03d81e40ea07203781b40cf), (265,0x1bb8d36093)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf806f805a60aba0169838c805a60d2e01698185805a60026016980b48065e0a5e019783718065e05ce09b28054c1044015301030054c1e1c015300a900cbc065c07a901a1813b806860a2601a1856c80686160e01a1818e80686109a01a185a680686062a01a183c3802a2028b0b6500a2c2b64028b060700a2c144c028b0b0700a2c215c028b050f00a2c1854028b0ab900a2c0a7c028b099100a2c15d4028b0b1f00a2c0c34028b029900a2c0a2c028b05330461404be16ca012f83d3804be13aa012f8182804be15b2012f817b804be0c0e012f845b804be0c52012f822e804be08be012f8289804be09c6012f826e804be0a22012f826d804be09ce012f8287804be081e012f8489804be0722012f8210804be12ba012f82c4804be0bbe012f8242804be0202012f853f804be0c82012f8316804be0c62012f8335804be0d1e012f8331804be0d52012f832d804be1626012f8329804be13c6012f8328804be025e014585438051612ce0145809c80516027e01458348805160bca0145840680516103a014581808051608f6014585a5805161002014584b98051614ee014583cb8051600d6014582ac80d3a025f0b650097c0414025f0ad90097c0bdc025f06070097c22dc025f06290097c0e44025f045d0097c144c025f09130097c1084025f05890097c29fc025f062d0097c19ac025f06630097c196c025f0b130097c194c025f09e30097c1444025f050f0097c2574025f04850097c1904025f06310097c103c025f06a70097c117c025f02d70097c0524025f01430097c053c025f01150097c23bc025f0ab50097c0d3c025f098d0097c003c025f089501e140456142e0a768085c2d9402170ad90085c0bdc021706070085c22dc021706290085c1174021702d90085c144c021704e30085c1444021704e70085c143c0217073f0085c1f44021707d50085c28140217077d0085c1de4021707830085c1e04021708470085c25cc021707a90085c244c021703910085c0ff40217053d0085c1044021704130085c0e04021704210085c2574021701250085c03bc021707ad0085c042402170a870085c16240217003b0085c051402170a7f0085c01040217062d0085c00d40217066b05254005e16ca0017856c8005e05ee001783038005e116e001783148005e0a26001782748005e09ca001782878005e06060017813d8005e04ee001782c88005e0f520017800b8042e0e7e010b818f8042e0f9e010b83e88042e0ef2010b83c18042e0f02010b81618042e0ae2010b84a48042e0722010b81fe8042e0822010b82098042e07aa010b84078042e12ba010b80778042e0212010b85438042e0072010b80cb8042e0bea010b807281b62002f0b65000bc09ec002f0591000bc1ea4002f0277000bc2b64002f02f7000bc181c002f08b7000bc18a4002f0257000bc0c0c002f045d000bc215c002f0513000bc143c002f0027000bc005c02170b190085c244c021703910085c0ff4021704210085c2574021700ef0085c162402170a7f0085c285c0217062d0085c17d40217066b0085c278c021706630085c194c0217065b05894009e16ca0027813b8009e15b20027817b8009e0c0e0027845b8009e0c52002782898009e160e002780678009e01de00268067c2d94019f08570067c144c019f03fd0067c2644019f0b1f0067c1004019f075702014009e16ca0027840e8009e101a0027813d8009e0b22002783d48009e04ee002781818009e15b20027817b8009e0c0e0027845b8009e0c520027822e8009e0a26002785838009e09c6002782738009e0a1e002783a88009e0eb2002784c78009e1322002784898009e0826002781c88009e0842002784ae8009e0b12002780808009e14fe002783168009e0cd6002783318009e0cb6002785898009e0ca6002784f18009e14ee002780358009e0292002784b38009e027e002782f28009e06020027823d8009e1002002782ac8009e12e6002783cb80d3a002f0b65000bc0bdc002f0277000bc2684002f027b000bc1644002f0ad9000bc181c002f08b7000bc18a4002f0257000bc15ec002f0303000bc033c002f0513000bc2c1c002f0857000bc138c002f04e7000bc042c002f0ab9000bc0a7c002f09ab000bc15d4002f030d000bc0a64002f0533000bc13fc002f097d000bc2d4c002f02f3000bc1f84002f07e5000bc1dfc002f0a73000bc25cc002f00170013c03bc0031001784d28005e0f52001781de8005e0806001781d48005e0732001781a48005e06f6001780138005e10620017800b821ca00330b65000cc1644003302f7000cc181c003308b7000cc18a400330115000cc0db400330385000cc0e2400330117000cc006411ad011585b2804560b22011583d48045605ee0115830380456116e01158314804560a26011582878045612ba011582fa8045613be011580138165202170b650085c09ec021705910085c1ea4021702770085c2b64021702f70085c181c021708b70085c18a40217045d0085c144c02170b070085c215c021705110085c143c0217040f0085c1a9c021703910085c0ff40217095d0085c03bc02170a490085c277c021704850085c052402170a170085c190402170a770085c18c4021700270085c1a6c0217097d01e14033e16ca00cf856c8033e05ee00cf83038033e116e00cf83148033e0a2600cf82878033e061600cf825d8033e15fe00cf84ae8033e019e010b813d8042e04ee010b82c88042e0f52010b8085804561196011582098045607fa01158077804560ea2011585248045613be011580a48045614fe0115850b8045614ee011583168045613c601158335804560ca601158331804560cb60b128085c0bdc021709a10085c117402170ad90085c1444021704850085c1904021706310085c1a3c021704b90085c144c021704e30085c139c0217031f0085c1f44021707d50085c1de4021702c30085c25cc021704130085c1aa4021703fd0085c2524021703810085c05a4021700ef0085c2924021701b90085c0744176d) (ReplayFast.packedGroup 3 0xb650054c0ff4015302770054c2b64015306110054c042c015302f70054c181c015305110054c02a401bf0265006fc0a1c01bf0285006fc1e34119d00a985b2802a6082600a9847d802a60b2200a983d4802a615b200a98289802a60a1e00a981c8802a612ba00a9822e802a6122600a98210802a60b1200a9850b802a605ee00a98303802a6116e00a98314802a614fe00a98316802a60cd600a98331802a60cb600a98589802a60ca600a984f1802a614ee00a98288802a6090a00a98320802a60c6200a9801d802a60bc600a9813b802a6081e00a98353802a6021600a98583802a610ae00a9829e802a6082200a98081802a6034200a9818c802a6015200df85a78037e062a00df836b8037e01c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdf853f8037e0c5a00df83358037e0cc600df832d8037e162600df83298037e13c600df82878037e12ba00df850b8037e14ee00df80378037e132a00df82888037e090a00df83208037e081e00df81fe8037e0e2a00df813b8037e12a200df81328037e070200df81438037e10ce00df83dd8037e006a00df81808037e069e00df800a821920153) (ReplayFast.packedGroup 1 0xdf85b28037e021600df856c8037e132600df82c88037e0f5200df817b8037e0c0e00df845b8037e0c5200df81c88037e08ba00df82898037e122600df82108037e0b12))))
def a4 : List (Nat × Nat) := [(11,0x7f83d81be0cf04981c009a019), (12,0xe4070033c1740ae056027813809304001c00c205e028013407c019), (19,0x10007f837c19e09304081c009a019), (84,0xff07e03c019e093038018009a019), (103,0x10007703901c00cf04982040e0060), (111,0x1fe0fd07c83c019e093038018009a019), (133,0x4041fe0cf04981c009a019), (138,0x3620478126057010007c03200e), (151,0xff078033c126070030814009a019), (162,0x8003fc1e20de0678330126070)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19801d8006604ee0019813d800660b220019803f800660c5a00198335800660cc600198319800660eea001984d5800660cba001983ae800660cb6001982bd80066060600198288800660a1e001983878006613a6001982d380066141a001984ef80066084200198040800661626001983468006614be001984b5800660ca600198352800661542001984f1800660c8e001983b08006201030b650040c215c010305130040c2b64010307790040c2ae401030b070040c2644010306150040c15d40103029f0040c0c340103003b0040c09dc0103027b0040c16440103007f0040c18b40103066b0040c198c010306330040c26ac0103065d0040c1d740103065b0040c15ec010303030040c2c7c010304e50040c138c010305110040c143c010302130040c18bc010304210040c190c010305a70040c283401030a5f0040c1cdc01030b130040c1a94010309410040c276c010309df0040c194c010306470040c1dd40103068d0040c278c010307610040c043c010300190040c17ec0103013d0040c2784010302fd0040c042401030a0b0040c1fdc0103021d0040c2284010301fb0040c14340c0d001980a48006602a6001984a58006600320776803fc2d9400ff0857003fc144c00ff0ab9003fc26ac00ff0613003fc2c7c00ff0511003fc143c00ff067b003fc29fc00ff0213003fc274c00ff05a7003fc283400ff0421003fc190c00ff0a2d003fc1a8400ff0a5f003fc1cdc00ff041f003fc01c400ff06a5003fc250400ff09db003fc2a2c00ff0a7b003fc277c00ff0647003fc257c00ff068d003fc19f400ff0aa1003fc043c00ff071f003fc074400ff069d003fc06dc00ff01c7003fc1f0400ff02f1003fc1dd400ff057f01d1401c6061200718314801c616aa0071845b80a42009307530024c1dbc0765003b85b2800ee10ae003b83bc800ee15b2003b830a800ee0a26003b8583800ee0aea003b8184800ee163e003b84d5800ee1322003b8288800ee028a003b8275800ee0e3e003b8148800ee0a4e01f68013c2d94004f01050013c23b4004f08570013c1de4004f0ad90013c1854004f05130013c2c1c004f05750013c0c24004f0ab90013c2c7c004f09ab0013c2644004f057b0013c09dc004f00190013c009c00770739001dc1f8400770787001dc1dfc00770785001dc19b4007703e5001dc0f9c00770671001dc0e9400770397001dc0edc007703db001dc269400770757001dc1d8400770775001dc01cc007705b1001dc1cdc00770777001dc02fc00fd002785b28009e15b2002783bc8009e1356002784768009e0af60027800c8009e04ee002781818009e10ae0027830a8009e0a26002785838009e0aea002781848009e053e002781868009e15720027858f8009e1322002782728009e09c6002782888009e09b60027818e8009e0b1e002784d28009e004e003b839d800ee05e2003b82d9800ee136a003b82dc800ee15fe003b814c800ee0b6e003b82c0800ee0516003b8293800ee05ee003b8286800ee0c52003b84d4800ee059a003b8450800ee0312003b8569800ee100a003b83cc800ee0442003b842c800ee13e6003b8505800ee007600498316801260cd600498337801260cc6004983908012612720049831a80126007200498319801260cba00498038801260e2200498039801260102085c801dc19ec00770a7f001dc084c007709d3001dc169c00770421001dc190c00770983001dc297c00770a81001dc041c007709db04b44009e16ca0027842b8009e0a260027856c8009e0ef20027855c8009e163e0027830a8009e160e002782ba8009e13220027814f8009e0a220027818e8009e0e8200278013800ee136a003b857f800ee0b6e003b8293800ee14ce003b80c480b32004f0b650013c215c004f07790013c2b64004f06150013c144c004f0b070013c15d4004f03090013c26ac004f09910013c0a7c004f09a30013c20dc004f0aff0013c0a44004f0a0b0013c14cc004f0a3b0013c0bd4004f00170013c287c004f03d90013c260c0c59001985b28006610ae001983bc800660c2a0019828980066160e001982ba8006605e6001983d7800660f3e001982c780066076a001981db800660b66001984d1800660e760019851d82bfa002f0b65000bc144c002f0ad9000bc2c1c002f0857000bc13a4002f04e3000bc139c002f050f000bc0bdc002f0607000bc22dc002f0629000bc042c002f003b000bc1854002f0ab9000bc0a7c002f0991000bc26ac002f0575000bc2c7c002f0145000bc0c34002f0299000bc14d4002f028b000bc0c0c002f057b000bc09ec002f0277000bc005c00330027000cc14cc00330591000cc268400330315000cc0b1c003302af000cc163c0033053b000cc16cc003309a5000cc1cec0033073d000cc20e400330973000cc0124003300ef000cc00640153080f0054c1e7c076d004983d48012607520049820180126077a004981ed80126078e004981bd801260eea004983cf80126009200a9808d828a2007700e3001dc02a400770b65001dc117400770513001dc2b6400770913001dc108400770589001dc038c007703fd001dc23ec00770591001dc285c0077050f001dc0e440077095d001dc00ec01bf02f7006fc181c01bf08b7006fc18a401bf05e3006fc09dc01bf0511006fc121401bf0641006fc103c01bf0715006fc29fc01bf062d006fc19ac01bf0663006fc196c01bf0b13006fc194c01bf09e3006fc042c01bf02d9006fc215c01bf00df0081c2544020704110081c27cc020703810081c1eb4020701030097c29dc025f006b0097c01b4025f00410097c00fc025f00350097c0b3c025f06350097c201c025f094d0097c04bc02d308d100b4c0c0402d3060d00b4c21a402d308bb00b4c0a1c02d3073d00b4c1f9402d3034f00b4c2bfc02d304fb00b4c2d3c02d3052f00b4c071402d304790437404be10ae012f8168804be002a012f81a7804be0f12058a8071c2d9401c70ad90071c0bdc01c706070071c22dc01c706290071c03bc025d) (ReplayFast.packedGroup 3 0x1d0037c1d2c00df000b0037c0b5400df04290037c109400df02df0037c011c00df01310037c1f6400df08610037c214400df083b0037c01ac00df006f004cc026401e700f30081c156c020708770081c0184020705eb043d403be16ca00ef8245803be090600ef8243803be0b4e00ef848e803be0c5e063a8071c0c4401c7099f04da4037e061200df82c08037e116e02908032c274400cb00df0032402460862009182198024201bf0437006fc10d400f500bf821e802fe088e00928054c13a4015304e30054c0bb4015307610054c1d940153024701e54006616ca001983a88006610ae001982898006615b2001983bc800661572001985838006613220019830a800660aea0019814f80066061a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9982878026609da009982758026605ea0099803780266140a009982c8802660c5600998116802660a9a009982a58026611a60099818180266126e0099857f8026604fe0099831d802660616009983e6802660f96009981098026613720099821080266148e00998559802660e16009983ee8026602f60099843a8102200df07710037c20d400df) (ReplayFast.packedGroup 1 0x9985b2802660b1a00998289802660ee200998448802660faa009983e780266063e0099839f802660d420099841a802660e96009982168026609ca009982888026609ce))))
def a5 : List (Nat × Nat) := [(11,0x1fe0cf04981c009a019), (12,0xd8a0ff078833c12607d038018409e020), (19,0x7f83c41be0cf050024c0e003a), (29,0x1fe0f106f033c126070), (36,0xfc056024c07a03b), (50,0x12808f02a013c06802f00f8070030014808003e007), (55,0x13808003f813c09002d00f807402200b), (56,0x3581a6c1f00e9072033c15004e), (63,0x33984001f00f107483901c00cf04981c00d801f), (64,0x34d83fc1e20cf04981c00a804f), (72,0x4b015806c01e00c005a005), (76,0x1fc0c904e024c0e404f016807402200b), (84,0x1f00f4052024c072029), (95,0x9602b00d803c01800b403600b), (111,0x38e0f8074839019e0a8), (113,0x4001fe0f807883b81da0eb06782f8170093), (119,0x19809c04981cc04401d)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21782f08085e0e4a0217814a8085e0a0602a0810ac18ac042b0323010ac0b7c042b04db010ac1374042b02d5010ac2354042b05bf010ac282c042b04e5010ac138c042b04e7010ac152c042b0593010ac2714042b041f010ac0854042f073b010bc1cf4042f082d010bc0834042f086d010bc1cb4042f02cf010bc0b44042f021d010bc13d4042f0687010bc18b4042f066b010bc198c042f065b010bc0514042f02dd0112408560c5602158191808561416021582728085609c60215810a8085e09f20217827a80862042b062b010ac152c042b09c5010ac107c042b0593010ac16fc042b0a0b010ac0b54042b04e5010ac138c042b0687010ac18b4042b066b010ac198c042b065b010ac0854042f002f010bc00b4042f0145010bc0b3c042f07fb010f4085616ca02158315808560a96021584e280856083e021582c9808560d0e02158316808560cd60215833f808560426021582108085606460215826d808560a1e02158278808560a52021582958085612c6021583038085610ae02158289808560e86021583b1808560e9a0215855980856041a02158332808560b52021583e7820f203f70a0b00fdc065c03f702d500fdc139403f704e300fdc137403f7051100fdc136c03f704e700fdc143c03f7059100fdc1fe403f701ab00fdc18ac03f7032300fdc164c03f701b900fdc082403f707e700fdc08b403f7030300fdc09fc03f7021500fdc180c03f7021b00fdc0b3c03f704f900fdc00b403f709a900fdc1d0c03f7078300fd408560c560215819180856032e0215816a80856105a0215841280856041a021583b180856005a021581678085615d20215827a826a2041b062b0106c152c041b09c50106c107c041b05930106c136c041b050f0106c258c041b05130106c0e6c041b065d0106c0e84041b06630106c1a84041b066b0106c18b4041b0ab10106c1a1c041b08d90210407ee16ca01fb8315807ee064601fb826d807ee0a1e01fb84b1807ee141601fb842b807ee0a2601fb8272807ee09c601fb8301807ee043601fb827c807ee09e201fb84d4807ee15a601fb8303807ee0cfe01fb8147807ee0a5601fb8109807ee0b5201fb8559810820373059100dcc13940373051100dcc139c0373050f00dcc15cc0373022f00dcc1dec03730303013f406ae141601ab82c8806ae0ff201ab816a806ae140a01ab842d806ae12f201ab8301806ae059e01ab8016806ae0e86016880d3c065c034f0a0b00d3c1d1c034f01a100d3c1d0c02b101a180ad806860e8e01a184378068605aa01a180b480686005e01a1801680686000a01a1800080686028a01a1832d806860cc201a1833180686135601a1833580686070201a181f9806860c5a01a1800a8260a032f00f900cbc187c032f06430109405a60ec6016983a6805a60786016984d580e52026305910098c216c02630a050098c23b4026308fb0098c09ec0263077b0098c1fc4026307950098c1fe40263098d0098c04c402d3074300b4c1d3402d3003b01e1404c6141601318098805a605aa0169842b805a60a26016980ac805a60e2e0169801d805a6002e01698559805a607fa01698210805a601f201698109805a6005a016980028188a02b3015700acc282c02b302d500acc144402b300fb00acc243402b3002d00acc001402b3000100acc051402b3065b00acc198c02b3066900acc19ac02b3017d00acc18b402b3067b00acc29fc02b30a4300acc084c02b309fd00acc283402b3096500acc190c02b309ef05444051616ca0145826e8051609b60145821880516001e01458328805160ca60145832b8051616260145835b80516096e0145825d80516141a0145800a805160b32014583178188a001f042d0007c002c001f000f00a2c0de4028b06b500a2c260c028b0b1300a2c18b4028b065b00a2c19ac0cc501318170804c60e8a08ec8097c29fc025f09d30097c28b4025f041f0097c2a2c025f05490097c19ec025f02130097c1084025f05130097c02041225011b807d8046e126600e8804cc02940133001d004cc144c013302df004cc1e54013308ed004cc25e401330585004cc1634013302f3004cc1e440133010b004cc18b40133067b004cc29fc01330213004cc169c01330421004cc1a8401330ab3004cc1fbc0131010b83358042e0c6e010b83328042e011206008081c0b74020704e30081c1374020704e70081c25cc020702250081c142c12ed00ef8335803be014a00ef8035803be003a00ef843e803be00a600ef8223803be0c6e00ef830082aa201330a7f004cc274c01330a2d004cc107c01330a8b004cc19ec01330213004cc1084013309fd004cc061c013300eb004cc007401330513004cc2acc0133017b004cc03ec013308a3004cc17e401330aaf004cc1c2c01330159004cc130c01330983004cc034413ed006f85b2801be003a006f83a5801be0016006f8216801be0b1a006f842b801be0a26006f83b8801be00de0099824180266095e009982d38026614ae009982038026601de0099853f802660c5e009982108026609d600998316802660cfe0099830f80266128a00998335802660b26009982ac802660c56009980528026603be00998441802660cca00998584802660132010384468040e0fca0103846d8040e11c6010382fb8040e0fde010384c88244a01330513004cc101c013305a7004cc29fc0133062d004cc19ac01330665004cc2c2401330857004cc0c7c013307cf004cc236c0bed006f85b2801be0ee2006f8174801be003a006f816a801be0b1a006f8289801be1122006f818f801be0132006f8079801be008e006f8098801be0fb2006f80378040e01ea08508079c1f5401e707d10079c1f3c01e708570079c144c01e704e90079c139401e704dd0079c144401e704db0079c139c01e7050f0079c281401e705910079c170401e7062b0079c261401e7022d0079c082401e703230079c147c01e703030079c14ac01e705310079c09fc01e709b30079c1f1c01e702e70079c2bf401e7053f0079c0bbc049d) (ReplayFast.packedGroup 4 0x16b85b2805ae012e016b826e805ae09b6016b8196805ae0b7e016b81c5805ae07d2016b8516805ae0c7a016b833d805ae0c5a016b8335805ae0cc6016b832d805ae1626016b8329805ae0ca2016b8287805ae12c6016b8289805ae07de016b8350805ae07da016b8288805ae1436016b8387805ae0842016b8315805ae0646016b8278805ae0a3e016b834e805ae0c0e016b8271805ae09ce016b816e805ae0e4a016b8100805ae0c66016b8043805ae05a2016b833f805ae12da016b8346805ae01b6016b8182805ae0f1a016b84a8805ae14b6016b84b9805ae0b5a016b8365805ae05e2016b80b5802fa042f0b65010bc18ac042f0321010bc0fa4042f0a2d010bc18f4042f067f010bc11ac042f0471010bc136c042f050f010bc258c042f0607010bc0b54042f04e3010bc139c042f0217010cc205c04330749010cc1d2c04330031010cc0fac04330377010cc0b440433027103924085e16ca021783158085e0642021781f48085e145a0217831e8085e0cfe021782358085e08e2021781918085e09b6021782878085e09e2021782948085e0a56021784b18085e0c0e0217826e8085e065a021782df8085e07160217833d8085e0c5a021783358085e0cc60217832d8085e1626021783298085e0ca20217816a8085e10ae021782718085e09ce021780198085e005a021781688085e001a021780058085e0e86021783198085e06ee))
def a6 : List (Nat × Nat) := [(7,0x138093024004401a00b), (55,0x7f027012604f016807402200b), (76,0x4441e00e4067827c13a09302780c002200b), (119,0xc9011105681fc09e03e018007c02200b), (121,0x8083f81900ac049824003c00e), (129,0x1780ac0500274126090), (133,0xc9012e05d02b80fe04f01f00c001c00b), (141,0x3a11c0c29c0e403881900bc04f025011802200e), (151,0xce60ff067824c0e004f), (152,0x8803fc19e093027807802200e), (162,0x1740138093024004401a006), (172,0x2200e005e02e015c09c04c024c0e204f018008002200e), (180,0x40019e0ae04981c0062011), (181,0x111070837019c0c804e824c09c030), (203,0xe0049814409e011), (208,0x4402000cf0570270126070028006402200e), (211,0x110080038019e0bc05c02b8138098049813c02200e), (213,0x110067824c0a002000f006002200e), (220,0x1c00ce050024c11c01e), (253,0x110070024c09e02000f006002200e), (262,0xce054024c09e028), (266,0x2200ce049814009e02000f806002200e), (267,0x44019c0c8049813802200e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1358287804d6060601358538804d6023a01358091804d613fa013582ef804d60452013582ee804d615ce013582c6804d60a9e0135853f804d614aa01358210804d6126e01358316804d614be013584a2804d60cd60135808b804d6152201358102804d6026201358165804d60cca0135805e804d60286013580e6804d60632013583a6804d6026a015584a0805560ea20155841880556026e0155846e805560c360155808381bda026b07d5009ac1f94026b09ad009ac1fe4026b0a0b009ac2064026b0513009ac264c026b0577009ac191c026b0aff009ac0adc026b0759009ac1eb4026b02ab04704045e16ca0117853f8045e0c5a011783358045e0cc60117832d8045e0c56011780aa8045e0b26011783178188a01c30b650070c03e401c305910070c1fe401c30a0b0070c1fd401c307e50070c1f5401c308190070c144c01c304e50070c139c01c3048f0070c046401c301170070c094401c303030070c048c01c309fd0070c177c01c301350070c08a401c3058d0070c153c01c30a550070c18bc01c304210070c188c01c3063b0070c297c01c309450070c0bd401c305930070c001401c309410070c18ac01c300330070c264c01c300e1012bc2a4404af06d1012bc191c04af0309012bc057404450251808b8094602220251808c80946091e0251807c809461032025181828094604a2025780808095e04ae025b83f68096e121a025b80a1804e204af0b65012bc152c04af062b012bc040404af0117012bc046404af048f012bc03e404af0819012bc215c04af0513012bc1c5c04af09df012bc29fc04af062f012bc18b404af0623012bc19ac04af02f5012bc030c04af0005012bc00cc04af0045012bc050c04af06d1012bc292404af0309012bc20bc04af0759012bc2d1404af05e7012bc104404af099502094094616ca0251807c8094610ae02518289809460a2202518287809460d1602518346809460842025182a7809460c5e0251852f809460c46025184a0809460b2602518002809460c56025180198094602860251851080946163e0ab28121c03dc048702e10121c0b54048709d50121c08b40487090d0121c050c0487006b0121c1fb4048704dd0121c136c048702df0121c049404870b750121c0464048701110121c2974048705610121c090c04a306510128c10b404a300470128c019c04a307270128c125c15d5024385b28090e09d2024382888090e09ce024382878090e0fe2024381708090e0fca024382138090e066e024382cb8090e0656024382ee8090e049e0243815b82792045b04dd0116c136c045b04310116c002c0ca1005f83ca8017e0ff6005f850c81642008702e10021c123c008704570021c010c00bf03f1002fc275400bf00f7002fc286400bf0925002fc1fdc00bf07fb002fc050c00bf09e1002fc05141219004382468010e08c6004382498010e09ba0043826d8010e05c2004383c48010e0f1e004384f08010e1416004383a18010e01f60043802f8010e0ca2004380008010e006e004380168010e008a0042802fc1e3400bf06b5002fc1e2400bf0457002fc123c00bf0493002fc0b8400bf0429002fc002c00bf005f0116c018c1219022b84ee808ae003a022b82c8808ae0fea09e080aac2d9402ab09d300aac29fc02ab062d00aac19ac02ab054f00aac118402ab051300aac176402ab021300aac108402ab094500aac120c02ab06a100aac137402ab046300aac2c4c02ab065300aac275402ab04db00aac194402ab048f00aac1fcc02ab02e100aac1f9402ab07d500aac18ac02ab032300aac153402ab08d900aac1a6402ab070b00aac181c02ab052b00aac14a402ab052d00aac14c402ab00d900aac1ccc02ab022300aac24cc02ab00f700aac2d5c02ab01550115c039c045702d30115c22cc0457024303324088e0fe6022383ea8088e0b520ab2802fc1e3400bf0145002fc0b8400bf078d002fc1e2c00bf06b5002fc164400bf0047002f408860c56022182c48088604260221850d808860b26067e810ec136c043b050f010ec258c043b05bf010ec18ac043b02d5010ec144c043b0a63010ec2acc043b0743010ec08740443054b0110c164c044300fb0110c290c0443062d0110c19ac044306630110c196c04430b130110c0514044306530110c156c0443090d0110c10bc1251021d8315808760642021d82df8087605aa021d826e8087609b6021d81968087607d2021d810b80876145a021d831e808760cf6021d833f808760c5a021d82388087608d6021d8335808760056021d8331808760876021d832d808760ca2021d85898194a04330b65010cc18ac04330321010cc0fa404330a2d010cc18f40433067f010cc11ac0433046d010cc136c0433050f010cc258c04330607010cc0e2c0433067b010cc18b40433066b010cc198c0433065b010cc2c4c04330653010cc144404330a1b010cc1c3c0433032d010cc0864043b0301010ec09c4043b0273010ec190c043b05ad010ec1d44043b0137010ec050c043b0217010ec0b4c043b0989010ec1644043b079500dc4086616ca0219816e8086609b6021982878086612c6021982898086607de021983508086607da02198288808661436021983878086608420219831580866064602198278808660a3e0219834e808660642021981f480866145a0219831e808660cfe021982358086608e202198294808660a56021983038086609ba02198196808660b7e021981c5808660cf602198316808660cd602198331808660cb602198589808660ca6021983288086605aa0219842b8086609c602198273808660e4a0219816880866040202198286808660a0e02198319808660ee2021980438086600560219804b8086602d602198321808660432021d8081808760faa021d83ca808760ff6021d8152808760b22021d851982aca0433062b010cc0c8c04330529010cc14ac043304db010cc143c04330963010cc215c04330513010cc1f44043302f1010cc2004043302a5010cc024c043305ad010cc05bc1565) (ReplayFast.packedGroup 3 0x1558589805560ca60155826e8055609b6015582cb8055613aa01558328805560456015582a78055605c2015583f2805560faa015581828055610ae01558289805560fea015583fc8055616e2015584f0805561416015581288055601f2015585ba8055602aa025781fb8095e0826025783178095e15720257847a8095e12e2025783198095e061a0257809f8095e16e60257841a8095e0ee2025780a6802fa02ab00f900aac0b7402ab066b00aac20c402ab0a9500aac050c02ab014700aac156402ab005b00aac2bb402ab004d031b404d616ca0135807c804d60ff201358505804d605be013583f2804d60faa0135840c804d605ba01358182804d605ae01358289804d609ca01358288804d609ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x25183ea809460a26025181fb809460c5e025183118094612d6025181288095e13c2025783fb8095e14160257850c8095e17ba025782098095e0eb2025785868095e1322098e8128c2d9404a307d50128c215c04a305130128c090c04a3086b0128c104c04a30ab901d94055616ca0155816e8055614fe01558316805560cd601558331805560cb6) (ReplayFast.packedGroup 1 0x94616ca0251826e8094609b6025182cb8094613aa025183288094604560251853f809460c5a02518335809460cc60251832d809460a9e))))
def a7 : List (Nat × Nat) := [(33,0xba05a62bf028412607102a813c03e00e), (47,0x14209d04981c40c204f), (112,0x28412606102e813c04401e00e804401c00c), (139,0x3620338142093030813c098022), (154,0x14209f04981840be05c027807402200e), (170,0x1b101f80cf050827c12606102f013c04401d), (268,0x33819009d0498138040011), (270,0x70308803c019c0c804e024c040011), (272,0x3770338190093), (273,0x38183c81dc0e80720334142070), (277,0xafc0a1049813c01e00b), (278,0xafc09300e804401a006), (289,0x1740afc0a104981c40c204f00f807402200e), (296,0x1b10afc16008803f019e0a104981f00c205e027813003e01d)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18f81098063e0842018f83218063e14be018f84a08063e01d6018f84a880dd202cb051300b2c138c02cb04e700b2c143c02cb067b00b2c18b402cb063700b2c03ac02cb040300b2c16b402cb038300b2c103402cb039300b2c1e3402cb079900b2c25cc02cb095d00b2c09c40c7500eb83bf803ae09d200eb8273803ae0ffa00eb815b8093a019706530065c032c01d7067b0075c18b401d7066b0075c198c01d7065b0075c195c01d70b130075c1adc01d7038d0075c2544072500cb85b28032e032600cb82898032e042600cb83178032e084200cb83218032e141a00cb852f8032e162a00cb84a08032e12a206b68018c1df40063027702bb4007e0e86001f81888007e003e00318094800c60e8a00318242800c609020031818e800c60fde003183ec800c6171600318497800c612b2003180f0800c603da003185ca800c61392003180c0800c6086200318388800c6142a00318073800c60dde0031821c800c60196003182618119a003b00fb000ec1634003b07ef000ec05ec003b0311000ec0074006305910018c1d14006309590018c24ac0063047d042f400760e86001d807d8007605aa001d82c680076024e001d83f78007602f6001d8188800760916001d82428007601d6001d839c8007605e6001d83f38007614c2001d80ef8007603da001d80f88007610be001d823e8007602ca001d800e800c6031e0031845f800c60042003183a3800c60062028f850480a3e059e060280c7c143c031f03c100c7c0e1c12bd001d822e8007608be001d816b800760c56001d82df8007601ce001d82a680076003a018f80108063e070e06fc8075c2d9401d702df0075c0bdc01d707430075c03ec01d707ef0075c05ec01d703110075c16ac01d709110075c15cc01d7062b0075c181c01d702d30075c0c8c01d704f90075c13d401d700e70075c2ba401d700eb00c7c063c051f0a0b0147c217c051f07470147c11f40ab1024982718092609ce0249816e8089202bb058d00aec05ec02bb07ef00aec049c02bb024900aec03ec02bb02d500aec121402bb01b300aec1e5402bb078b00aec077402bb038d00aec07c402bb093700aec2d9402bb058d00aec1fbc02bb017b00aec272402bb01b300aec049c02bb031100aec144c02bb048b00aec1a8402bb050f00aec121402bb068900aec1f5402bb073d00aec215c02bb04db00aec1d0c02bb018100aec0c2402bb024900aec1e2c02bb07f900aec0fec02bb064300aec191402bb0a0b00aec084c02bb094500aec188c02bb02f500aec222402bb000500aec11cc02bb015d0147c0584051f06990147c1824051f026d0147c2ecc051f03990147c14bc0465024982c68092616ce059080d9c16340367012700d9c1fbc0367048100d9c0b84036702d700d9c2754036700f700d9c017c0367028f00d9c1644036707f500d9c1fe403670a0b00d9c06cc04930b570124c24c404930bdd0124c0444049304a10124c0db4049303270124c0df4049303390124c0774049306f10124c1d0c0493000f0124c1894049301df0017406ce051e01b382c8806ce0fea01b3802f806ce01ee01b382c6806ce024e01b383f7806ce02f601b38188806ce090201b38516806ce083e01b38245806ce090a01b383f8806ce0fca01b38274806ce09ce01b380f7806ce028e01b380c8806ce157e01b384e4806ce03ba01b3818c806ce037a01b380d980926049e02498145809260712024981ba80926068a0249831680926126e024983a18092610f20249842f809260e06024981868092602e60249844481bea03bb058d00eec1fbc03bb017b00eec1fc403bb07e500eec1f5403bb073d00eec13a403bb04e500eec298403bb01dd0124c1f74049309e90124c0c540491028f807b80a3e0b1a028f809380a3e0fde028f80bd80a3e051e0291825180a4609560bd88147c2864051f07f70147c1634051f07d90147c0b7c051f005f0147c049c051f07ef0147c05ec051f00230147c0444051f04a10147c2d9c0671002380c98008e0b22002381708008e09ba0023826d8008e13aa0023850c8008e16ae002383fb8008e0292002380338008e0af20023800f8008e0046028f819d80a3e0d56028f858a81952051707f10145c1f94051704e90145c139c0517024f031b40a2616ca0289819180a260a9a0289846c80a260d320289830380a260a56028982948088a050f03d30143c266415b5026b8082809ae0fb2026b82c6809ae101e026b83d7809ae1012026b80e8809ae0322026b82d3809ae0a26026b8287809ae0a22026b8387809ae0842026b852f809ae0d4a026b84e9809ae145a026b820f809ae0d42026b8131809ae0c6e026b8338809ae07ba026b8316809ae1332026b8097809ae0e06026b8323809ae0622026b80ae809ae126601808131c1f6404c7058d0131c203c04c705a70131c144c04c7050f0131c144404c7070f0131c108404c70a5f0131c1a9404c706a10131c1fc404c707e50131c13a404c704e70131c093c04c70a3b0131c0c6404c702b70131c2bfc04c70bb70131c250404c703070131c284404c704bf0131c1c2c04c7062d0131c058c025d025b83f88096e0fca025b839e8096e0a26025b81bf8096e06ea025b81b98096e1476025b82e482bfa04af0b65012bc164404af09dd012bc049404af02e1012bc1f5404af09d5012bc137404af04db012bc29fc04af0597012bc179404af0a17012bc18b404af0651012bc1fec04af0797012bc017c04af066b012bc282c04af09e1012bc198c04af0251012bc188c04af062f012bc0fcc04af09bf012bc26ac04af0143012bc21bc0cb9025185ee80946000a025180a48094602860251801980946087a00668115c2d9404570a7f0115c18b40457066b0115c198c0457065b0115c2c4c045706530115c1374045704db0115c165c045709d50115c19440457022b0128c045c04a302e10128c055404a305910128c011c04a30a170128c019c04a3006b0128c052404a30251012bc1d4404af0119012bc26fc04af091f012bc18bc12d5) (ReplayFast.packedGroup 3 0x41f00c7c122c031f06a100c7c138c031f04dd00c7c136c031f04e700c7c143c031f005700c7c0144031f005900c7c1644031f06b500c7c1944031f079500c7c2d2c031f080100c7c116c031f045f00c7c1194031f032d00c7c0cc4031f062b00c7c25cc031f08d900c7c09cc0d01016583218059607f6016581fc805960c56016581f58059611b202208025c144c0097048b0025c1a840097050f0025c1214009706890025c0c7c009707eb0025c1fbc009707ed0025c1d3c0097058d0025c012c02cb059100b2c23ec02cb03f900b2c0fec02cb040300b2c190c02cb064500b2c100402cb058900b2c264c02cb0a1b00b2c18ac02cb08d901104012e090a004b82898012e00960165802b8059602ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x485013bc144c04ef04dd013bc136c04ef050f013bc19b404ef0663013bc196c04ef0b13013bc194c04ef0651013bc015404ef004f013bc1ad404ef0b4b013bc18ac04ef063d013bc28f404ef059305074063e0cd6018f83318063e0cb6018f80c7809de01d6063680c7c2d94031f051300c7c298c031f0b1300c7c194c031f048100c7c28b4031f) (ReplayFast.packedGroup 1 0x4ef0105013bc2d9404ef0481013bc28b404ef041f013bc152404ef0569013bc19ec04ef))))
def a8 : List (Nat × Nat) := [(14,0x1fc0a004981e80e205b0278134094011), (15,0x1fc0f4071037016c0a004f026012803e011), (17,0x14209e04981c40c205e02e013c07c01a), (24,0x1fe0fd075838419e0be), (37,0x9304081c40b601b), (101,0xafe09303e01800a801c), (117,0xff07e82ec12603a), (174,0xfe050824c0f407102d813c034011), (178,0xe847030700338126060), (199,0x38199201fe0fd049816c036006), (217,0x3f814209303881840b604f), (238,0x2fc0fe050827012609003d01c40bc04f), (277,0xd880fc050824c0c205e027813004401d), (292,0xbc050027412608c), (296,0x13c09004001840bc05002480f804001f00c804401c00b), (299,0x36215f819e0a104f024c100061028013c09801c), (301,0x3fc14209c04980e806c01c), (305,0x36285f01c80cf05d828412606102780fc03e01d), (309,0xd8a161072033c14209304001840a004f02600fc03e01d), (315,0x67307f82e812605b01d0088036006), (323,0x7f8394126036), (324,0x742381871c1e40e405081c00c804f), (325,0x64807d028412603a)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67b0072c18b401cb066b0072c198c01cb065b0072c2c4c01cb06530072c0bd401cb00e500a8c09c402a30a2500a8c278402a30745010c4039605ba00e5814880396143600e582778039610ae00e580628039605ea00e5822c803960e0a00e5839b8039600aa00e5810c803960bc200e582e28039604c202a0802ac1cdc00ab02df002ac215c00ab04dd002ac144400ab04db002ac143c00ab0629002ac2dac00ab096d002ac031400ab046d002ac11ac00ab0457002ac0bd400ab0459002ac116c00ab0a33002ac1fb400ab00e5002ac1fec00ab062d002ac072400ab066b002ac198c00ab01cd002ac054400ab0653002ac194400ab02af002ac284400ab0581002ac086400ab0a1b002ac171400ab0a23002ac1a3400ab0a27002ac289400ab01fd002ac0154056f0149015bc140c056f0067015bc0b4c042102af828980abe0d4202af839b80abe05be02af827780abe10ae02af816b80abe15fe02af84c280abe0d3202af818580abe084202af838080abe0b1202af809080abe00aa02af850b80abe027202af80a480abe00ce02af816980abe131202af84fd8278203a3021300e8c2d5403a30699021040316018a01d1806480746064606288072c144c01cb0a330072c1fec01cb01c90072c1a8401cb07ed0072c1cdc01cb02f70072c13bc01cb067b0072c29fc01cb09d30072c283401cb0a230072c260c01cb046d0072c04e401cb00e500e8c27e403a300c900e8c0c8c0c5100e580c880396029200e582378039608b200e584e980396145a00e5810980396084200e58188803960a2200e58287803960e1600e5834c8039616aa00e582c980396126600e58061803960c5600e580c280396030200e583468039601ca01d180b18074602ce01d183a180746142601d184a58253a039b0b6500e6c2754039b02f700e6c196c039b0b1300e6c10b4039b04b700e6c12ec039b0a0d00e6c1664039b062f00e6c188c02a3015100e6c2b9c039b096d00e6c030c0c51015185068054614fe0151831680546142e015182298054608a20151839b8054605ba015182718054609ce01518090805460272015180a880736039a01d181128074605e201d183cc807461546063680e6c0b44039b020100e6c07f4039b063300e6c0cec039b077102f64072616ca01c9817b8072609de01c9825e80726090601c9825780726096a01c9825c80726151a01c9819a807260b4e01c98317807260c6201c9838c8072614fe01c98549807260c4601c9831680726150201c98335807260cc601c9832d80726039201cd85898194a039304d300e4c135c0393073700e4c144c039304e300e4c1374039304db00e4c139c039307ed00e4c0724039b02d100e6c0804039b050b00e6c07f4039b063300e6c25cc039b09e100e6c0bc4039b080100e6c2404039b094100e6c073403a3016f05b14072605ba01c982898072609c601c98273807260e4a01c9811280726060201c981398072605e201c9809b80726128201c980e8807220553050f0154c1a24055302f70154c13bc055305110154c190c055306450154c1624055302130154c1a2c055306230154c032414a502a5818180a9604b202a582c880a96024a02a5831480a96064202a5819180a960a1e02a584fa80a960d1202a5817b80a9609d602a5827780a960a2202a583ea80a960ff602a5814d80a960b0202a5814f80a96146602a5832180a960c8a02a582c480a96042602a5834580a960c4602a580648294a053f0b65014fc144c053f04ef014fc18a4053f0581014fc2bfc053f0857014fc1c7c0bc1029b83cb80a6e05c2029b810c8171204b302dd012cc139404b304e3012cc139c04b30795012cc17a404b307e1012cc25cc04b3050b0112404960bc6012580928190a041702dd0105c138c041704dd0105c136c041704e70105c1c9404170a250105c141c0417020b012c40a6616ca0299827780a6609c60299827380a6604e2029983c680a660c1a029983e8825ca052702e70149c0214052706330149c1e6c05270201012040a4609c60291827380a460a120291828681c92013b0665004ec02240139028f840780a3e0376028f814780a4608960291822182552051f01bb0147c203c051f02df0147c02cc051f0a990147c02e4051f044500334063e16ca018f82408063e145a018f820f8063e09ba018f826d8063e0ca2018f83298063e1626018f832d8063e0cc6018f83358063e0c5a018f85458063e0cf6018f84568063e0916018f816b8063e0a26018f83158063e0c7a018f81918063e0642018f82a68063e0b260b1c802bc064c00af0b65002bc063c00af0513002bc298c00af0b15002bc120400af0a2d002bc107c00af048b002bc0b5c00af04dd002bc136c00af0277002bc015c051f00510147c0164051f05910147c1dec051f028f0148c196c052306630148c19ac0523062d0148c19ec052305690148c2a2c052305490148c1944052306b70148c1e54052305ab0148c18ac0523063d0148c0c8c052303210148c153405230593058e40a3e16ca028f82c880a3e0ef6028f828980a3e14c6028f824080a3e145a028f820f80a3e0916028f835080a3e09c6028f826e80a3e0a22028f826d80a3e09ce028f828780a3e1626028f832980a3e0d6a028f832880a3e0f2a028f85a580a3e08b6028f822f80a3e08ca028f819680a3e0662028f831580a3e0646028f82a680a3e11b2028f838580a3e0d32028f834080a3e0616028f80c480a3e16de028f83e880a3e0492028f8285825ca04ef0637013bc09dc0c59018f82898063e14c6018f80c780a3e0c5a028f814780a4601d602768147c064c051f0b650147c1204051f0a2d0147c107c051f018f0147c18b4051f05490147c2a2c051f05690147c19ec051f05130147c298c051f0b150147c122c051f06a10147c138c051f04dd0147c136c051f04e70147c015c051f00510147c0164051f05910147c1944051f077b0147c1adc051f07950147c2004051f05ab0147c25cc051f062b0147c18f4051f02730147c23640c0d) (ReplayFast.packedGroup 3 0xe5850d80396064600e58295803960a5200e584b680396064200e58183803960a3e00e582778039609c600e582888039609ce00e582878039605ea00e5822c8039605ba00e5814d8039601ca015180a8805ae0b22016b8382805ae0372016b812c805ae044e016b8181805ae04fe016b80b5807360b8a01cd85128073603fa01cd813980736044a01cd83e8807360f3201cd80c482dba02d70749010c4054605ba015181c5805460cb601518589805460ca6015182718054609ba0151826d8054609ce015181828054604e20151852d805460e4a01518512805460402015184f0805460c660151810b805460ee2016a8072c0e2c01cb04590072c031401cb04570072c28b401cb04ef0072c074401cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11100a8c206402a3004f00a8c036c02a304e900a8c137402a3051100a8c139c02a3013f00a8c1b3c02a306dd00a8c004402a3031900a8c070c02a301bd00a8c0e9c02a3063700a8c163402a3080300a8c1dfc049d00e5822b80396145a00e582c98039616aa00e5833d803960c5a00e58335803960cc600e58289803960b0200e581f7803960d42) (ReplayFast.packedGroup 0 0x2a3))))
def a9 : List (Nat × Nat) := [(42,0x1c00cd04e824c0e2061027012408e01f), (43,0x1c0c1fe0ba049816c036006), (78,0x62009702b80dc03e01d809801c00b), (98,0x19c092047), (114,0x38e0e70668274126049), (146,0xe0049817c09e01f), (168,0x19201c00ce04981ac0c205e02d81600a004e015007401c00b), (199,0x33812605b011002800c004), (228,0x1c00cd0500274126073038818408e01f), (232,0x3a11ac0d360e404981980c804e), (261,0x7703781b80cf066832815c09e04e824c09c00e), (300,0xde066827c13a093), (315,0x7f82e812605b01d0088036006), (327,0x2e80fa05e02e016c07803b010007c03400b), (328,0xed066827412601c), (329,0x2fc03b019a0b004e80ec05600b), (332,0x1c20de067833413a093), (335,0x2000cf066824c0e004e), (338,0x1c00cd050827412605f), (340,0x73038019a0c704981800ac047)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe582c68039605ce00e5800280396038200e58072804a60ca2012984ea804a606f6012981fe804a600a2015c8072c10b401cb00d70072c016401cb0b130072c05ac0d6900db82898036e09de00db85848036e13c200db80ff8036e108600db83f2825ea0107042d0041c196c01070b130041c215c010706b50041c0a440525006780dd8019e0a1e006782428019e0d12006782728019e0a22006782738019e02260067836d8019e0dba0067848f8019e1536006783228019e05be00678102820fa00230b650008c19ac002306630008c10b4002304590008c13bc0023050f0008c1214002306890008c18c40023048b0008c021c0023062b0008c18a4002303070008c147c002308570008c144c002304e90008c1444002304e70008c1154002306650008c004400cf02e70033c023400cf00830033c022400cf069b0033c1bec00cf06330033c18dc00cf08030033c093400cf0a670033c0c6400cf07cf0033c0bcc00cf077f0033c2ae400cf058d0033c14fc00cf06a70033c05fc00cf01270033c0c6c00cf02970033c298400cf05a50033c1e7400cf07ef0033c05cc00cf01f100c14004616ca00118335800460cca00118216800460cc60011832d8004616260011832980046010e001183148004601ae0011822c8004609de0011828780046090a00118344800460c6200118245800460c56001181838004610ae001182898004609ba0011817a80046017200118508800460252001180338004610360011849180046152e00118053800460292001183648004605a20011800580046002200db84f08036e0c6600db83078036e01b600e5810880396134e00e582bd80396152200e58072804fe103a013f83af804fe0cba013f80fc804fe020e013f8559804fe0d4e013f838c804fe0256013f8322804fe1082013f8180804fe04de013f84aa804fe036e04128095c2a040257011103984041e052a0107814680a8201cb062b0072c18a401cb05130072c180401cb009f0072c163401cb07070072c00ec0d4d00db85b28036e10ae00db82898036e0faa00db83c48036e0fee00db855c8036e141600db81fe8036e150200db80888036e020e013e8033c18a400cf066b0033c199400cf00b90033c04a400cf042d0033c198c00cf065b0033c2c4c00cf06530033c035c00cf04e30033c139c00cf06b50033c019c01b70725006dc0c0401b70271006dc09cc01b700db0072c089401cb02e10072c1fec01cb07970072c2a5c01cb0a0b0072c278401cb006b0072c001401cb00f50072c1d34005900db83148036e025200db83358036e0cca00db83318036e01ae00db83158036e05e200db83cd8036e0f3200db83198036e0c6e00db83b98036e153200db85778036e0e6e04028033c0b7c00cf04dd0033c0b4400cf01fd0033c1b2400cf09e10033c1d1400cd00b98216802e60cd600b98331802e60cb600b98589802e60c5600b98277802e609c600b98273802e60b2200b9805c8036e0d6a00db83ca8036e0b5600db83f08036e12e600db8285808920173042d005cc19ac01730663005cc196c01730b13005cc194c01730629005cc035c0173062b005cc1374017300b9006dc278401b7000b006dc1d2c01b706cb006dc03d40e5500b985b2802e60b2200b9842b802e609ba00b9816a802e60c1e00b98101802e611de00b98479802e60fea00b98500802e6042200b982c6802e60c6e00b98168802e6106600b980e0802e60d9a00b28043c0c1c010f04ef0043c115c010f0a2d0043c144c010f04dd0043c1444010f04db0043c143c010f02f50043c1164010f045b0043c0c8c010f03210043c164c010f096d0043c2dac010f05810043c14a4010f052d0043c14ac010f046b0043c11bc010f04710043c2d54010f02210043c286c010f03ef0043c0e2c010f05b50043c19ec010f04210043c1a34010f06a10043c18b4010f0a5f0043c2514010f018f0043c19ac010f00db0043c198c010f065b0043c2c4c010f06530043c0394010f06b50043c013c010f01510043c0c14010f0a5b0043c021c0173016b005cc097c01730897005cc2acc01730789005cc02e40257012b00bac0ee402eb079d00bac27c402eb017500dec1644037b08fb00dec1634037b07ef00dec2204037b018b0455405d605aa0175842b805d609ba0175826d805d605be01758508805d6040e017582be805d605a202108095c0c0c025708550095c04ac02eb058d00bac1df402eb07850164402e60f1200b9816a802e6060e00b982da802e6010e00b9826e802e6071600b98335802e60cc600b9832d802e6162600b98329802e609b600b98182802e614b600b98027802e601b600b9842b802e602ea00b9816f802e6103600b98508802e600ce00b9805c806f60d9201bd8168806f6002201bd8108806f6074e01bd8103806f605d601bd8554806f60c6e01bd8419806f6038600b280bac164402eb08fb00bac163402eb01bd00bac215402eb03b900bac05d4039b07ef00e6c1e74039b07a100e6c2204039b01e705d6405ae09ba016b84f0805ae0016016b83a5805ae0d9600328043c0234010f008700b5c023c02d703b900b5c0e9c02d70a69031b405460a22015182878054614360151834680546071601518335805460cc60151832d8054616260151835a80546009e01518329805460b6a0151806d805460a26015181f7805460d420151817a805460442015182108054608da015182358054608b201518382805461032015180888054602d6015182c88054602a201cd84f080736001601cd80e68085e027e021785b98085e0286021781698085e00360217810e8085e110e03b880e6c1394039b04e700e6c0c0c039b011f00e6c1634039b077b00e6c17a4039b07d50164405460b22015182728054609ce0151842a805460fea015181dc805460372015180468054605a6015180a880736060601cd808f807360bd201cd83bd8163202d7051100b5c143c02d702df00b5c288c02d7027d00b5c04fc02d706dd00b5c0c6402d701bd00b5c21340b19) (ReplayFast.packedGroup 3 0x62d0002c29fc000b09fd0002c0e24000b066d0002c198c000b065b0002c2c4c000b06530002c19ec000b02130002c0cac000b02e10002c1e54000b078b0002c1fe4000b07f50002c0dd4000b06430002c282c000b09e10002c2754000b00f90002c0464000b0a950002c24a4000b022d0002c050c000b00330002c2dd4000b0005009fc277c148501298274804a609ce012983c8814ea01eb0a05007ac164401eb058d007ac09ec01eb077b01654039601ea00e5816a803960b2600e5831580396140a00e582c88039610ae00e582898039609ba00e5826d8039608b600e5817580396161200e584bc803960fce00e58102803960f2a00e583c5803960ff200e584c680396048a00e582c7803961416))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x62d0019c19ec006703d90019c28b40067041f0019c144c006703e30019c1a84006703df0019c0f74006706290019c0744006703d70019c0c8c006703210019c22dc006700c90343400160c6e00058316800160712000581ef8001607b2000582c880016000a003382d5800ce0c560033851e800ce0b26003382a58283a000b01050002c18dc000b) (ReplayFast.packedGroup 0 0x19c18dc0067))))
def a10 : List (Nat × Nat) := [(2,0x2f817409303e813c07401e), (8,0xc900e706682b812605b024806801c00b), (25,0x5d024c09c03a), (51,0x381174019e0af04982000fa05e02d814009403b011007403400e), (65,0x17e019a09301d80ac03800b), (67,0x1c70738334126049), (92,0x324071819a09302d812405e02a00f006801c00b), (109,0x2bf033c19a0af05682a8126010), (114,0x2e815f81c80af049816c09e04901d807802200e), (122,0x1f40ee067824c0fc01e), (131,0xf1077039c1a00cd05802b4152070), (148,0xfa05d82a813e093), (149,0xb002000c205b027812404001d)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f500a8c045c02a306b500a8c171402a309fd00a8c2a5402a3002104f7405260a260149806b8052601e2014982108052614c601498331805260cb601498589805260b5a01498315805260a960149826d805260a1e014984b1805260b22014982db8052610aa014982e28052615da0149807d805260c66014980b78052601860149835a805260f32014983ca8040a0253062b0094c0c8c025304db0094c143c025309630094c0014025300d70094c1644025307910094c215c025305130094c13a4025304dd0094c139c02530aff0094c2614025305390094c08f4025304eb0094c13cc025304f90094c093c025307f10094c2904025305730094c269c025302d30104403c60b5a00f183a7803c60c5600f182a5803c60b2600f18188803c609b600f18287803c612c600f18289803c60a2200f18109803c6044200f18558803c60d1600f18311803c611a600f18316803c60a8e00f18078804a615fe01298335804a603a60129811d804a6047a01298331804a60cca01298319804a602fa076c806bc2d9401af0591006bc1e4401af0857006bc144c01af04e5006bc137401af0511006bc139c01af050f006bc04a401af0a67006bc0c6401af07d1006bc1fc401af02f1006bc1e6401af0803006bc1ff401af0911006bc16ac01af05e9006bc15cc01af062b006bc0c0c01af02d3006bc0c8c01af00d700a4c10840293058900a4c084c02930a5700a4c088402930a5500a4c286c029304eb00a4c234c029304f300a4c13e4029304f700a4c152c0293063b00a4c290402930aff00a4c269c0293091500a4c1a2c0293071300a4c24dc029302b900a4c0cec029306a700a4c0334003900d783158035e064600d7818c8035e10ae00d782898035e027e00d7806b805261566014980a4805460a5201518295805460b5208a680a4c18ac0293032300a4c215c0293051300a4c2bfc0293098500a4c14dc0293053300a4c13dc0545013f85b2804fe0a26013f8531804fe0c56013f8190804fe07de013f81f6804fe0d42013f8089804fe05ee013f849b804fe0c0e013f82ae804fe11a606988089c2d94022703e90089c28b40227063d0089c18ac02270aa50089c188c022704eb0089c021c130900d782d68035e0e9e00d782898035e14c600d782df8035e0c5600d782c88035e09ba00d7826d8035e0b2600d782a58035e126e00d785218035e0c4600d783168035e042600d783358035e0cc600d7832d8035e0c6600d785898035e0ed600d780b78035e0ca600d7835a8035e018600d7807d8035e01ee00d782e28035e0c8600d7842a8035e11f600d783328035e0b1a00d784838035e0f4200d780f38035e03ca00d7830b8035e012206508061c1d3c018703110061c144c018705110061c143c018700c3006bc169c01af068d006bc1a8401af0113006bc071c01af0b5b006bc074c114500c385b28030e0e9e00c381888030e14aa00c383178030e090600c3830d8030e0d4200c380e98228a009f01130027c035c009f004f0061c1b7c038d00058082800160b2200058289800160656000581ef800160c6e000581c4800160cda00058019800160c5a00058331800160cf60005853f800160cb6000581098001613fa00058589800160842000583298001614be000580ae80016018600058502800160b5600058002804fe05c2013f83ca804fe0f16013f83fa804fe1282013f81ba804fe0c86013f84f0804fe02d6013f84ea804fe01f2013f8494804fe045a013f807082dd2018701050061c0574018706370061c18b40187067b0061c084c018704210061c297c018703890061c19b4018706630061c196c01870b130061c194c018700330061c29fc018709fd0061c0f6401870a2d0061c107c018705130061c0f8c018706a10061c0f7c018703dd0061c0cac018705910061c14440187050f0061c1f3c018702f30061c1f94018707e70061c2adc0187077b0061c19940187058d0061c22cc01870af10061c160c018701510061c25040187016b0061c1e74018707ef0061c2ab4018701490061c030c027f068d009fc05cc027f070b009fc066c027f013f00eb405ce0fde017383ce805ce0622017384e1805ce01aa017380ec805ce03da017380f8805ce14f208aa8061c144c018706a10061c19ec018702130061c108401870af10061c163401870a7f0061c27f4018700c300b9c168c02e7019d00b9c079c02e701ed00b9c04fc02e7060100b9c03a402e704d10385405ae16ca016b842b805ae0a26016b858f82aca02bb063700aec18b402bb003300aec0e2402bb03df00aec0f6402bb062b00aec28f402bb059300aec152c141d01518082805460b22015183bd805460b1a015183aa8054607be015181ee805460a26015181f1805460d4201518019805460c6e01518316805460cf60151810980546084201518336805460fce015183328054615e2015181c4805460cc60151832d805461626015183298054606560151845980546156e015183f28054605e6015183e78054614fe015184fe8054607b2015182c1805460292015180a8805760e16015d80cd80576027e01d680a8c041402a30b6500a8c163402a3075500a8c0f7c02a303dd00a8c144c02a303e300a8c1a8402a3003300a8c18dc02a3062d00a8c19ec02a3021300a8c108402a3066d00a8c199402a30af100a8c0e2402a3066300a8c196c02a30b1300a8c194c02a3032b00a8c22cc02a30a7f00a8c27f402a3085700a8c06c402a301d900a8c079c02a301f100a8c212402a3063300a8c2ae402a303e100a8c169402a3079d00a8c058c0305014982c8805260b0601498289805260d420149833d805260426014982108052615e2014982c68052614be0149853f80526145a0149820f805260a1e014984c1805260d0e014984af805260b46014980ce80526027e0149834c805260e16014985018281a027f01e7009fc19ec027f0213009fc1084027f0a5f009fc144c027f0307009fc27e4027f0077009fc2bfc027f06e1009fc1864027f0309009fc1e7411f1) (ReplayFast.packedGroup 4 0x15185b2805460c56015182c9805460a96015184e280546083e015180948054611a601518343805460c5a01518335805460cc60151832d805460a26015181108054608420151853180546162601518191805460a5601518296805460a3e015180028054601ae015182c8805460f22015182748054609ce0151818c8054609ae01518127805460fa2015183cc805461006015185a9805460d6a015182db805460c66015182c68054610aa015183b580546112205c480a4c198c029302f100a4c20c4029307bf00a4c1dd40293063500a4c18cc0293057f00a4c08fc029306b500a4c1e54049100f185b2803c60b5a00f183a7803c60c5600f182c9803c60a9600f184e2803c6083e00f18094803c611a600f18343803c60c5a00f18335803c60cc600f1832d803c60cfe00f1826d803c60a1e00f184b1803c60c0e00f1817b803c60b2200f18002803c60f2200f1851c803c60a3e00f1806b803c605ce00f1842b803c60a2600f18274803c609ca00f1826e803c60a2200f18273803c601e2014982108052614c601498589805260292015185548054610060151811b8054602fa015183ce805460f4a01518127805460a7e0151847d805460c86015180a8805d60bd2017582b9805d6058601758169805d60e820175804f805d6041201758176805d6018201758422805d60eee0175840c81ad202a300f700a8c05f402a3073d00a8c0b8402a3079500a8c1fe402a3))
def a11 : List (Nat × Nat) := [(2,0x5d024c07401e), (39,0x7e036810007d03d01b00bc05b02780f003a00b), (97,0x1c0cd360fc072024c0fa07a03881b00ac05002780f006001d), (107,0x5d82a812601e), (120,0xfc067024c0f407102780f007401e), (137,0xe4067024c09c04c), (148,0xe6067024c07401e), (159,0xe060e4067027012604e), (164,0x6202d303f01c80ab04f824c0fa03d), (168,0x33812607b038813c07401e), (174,0x6702e812603a), (181,0x1c0c2000fd072033c126070), (185,0x74107f03c815c07f03901c40dc06b02f016c0a004f02480f805e00e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d00a4c0a9c029302ab00a4c19ac0293066f00a4c14f40293095300a4c1ecc029307a500a4c292c0293009f00a4c1eec029300c103bb404260b22010982728042609ce01098002804260f22010980788042601ae010985028042610b6010982d58042611e6010983ca804260f16010983fc8042609d2010983f880426049e0109818c8042601e6010980948042604f6010981148042605a6010984c680426139e010980758042606220109829c804260a260109852f804261282010983a7804260212014981fd8052611fa014981ff8052607f20149807d8052602620149835080526030e014984518052602c6069c8084c2d94021305910084c0014021300d70084c03c402130a050084c1e44021305ab0084c23cc021300f30084c216c021307950084c1e2c021307f90084c13a4021304e70084c1fc40213024f0084c0c64021301290084c03ac021305130084c297c021309410084c1d3c021304e50084c09ec021302290084c2a4402130b5d0084c0c54021302d30084c2634021309cf0084c14e402130a0b0084c0b9c021301490084c27f4021305d50084c153c02130a7f0084c2954021305950084c2bfc02130a3f0084c18b4021309450084c0a9c0213009f0084c19ac021306470084c14f4021301a90084c042402a307b50525405260326014982c880526000a0149806b8052601e201498502805260f22014982d58052611e6014980798052601ee014984ea805260a260149853180526162a0149832a8052610b6014983ca805260f16014983fc8052609d201498273805260fe201498127805260632014980948052601d60149852f805261282014983a78052609ca0149813d8052604520149816980526131a014984e7805260622014985058052605c20149826e8052609b6014980a48054602a2015580a180556029e015580c8805560262015584f6805560be2015581a680556064a015581a8805560d56015580be80556128a0155851f805560d420af480a8c2d9402a300f700a8c1d3c02a3051100a8c143c02a30a4900a8c2a1c02a30aa100a8c1a341441014982c880526000a0149806b8052601e201498502805260f22014982d58052611e6014980798052601ee0149842d805260f2a014983c5805260ff2014982748052609ce014983f880526049e0149818c80526025201498075805260a260149852f805261282014983a78052614c6014982728052604f6014981148052605a6014985058052605c201498288805260a1e014980ef8052603de01498098805261492014985438052615420149819c805260d1a022a8094c2d9402530a0b0094c0b84025305130094c14440253050f0094c16340253012900a4c10840293064300a4c298c0293012300a4c03dc029301b300a4c0774029301ef00a4c27ac0293068d00a4c25841441012982c6804a60fde01298505804a60fe2012982c4804a604260129853f804a60c5a01298335804a60cc60129832d804a60252014983298052616260149819d80526071a0149830f805260bbe014980d98052603ba014985738052603de0a488094c2d94025305890094c29fc0253062d0094c19ac025306630094c179402530a550094c165c02530a570094c16340253017b0094c0b9c025305130094c2784025309290094c1d0c025308eb0094c18cc025302370094c2aa4025301a70094c0294110100f385b2803ce09d200f38273803ce0f2200f383f8803ce049e00f3829c803ce063200f383fc803ce141600f383c5803ce0f2a00f38170803ce10ae00f38289803ce118a00f3857f803ce0b0200f38314803ce01e601298075804a602d60129858f804a60b1a01298210804a6080a01298207804a607fa012981a7804a60722012981c0804a6042601298475804a60bbe012983eb804a60c3e012984b8804a6075e012982b0804a6046e012980f7804a6157603c28079c144c01e70aff0079c160401e706290079c1e2c01e707950079c144401e7053f0079c09ec01e7003b0079c2acc01e703fd0079c0e4401e703810079c108401e705df0079c162402a900f185b2803c60b2200f18002803c60f2200f1842b803c60a2600f18274803c60a2200f1826d803c609ce00f18287803c60c5600f184b1803c6064600f18094803c60a3e00f18469803c60a5200f18295803c60c0e00f1817b803c6044200f18210803c6022600f18078803ce156600f382d4803ce0ef200f383e2803ce0fa200f3829f8093a01e30b650078c144c01e3062b0078c04a401e308d30078c088401e304210078c298c01e304db0078c143c01e309630078c181c01e305910078c001401e307910078c28e401e3051f0078c0c8c01e305bf0078c035c01e308570078c164c01e3054b0078c271401e3041f0078c1a1c01e3062d0078c19ac01e306630078c196c01e30b130078c054401e301750078c03c401e700eb0079c163401e707dd0079c052401e705b70079c18cc01e702eb0079c215401e7076b0079c158c01e705c50079c0b4c01e700f300cec01bc033b07950081401be16ca006f82c6801be0ca6006f8289801be09ba006f826d801be0d6a006f8448801be00de019d819a819420293058d00a4c1fbc0293017b00a4c198c0293065b00a4c18ac0293059300a4c16fc029300d700a4c0b9c0293059100a4c1e44029304e500a4c139c02930aa900a4c08dc0293014900cec1e74033b06b500cec0674036305c500d8c1fd4036305e900d8c15cc0363030300d8c0b4c036301d900d8c079c013d019d83ce8067601f6019d801080676028a019d83a5806760ab2019d80528027a029304e300a4c139c029302dd00a4c0804029302730392403c602a200f18315803c60b2600f182a5803c6138a00f1820f803c6025200f18469803c60d0e00f18316803c60cd600f18331803c60cb600f18289803c6044200f18210803c614c600f18589803c609b600f18287803c612c600f18002803c601ae00f182c8803c60b5a00f180a4803c202eb015100bac001402eb02f100bac1ff401e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf18078803ce140a00f3842d803ce0b5600f383f8803ce0f1600f383fc803ce049e00f38505803ce0a7200f38079804260c52010982c080426116e0109857f8042607f6010981c78042615b6010985158042604da05528079c2d9401e705910079c001401e700d70079c03c401e70a050079c1e4401e705ab0079c23cc01e700f30084c13a4021304e70084c1fc40213024f0084c14e4021303190084c1fe402130a0b0084c1e2c021307950084c0b840213085b0084c0b9c021305130084c1394021301290084c03ac0213098d0084c09ec021309cf0084c08a4021302d30084c2a4402130b5d0084c04240293042100a4c16240293054f00a4c29fc029305e500a4c165402930aff00a4c18b40293) (ReplayFast.packedGroup 2 0x6bc2d9401af0591006bc144c01af050f006bc13b401af051b006bc148401af0523006bc16bc01af0adb006bc281401af085b006bc0c5c01af02b3006bc0ac401af0315006bc0bf401af026d006bc1fe401af0911006bc23b401af07e901564001616ca000582c8800160a26000582748001609ce0005828780016000a00d783c88035e01ae))))
def a12 : List (Nat × Nat) := [(2,0x24c07401e), (55,0xb4c10007f027012604f01800b4022006), (107,0x72838012601e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11982738046604f6011983bd804660452011981698046611de011983ce804660fda0119808c8047e023e013782e180cea023302eb008cc029402330143008cc171c02330137008cc2c4c02330119035a405460c52015184b680546026606228094c1fb4025303110094c0d2c0253040b0094c0df4025300ff0094c1d4c0253011905ad4006e16ca001b85028006e01ae001b83148006e116e001b83038006e053e001b83ce8006e01e6001b803d8006e1416001b83f68006e147e001b81888006e05ee001b82898006e0b02001b857f8006e0642001b80028006e0b22001b816b8006e09ca001b82738006e003601298311804a6042601298210804a614c601298094805460b420151809980546138a0151820f80546007a01518343805460b1a01518316805460cd601518331805460cb601518589805460ca6015180a480546021201518264805460986015182658054603020151857c8054601fe015180f38054613c2015180eb805460406015183fa805460606022e80a4c2d940293048300a4c169c0c5d003d8289800f605ee003d8311800f60426003d8210800f614c6003d852f800f60f3a003d83d3800f60fda003d84ea800f6140a003d8002800f60b22003d8477800f604f6003d83bd800f604b2003d82bb800f61282003d83a9800f61486003d8316800f60cd6003d8331800f60cb6003d8589800f6023e003d8329800f60d6a003d805e800f600c6003d80a1800f613c2003d8116800f60232003d83bb800f601fe003d809b800f6007a08648099c18a4026703210099c144c026704870099c11fc0267055d0099c1a8402670a2d00e8404a616ca0129806b804a60c520129845b804a60c0e0129817b804a6003601298311804a6042601298210804a614be01298079804a600f601298505804a60f4e01298502804a6053e012983f6804a6064201298289804a603e2012980c8804a6025201338243804ce08fe01338538804ce0aba01338080804ce093601338350804ce0d4a01338516804ce02720133839a804ce03a20133807f804ce11de034a8094c2d94025301f10094c062c025301870094c144c025306290094c22dc025306070094c0bdc025306230094c084c025304210094c298c02530a050094c0a7c0253079d0094c01ec02530a0b0094c1e9c025307ed0094c28fc025309d50094c0c84025300050094c0b5c025309c50094c107c025306870094c18b40253066b0094c198c0253065b0094c2b34025304cb0094c047c0253058d0094c042402530a5102f74047e16ca011f85898047e0ca6011f84ea8047e0b22011f82898047e09ca011f82738047e0a1e011f85a58047e11de011f813d8047e0ef6011f835a8047e13c2011f81148047e045a011f807f8047e05a6072a800dc2d9400370a05000dc035c00370629000dc22dc00370607000dc0a7c0037079d000dc0bac003700f3000dc01ec00370a0b000dc1e9c003707ed000dc28fc003709d5000dc0c4400370513000dc160400370aff000dc0c2c00370321000dc0c8c003702d7000dc116c00370459000dc115c0037096d000dc1694003700c9000dc11b40037046f000dc11c400370181000dc061c0037018b000dc06440037059f000dc2f7400370137000dc0c0c00370a51000dc12740037058d000dc04cc00370701000dc23bc003706ed000dc0d440037001b0016401ee16ca007b8502801ee0c52007b845b801ee0c0e007b814f801ee0622007b817b801ee0b02007b8190801ee000a007b82c8801ee0a26007b8288801ee0a1e007b83fc801ee11da007b84bc801ee0b1a007b82ce801ee130e007b83f7801ee0f3a007b803d8047e09aa011f824d8047e0992011f83508047e0212011f822c8047e0b4a011f82378047e0d32011f80c08047e0842011f80f88047e0d16011f80e082d62021309c50084c144c021306a10084c1e740213058d0084c1fbc021309d50084c18a4021303210084c0b5c021306230084c11a4021301d10084c1184021305a10084c1bcc021301f10084c070416b1007b85b2801ee140a007b8314801ee116e007b8303801ee053e007b82c0801ee0b22007b83fc801ee12f2007b84c3801ee0f3a007b8476801ee0b1a007b83f7801ee0b3a007b82d5801ee0fd2007b8179801ee13aa007b817b801ee0a26007b857f801ee0616007b8190801ee0212007b84e2801ee083e007b808f801ee0c46007b8343801ee0426007b8316801ee0842007b8335801ee0cde007b8531801ee0cc6007b832d801ee1626007b8329801ee0252007b82d0801ee00f6014982618052608d20149837c805260906014982d3818ba00f7079d003dc164400f707f9003dc23b400f7058d003dc1fbc00f70979003dc167400f7085b003dc0b6400f70603003dc0b3c00f70311003dc139400f704e7003dc060400f700ff003dc278400f70203003dc07e400f7022f003dc197400f70303003dc01cc00f70767003dc276400f701e3003d404a616ca01298314804a6116e012984e2804a6083e01298343804a60c5a01298335804a60cc60129832d804a60b1a012984ea804a606420129816b804a60316012980f8804a6159a012984ec804a603b601298265804a6149a0129826b804a608d20129852a81be2023f079d008fc1634023f07ef008fc1674023f0311008fc0c84023f0323008fc0b5c023f0459008fc115c023f05a5008fc0324023f046f008fc0604023f018b008fc07c4023f059f008fc2764023f01db008fc047c025304d703804042616ca010982c6804260fde0109831480426116e010983038042605ee01098190804260a26010982438042608fe010984b68042614e2010982ae804260d4201098516804260c46010984ec8042603a2010980f88168201e70b650079c18a401e708b70079c181c01e705810079c0c8401e703230079c2a3c01e705130079c191401e703ff0079c0fe401e702a90079c1a8401e7055d034c400ae0622002b807f800ae0e92002b80c0800ae030e002a8078c144c01e3050f0078c0c540559) (ReplayFast.packedGroup 3 0x3d80f7800f60bde003d8350800f603a2003d834c800f60cf6003d8210800f60c5a003d8345800f61462003d850e800f60f660968800dc2d94003700d7000dc03cc0037007b000dc282c003707a7000dc281400370629000dc22dc00370607000dc0a7c00370a3f000dc0bdc00370513000dc160400370aff000dc0c8400370a8f000dc001400370591000dc0bac0037079d000dc006c007b030f001ec131c007b059d001ec03d4007b058d001ec0ad4007b08ef001ec09ec007b0259001ec04a4007b0631001ec1a5c007b0941001ec0544007b09c5001ec00f402330119008fc196c023f0663008fc19ac023f062d008fc19ec023f0149008fc1a8403a101198236804660b4a011982c88046609ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x663007ac196c01eb0633007ac2c4c01eb0653007ac1ad401eb09e1007ac03fc01eb088b007ac159c01eb091f007ac28bc01eb0147007ac01340bf9003d83d3800f60fda003d8289800f615fe003d8314800f60642003d8191800f60a22003d8287800f608b2003d822b800f612da003d82d2800f60192003d8236800f617ba003d8516800f602a6) (ReplayFast.packedGroup 0 0x7ac08e401eb07ed007ac275401eb0a43007ac18b401eb066b007ac287401eb))))
def a13 : List (Nat × Nat) := [(13,0x1c00cf049813805e01e), (21,0x12008003881b80d00610180044018008), (30,0xe6072038015e0ab04982380fe071030817809c04901f00c005c019), (61,0x39019e099049818409c01e), (120,0xfe07b839816c093), (121,0x1c80e0067824c0c004e), (122,0x3ac1c80e005782ac13809304801c40c205e02e015809c04801d80c0044020), (132,0x1fc0e404981c80e206e03301840ac04e026012007602f), (153,0xd360e404981900ae04e), (164,0x1a6c126073), (168,0x1c8093032015c09c04c)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d0094c181c025309850094c14a40253052b02d44047e0a22011f82878047e0036011f83158047e0a96011f83468047e000a011f80288047e1066011f82c68047e0382011f84fe8047e0fbe011f81778047e0622011f83f78047e14c2011f80f58047e03e2011f80598047e0232011f825f8047e111e011f842f8047e0f3a011f82e28047e10aa03be808cc0b9c0233001b008cc153402330323008cc274c02330a2d008cc107c02330513008cc169c023306a1008cc143c02330511008cc1c3c02330421008cc001402330857008cc1a640233070b008cc14c40233052b008cc022c023309b3051a4040616ca010182d3804060a2601018287804060a22010183878040608420101852f804060d4a0101800d8040613fa0101850680406000a010182c88040611f6010182c6804060fbe010183c58040609ca010182718040609ce0101839f80406063e010183e7804060fa201018502804060f8e010183e6804060f96010182f4804060c56010182d6804061566010184dc804060a7a01018323804060502010182a6804060b26010182a580406036a010184b9804060d1a010185218040614c20101849b804060c5a010180f48040603e6010180fa804060cd601018337804061496010180ca804060f6201018425804060f82010182a18040602c60a6c800dc1644003704e5000dc138c00370511000dc139c0037050f000dc006c0203078b0080c03d402030101008cc1f3c023307d1008cc2814023305e9008cc286c02330281008cc1c3c02330973008cc04fc0841010185b28040600360101807a804060b220101847d804060b1a01018069804060fde01018002804060fbe010183c580406060a0101831480406064201018191804060a2601018288804060a1e01018080804661436011981f78046607da01198089804660e1e011983508046605ee01198210804660c0e0119809f80466128a011984698046609e60119827a8046612a201198348804660d320119814180466050a011983a980466036a011980b680466098e011982648046606020119818180466038e011980fa8075202030b650080c006c020300f50080c1644020308fb0080c1634020300d30080c1fbc020303110080c1e2c020303050080c18a4020303210080c0c8c02030a8f0080c0014020302ef0080c144c020304e50080c139c0203085b0080c1604020308b70080c20fc020302790080c18440203060d0080c16ac020309790080c181c020302d30080c080c020302590080c15b4020306210080c0c04020307e90080c261c020309cf0080c1674020302f70080c0bf4020300f10080c040402330269008cc282c0233011f008cc0c4c023304d3008cc130402330491008cc03f4023306a1008cc054402330309008cc04a4023301190099c1a640267067b0099c19fc026704210099c18b4026705a50099c16240267066f0099c0604026705e50099c1ecc0267018d0099c1eac11c1012985b2804a60b1a012983ef804a60a2201298287804a6099201298265804a6018a01298579804a60c46012980f3804a60c5e012980ed804a60382068c808fc2d94023f0607008fc0bdc023f07ef008fc1f7c023f0513008fc047c025304cb0094c031402530af30094c188c025301cf0094c084c025307c30094c108402530941052f4047e0fde011f81888047e0a26011f808c8047e0bb6011f833f8047e0c62011f82d28047e08de011f834b8047e0302011f84a08047e03a607c28080c1fbc020303110080c1f7c020300c90080c0404023f0119008fc19ec023f067f008fc18b4023f05a5008fc11bc023f066f008fc0604023f01af05b4404660fde01198289804660426011980a4804660842011983508046614be0119834c8046612820119825f804660982011982d0804660ea6011980da8046603a601ca8080c1574020304c30080c132c020300c50080c2bcc02030a430080c06a40203062d0080c2da40cdd00c9828980326081200c9832380326082a00c9831880326034600c98352803260cfe00c9806481a5a01fb03170159403d60b2200f5847d803d60f1600f5828d803d60a4200f58291803d60b5e00f5856d803d6122200f58502803d610b600f5818b803d60fd200f5807880aca01a708570069c178401a707cd0069c01ec01a708c502d7401ee16ca007b82f0801ee0c52007b801e801ee0c0e007b817b801ee053e0112801ec0c8c007b0857001ec144c007b08d3001ec13cc007b04f7001ec245415fd001b85b28006e0c52001b81908006e0646001b82c88006e0a26001b82718006e0a22001b82738006e0a1e001b806b8006e0036003d82df800f61436003d81f4800f607de003d8196800f607da003d81c5800f60226003d81f5800f60e1e003d8350800f605ee003d822a800f60842003d8303800f614be003d809f800f611a6003d8279800f609f2003d827a800f609ee003d83ca800f615fe003d834c800f615d2003d80dc800f60aba003d8263800f60986003d8505800f605a6003d8346800f6145e003d83d3800f601a6003d8086800f6128e003d8168800f6007a007b847c801ee0bc2007b83e8801ee0f8a007b84d0825ca007b0311001ec03f4007b07ed001ec239c007b0171001ec0e9c007b0845001ec1714007b090d001ec1d0c007b018700c04006e16ca001b806b8006e0c52001b81918006e000a001b82c88006e0b36001b842b8006e0a26001b82728006e09ba001b82738006e140a001b82c08006e116e001b857f8006e0c0e001b817b8006e053e001b80798006e00f6001b851f8006e1416001b800d800f6130e003d8584800f610aa003d84bc800f60fce003d8102800f6131a003d83ca800f6048a003d8114800f60b1a003d829a800f60472003d8181800f604aa003d8535800f604a6003d8180800f6007a00f583b5803d60e86033e801ec1e9c007b07ed001ec144c007b0aff001ec00f401eb0623007ac084c01eb0421007ac298c01eb00f50080c040402330133008cc04f40233034b008cc06441379) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa0d0099c2c54026705130099c169c026706a10099c1e2c026703050099c0b5c026704e30099c1374026704db0099c139c026707e10099c1f9c026707e90099c25cc02670a350099c0dcc026706b70099c0c9c0267037d0099c1e7402670a5b02a84047e0036011f84fe8047e0b1a011f80028047e0a22011f82878047e0c56011f82a58047e0d1a011f80e08047e0fbe011f85308047e03e2011f80f58047e0a9a011f84e98047e145a011f820f8047e0a26011f82d38047e0d42011f83878047e0842011f81778047e0b22011f84198047e00a2011f808f804ce0fce01338059804ce146a013383ce804ce01160133844781c2a02530b650094c18ac025303230094c215c025305130094c2acc0253) (ReplayFast.packedGroup 2 0x99c064c026705910099c23ec0267050f0099c14440267070f0099c1084026701010099c04a40267011f0099c006c026709fd0099c1634026700050099c18ac0267054b0099c1a34026701c10099c1f7c02670a610099c079c0267017b0099c274c02670a2d0099c107c0267))))
def a14 : List (Nat × Nat) := [(13,0x24c09c01e), (30,0x38e1000788390192093), (61,0x100072024c0e004e), (100,0x6ed07c03981c80c8063824c0f0047), (105,0x70824c0e004e), (122,0x72838412601e), (126,0x2000f907b03d01d00b8), (128,0xd8a101072038412601e), (140,0x362871c1c80be049819005601e), (143,0x36283f81c80ce04981c403c01d), (148,0xe061000720338126070), (153,0x36283901c20dc06702fc12601e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16383198058e03fe02408060c2d940183001b0060c1644018308fb0060c16340183011f0060c05ec018307ef0060c040401830a7f0060c18b40183066b0060c198c0183065b0060c2954018305970060c0014018307df0060c1e2c018302ef0060c215c018305130060c1394018304e70060c28140183085b0060c20fc018308b90060c09e4018306110060c1834018305ab0060c25e4018302d30060c15b4018307e90060c1654018309cf0060c0bf40183097f0060c0554018304210060c297c01830a630060c251401830b130060c194c018309e10060c03ec018301630060c181c018302670060c13f4018302650060c13ec01830a0b0060c191c018307b30060c1d1c018301950060c057c018309430060c1974018302330060c2504018302e30060c2544018306190060c1794018300c104704058e16ca016385028058e0036016382898058e11720163853f8058e0c5a016383358058e0cc60163832d8058e0b220163847d8058e0b2e0163852a8058e0f16016384bc8058e09ca016382738058e107e016381698058e0b2a016382d58058e0fd2016384bf8058e02aa016382108058e14c6016385898058e0ca6016384f08058e0fc20163813c8058e000a016382c68058e0fbe0163842b8058e04b2016382858058e0a12016382f28058e1066016385908058e05d2016381208058e117a016381738058e013e016380608058e014a016383bb8058e0f6601aa80aac001402ab058d00aac1f7c02ab02d700aac295c02ab014700aac079c02ab05c702a84051e000a014782c68051e0fbe0147800d8051e0a22014782878051e0b460147855f81a2a023f0b65008fc0404023f0a7f008fc18b4023f066b008fc198c023f065b008fc2954023f0597008fc0014023f0591008fc23ec023f058d008fc1f7c023f078b008fc0c14023f001b008fc0b5c023f0513008fc1374023f04db008fc047c028f03f300a3c103c028f0ab300a3c1a9c028f039100a3c18bc028f042100a3c2c4c028f065300a3c296c028f013d00a3c2814028f08b900a3c09e4028f061100a3c16ac028f097900a3c0d3c028f056d00a3c1fa4028f059500a3c05a4028f061f00a3c25fc028f017f00a3c1544028f00a500a3c079c028f014700aac181c02ab025900aac179402ab01a100aac1d2c0355014781c88051e0b1a014782878051e09d6014781328051e0c76014782088051e12be014783ed8168a027b062b009ec0884027b054b03894047e0f9a011f808f804f60c56013d8094804f6007a013d821080882023f0b65008fc1f34023f078b008fc215c023f0513008fc09e4023f0611008fc1834023f08f5008fc2d14023f056d008fc1424023f04fb03034040616ca010182c8804060f160101842b804060a2601018272804060a2201018273804060a1e01018387804060842010180808047e023e013d841f804f604f2013d8308804f60c1a013d8548804f60ada013d809e8051e15660147847a8051e15f6014782848051e09f60606809ec1644027b078b009ec047c027b05ab009ec1fa4027b0979009ec0404027b001b009ec144c027b08b9009ec27f4027b0005009ec23ec027b058d009ec1f7c027b0511009ec143c027b0311009ec1fbc027b017b009ec273c027b013d00a3c17c4028f03d100a3c07c4028f05a300a3c24d40d19013d85b2804f60202013d800d804f60a26013d808f804f61172013d82c8804f60f16013d84bc804f6139e013d847d804f60b1a013d80bd804f60fde013d8188804f60b56013d83f4804f60c22013d813c804f60ada013d8272804f609ce013d841f804f605a6013d8306804f60b4e013d8287804f60a22013d8387804f60842013d852f804f60d4a013d8350804f613fa013d8506804f6000a013d83ef804f6027a014780df8051e0382014780da8051e0e16014783468051e1282014780cc8051e04de014780eb8051e0c0e014780f38051e03e2014781328051e0266014783238051e01f608b4809ec2d94027b0101009ec006c027b0513009ec047c027b08b9009ec1644027b078b009ec25e4027b09cf009ec23ec027b058d009ec05ec027b07ef009ec0c44027b05ab009ec1fa4027b0611009ec09e4027b056d009ec1394027b04e7009ec20fc027b02d3009ec169c027b050f009ec1444027b070f009ec1084027b0a5f009ec1a94027b09d3009ec28b4027b041f009ec1a84027b09fd009ec2834027b0005009ec1f7c027b0a61009ec079c027b01ed009ec07c4027b0133009ec03ec027b05f9009ec217c027b013d00a3c2394028f088100a3c1314028f008b0385404f602ae013d80bd804f60622013d8332804f60cd2013d8335804f60cb6013d8316804f61626013d8557804f60e16013d8444804f611be0686809bc2394026f0881009bc01dc026f008b0385404ce05ae01338192804ce0682013382a880d0a023f0b65008fc0404023f09d3008fc28b4023f041f008fc144c023f05a7008fc1a84023f050f008fc1444023f070f008fc1084023f001b008fc27f4023f0a0d008fc0014023f0591008fc23ec023f058d008fc1f7c023f0305008fc1374023f04db008fc18ac023f0593008fc152c023f068d008fc0704023f0129008fc05ec023f0a61008fc07c4023f01f5008fc047c0267013d0099c2364026706070099c1a1c0267062d0099c19ac026706630099c196c02670b130099c194c026706b50099c296c026702710099c04cc026d013d83f7804f6097e013d8260804f6111e013d81be804f61042013d84a8804f6039605ac809bc2d94026f01ed009bc1444026f050f009bc006c026f062b009bc152c026f068d009bc164c026f054d009bc274c026f0a2d009bc107c026f0513009bc169c026f06a1009bc1c3c026f0421009bc27f4026f059b009bc2364026f0699009bc1c2c026f0119009bc181c026f0687009bc147c026f00d5009bc0bdc026f062d009bc039c026f06e7009bc19ac026f02f9009bc03ec026f030d009bc059c026f0663009bc1714026f0253009bc07fc0c65) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1d8060800760c56001d82a5800760b26001d82a6800760b22001d847d800760b1a001d808f8007602f6001d83f7800760202001d852a800760b2e001d8002800760fbe001d83c580076060a001d82898007609ca001d826e800760a22001d826d8007609ce001d82878007614b6001d84908007601ba001d842a800760fce001d82e2800760bd2001d807d800760606001d806c8007602c6001d8350800760e16001d8210800760426001d8345800760c46001d80e080076019a001c80b1c18ac02c7059300b1c17dc02c7014900b1c07b402c7062300b1c034401cd00d980bd803660fbe00d980df8036601b2016385308058e03da00e6806ec29fc01bb062d006ec001401bb07df006ec006c01bb02ef006ec165401bb079d00854023e16ca008f800d8023e0182008f83158023e0a96008f82a68023e0642008f82c88023e11f6008f82c68023e023e008f80bd8023e0fde008f80808023e14fe008f83168023e0cd6008f83318023e0cb6008f852a8023e0b2e008f80028023e0fbe008f83c58023e060a008f81778023e10ae008f82898023e09ca008f826e8023e09b6008f82738023e03ce008f82fb8023e157e008f80a38023e0d42008f85738023e0842008f83858023e1626008f846c8023e0616008f80df8023e0ca6008f83038023e14c2008f852d8023e1242008f81818023e01ba008f80478058e0bd2016381178058e0dca016383f08058e0fce016381868058e02ce016381048058e1602) (ReplayFast.packedGroup 0 0x1d85b2800760036))))
def a15 : List (Nat × Nat) := [(14,0xafc12e072038412601e), (71,0x25e0e4070824c06e01e), (96,0xe4070833c12601e), (108,0x3f819c07f03881ac0bc05002780ec01c00b), (128,0x6c5072038412601e), (143,0xe4070824c0e001e), (153,0x25c0b6057024c120072037019007c03b018008802000e), (155,0x3a11c0c25c0fe07201fc0f407103701900bc03b01b80c005e00e), (158,0x1d00ddc0e4067024c0c804f), (163,0x37705f81fc09304001b806e01e), (170,0x6ee07f02b8126080037019006e030017807801c004), (177,0x67024c10007f03981b80bc05002780f801c00b)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b807b8026e146e009b80d98026e1416009b82d58026e12f2009b810d8026e0fc2009b83f48026e0b2a009b817e8026e1376009b84bf8026e0f3a009b80a08026e1026009b85278026e02aa009b82518026e01360a9e8063c2d94018f05890063c29fc018f062d0063c19ac018f06630063c196c018f00050063c143c018f05110063c1a2c018f01c10063c144c018f0a570063c1a84018f0a550063c084c018f06890063c006c018f001d0063c0374018f00d90063c07c4018f01ed0063c07ac018f00c10063c02c4018f017b0063c1fbc018f07df0063c0c44018f04dd0063c136c018f038d0063c1914018f095f0063c2c4c018f06230063c194c018f05a50063c296c018f00c7006ac1c2c01ab0889006ac1e7401ab0743006ac0ef401ab085504f04031e0b4a00c781888031e003600c780028031e05de00c7826e8031e09b600c7806a8031e01d200c7853c8031e018e010180c080406030a01018328804061042010182678040600b200b2806ec144401bb050f006ec049c01bb0123006ec04b401bb0643034540366003600d980bd803660fde00d9800e80366000a00d98288803660a1e00d9855f8036601b200dd809180376025a00dd832181a2a01b30b65006cc144c01b30005006cc1f7c01b307ef006cc006c01b305f7006cc1a8401b3017b006cc2afc01b30591006cc02c401b3085b006cc0c7401b30511006cc143c01b301d7006cc076401b30315006cc06fc01b300dd006cc03640203068d0080c1a2c02030a550080c25fc020304210080c066c0e1500d982c880366016200d9842d80366063a00d983f780366000a00d983ef80366003600d980bd8036603ae00d9818a8036601ba00d980ec80366037e00d98289803660bee00d9835080366003a00d982d180366092a00d980cc80366079e00d9806c825fa01bb04e9006ec139401bb07e902b840366003600d9807b80366016200d983f780366000a00d983ef80366063a00d9800e803660a2200d98287803660e1e00d9850680366084200d984f3803660e1600d9809c80366133603d08060c2d940183001b0060c05ec018307ef0060c0014018307df0060c0c740183001d0060c144c018305110060c143c018304650060c0cd40183032f0060c165c018306a10060c048c0183070f0060c1084018300c1006cc2afc01b301d7006cc076401b3068d006cc066401b301bf03854030616ca00c1800d80306003a00c1819780306024600c1807b803060b2e00c182c880306016200c1842d803060fde00c182728030609c600c182888030609ce00c182878030603ce00c180f780306018200d9834680366149200d98505803660ff200d9810d803660b5600d9817e803660fc200d982b080366028200d9840c80366060200d984b980c9a01830b650060c116c018304630060c117c018309830060c18b40183066b0060c143c018305110060c165c0183070f0060c10840183001b0060c00740183032f0060c048c018305130060c0cd4018306a10060c15e4018304650060c02c40183017b0060c0c74018300050060c1644018301b30060c0704018305ab0060c25e4018307e90060c19940183066f0060c1e74026d00b185b2802c6003600b180bd802c60fde00b1818e802c6003a00b18002802c60a2600b18288802c60a1e00b18315802c60a9a00b182a5802c60d1200b18047802c601ee00b18091802c6016200c18232803060af200c1819a803060b2e00c182ee803060d4200c1838780306126a00c182108030603da00c183858030601aa00e68058c006c0163001d0058c143c0163062b0058c152c016306890058c023c016301230058c03dc016305930058c1534016305bf0058c05ec016307ef0058c0014016307df0058c1374016305110058c136c016300b10060c1944018306530060c030401b301eb006cc07bc01b30ac1006cc034401b3018f006cc2c4c01b3068d006cc196c01b30a7f006cc198c01b3062d03354034616ca00d1800d80346000a00d182288034608a600d185068034615ce00d1831780346154600d1831180346102609308060c0014018307df0060c0c740183001b0060c0b5c018305f70060c2afc018301d90060c2b9c018309750060c06fc0df900b185b2802c6003600b1800e802c60a1e00b18315802c60a9600b18344802c6011e00b18091802c601ee00b182a6802c602f600b183f7802c6000a00b183ef802c6063a00b18289802c60a2200b18058803060d4200c1806080346157e00d180ec803460d1600d1834680346037e00d182108034614aa070a8060c10b40183001b0060c143c0183062b0060c152c018306890060c023c018301230060c03dc0183017b0060c1644018301ed0060c030401a309370068c034401b30795006cc039c01b302d300dc403060fde00c1800d803060a1e00c18315803060a9600c1834480306011e00c1807b8030602f600c180f880306139200c180918030603de00c1856080306016200c18216803060b2600c182a680306063a00c180028030605ae00c1837b803060dfe00c180d98030601b200c18169806e2016b0449005ac110401cd00b18002802c60fbe00b1800d802c605de00b1826b802c609b200b182fb802c602c600b180f5802c6088600b18220802c2011f05130047c1914011f03ff0047c1a8402c9001d85b2800760036001d8002800760b22001d8289800760a22001d828780076060a001d847d800760b1a001d83ef800760202001d853f800760b2e001d852a800760c5a001d8335800760cc6001d832d80076023e001d83f78007602f6001d8060800760c56001d82df800760a9a001d82a580076016a001d800e8023e03ce008f8047803760bee00dd855f803760cde00dd8350803760d1600dd83f480376084200dd851c81a62016b0005005ac1634016b07df005ac006c016b02ef005ac194c016b0b13005ac10b4016b0451005ac114c016b04bb005ac2b9c016b0599005ac049c016b01c1005ac24d4016b01eb005ac02d401bb0833006ec1d4c0195) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd5831680356162600d584c1803560ca600d5823980356125200d5809c8035612de03408063c064c018f015b0063c0b4c018f0b150063c1954018f00f70063c2b04018f09d50063c215c018f02d70063c1374018f04db0063c22cc018f00250063c0084018f06530063c1aac018f06f10063c083c018f0b130063c2f74018f01610063c1984018f01f905054026e16ca009b800d8026e003a009b806e8026e01b2009b80f78026e03ce009b80608026e0b22009b80588026e10b6009b80bd8026e0fde009b80028026e0fbe009b818e8026e09ca009b82718026e0a22009b82878026e0b12009b81098026e0d16009b853f8026e14aa009b83168026e0cd6009b83318026e0cb6009b80638026e13aa) (ReplayFast.packedGroup 2 0x4060622010180bd804060fde010180c1804060302010184e480406155e010184c1804061112070a8074c205c01d3079d0074c1dac01d307430074c157c01d3011104e34035602ae00d585b28035605a600d5807b80356158200d5842b80356018e00d58332803560cd200d58335803560cb6))))
def a16 : List (Nat × Nat) := [(14,0x72038412601e), (71,0x6ed0700338126060), (77,0x1bb81c809303f81c40ac01e), (88,0x1c80ce04981fc0e201e), (90,0xa703380dc05e028013c03600b), (96,0x1c809303f81c403c005), (99,0xb0034014009304001c40d2064030817809e04c017808801e004), (104,0x58027409303881840ac05402400f804601e), (106,0x5801c80e0068033c15c0a004982000e206903201840bc04f026008801e004), (108,0x2fc0e404981fc0e201e), (110,0xe004981fc0be04f), (116,0x2c00ae04982000e206102f016c0a0031), (128,0x7423819a70ce61700a7039012607f03881780a8050027813006000e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79804d801e60b1a00798058801e60fda0079800d801e601ee007982c8801e60ef600798272801e609ce0079842d801e6131a00798477801e604f600798476801e6136e007984e7801e60452007983f8801e60f2a007983fc801e605a60079851f801e601460079803c802ce091e00b38246802ce077600b381a3802ce06f200b3809a802ce027200b380be827ba014705910051c1394014704e70051c1dec0147027b0051c08a4014702d30051c23bc0147098d0051c006c014704510051c113c014703870051c0cec014700a30059c029402610079800e801e60b220079804d801e60b1a007983bd801e60162007984c6801e611de00798476801e60fe2007983ca801e60ff200798272801e609ce0079813d801e6045200798169801e6147e0079806a801e6141600798502801e60a2600798583801e60ba60079818c801e6139e007984db801e60fda0079800d801e601ee00798287801e612be0079805d801e600f200b380bb802ce0baa00b380be802ce02f200b381df802ce078a00b384f6802ce0dfe00b380a182f7200f300b1003cc006c00f300f7003cc1fb400f308ef003cc23b400f30591003cc1dec00f309b7003cc263400f309cf003cc139400f304e7003cc09ec00f30229003cc0b4c00f300bb003cc1fc400f30795003cc1fe400f300d5003cc216c00f300fb003cc02cc00f100bb85b2802ee0b2200bb83ca802ee003600bb8288802ee0a1e00bb8218802ee0b2e00bb82b7802ee064e00bb8070802ee13fa0566803cc064c00f3001b003cc02c400f30591003cc216c00f3077b003cc263400f308ef003cc26dc00f308ed003cc1fc400f30795003cc1fe400f304e5003cc139c00f3027b003cc08a400f302d3003cc035400f300fb003cc2c5400f30655003cc282c00f309cf003cc1fb400f300f7003cc275400f30311003cc001400f302d7003cc137400f304db003cc194400f306eb003cc1aac00f3011f003cc1adc00f30131003cc12bc00f304b5003cc20cc00f300bd003cc029400f30187003cc1bc400f30777003cc186400f30181003cc058400f307b3003cc0b8c00f100b382c8802ce10b600b38502802ce003600b38002802ce05de00b3806c802ce011200b38052802ce017600b380d3802ce067200b38419802ce009a00b2808fc064c023f0b15008fc1954023f07ed008fc03dc023f09d5008fc0b5c023f04dd008fc136c023f0651008fc1bd4023f06ab008fc1adc023f011d008fc27bc023f0111009d403ee0fda00fb807b803ee0a2200fb8287803ee0b2a00fb81b8803ee068200fb84fe803ee0d1a00fb8088803ee13de013a806cc0224013d00d5850580356139e00d584db803560b2200d5842d80356140a00d583f680356003600d5807b80356062200d580028035605ae00d582748035609ca00d5824380356149200d580a180356029e00d580c880356034e00d584f6803560be200d5819280356067600d580be803560aa200d5830c80356026600d581718092a018f05110063c143c018f06890063c12140c8100b182c8802c60ef600b18060802c6131a00b18058823b201830b650060c0fc40183050f0060c023c150500b182c8802c60ff200b18505802c6071a00b18321802c60b1200b1853f802c60c5a00b18335802c60cc600b1832d802c6162600b18329802c609ba00b1826d802c614b600b18170802c60fea00b183ca802c606f600b1800d802c613c200b1807d802c601d200b18052802c60e8600b1839e802c607f200b18287802c60a2200b182b2802c607fe00b18002802c605ae00b18274802c609ca00b181de802c602fa00b183d1802c60aa200b1830c802c6079e00b181718092a0137001d004dc006c01370005004dc1644013704dd004dc136c013707df004dc05ec013700b1004dc0304013700d9004dc077c013701e7004dc026c018f04870063c031c01ab038d006ac190c01ab0589006ac29fc01ab062d006ac19ac01ab0663006ac196c01ab0b13006ac194c01ab0a5b006ac0354023f02e1008fc1e54023f07f9008fc1fd4023f037b008fc282c023f09e1008fc03ec01d309e10074c1d0c01d3090d0074c08b401d3000100164035609ba00d5826d80356071a00d58321803560b1200d5853f803560c5a00d58335803560cc600d5832d80356162600d583298035614b600d581fc80356000a00d582c88035605ae00d5843f803560b5600d584bc803560f3a00d582a8803560fd203ce8063c2d94018f009b0063c121c018f001b0063c0074018f00dd0063c0364018f01f10063c07bc018f01e70063c0304018f05910063c02c4018f085b0063c05ec018f07ef0063c0014018f07df0063c0c44018f02d70063c1394018f04e30063c139c018f00f70063c2924018f09c90063c282c018f07f90063c087c018f021b0063c16ac018f09790063c160c018f04fd0063c0bf4018f07e10063c1fa4018f06070063c04e4018f01410063c0bdc018f08170063c2064018f07490063c0c04018f01810063c272c018f09730063c0dc4018f036d0063c031c0aa1009b85b28026e0036009b800e8026e01ba009b806c8026e03de009b82c88026e0162009b842d8026e0fde009b82898026e09ca009b82718026e0a22009b82738026e0a1e009b804d80356084200d583218035614c600d5807b8035612be00d5806a803a60d1a00e98510803a6141600e983fc803a6043600e982d5803a605fa00e983f0803a6027200e980a0803a6103200e98180803a612e605e4806ac007401ab009b006ac190c01ab001b006ac037401ab00d9006ac07bc01ab07ef006ac03dc01ab0ac1006ac07c401ab017b006ac272401ab050f006ac02c401ab0513006ac108401ab0a63006ac257c01ab09c5006ac107c01ab01ed006ac079c01ab00c1006ac001401ab07df006ac0c7401ab0311006ac164401ab02d7006ac122c01ab01b3006ac1a8401ab05ab006ac25e401ab0583006ac1fa401ab00e9006ac060401ab00d5008fc0404023f062d008fc19ac023f066f008fc15440cc9) (ReplayFast.packedGroup 4 0xa585b280296003600a580be8029609ca00a58273802960b2200a5804d802960b1a00a583bd80296003a00a580588029600f200a58051802960fea00a582f480296060600a58315802960a9600a582c9802960a9a00a5819080296064600a583f68029601ee00a584ea80296062200a58002802960a2200a5828780296014a00bb8422802ee016600bb8076802ee029e00bb80c5802ee01ce00bb82b0802ee027600bb80c1802ee08ee00bb8549802ee093e068c8059c2d94016702d70059c144c01670a7d0059c0364016703290059c0ec4016703ab058e4029616ca00a5800d8029602fa00a5803c802960c5600a582a5802960b2600a5800e80296013600a582c680296016200a5807b802960b2200a583bd80296062200a58288802960a1e00a5852180296126e00a58316802960c4600a58335802960c5e00a58331802960d1a00a5832d80296162600a5835a80296022200a5844e80296113600a580a780296097e00a5808c8027a0147001b0051c18ac0147054b0051c164c014707ed0051c03dc014709d50051c0014014705910051c0b5c014704dd0051c136c014705c50051c0824014709cf0051c1d24014701b90051c02ec0147073d0051c1fc4014707950051c1fe401470a430051c24dc014701590051c18b4014701170051c0294014701870051c19ac014709d30051c26f4014706650051c1bc40147017d006c401e6003a))
def a17 : List (Nat × Nat) := [(60,0xe4067824c0e201e), (77,0xe404981fc0e201e), (81,0x38019c0ae04982400e206101f008803c00e), (82,0x7202b812607102a00f806002f011008003c00e), (88,0x1fe0e004981c40c001e), (89,0x25c0e406382b815809303701980a804802380f8076030017808801c006), (96,0x700338126060), (99,0xdd8093), (108,0x12e05701b807c03b01800bc01c00b), (116,0xafc11004982400e2050010007403200e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0d0003c0e34000f06310003c1c64000f0a7f0003c1d24000f06a50003c18b4000f066b0003c198c000f0007000ac2b9c002b054b000ac18ac002b0a05000ac276c002b08f5000ac2c7c002b09ab000ac2c34002b0ab9000ac0c34002b0049000ac1974002b0991000ac0e14002b075d000ac191c002b0095000ac053416a1000785b28001e141a0007853f8001e0c5a000783358001e0cc60007800e8001e071a000783a48001e0a26000785318001e0842000780638001e0962000783188001e096e0007825d8001e0e32000780018001e0722000782278001e089a0007800d8001e032e0007842b8001e002a0007817a8001e0442000785028001e163e000784d58001e168a0007855c8001e12820007832e8001e0612000781c28001e1542000783ae8001e000e005180a5801f2002b0b65000ac2834002b0a7f000ac18b4002b066b000ac0074002b038d000ac006c002b0513000ac298c002b0421000ac177c002b042b000ac109c002b04b7000ac10b4002b04bb000ac1664002b062f000ac1d24002b00c7000ac12c4002b0631000ac1c64002b0003000ac0e44002b044f000ac1144002b0197000ac0b54002b0591000ac138c002b04dd000ac1444002b04e7000ac188c002b067f000ac0bdc002b010d000ac005400a307950028c251c00a302d10028c25dc00a308990028c1e6c00a306650028c25cc00a309790028c268400a3062b0028c1f140079001585b280056071a001585068005608560015821380056096e00158216800560976001582cc800560c5e0015831180056021a0015800d80056019a0015817b8005614fe00158316800560cd600158331800560cb6001582898005614c600158210800560bbe0015825e800560d4a001583a480056032e0015816a80056000a001582888005606da001580a28005604ea0015802880056150a001584788005612120015848180056121e00158186800561282001581c2800560632001583ff80b0200070b650001c00740007001b0001c1644000704e50001c139c0007009b0001c16340007077b0001c02c4000709d50001c03dc000700790001c18ac0007054d0001c164c0007054b0001c022c000708550001c1714000707490001c028c000700a50001c17a4000703030001c000c002b00b7000ac10b4002b0427000ac12ec002b0a0d000ac2b9c002b036d000ac1664002b0111000ac18bc002b0b75000ac00540c45000385b28000e10aa000382e28000e0e92000383a18000e0036000383158000e0a96000382c98000e0646000383f68000e01ee0003842b8000e0a22000380688000e0bf6000385ba8000e0286000381688000e005a000380fd8000e0492000384a38000e059e00038001803560e7600d5827580356041a00d584c280356046200d58294808ca01a30b650068c0b7401a304e30068c137401a305110068c139c01a3050f0068c0c0401a3048f0068c25cc01a307250068c1e6c01a308010068c25dc01a305ad0068c13ac01a3010f0068c19fc01a3068d0317402de16ca00b783a4802de01ee00b784ea802de0a2200b78287802de148600b7849b802de0c5a00b78311802de0cd600b78331802de0cb600b780a2802de162600b785ba802de0d6a00b78247802de022200b78346818ba014b00a30052c0074014b009b0052c1634014b00b10052c01e4014b008b0052c2154014b05c50052c1d24014b001b0052c18ac014b054b0052c164c014b00f70052c2754014b05910052c1e54014b07f90052c290c014b0a3f0052c18b4014b066b0052c198c014b065b0052c0514014b090d0052c02dc014b01430052c029401a309fd0068c047401a305e50068c2b9c01a300e1009a402960b2200a583ca8029613aa00a58521802960c5a00a58335802960cc600a5832d80296028a00a583a4802960fda00a5800d8029601ee00a585ba80296137e00a5806880296162600a5807081ad2014700790051c022c014708550051c1714014702eb0051c006c0147062b0051c152c014705930051c0c8c0147001d0051c026c0147058d0051c02c4014707ed0051c03dc014705910051c1dec014708570051c144c014702d30051c15e40147056b0051c24a4014701b90051c158c014706530051c1e5401470aff0051c290c0147029d0051c18b4014702450051c19ac014702390051c2874014706630051c196c014706570051c2c4c014706b70051c2b9c01470a650051c04440147014d048f4022e00f2008b83158022e003a008b800d8022e0b22008b80598022e011600a381698028e004200a380dc8028e0fea05c48045c00140117001b0045c01e40117062b0045c02cc011707a30045c1e740117017d0045c152c0117001d0045c026c0117058d0045c02c4011707ed0045c03dc0117008b0051c2b9c014705c70051c04740175008b80028022e0036008b803c8022e0c56008b80598022e0f46008b83ce8022e02fa008b82a58022e0a9a008b800e8022e0136008b82c68022e0162008b83f68022e01ee008b82c88022e0ef6008b82898022e09ca008b82888022e09ce008b82878022e014a008b80518022e0902008b82418022e08c2008b83fa8022e0d16008b83508022e0bd2008b82108022e0606008b83858022e0176008b80458027a0167054b0059c27140167041f0059c144c016705110059c143c016705950059c0f140167070f0059c1a8401670a3502104029609ca00a58273802960b2200a5804d802960b1a00a583bd80296003a00a580588029600f200a58051802960fea00a582f480296060600a5800d802960c5600a582a5802960b2600a582a680296064200a58191802960fda00a5807b8029613aa00a580028029605ae00a580be80296014a00b3840c802ce017600b3806c802ce016600d5842280356126e00d581938035606fa06f0805dc18ac01770593005dc153401770311005dc144c017700ed005dc062c017700e7005dc168401770183005dc133401770477005dc188c01770213005dc052401770421005dc1a840e15) (ReplayFast.packedGroup 4 0xb85b28002e0a26000b80018002e10ae000b800d8002e0a96000b83158002e140a000b800a8002e1572000b85598002e0842000b826e8002e09b6000b80038002e0e92000b84ef8002e0b2e000b84ea8002e14fe000b83168002e0cd6000b83318002e0cb6000b85898002e0ca6000b83288002e08fe000b83178002e14e2000b800e8002e032e000b816a8002e000a000b80288002e0702000b84198002e0016004d80268016e005e005b80318016e0286005b802d801be01c2006f84cb801be11da006f809c801be0fae058c8028c2d9400a308570028c144c00a30a050028c2ae400a3001b0028c007400a301970028c0b5400a305910028c1e5400a300990028c1e6c00a3002f0028c0b440491001585b28005609ba0015826d80056003600158003800560006001583a48005613be001582cb8005613aa0015853f800560c5a00158335800560cc60015832d80056162600158329800560ca2001582a5800560c560015850280056003a001580cb8005605aa00158002800560b220015831980056010a001583b780056001a001583b880056005e0015803180056012e0015804980056061a0015847a800560132001581c08005600de001580268005611da00158070817f2000f0b650003c006c000f001d0003c065c000f00030003c0014000f00c70003c215c000f05130003c1144000f044d0003c12c4000f04b70003c12ec000f04bd0003c0e44000f))
def a18 : List (Nat × Nat) := [(1,0x72024c0e201e), (3,0x1c8093011807802200e), (5,0x72024c0c2057018007802200e), (10,0x7202b012606102b807802200e), (89,0x38e0e4057024c09e02e), (91,0x27012607103081780ac04f024008802200e), (93,0x97839019c09304001c40dc05e028013c06000e), (104,0xce050027412609003081740ac048)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b8022800b2001b00070006c0084001b02f10006c153c001b09d30006c28b4001b041f0006c143c001b05110006c1c3c001b04210006c297c001b05af0006c2964001b0ad50006c1d0c001b02d50006c000c001b0adb0006c2b84001b0a0b0006c1ea4001b04dd0006c0e3c001b08ad0006c194c001b04db0006c0c14001b0a5b0006c0cc4001b06510006c006c001b00250006c0dfc001b079b0006c0074001b03ad0006c025c001b000d00174009605aa00258001800960f520025816e8009601d20025811680096006a0025803180182004305250010c148c004304e90010c138c0043024701e44007605e2001d8287800760a22001d82a7800760e1e001d82108007614be001d82d78007614b2001d83a1800760f32001d84a8800760f36001d81ef80076081a001d81d68007602de001d804280076001a0092800dc000c00370053000dc011c003703df000dc1e6406fd000782a78001e13a6000785168001e083e000782878001e0a22000783878001e08420007852f8001e0b5e0007852c8001e15aa000780018001e15b6000785708001e1416000783d48001e09ba000781c78001e115a000783298001e09b6000781828001e14b60007816f8001e1052000784138001e073a000781e98001e10de000783d78001e0072000780358001e14ee000783888001e00d20007825381a32000b00030002c2b6c000b0ae10002c282c000b07a90002c1374000b038f0002c153c000b09d30002c28b4000b041f0002c22b4000b06530002c136c000b03050002c296c000b07cb0002c143c000b05110002c1c3c000b04210002c297c000b05af0002c2964000b05490002c18b4000b066b0002c0cc4000b04e30002c1cf4000b07f10002c1e34000b07890002c154c000b0add0002c0dfc000b034d0002c0bf4000b07b70002c00d4000b08ff0002c2b54000b00e90002c0114000b00630002c1554000b00410002c08b4000b098b00304000e00060005807a8035a0007001b0001c1644000705130001c0074000700030002c0014000f02d30003c15e4000f00070010c0084004b09290012c194c004b000b0012c1f9c004b05730012c1f54004b0025001ec2acc007b0391001ec1084007b0b13001ec1624007b065b001ec29fc007b0663001ec18b40cd5002583f38009610ae002582c7800f2001701570005c19a4001703870005c196c1625000785b28001e0326000780028001e0af2000780018001e003a0007800d8001e0b220007842b8001e0a260007826e8001e09b6000780038002e007a000b85028002e0c2a000b847a8002e168a000b802d8002e00b2000b81a08002e0676000b85678002e004a000b858a8002e0caa06aa8003c0014000f05790003c000c000f001b0003c144c000f0ab30003c0e44000f034f0003c1084000f08550003c1624000f03c30003c29fc000f08b30003c18b4000f06530003c19ac000f0b130003c198c0cb500058001800160036000582c880016018e0005828980016000e0005802880016000a000b82078002e1566000b83538002e080a000b81998002e069e000b82108002e0c62000b842a8002e0fea000b81098002e0bbe000b809e8002e0786000b84768002e0b56000b84b58002e0e0e000b82c68002e0fc2000b83f48002e0fae000b81ea8002e02aa000b80a38002e102e000b80f7826ea000b0b650002c0144000b00070002c000c000b001d0002c006c000b00050005c1644001708570005c144c0017003d0005c2814001706150005c23d400170b1f0005c26ac00170b450005c002c009b004d0037c163400df07df0037c037400df07d70037c016400df03530037c0cf400df033f0037c06d400df005b0037c1d7400df060501a04016e10ae005b83f38016e040a058e802cc2d9400b30203002cc1fd400b3092d002cc084400b304ff002cc14340c0d005185b280146000e0051800180146003a0051800d80146000a0051842b801460a26005180608014607fa005181a480146140a0051847b80146163e005184d580146161a005180058014610aa005182c680146080600518067801460752005181de80146134a005183ef8014601ba005180da81812000f0b650003c000c000f001d0003c006c000f00050003c1644000f08570003c144c000f00070028c0ffc00a303f90028c030400a303fd0028c281400a30b1f0028c26ac00a30b0d0028c002c00a3004d0028c100c00a303990028c033c00a303a90028c163400a301b50028c1d8c00a308eb0028c1f7c00a300dd0028c0dec00a306050028c1e5410fd000785b28001e05aa000780018001e003a000780028001e0b220007842b8001e0a26000783a48001e000e0051801e80146140a0051847a80146163e005184d580146161a005185a280146001600518024801461322005184ce80146009a005182c6801460fae00518028801660f2a00598081801660fc205aa8028c001400a3058d0028c1f7c00a3001b0028c065c00a302d50028c26c400a309af0028c1d9c00a307630028c1ddc00a300bd0028c21bc03f5004d813d800ea007b04e5001ec1444007b04e7001ec143c007b0015001ec1f3c007b07d5001ec1de4007b05e9001ec0c0c04fd001583158005602520015801e80056084202208005c2d94001708570005c144c00170a05055c4001e0016000783a48001e13aa000780038005600060015800d80056000a001582898005609ba001582888005609b60015828780056081e00158559800560d4e0015820280056066600158210800560b120015810980056027a001583458005614fe001583978005612b600158316800560c460015831d800560cd600158331800560cb600158589800560ca6001583288005601ca0015802c80056078600158044802e200170b650005c000c0017001b0005c1644001708570005c144c0017054b0005c18ac00170a050005c005400170ab90005c002c009b07630026c05a4009b074d0026c0e7c009b07e70026c0814009b0b090026c20f4009b02450026c08e415fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x583508001614be000582d78001614b20005856f800160f3a0005856d8001615c200058505800160f520005826e80016071e000584e980016145a0005820f80016115a000583298001609b6000581828001614b6000583e580016066200058291800160a420005816f80016133200058413800160b1a0005807e8001615a2000583f780016062a000580eb8001603c2000580f380016114a000583888001611020005801b80016088e06508000c2b6c000307cb0000c148c000305210000c146c000300050000c0004000f08110003c1e14000f00f10003c001c01f9000580068001605d6000580028006e0b5e001b842b8006e069a001b85728006e04ba020e8006c000c001b0adb0006c2b84001b0a0b0006c1ea4001b07cb0006c1494001b05230006c1484001b04ed0006c215c001b04db0006c0b3c001b060b0006c0b94001b09810006c20a4001b02350006c0f4c001b05530006c03f4001b02e30006c1ebc001b07b30006c00e4001b02fd0006c0c54001b00ab0006c02bc007d000180028000600060001856d8000615c200018505800060f520001826e80006071e000182a78000613a60001851680006083e00018456800060ca60001826d80006060a0001852d800060f9600018287800060a22000183878000608420001852f800060b5e0001852c8000610ae0001816a800060e860001856a80006000e000182a9800060e820001817e800060042000183db80006001a000180008006e0aaa) (ReplayFast.packedGroup 1 0x58001800160002000581e0800160f3e00058287800160a22000582a7800160e1e000582108001608460005828980016080e))))
def a19 : List (Nat × Nat) := [(0,0x72838415e093), (1,0x12601e), (2,0x72838416e093), (5,0x2d382b812602e), (10,0x2000f10720338126070), (16,0x7282e0126034)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xadb0012c0c5c004b00010012c0fec004b00030012c215c004b05af0012c0014004b0a330012c275c004b02fd0012c1fb4004b07370012c153c004b01390012c03dc144d001d800d8007615b6001d818b800760002001d81fd800760006001d842b800760b5e001d8002800761466001d84eb8007605fa001d8412800760fda001d839b80076071e001d82a78007613a6001d851680076083e001d8456800760ca6001d8198800760a4a001d82908007615ae001d852280076069a001d8167800761312001d807f80076139a001d80a18158200370001000dc0fec00370003000dc215c003705af000dc2b6c00370005000dc28cc00370743000dc1d6c0037034d000dc2b5c0739000582ab800160f9208c48000c0e3c0003054f0000c274c00030a2d0000c107c000308ad0000c194c0003050f0000c14440003070f0000c108400030a5f0000c108c000305130000c101c000306a10000c2b6c000305af0000c0cc40003051d0000c146c000300030000c1374000304db0000c0c1400030ae10000c296400030a5b0000c282c000300010002c0f04000b079d0002c2b7c000b079f0002c0014003703d3000dc00e40037000d000dc029c00370619000dc027c00370075000dc01dc00370651000dc02340d3d000d8001800360f52000d816f800360a22000d82878003614ee000d83888003600d2000d825381a32000f07b30003c01b4000f00a70003c00fc000f06190003c0b3c000f02e30003c01cc0389) (ReplayFast.packedGroup 3 0x1000dc1394003704e3000dc136c00370ad3000dc0bd4003704f9000dc13f400370323000dc086c00370629000dc18ac003707fb000dc096c00370263000dc290c0037062d031b400060006000180008006e0036001d83ec800760f5e001d81438163200030001000ec0fec003b054f000ec000c003b0511000ec143c003b09f5000ec04840d19001b800d8007615b6001d80008007607f6001d80018007610ae001d82d780076000a001d851980076104a001d80108007605b2001d83f6800760e6e001d82768007609ca001d82718007609b6001d800e80096073a00258012800b602a6002d83b2800b60eee002d847f800b60f7a002d81bf800b6075a002d83fd800b6108a002d85698087a004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x25b0010c03e404d5001d8001800760f3e001d8407800760f5e001d81da8007614d203cc800dc0b6400370003000dc1f640037058d000dc285c0037080f000dc1ebc0037) (ReplayFast.packedGroup 0 0x3707af000dc20340037001b0010c180c004303450010c1fec0043))))
def a20 : List (Nat × Nat) := [(0,0x1ca093), (2,0xf9072833c160070), (3,0x2fc047c1d00b805802600dc05801f00dc06002f010006402c00e), (6,0x1b1423c09301f006402c00e), (13,0x36285f02c20ff072033c1740b80540264126090030815809e04c01f80e803e018), (14,0x5b02b412603f)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1523 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1523 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1523 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1523 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1523 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1523 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1523 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1523 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1523 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1523 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1523 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1523 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1523 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1523 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1523 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1523 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1523 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1523 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1523 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1523 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1523 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1523 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1523 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1523 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1523 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1523 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1523 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1523 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1523 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1523 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1523 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1523 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1523 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1523 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1523 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1523 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1523 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1523 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1523 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1523 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1523 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1523 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1523 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1523 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1523 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1523 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1523 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1523 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1523 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1523 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1523 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1523 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1523 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1523 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1523 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1523 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1523 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1523 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1523 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1523 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1523 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1523 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1523 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1523 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1523 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1523 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1523 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1523 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1523 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 38, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1523 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4454) : outRef i%2≠0 → outRef i/2<1523 ∧ newAt (outRef i/2)=i := by
  by_cases he0_35 : i<2240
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
    · by_cases he17_26 : i<1664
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
            · by_cases he24_25 : i<1600
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · have h := routePg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
      · by_cases he26_30 : i<1920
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
            · have h := routePg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
        · by_cases he30_32 : i<2048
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
  · by_cases he35_52 : i<3328
    · by_cases he35_43 : i<2752
      · by_cases he35_39 : i<2496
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
        · by_cases he39_41 : i<2624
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
            · have h := routePg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
      · by_cases he43_47 : i<3008
        · by_cases he43_45 : i<2880
          · by_cases he43_44 : i<2816
            · have h := routePg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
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
    · by_cases he52_61 : i<3904
      · by_cases he52_56 : i<3584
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
            · have h := routePg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
        · by_cases he56_58 : i<3712
          · by_cases he56_57 : i<3648
            · have h := routePg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
            · have h := routePg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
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
      · by_cases he61_65 : i<4160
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
        · by_cases he65_67 : i<4288
          · by_cases he65_66 : i<4224
            · have h := routePg65 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
            · have h := routePg66 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
          · by_cases he67_68 : i<4352
            · have h := routePg67 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
            · by_cases he68_69 : i<4416
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4454 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4454 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4454 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4454 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4454 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4454 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4454 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4454 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4454 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4454 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4454 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4454 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4454 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4454 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4454 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4454 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4454 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4454 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4454 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<4454 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<4454 → wantedMask (newAt (1280+i.val))=get4 s21 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<4454 → wantedMask (newAt (1344+i.val))=get4 s21 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<4454 → wantedMask (newAt (1408+i.val))=get4 s21 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 51, newAt (1472+i.val)<4454 → wantedMask (newAt (1472+i.val))=get4 s21 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1523) : newAt i<4454 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
