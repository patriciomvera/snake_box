import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x63c18d06305ce2decb6c2d781421658b57040459503fc5941628b722dacb5d0a08b5c0f0c1de10e0184060c182060443610d41802d6c13c0f6c0f403cc3d80f5c3d603c03c204d028505f017b09e827809dc1df07641d8075c169059c166059413d04e013704d80db03680d8035c0d6 else (if page < 2 then 0x1ee04dd139c4da13a04db1dc84e61dc047911e047711f87bd1d28baf106c41a10807230cac32e0cb476b0ca87442e04b641c186fe1c0472e04281081c1470204186f704146f62e70b942e38b802ddcb632e6cb7f19c0b922df8b762d8466f2e44b8b2df4b752db4b602e28b7c2dd0b5f else 0x24408cb23248c823188c52310bc02eecbae2e9cba22e64b862da4bbd2ee8ba12e60b851b146c81b247c32ee4ba02d9c6ac1a6469c19f8bb82eb4baa2e7cb962e0cb662ec463d18e463a1de463b191c77a1de081b2edcbb617e85f8180860020645bf2eb0ba92e94b9e2e54b8f2e08b65)) else (if page < 4 then 0x798149042cacb2b34ad22ce8acc2b44b392cecb322ae0a8c2a2cb4d29f0a7b2960b452cc09f727d89c427209c32c347141c4c71823f07121c5c71623e8aea27709dd2a8c9392980a5f297891723bc8ed29008ec28fca3726c093727649db27688e323808df23789ad237499c2438911 else (if page < 5 then 0x1554554154c54d12a0496124c406100c3ac0ea03a20e8039f0e783960e4838a0df42d90b602be0ae42b50ac82a20a800b502cc07901d807321b0867216483e209482120788161fdc7d51f2c7c51ee87b61e3c72a1bc46db19b0648180c5d6167c53013ac48211004230f903c60cf0290 else 0x1be86f803300ba02d879e02b474e1d247261c74563153c54915203900d4c34f061416b05a00f703d40e803780dc036409901fc06e01b036f062409801f8bd82f5cbd4213c8041d847601d7475c1d547541ae86b41ac86b1186861018345ae15e857415c457015bc56e15b45661570556))) else (if page < 9 then (if page < 7 then 0x2468b0f2460aee2bb4aec23c48d923308c7230c67121108422104818166c710167470f1c3858c2018802200057c15e4578204c57720047ff10fc7c010f43e30f8470c1c283e21c243c51e807991e5c3b00e9c7c20e987b40e947981e581e5079074d0788730056015a051c72505106fc else (if page < 8 then 0x1fc07bc1d9c67717b80161c647a60cbc34109341c327446dd26a06e907401c42524a1320247a115f87a81dcc812062808501c0ac00a3c9a92450a1f0a3852202c00131c2ca662994b4e2990b4c2d2ca45291caf72bd8af52d18b4727849de277cb362c54b3426d0af42bccaf22cb091b else 0xbd830a0c94a0f2afca292af4abe2a704c714501bc066c20c09285fb1ea476a202c48b08401c91dec4df1db43400018543150854114f853d14ec005019805e0034008001c45a102040920a482a20fc840205c864217cbda1eb07ad1eecbd61c70bd018b8bce16ccbcd2f28bc921547ef)) else (if page < 10 then 0x1fd0a2f2a80ad82b9cb3f2d00b4f2d04b5028d05f111b867a1058678105c4ce103040e18c063118cc4cc18bc9ea27b49752798aaf2a0ca0126f89e927f09812ac0a842d54b562b18b422810b5117cc5ef0c705f217c041516f431b16f85b816d45ba1fc88601afc7f320e831f0bf831a else (if page < 11 then 0x24a87d71978043171c99206b001b07c031e0288942261021c2700aa7270446911bc4711b686ae292c9bf293c9832614663198866b2620a4e11784632930a6b261ca822a044cf1bbc6641a986d527b0a9d29bca7027bc9bc26f496e25e8a2828a883b1fc483928009ff28aca9e2b5c4d3 else 0x1cc84e421c836b1b0478418ac5cd172c5c61f483b61cd447d11f0426253076914385132500bd10ee01db08c090113788492c781bf24982ff07ec42415f4bd91f9090b0c384e510a423203ec1091490a3c15ec0c52654830083c3c818fc76c25c840d1cac33e08b81ae14e05122a6018b)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x256c046009004d0680411147814f07a04e3135848708341501eac869118045f05fc30b0cecb312f487001e9c7942028790107433d1d4c62d19d854717b47951a2c6bd2f5479103041732b40669085c6fb05d45b11f1020113846d31928a0b14604ec256804a15183090c1434205c8327 else (if page < 14 then 0x259c7fe0d347d81fe4295282896a2c74b1f2c80a882c68a19263cb212d0cb280e74a2e28b43a4010801f01a0532241c96b14cc01214d05351d9405621ac73d2d4899b14c41a209904d722dca8523e0ae900f412b00dc0bf27e49500434a8d044411620f095302bc4b604541c806e0a11 else 0x8ac84b1df43121a3806920f43b52178a03294493011084f20aac22a189476e19987a20ecc3620e708271fd871102c8b0b25e096f17f8970203098025986fd1d648370308a7829dc93f264445b15fc7fc0ca09792a54293010497727e89d625a4ab11f30ac71e94a16000862a1fe0708)) else (if page < 16 then 0x255c9d4265c925248c9282414908241890023f48c227409d2297094d09201102b84ae2257ca9b25b088929f4a792cf49c621cca5d275492423f89ba26ac8ab225c9462a7ca6a2c0828709f028902f099a267ca3528e4b5311886c70e68a921194114051478024086b800d47aa21707ee else (if page < 17 then 0x6dc6eb1b7c42f10b43bf0ef858507181c7071412a1604128072858304a460e0f443d00f4c3ba04986e6048c65b197065f091c251043c19c044c11c1b4451b147451f14943cd082420a0874220285c1ec2578657090c5612b6ca1826609932698ad52884b22287492c24b4a322424a31 else 0x26289202570955273ca971f3caaa101c7a41ff4aca22f8ac32ab42792a1890425c498602f897f2174a6c2a88aa421203b7141450414044fb13f86f52ba07631a306be2f3c0b10250af8195458007d8260096c11204941b506cc75704b065a07306611b405cc10ac42a1b386cf1edc3cf))) else (if page < 21 then (if page < 19 then 0x2b8041c14682181b3025a13082f22730a1c259492e250c98925b497d2b7ca7a2b3c8cd0dc4475256473f24284dc131469a272c1ba13a83fc114c5de16a40cd03280c4030c14b25900c905549ce2538a7f20b0a05236c82d27acade2734921156497427d0a4d29b482e0ce885a1f94576 else (if page < 20 then 0x68c1e9253c1ff081021510c495611c825426e42d50f3018606f433227f85110bdc4c605d0311047c3d203bc143284863406b419e145c6cd2c8c65809247ea05801d610d0433034413005780d00cc096209b812d286c7e6252c216107c88f2bc4982247c7e717f43101040558027cace else 0x25d86ad0cc40290a5071b043804507f802d08c40ec015c21b1440250057415c1a4c03908382211a3c4f806e41b011c0028080003b04cc06f05c01f100c04cb07bc30d00804c80f3804b0c0416307ac427086430c142c178067c64b08e81f3155c31d258c11e1184a8000981af1170177)) else (if page < 22 then 0x2c2087822348d223408cf23448f622f48bc2bf075222888a0222c8bf22c88af22048c129d887e22b4879222887b24cc8b022c487424bc197278cb0624f0afd27c8b052c1089c227487f27c09f124c893823a08f3227c8c024ecb012bfc98b2c0cb0029a48d707f433525ec8900da817d else (if page < 23 then 0x249c9e82f2cbcc1e8c3b9030073b1d00a720bb87e8229c8762728ae400508d407689342368b1024880a021f08a422103a31d98973263445222d88a5188c05122189032854ae52214875233873c01406222250893222086f2a40877221c0211d04a9122d48b8285093a220093d29d0b09 else 0xbdc0de438727cc5f40e189d70ebc3841c347150e08929009c14a256076400788a626ec6c20c80bd3000401900b022d)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x2eacbab2eacbab2eac34a2eac04a0084bab2eacbab2eacbab2eacbab2eacbab10943192eacbab1f304bb1184bab06088c106d843922cc3161c208b9242016522d896a0c801ba234417f039c0c903d889910a09660c7c04719a818d1d4c8f00000af02e8006006a030125607e203a061f else (if page < 2 then 0x2eac4c420f05ee1544bab10a41712eac77d2eac4ef2eac1742eacbab2eacbab2eac3131d144272eacbab049ca642eacbab27340552eac3090d30bab1398bab2744bab2eacbab2eac04b2204bab12e899e2eac40a2eac3b12eacbab0210bab2eacbab2eac0222eacbab2eacbab2578bab else 0x2eacbab2eacbab2eacbab2eac4d00bf43a418c4bab0328bab2eacbab18c820821640cb2eac566013450f0104bab2eac3442eacbab25c8bab005073f2eac2212eacbab14b84bf2eacbab2eacbab070c75f2eac2870d20bab013c62329b80290f3cbab2eac0520dd0bab2eacafd2eacbab)) else (if page < 4 then 0x2eacbab2eacbab2eac5302eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab24f8bab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab else (if page < 5 then 0x2eacbab2eacbab2eacbab2eacbab2eacbab0c38bab2eacbab2eac795213cbab1d00bab2eacbab2eacbab2eac0482eacbab1d1cbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab else 0x2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eac6262eacbab2eac20a1fb4bab2eacbab2eacbab2eacbab2eacbab2eacbab))) else (if page < 9 then (if page < 7 then 0x2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab else (if page < 8 then 0x2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab else 0x2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab)) else (if page < 10 then 0x2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab else (if page < 11 then 0x2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab else 0x2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x2eacbab2eacbab2eacbab2eacbab2eacbab2eac8422eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab else (if page < 14 then 0x2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab else 0x2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab)) else (if page < 16 then 0x2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab else (if page < 17 then 0x2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab else 0x2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab))) else (if page < 21 then (if page < 19 then 0x2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab else (if page < 20 then 0x2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab else 0x2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab)) else (if page < 22 then 0x2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab else (if page < 23 then 0x2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab else 0xbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab2eacbab)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x3b01780ac017d80b405600bbc05a02b005f602f01680ae5211f94846652111d20390148027480e40520279384277017809c00f9c05e029013de029013801f701780a404fa80b40520258f84763e1198f8446f807c02e00f8e8446e80f403a015ba01d00d8036d80ec03e01bb601f00d802fb00f806c0176c03a01b005f601d00d802ed807c03a01bec03e01d00dfc03a01b005c6422364032017004d701b807c02f5c03e017003ee01f00b801eb80dc032017ae01f00c805f700f806402ff00c805c00fa8074032015a20110068026780bc03e00f9e02f007802ef00f803c0173c05e011007cf00f804401f7807c02200f9a02d00e8036680b402200d9a01d0088036d00e804401b6807401a00b9a011006802ed0088034017d008803401724052019004c9014804401324032011004d2019008802648064012007a4032009003c9008802400f48044012007c8044012007,0xa8a0a5d0a300a0309d609c009aa099409660938092208f508c7089a086d0840082a081407fe07d007ba078c075e0730070206d506a7067a064c061f05f305dd05af05810553052604f804ca049d04710444041603e803ba038d035f0331030402d602a8027a024d022001f201c50199016b013d010f00e200b400870059002c0000) else (if page < 2 then (0x8103081740b3fc0be04f00fff02f816c03f7c0b604f00fff030817c03f840be04f00fff030817c09f840be05b00fe102f816c09ff40ba04d00ee102e813403b740b604d00ee102e816c03bf40c205d02de102e816c09b590a3e102c8124033640ae04900ce102c815c033840b2057024e10288134023c40a204f008e1028813c023c40c2051027d10278134023840a204f026d3c23f4f088e781bc09e047be04f025811f3c0a204f023db02781340978e067023801f1c09e047003e3819c09e047c702b813c08f8e049023801f1c09e049023cf024811c00f5c09e049023cec25f3b096cec2533b08fcec23b3b088cdc25f3708ff701c80dc06735096cd423f3508ecd4223d80dc06a0339784b65e12997847e5e11d9784665e1119684a65a11f9684765a111,0x930090108d308a508770849081b07ed07bf079107630735070706d906ab067d06670639060b05dd05af05810553052504f704c9049b0485046f0440041203e303b503860357032802f902ca029b026d023f0229021301fd01e701d101bb01a5018f0161014b0135011f010900dc00c600b0009a0084006e00580042002c00160000) else (0x548264122089c9054822410f92099044821ea4132089043e48244112087a9048822410f32091044821efe17dbf8586fe13bbf84d6fe12fbf84b6fe11fbf8446fa171be8586fa12fbe84b6fa11ffe07b02d80eff81ec0d603bfe07d03d80eff81f40f605bbc8586f212fbc8447c81dc0ea039fe07702b80dff81e40ee037fa07903a80d6e2161b884eee2137b884bee212db8847ee2111b7852ff81bc09e02fde06702780bf781ac09e02ffe06f035813f881bc09e02ffe07103780bff81c40de04fe206f035813ff81c40de06bb6857eda15dfa06d02680b7881b409a02dfa07103680b7881b40d602dfa07103681af4819c092029b084eec2137b084d6c212fb084b6c2129b0847ec2111,0x857082807f907ca079b076c073d070e06f806e206cc06b606a0068a0674065e06480632061c060605f005c20594056605380522050c04f604c8049a046c043e0428041203fc03e603d003ba03a4038e03600332030402d602a8027a024c021e01f001da01c401960168013a010c00de00b0009a0084006e00580042002c00160000))) else (if page < 4 then (0x468036240130e007fb075836c177fe0fb06d82effc1f60eb05dff83ec1d60dbfd07d836c177fa0fb07582eff41f60eb06dff83f41f60dbf907b83a41b3fe0f907b82dffc1de0eb057f883bc1d60afff07883bc1d7fa0ed07582b7c41da0eb056fc83a41ce0a9f907883a41cf0107083741b3fa0dd06d8277841ba0db04ef08364192099f906c835c133b20d70648267841b20d7064f3831c10e047d7063821c08fce0d7063811f9c19e0c7043e4831c10e047e7064831c08fae0c9063811f3c1920c7043eb833c1920c7bb05982ac1377e0bb055826eec16e0b5059d682ac14a08deb05d82bc157d60bb05682afac15e0ad055f482a414e089b7057829c10f6e0a9053821f9c15e0a9053d782a414e087b705782a414f6a0ad05482968413e09b04bee828413a08ddd0508274137b60bb04f826f6c17609d04deb82dc12e087b704f825c10fae09904b821edc132097043eb827c1320979f04c825c10f6a09d04c82568412208d044e48264122089,0xb730b5e0b490b340b050ad60aa70a780a490a1a09eb09bc098d095e092f090008d108a208730844081507e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x3c0158070016008f80158060016008f3815804e016008f3815004e014008f3813c073027007bf813c07e011807bc013c070011807bf01f009803e01e0031f80f004c01f00e0018f00380194027c0065030004ff819c07e027004fc019c070027004f380ca04e009f003380c004e009e702e809c03a009e702d809c036009e702b809c02e009e702b009c02c009e702400e604e0086702400ca04e0087f02400fc02300867024009c0230085602400580230084f024004601e008480194026010ce0480138026010fe06701f809c005f006701c009c00590039804000b9c090027004000b3c09000f004000b01040ff81ffec0f7e2071ef037f681b7ac0d7d2069e1030ef817f740bbb605bd902ceb815f440a392049bf01fde80f6c40635e02fad016d580ae9c04f420219f00fce80766c037320199700bca8056440231e00f,0x9fa09be09820946090a08ce08920856080d07c407950766072a06ee06bf06830647060b05cf05930557051b04df04a30467042b03fc03c003840348031902dd02a1028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x2c812408f44092047a303180cc056024011c00d9400b5400b940ab3400b9409b5409b94093340939808eb011ce023940479804f6013b804eb00d802eb006802f600d005c700b801e700b801e3803c00f1c0120079c012007b802400f28016a005d002c80163009c600b8c00b3002f16381f02377ec4358ff03f01f007e03e01e3f01e007c0380197f819c07e039813be019c078039813bf819c07e032813bc019c070032813bc019c07002a813b8019c06002a813bf817407e03280eb8017406503000eb3817407302700eb3817406502700ebf815c07e03280bb3815c07302700bb3815c06502700bbf815007e03280a3e01e0078038008fc00e0055011ff03380fc04e011fc03380f004e011f803380e004e011f003380c004e011e7015409c023ce05b013806c023ce057013805c023fe05601f8058023,0x9c209a1098009290915090108ed08d908c508b1089d0889087608630850083d082a0818080607e607c607a70786076607450724070406e506d206c006af069e068b067806650653063b0623060b05c20586054a050e04d20496045a041e03e203a6036a032e02f202b6027a023e020201d30197015b011f00e300b40078003c0000)))) else (if page < 9 then (if page < 7 then (0xd90648227a41b20c9c90638227a41920c7d9064831f441920c7c7053821f1c11e087c7044821e5c1120878f044821f980cfd81cfb81cfa81cf781b40d79c08e027ee067023ef033809f7819c08fa40ce047ca025ea065da065d2065e6023d6023ce023e6067ca023d6065ce065f605b00dfb02f816ee816c037dc0ae017ae04700bf702b811ef815c08f640ae017b2057023d500af502add02ad902af3009db009f302dd7009f302bd5009db02ad702aed0268036e813401bb40ba04d9a04b006dd026812e940ca035013809804b00552819406a02d013809600ab2049004e902c81264811c013a4092047,0x7580736071406f206d006ae068c066a06480626060405e205ce05ba05a6059205710550052f050e04ed04cc04b804a40490047c046804540440042c0418040403f003cf03ae038d036c034b032a030902e802c702b3029f028b02770263024f023b0227021301ff01eb01d701b6019501740153013200db00840063004200210000) else (if page < 8 then (0x6ef07001837603680b5ac0d360ce02762005a00d2fc02b005955010c00600269a02601236283f81e407e03201680ada680a204f008ff03e81ec0cc06402b01500440129701b807c030017809801d2c01e00c005a02300675836c17c0bc05d82a81357e04001fc0e604f01f7b02f81700b7053025afc08003f81cc0bc03e96019407803001680325806c01800b404600cde05f028013e0960474001c20dc06b831c141a680cba680ab550047bb8d8a05a02b6f02f813ff81bc0cf2c03600f006002d012002ee80260030005f002ff03ec1d40d705d6f027803fd817c0b805b82c812db60b604c025c1130007083781b00d00505f027803ec008003081780b80500107383380ac04e002d5400500180099c0ae047fb07582afbc1d60abfb07783afb41d60abfb07683afbc1da0ebe7063829fdc1ce0a7f7073831fbc1ce0c7e9073831fdc1d20e7eb073fd836c137b60cb04dee836c137f60dd06dee836c197be0dd06deb831c12fee0d7063ef835c18fb20d7063ed835fa4192089,0xbd30bae0b890b570b320b0d0adb0ab60a5d0a2b09bc0965091b08c5087b083207e8079e0754070b06c106a90691067906470626060505ae057c056b052f050e04c50489043f041e03c7038b03590338031602f402d202b0028e026c024a0228020601e401c201a0018b016901470125010300e100bf009d007b0059003700220000) else (0x2100c8046100f8047880c40230005f02f01700b0050404173720a1bd05cdf82e6e41638404201fb002000c205c02d814009e0208e01700b603b01000740191002800bc0400110070032e8047813c05e01100800340160074b807602f016809801d7003881b80d806802800b77601680ad7c0a204fe80717035019ae8027804401e8f017807c02000f805801d2c03580f006002d0120033a01c5c0e206f027eec02f813c03fbc0a204fe406a03301900b405602a0088025c80d4066032008802400a0030012d207203501980c8022ae81c80d4066032008ab207203501980c80229581c80d4066032008a4e07203501980c80228481c80d4066032008b901680ac05401100480140060025a40c805402601200090d032015009804800251c04401200500180090d0110048014006002424044012005001800969813801cb5057f04c0062d30260031da8e7e0f207801c80e1d041e40f003901c3b51d041e4072e860f203974038b83a80d5dac1fc07eed60fc03e73e38beee36283580adbb01ac056ddc6c506d016b761b174d0320091a68ce788015c02ec405f9bf00a80145f82e8dd02d4da62bff6b07c01e3811bb41c0060,0xd920d720d520d310ce70cd10cbc0ca70c920c7d0c5c0bf80ba10b4a0ad70a8d0a360a1109f009be098c093508de089f086d084c07dd076e072406da0690064605fc05b2054304f904af0465041b03d103ac037a0355030902ca029802730241021c01f701df01ad01880156013e0119010100dc00c4009f0087006f005700320000))) else (if page < 10 then (0x4081fc0c301050c041630105ec0417f010788386020f9070c041f20f18083f41c30107e83c7d017e0b50590293d01a80b7d01a8077d01d80d7901a8067901b80d7901b8067f01b807e100e8066100f8067f01b80bff01d80bff80fc05ff80bc03fc406202fbd0568276f417609da104e82468413e09dbf05d82defc1760afbf05d827f84142099e105082778414209fe10508247fc17e0b7ff05f82be020ff07cc041fe0fdff05f82ee020ff070ff82fc13f0107f83c7e80f405b880bc05b880b4023e80ec05bc406202de4052019e406e029c4052011f2039014e202f014e202d014f101880a6040f20618103f81f7e80f40770207d030c081f40e3880bc0230807402384042011,0x83f081d080707f107db07c507a2077f075c0739071606da06ba069a067a065a063a061a05fa05da05ba059a057a05590539051804f604d404b20490046e044c042a040803e603c403a20380035e033b031802f602d302b1028e026d024d022d020d01ec01cc01ac018c016b014b012b010a00e800c600a500830061004100210000) else (if page < 11 then (0x2f01600ad0550290119bbc2020eb03901c00c8060e8217007903c010007203701a00a0030afc09000800125c0cf027812c07c03001780abc41dc0e807082462005002780bc04001100653825c07203701900bc050027812807c03001780b404401200700280091002800b403a0110075c00fe07d038813c05a0119a00ec06e035002f702f815e0a6048823bb819e0be05782a81230005e01f00f0070030010007c03400eb905a8266e416e0b5b905b8267d0168077d01d8077e80f403b0203d8101cd882b4153720a904cdc82d4153620a9048d882b4123e80c79018c080c7c4162091f105882a6100f80770808403b620af054d882bc15b620af048df82dc15fe20b1057fe03b00fc080fff018fe039fc07b7a0b504ede82c6f416a0adbd05d82b7f417a09da104e82668413e099a104c82468413e091b1050de8286040fe071810388186040f2071bf05b827efc15e09fbf050df82c6fc17bfc07e01f,0xaea0aa10a4809c80996093208f6089f07b9076f071806db0692064905cc05aa0588056605460526050504f004db04b90497047504530431041e040b03f603d403b203920371034f032d030b02e902c702a70292027f026c025902370222020001de01bc019a017801560134011f010a00e800c600a400820060004b003600210000) else (0xa204f025d800e206102f01700a001fc805402401120868f017807c02000f804efc08003f81b80b604f01deee339833809f8801760ad0174e80e603e01e00ec0553a02d80f807803b01900aa5806501e00c005a02add806102feee34d804f7813c097bb02c008003081780a001ddd869a0b002000c205e02800763c05e02780bc04001f00d7f83b81b609f04b023b76013a3e0fe04001fc0dc06102b814007c020b001f40c205e0280134041a00c9054828012208ed88673ddc6c5009df82bf82b0138011006cbc0dc05e02d814009e04601f008003e00ed005f824411c088ddc6c502f813c03fbb8d8a073ef06f833e3806102d80ec03a00cdc05d828013a09a0465f809602b007802300e80465c03e017808c02200e9d00f807602300e806b8183c8047d00e07b141fc0e003f0183a01700b0054829011110027812405201f008df02b807e7403e01e00ec04601ab081b80bc057028013c09403e010007c01d1e02f00dc04001f003d7023801ec008003081780aa020ee05f02c015e0aa05371707803ac0e0023ca05a02b0048014006dc05e028013a09a04a7f03c00fc070dd811e02780f804001f00b003a3005802480a404001900b73e037813c05fa680c2051027ef033c17c09f04d0246c006102b813c09a01d00ce7306b833809374013c01e0094780bc05b01d808003e00eb081b00b804f02680c00400110064e015809a022b001c40c205b02781340410007883ac1d00d00584b80dc03e01800bc04c00b,0x111010ef1098105c10120fbb0f890f570f0d0eb60e6c0e470e220e010da80d420ceb0ca20c8a0c0c0bb50b6c0b540b2f0ae30a580a1c09dd09b80996094c090308aa0860081607f107d9079a0751070706e6069c061105c705a6055c051304d4048c0443041403ae0357032502f302aa0253022101ef0198012700f800a100570000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0xee05f02c015e0a60475d0088027012005002780c005a0220090012bf02400dc05001f00bc054020007003000955029c11e04f01b80bc057028013c07c02000f8012bf04401e00a804801c409e030010004801c00caa809e04001840ae05002780f803e019b001c40c205e02c01400414b023808802400f0054780fe05e00f805802200eb002000c205c02d814003f6003881840b604d00fdd006b831c16209d043008803d1e02f00bc04001f00b003b5803380e406a03301900b40560110048015e00e606d83380e006602b7803741b609d040ec408f83c019e0be05e02ec0e0061028013c05e01f00eec42aa84781e40f006782000e0061028013c05e01f00ee2006782b809e02f016808003e01a005df805401c409e049013009003e011e8217007901c80e206e0340184023ee0e90700367761a6f620164098047d620eb06b01980b4056dd80d606701536201975881680ac054d8816003881840bc04c00cd5504f008803c012d880ce02a013afc82b805d7e4168034b52022ba20ac0166c434d81531082d806d88417403addc6b1d620d602b0153620016e80f406102f00f807803b017807c01c00b8003fc1dc0eb06f02ef1002ec0e20318f015c07c01f00c803b3812408f88025c0ae03700f8076026007002efc03a01700b00530220051dac2000ec06e02f00fe07b02dd3c10006102f0140092030008803afc08003f81e80dc04f00fdf010007d03981b0079f808003f81f40e206502e013c0780308003fc1ec0ee067827ec007103081780b804f0105801fc0ba05b01fc0fa06a03201840bc05402780f807803b01c00dc06002a0130083ac17c0b0057829811d7e02000fe07902b014009002780c004401d0025d02d3808afc03f81e40b1057813c03a011fe07902c409e02d00e8046e804b80fe06e01800bc04c012cf057013c06002f016808003e01d007002f1002ec062011,0x1590154714ba142d138612ec126c121511cb1174111d10d3106d10160f890f330ef70e430d8f0d0f0c9c0c290bfa0be20bb00b640b320b1a0ae80a8f0a500a1e09f909d409bc09970972094d0928091008de08c6083c07f207c00776075506e20689062305b2055b05110494044a03f302e6029d020301de0178012200bc00320000) else (if page < 14 then (0x33c12208fe2c6ed03257e2aa804b8b03800c8060e8470307301980c95f812001200879037c19e09fcf057823fc81c20df067ff83c81be0cff207883bc19fe40ef06782bf841a20cfff070837019e0a0d10678247fc1e40ef067f903a81cde40da06b7801c009c048009ff83f41e40cf050ff83c81e20cf050e73067013c0275f81a008e0460220020004e606d83381380860270088014004ba010007b03c81d00d806702e010c0780350138009ae0ce05682a810c02c0116c02e014009904b0222000f006b834419c0a0048670244058022d4066032013009002200500180099c0c805600b0045e20ce016008b39833819004eddc0ce035013809802200276b07f03f0103bb81ac0ce0270133b51c0c1e56809804af883381900900400138058022d625a607f03ac1ac0ce057027010e080037016809c04c01800bc04402000f807401c00cd8a0fe07c03981ac0ce05702000b405502700c005e00efe07003380be055027007e020e6067032015a086ff07883381900afee06382f81600af043ff83c81e20e106b032018f55025c06e03380f805e02d00700125003501680a404c008ddc6c52aa047813c05e01f00dc04001f0070012b800be40cf05b828013fe40de05b828013e08e8800bc04001100700300110007883ac1920c705857e08802400600200090038018008afc110048013c0600200090030011dac1ec0eb06f02f8102071ff079031c14009f0476701a80cc0560270017c81c20d006782c414009f030007a4010007103701a00c20110060022fc04b015803b01800a804800c8e015404001d00d0032000e106b834018e0a0,0x12921270124b122611f411b5118311541132110310d410a51076105410180ff60fc70fa50f830f470f0b0ecf0e9d0e440dd40d2d0cd70c8e0c370c080b990b5d0b2e0afc0aa30a710a320a0d09eb0988086c07b80762071806dc0693063d05ca058004e604d10495044c03f503ab033802c5026c022301da016a00fa0094004a0000) else (0xdd811e02f013c07c03b01b808003e00ee2c073e7c07f037813f9f95f81f80f205f82bc13207c01d80dc03e011e2c6ee0bf03f810007f037017809e03e01d80dfb51bb8d8a0f2067013c009f80bf04081c777169c027c0c1f807cf2078833c17e09ff2078833c17e0a9d0054828012208e046dd0079033c17c02200f0073b59b141e407f03e81c40cc064030813c07c02d0105a605080600219cc2e00fe079038013c07f03881840bc05002780f806002000f803b1003b815a0a9050823805da680e2051027e2007903b817c08e03880c7771b140ab420139e0270078027d081c00c70350180098047009f6a39f83f41e40cf05801c80e1dac2000f206d833c17c081030f6b08003c81d80dc06382ec0f8047e060f206b03380d404e002f083441939e0b004e82473c152099048f6b3a11c0c2000dc06d82f00e206d03200b73c160099048f803741b60ce04e819bc819e0be05782801233e091047f42381831c0d4049023f5838019c066030013b8183c81e0070e2c0058003c81e20cf056fe83c41ae0cf056ff83c819e0be05d827412208e8003c81c20dc0678246e802700395f8047c0c1e40f003801931004041e40cf0188047c419e0c904e8246000f207883a019e0b0afc0cf05f8230024010bf00cf064828005802200800133c1920af04e8246000ff06b833c14009fda05d02ac13809bcf04f823e000ff06b833c16fc0c2fc0fe07c03c80fe07a03901a80c805e8003fc1ae0cf05dec507303580e406603201680ad00070835c19e0c905079031c0e406603201500900470110048014006002620077033c17c0b005500bba11c0c0d4066032742362838018e06603201800ac047,0x132812a81290125e11c4112a10d110a2107d1058101c0fe00f970f3e0e970e650d8a0d310cff0ca60c810c6c0c3d0bd70b710b0b0a980a3f0a1d09ee09bf0932090308ba0871084f080307ba07880770073306f70694064a0625060d05ce0582054604fc04b0044a040e03c4038803660329029c025f01f901af010b00b200730000))) else (if page < 16 then (0x17c0b005782a814c08efa06f03701b60ca04d5e02e016a0b20520253701780a004e8250119780a004e826812808cdc05e028013a09a0465c028013209604a0222e01600a90530290111b00b80500264128088d0058028012208e04458028012208e04602231814c096047022010f7c0bc05d82c815409afa05f02f01760aa04d7d03b81d80eb06502ab7817c0a004f826811d2e03700bc0540260074400a001100700300110007f83d81dc0de05f4001fe0fa077037817ddc0be05802bc15408e8003c41dc0ec06802c3c01c00d106703201219c0ae04f024011e086fe07803bc1cc0ce0577e83ac1c20db056ff83e81ec0ee06f4001c20d7067826720150098044821ba81740ae05602af6817409e04e026f7013a09a04a02334012208e0460223e01b20d606402635816c09e04c025f9816c0a8053821b5816c09e04b821b7813e09a04b023b841bc0d806802c7f01e00ed07502b3e01c00d906b0322aa013c03e00faa804f008803eaa013c05e00fe820f0038001670130095b404e0256b01500a5b40560297f01f00f5d3416004001840bc057028008003bdac2fc0fc03f81b80bc03b9d01fc0fa03b009fc83c41dc0cf06482c2fc04b015804d01e00bc05402400eff03881b80d00500100044018008aa80860238027c41a00cf064831c12204f80834012208e0447e03c817e07c03080eb8b1bb8aa811e04f017807c037017808003e00e00271637701680adf80f205f82bc0f9c08dda0f206e033c17e060,0x110910c01077102e0fe50f9c0f530f0a0ec10e780e2f0de60d9d0d540d0b0cc20c790c2f0be50b9b0b510b080abe0a750a2c09e309a7096b092e08f208b6087a083e080207c6078a074e071206d6069a065e062205f005be058c055a0538051604f404d204b0043d03e403a7035e02eb027c024a01f401b7016e00c7009500590000) else (if page < 17 then (0x8e017007802000e80680197e04001fc0f407603700fafc08003f81e80ec04f01f4e80f403e01e00ec06401a9d01e807c03c01d80a80353403a00f007003501200526807401e00d406402400a4d00e803c01c00d40640249601b006002d01500900192c03600f005a02a01200325803c01800b40540240064a00d003801800a40480089401a007003001480980492801c00c005202601200225806c01e00c005a0240064b00d803c01800b40540249401a006002901300900116e03801bc0d406602700ba6c07601f00e006e02600b4d80ec03e01b80c804c0169b01d807c03801b80c802d1802c00e004001900b00523005801c00800320160045f810007f03d01b80bc03e8c00e004001900b00500117004001c40d806802800c2e008003881b80d00500185c010007103701b00a00309700f806002f015009801d2e03700f806002f015003a20030010004401c00c0044400a0030010004401c00c88014006002000880300111002800c00400110070022f808003e81e80e805c01e5800c205e02e01600a0020b002000c205c02c01400416004001840bc0580280082c008003081780b80580104780bc03e010007c0340168f00f804001f00d005801d1e02f008003e01a00b003a3c05e01f008003e01a0074780bc03b00f807401de20e106c035c19e0a0880140052019008803bc81dc0be05782a411d7003881b80ca0500184b807c030017808c01d2e03700f806002f011c001fe0eb06d833c17d0007083781b80cf0507a02f01700b50520253601700a004c82581297c0b805b82c814c0968003f41f40ec06e02f2000e106f03701a00a08003841bc0dc06c0343841bc0dc06c0340141d80bc05802b414808cec05e02c015a0aa0467602f01600ad0550293a01700a90530290111d00b805802a414c0a4,0x14a4144d13f6139f134812f1129a124311ec1195113e10e7109010390fe20f8b0f340edd0e860e2f0dd80d810d2a0cd30c7c0c250bce0b770b200ac90a720a1b09c4096d091608bf0868081107ba0763070c06b5065e060705bd0574052a04e10497044d040303b9036f032602dd0294024a020001b6016d012400db009200490000) else (0x1dc0de06503181239e0b00500244119d60bd057829811dd60af053028411d01079033c13e09afd07903c419e0b0bf01fc0e606e02f7e83e41d80dc05add007f02600fc018e003281800b4056d8a0fe03f01cc0c90007f83b81ae0bbe606b0338190086fe07e03ec1b40bafe07b83981ac0b6aa801f008803ffc1e20ce057c0419e09104478833c13209180833c15a091e820fe03f00173c15a0a0048fe03380f9760af056dd02d0167740b6059eb1039eb1009d8410003e01e00e00600209d820007c03c01c00c00412f04000f807803801800822208001f00f007003001047c10003e01e00e0060020ce02367031b1809d9c816c036ce40ba01d672310f0018009c0059e027007800bb60cf0658322e00cf04001c40ca04f0184a00d003701800a404c02488012408e030010004401d2e033811c07c030017803a5c06e03580f805e02d00744009e03001000440180088c016007002000c80500111c02e00f004001d00a00323803c01000740340140065780fc06002f81680ac04e9401a007003001480980117003881b80d806802800c25806c01e00c005a02a0065c010007103701b00d0030be02000fa07a03601700793a03d00f807803b01900aa7407a01f00ec06402a00d4e807c03c01d80c805401abe01f40f407403601700797c04001f40e806c02e00f2f008003c81d80e806802c4d807c03801b80c804c016,0xff10fb50f790f3d0f010ec40e880e4b0e0f0dd00d940d550d180cdc0ca00c640c320c030bd30ba40b740b420b130af10acf0aad0a8b0a730a5b0a0409ad095608ff08a80893087e08690844081f080707d807a9077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)))) else (if page < 21 then (if page < 19 then (0x2000ff07b03ac1bc0beb002000c205e0248066c0079030815c0a00208f015c07c01f00c803af808003e81940b803c9701b807602f016803bc819e0be04f827403de20cf0500274122010d706382f814009f04d4001c20db06c0340141e40f106f032818c08eec07582ec1600ad04670832418e0b0048823a000ff06b831817c091f206782f813e096048f9033c17c0b004f8247fc1e20eb06f036c17dfe0fd07603ac1b80ad8003f41f40ec06e02ef1c1600a0048823010f3603b00f806e026009d800fe061027813403bd60be05782b414c08eb601f00e006d03501339c1700b00548290111b141fc06402f813c03fe40cf05d828013e01ebc01fc0f206802c00df7819e0af050027c1351c02e00ec03e01d0065f80fe076037018403f5803c01640ac04800c5700f805d02d01300396c03e01b40d404c0165a00f0069033012005146033015809c0480034980cc036017009c00d0802400a0030009003420090028008002400d0c026007002000d0057703781a00ca063023a4c06601b00a004e0069501a805c02c015802b8419e0be04f826b7816e09f04e823bc819e0bb05802bf7683e01e00780387903c41940c604fe802a4140091043f3f07c03c00f0070f2070833c16209d8003fc1f40cf05f79033c16209f04d70833c1600910464b00fa071016808f3c1600a004e8246000e106d833c13be40cf05f02bc153e40cf05f02bc15bcfc1f80f003e01c2e00710328184023cfc1fc0fc03f01f3a083f81c007e03074237683800c0023,0x1162111810ce1084103a0ff00fa60f5d0f140ecb0e810e380def0da60d5c0d130cca0c810c380bee0ba50b5b0b110ac80a7e0a3509e909a00956090d08c30879082f07e5079b0751070706bd0673062905df0596054c050204c6048a044e040f03d303970358031c02df02a30267022a01ee01b10175013900fa00bd007e003f0000) else (if page < 20 then (0x1780b803b010007c03a00e006554088014006001d00c804401ddc0de05f02c015e0a004f823bc81840ae04d016804401dc40dc06102f012402200ebc037019009803e0190074e80fe07d01f00ec06401af207883b819e0af050823b1003e81760b704d00f403b2e03881b807c02f015003b841bc0db0680320140098f206382b413a09102380423c04f01f008003e01a00b4b00d803c01800b403600b9601b006002d01500740197004001c40dc06c0278047fc1f40ee06782f815e09fb002000c2057028012404155022004f02680c0032011b001c40c205c027808003f1e030817807601f007002f8818409e04d017807c02300071032818402200e0044d80fe07901f00dc04c0168f018409e03e00f805800f7004001c40920300178026000e106f036c1a00c70505f810007f03d017809e02faa811002800bc0400110064400e2050010004401c00cb001c40c205c02d813c0417c03e81e80e206c02e00f3fc1e20eb07403781b60d0b801e40e206e0338140061e807603201780b404c00efd07903841bc0d005001825a04a015006801c00c005df40d805c028013409400cb081e80bc05c02d81280351f03d01780b805b025006a3e046013005801c008003c440d0058028012408c00888812805401a007003001711023009802c00e004001ec008003081780b804f008c001e20eb06802f815e08ea701b80bc050025011801d2803280c00520260044001f20f2070833c141e40e106782c4132060f207082f813e0960474780bc03700f806401d6003881840ae04f00cef027c13a096048821a000e106e035c1a00c7e106782bc1560a7048e4831c1600a00488232000f2070833c132060b801f40e206e02800b62004f02680b403e0118c015c09202900f80665806c01e00c005a0239601b00780300168016000fd07603ac1b80bb,0x14f91497143113ce1379132412cf1278122211c91172111c10c6106f10180fc10f6a0f140ebd0e640e0d0db60d610d0b0cb40c5d0c060baf0b580aff0aa80a5109fa09a4094d08f808a2084b07f4079d074606ef0698064105ea0593053c04e5049b0451040803bf0375032b02e20298024f020601bc0172012800de0094004a0000) else (0x6782b413a091c400e805682200f2039b002000fe06102e013c023a68afc554088014005a02000880380096a0aaa09000900435819cc1900489004001c40dc06c02780c00400110070030011cf8aa812e05702400bc05002780bc03e0110027e02000fa074030814009a03c01800b402200e9702b80e406e03200ec06e030017804801c004a704780dc05b028013c08c03e010007c01da00bc05002780f8070029010007c022007bf00fe079033c17c0af050027c09e0220026702f014009e04a01800bc04001f00d003bf810007f03d01b80c205e02e016007c020ae04001c40dc06c02800f806002f015003ab80dc04a01f00c005e02a00d003801800bac036012807803001680a803400e006002f771b142fc0fe04001fc0dc04f01d80df771b14aa811e02f00dc04001f0070012000bc03e01e00e006002000f805801d5f8aa8110048013c092030010007401dbb02fc08003f81b80bc04f01f00ec06fc40c205e02c014007c03c01c00c0041c008003081700a004f01d807c03a00cc205e02e014009e02f015009802200c8003f81b80bc05c02d812807c03b00ed5408802400a002d014808002200e0027002000c205e028012408e030008803aaa04b815c06e01f00bc05a02900700134d058010006102f013c02200d004d602400d803c016808002200e002de02800f807602d00f804401c00baa8110048013c09203000e804401d55023c057017808003e01d0070012000fa06c02e016c07602f016807f7014007603001780b403a0110074001c40dc050027812405201f008d54097019c09e03e01800bc014004b500d006482c0138091047008403f0007f03b01b80bc02000f806802d7e01fc0f205882bc09e02200e8012000f203f81c80c804f0168074023b809403e01780b403400e006002eaa04400a003001680800320110076e01f00f0076030017808c035fc0f205802b811803e019007710278124070029013007c023c40dc06102f012408e0300104b815c06e01d80c005e00e005f103081780b804f00880380190007d03881940b805001e00c222080030815c0a003e00f803aaa04400a004d014808002200ee206e036014007c02f016808f3c0e206102e013c09a02d008c001fe0db068033c1920be04744012007103080c002200e0045800c205b02c014009e02000ef9039c1bc0d006782f81600afaa8110038813c0400110060012aa04400a004f018008002200c8f01780b604f017808003e01d9701fc09e03001780b401c00b,0x1c671c381bec1b951b151ad61aa41a0d197318dc184417b9173016a3161a15901506147c13f2137212f2127511f5117510f9107c10000f830f030e860e060d930d230cb40c410bce0b5e0aef0a7f0a0c0999092908b6084507d607630701069f063d05db0577051504b2044e03e80386032302bf025b01f70194012e00c800640000))) else (if page < 22 then (0x3c41da0eb06447823410d5608f0436482b013808d043e4827012008d043d6027012008d043e482b012008d043f502e815c0ab043f5832c190086db065832010dd60db06583232009b9609b04355826c10d3608f0436d833c196086eb05d82ac10dd60ad055821b2015a08d04375836c196086fd076832015b5a09d046821abc15a0ab0434e824411a086af048823c10d90091046821b2015a091046dd82bc156086eb05782ac10d940aa04d0238118086ec06e03401940c804643002ff01ba0da0648273b41ba0c8dd0640237741960c8fd06e832013bfa0e106e8323f41ba0db0645d8274136086db04e826c10d9009d046821b741b60c804ef0837419009dc804e824411b900ad04e82376817409e04d821ee815c0ac055821f6c13e09b04375833c196086d10640237b41a20c8dd0688323841a20c8048f083741b60c8f10708344191f80f007683241599c0ae04f024011e0879701fc09e02f015004401d6003f81840bc05802800473c15a09f048e7832013e098048821bf81e80dc05e01f00ec04001f009cb80dc03e017809802200b,0xc920c630c410c1f0be30ba70b6b0b2f0af30ac40a950a660a510a2f0a0d09eb09bc098d095e092f090008d108a208730844081507e607b707880759071006c706b2067606540632061005e105b205830554052504f604c704980469043a03fe03c2039303640342032002fe02cf02a00271023501ec0195013e010f00c600570000) else (if page < 23 then (0x1c20c805e028013a09a0467f838419e0c805002778196a78b16a78b015776004f4d001739833819204e0266b033983240990007883b81a00c8056e402fc12208e0440042000e106f033c19009d0307603841a00ca064027410db80bb0500274118086ed06402fc13a09af1073832018e0bfbf0554068033c1900ae054828412208e02780c005e01f00e804001c0060026482c413808d043d5404380b402200dee06f035c1a00cf064024411be40da067827c138091043fe03801ba0da064f603841b60ca0640244119dac2580ed075832006002d002ef027c12c08d0436f02bc13e09d0436d832015409a048823810d9209c027004f621ac019204ee106f03681b00cf06482701230007883b81d60c8048f9032018e0b0056828013a09a046021808e01ceb06402fc15a086fa05f02ec15409d0437f83b81b60bb057823810c02eba00d004e822010c0610110084009a00b004e824411c086cf0640274122088ff070836c1a00c805070836c19e0c805fe502ec15409d048823810dd60ca05d827411c08c04367832412208c043eb00648138099a68aa80cf06482c0122089030813c040004c400f206782f815a08e04300ba020de04f825810dbc0bb050027c12c086ee05d82c015e08e0436802c0140091044021a000f1075833c1900b0db06782a813e08c0437702f815e0ad047021aaa021c014004d340c90264001e20ee0740320161d60c805e02c015a086eb06782f81600af0434001c20de06d83401900a0cb0640236ac11a086ed0640237b41d60c8056fe83b41d60c8,0x11d1117b1132111a110210ea10d210ba107b10490fff0fb60f5f0f090ec00e840e480d530d170cd80c750c1f0be30b8d0b270aeb0aaf0a590a2a09f80995094b08b40878082f07cc0759071006d4068b064f05f905a30567053504a80442040503bc0373032a02e00297024e021c01f701ad0164011b00c400a20080005e002f0000) else (0x2580ce050027c13a08c03280f005a013dd067028013e09d03280b4056013fc06b833814009f04d019405a013fd06e833813bc0cce45a6063828013e08c01e80b65a0ce04f8274118065016804f3813e09d04dcd017a09d032804f3818e09d048819408e02d009ed83381920c704e82440cc047fd06d832018e09d048823008fdac1fc0fc067019407602d009ee036c1760a004e82335819c0c8056027012004e0068013a103981ae0ce06402b815809e04e02400d404e006002bb815e0aa053023b3c18e04ec703501980c804f026011c04400a0027f836c1760af04e821bfc19e09f04d0266fc08003f81b80b604f01dd800e206102b813c09a02f008f6a3a09a6fceaa04b80dc03e01800bc01c00d0048012e804b823c06e02f00f806002f010007c02400e0024780b604f01d808003e00e,0x992091408a4083408050792072e06ff06c2065f05fc0599053304ea047a03c6038a036802eb02a20266020f01ab0186017e00fe00570000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1499 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3036 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank) i else 0x100000000000000000000000400000000001a000100000000020000000001000200000080000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3037 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3037 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3037 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3037 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3037 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3037 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3037 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3037 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3037 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3037 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3037 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3037 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3037 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3037 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3037 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3037 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3037 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3037 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3037 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<3037 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<3037 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<3037 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<3037 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 27, refAt (1472+i.val)<3037 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1499) : refAt i<3037 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3037, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1499) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3037, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1499
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf81a68033e06c600cf831e8033e172600cf83608033e0c1600cf853b8033e019e026b8253809ae0236026b800f809ae0812026b8443809ae081a026b80b8809ae136a026b8459809ae0bce026b8062809ae0baa026b8479823aa043b0b87010ec22ec043b08bd010ec02ec043b06df010ec08cc043b00b9010ec1064043b06fd010ec116c043b064f010ec1094043b0665010ec1c2c043b0427010ec2404043b05d5010ec1aec043b0421010ec22cc043b040d010ec103c043b0409010ec134c043b0131010ec101c043b0a77010ec29ec043b0485010ec04241039013d85c3804f61176013d845e804f61556013d80df804f60dbe013d8119804f606f2013d81ba804f6071a013d80ae804f6064a013d85ba804f60dfa013d809e808760176021d810e809ae04da026b822d809ae137e026b82108109a027b0b87009ec0574027b029d009ec0e34027b0b4d009ec1a74027b08bb009ec22f4027b0aab009ec06fc027b06df009ec08cc027b0375009ec0dec027b025f009ec09ac027b08c9009ec0c7c027b0325009ec0e44027b01d3009ec08a4027b0383009ec2ea4027b0baf009ec234c027b0b29009ec0fec027b025d009ec2d1c027b0263009ec035c027b0411009ec1214027b070b009ec174c027b0489009ec1204027b0359009ec0d5c027b02b7009ec16e4027b013d0151c080405470afb0151c0a840547024d0151c2294054704ab0151c257c0547013b02bd40a86043e02a1826a80a86167a08b4809ec2e1c027b08bb009ec1a34027b07e1009ec087c0279026b85c3809ae064a026b8212809ae117a026b845d809ae0af2026b8125809ae080a026b805d809ae0ee2026b838180ada04bf073b012fc2b440f7d024d85c3809361192024d85a3809360ba6024d815b809360b72024d845e8093606ae024d81ac809361652024d8192809360582024d806b80936090a024d809e809360402024d8452809360112024d809d809361082024d82bd80936003e06c0809ec2e1c027b08c9009ec0fec027b0411009ec22cc027b040d009ec1024027b08bd009ec0d74027b035f009ec0d64027b08bb009ec06fc027b06df009ec08cc027b0377009ec0de4027b0221009ec1a64027b07e1009ec097c027b08e3009ec11c4027b04f7009ec1414027b0957009ec1b3c027b0695009ec04f4049b09bd036d40876170e021d85d78087611a6021d824680876064a021d82128087616ea021d8160808761176021d845e808761556021d80df808760dbe021d811980876053a021d81c680876169a021d834e8087606f6021d81ba8087603a6021d80ae808761582021d8115808760176021d836a8087604da021d85c9808761746021d8381808761166021d8360808760236021d815b808760802021d820680876081e021d83b880876019a021d8079808760812021d825280876080a021d859c808760af2021d81dc80876003e058880aec2e1c02bb0ba900aec0a7402bb0baf00aec234c02bb022b00aec22f402bb08bb00aec0d4402bb035500aec0f5c02bb021d00aec129c02bb015d0126c17a4049b02650126c0274049b0ba50126c2ecc049b0bb10126c0adc049b01ff0126c2bf4049b024d0135c1b7404d706b70135c21b404d7068d0135c074c04d704210135c1aec04d701070135c29ec04d5029d85c380a76117a029d845d80a76038e029d80e080a76155606dc80aec2e1c02bb034100aec09b402bb0baf00aec234c02bb021d00aec129c02bb064b00aec0d4c02bb035100aec08ac02bb08bd00aec22ec02bb015d014ec1b74053b0229014ec2aac053b01d3014ec0e34053b0375014ec0de4053b01bf014ec2e8c053b06df014ec26fc053b0669014ec2214053b015f014ec0a5c053b029b014ec23b4053b00b9039b40a6e05ea029b817880a6e117a029b82db80a6e1652029b812b80a6e0c62029b824080a6e065e029b8199820ca052f0b87014bc192c052f02f9014bc1084052f02ab014bc1adc052f02b703ba40576170e015d81a08057604da015d85d78057611a6015d810e80576094e015d83258057606a6015d81a8805761752015d811580576117a015d845d80576044a015d81c380576038a015d80de805760716015d84b780576169a015d836f805761552015d855e80576152e015d84ca805761642015d83da805761646015d8282805760956015d8100805760faa015d811b805760cd2015d84428057602ba029780b880a5e02be0297815080a5e052e029b82db80a6e0536029d84ba80a8a052f0297014ec25d4053905b781a2816de0c7a05b7817c816de117a05b7845d816de017a05b7853d816de14ee03f48150c192c054303410150c23b4054307370150c0a840b6f05f702db419a6091a06698244816da04db0b870136c2ea404db0baf0136c22f404db08bb0136c1cfc04db06dd0136c071c04db03870136c071404db01bd0136c0e2c04db096f0136c2d3404db06df0136c2ae404db0abd0136c2c8404db07b50136c12ac04db0afb0136c239404db07cf03f140876170e021d81a080876068a021d85d480876117a021d845d808760d82021d839f808760dba021d80e380876038a021d80de8087612de021d836f80876167e06c2804ec0d44013b034f004ec0d14013b0ba9004ec0994013b021d004ec2864013b0139004ec027404db0bab0136c2e9c04db06c10136c1b1c04db07f50136c09b40cd3024d0334c2ebc0cd3047b0334c03540cd308d30334c121c1099021d85c380876068a021d8132808760daa021d845980876081a021d8204808760c16021d81eb808760bd2021d815b808760682021d85d480876041e021d845e808761176021d810680876043a066985d6819a60fea06698360819a607ee0669839f819a60dba066980e3819a6037a0669833482d0214330265050cc1b54143308b3050cc103414330345050cc2ea414330bb5050cc1b04143306c7050cc0fdc1433026d050cc0934143304cd050cc11ec143300d5050cc1fd41433022b050cc2ebc143308d3050cc121c1431) (ReplayFast.packedGroup 4 0x436170e010d80ae80436019e010d82ee804360dfa010d809e80436053a010d845d804361556010d81ba8043606f6010d812f80436117a010d80df804360dbe010d811980436071a010d85a6804360d3a010d81bc80436071e010d80e9804360452010d81c1804361582010d85d7804360456010d8136804360e6e010d822d80436137e010d812c80436084a010d8213804360e06010d821080436056e010d8319804360d72010d81fd80436168e010d8208804360e16010d8459804360b52010d819b80436065e010d819a804360666010d8207804360896010d82698043605ca010d81748043604a6010d82428043601ae010d8544804360212010d8086809ae103e026b842c809ae0402026b834c80a1204b30b87012cc234c04b30489012cc22ec04b308bd012cc06fc04b306df012cc08cc04b30367012cc0d3404b30363012cc232c04b302590135c0a6404d706c10135c2ca404d704850135c129c04d7011b0135c007c04d700d70135c221c04d70a6f0135c26d404d7067101844033e170e00cf809e8033e053a00cf845d8033e155600cf81ba8033e06f600cf812f8033e117a00cf80df8033e0dbe00cf81198033e071a00cf85a68033e0d3a00cf81bc8033e03a600cf81148033e070600cf80ae8033e158200cf85d78033e11a600cf81158033e017600cf805e8033e04da00cf81fa8033e137e00cf837d8033e080a00cf810e8033e06ce))
def a0 : List (Nat × Nat) := [(78,0x33814009f04e82300ca013), (103,0x3741b60ce050027c13a04f), (134,0x3741b60ce050027c13a066), (158,0x3741b60ce050027c13a013), (174,0x1ba0ce050027c13a065), (270,0x2aa83f81f80e6070035819c0ae04801c80c805c02d013c02400a), (294,0x3f81bc0d6067032414009f04d0218100067030813807c02f010004c022004), (300,0x1f80f106703281920ae04801cc0c205c02d013802400a), (303,0x1a009f04e8244110086), (331,0x7f03380fc065), (333,0xb0035819c0c9048021810007f03281840b8012), (334,0x6e833813a087), (336,0x19c81f40aa04e821807e02f), (820,0x6c507f038010207d)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac100b8c2ebc02e308d300b8c08ac02e308bd00b8c0e0c02e3022900b8c2aac02e30aaf00b8c074c02e3039100b8c0e3c02e3022100b8c0dd402e3037900b8c06fc02e306df00b8c2b1c02e300d700b8c02fc02e3073f00b8c237c02e3053300b8c160c02e301e300b8c13dc02e304f900b8c13c402e307e300b8c1f5c02e303e700b8c08d402e301dd00b8c080402e30171012dc0adc04b706b9012dc04f404b702f3012dc0bc404b702ef012dc0c7404b705a9012dc1c1c04b70253012dc09ec04b709f90146405c6170e0171805f805c609120171845d805c6117a017180df805c60dbe01718119805c6044201718560805c60b760171835b805c60e9601718360805c6084201718253805c602e2025b818e8096e062e025b82d48096e0e0e025b84bb8096e02be029a80b8c2e1c02e3048900b8c22ec02e308bd00b8c06fc02e306df00b8c193c02e303fb00b8c2d1c02e303d700b8c104402e3070b00b8c22d402e3027700b8c186402e3053100b8c03dc02e3017101f0402fe170e00bf845d802fe117a00bf80df802fe0dbe00bf8119802fe158200bf81a4802fe068e00bf81d9802fe017e025b809e8096e056e025b83a58096e021a025b821e8096e0812025b81778096e081a025b85b8822ca027b0633009ec106c168d00d7845e8035e054a00d7839b8035e07fe00d783218035e0766041a8066c2e1c019b00cf0066c0a74019b08bd0066c22ec019b00cd006bc054c01af00d7009ec096c027b026b009ec1b74027b00bb009ec074c04c500d785c38035e064a00d782128035e119200d7818d8035e05ba00d7816f8035e053a00d785d78035e11a600d781158035e117a00d7845d8035e045e00d782448035e04da00d781258035e04ca00d783aa8035e0c8600d781fd8035e090200d782e98035e056e00d7809e8035e06ea00d781bc8035e037e00d785aa8035e0dbe00d7837b8035e155e00d781c88035e071a00d781c78035e158e00d781ac8035e06ba00d7806b809860402026185628098615aa0261813080a8e04d202a3807b828ba04c309bf0130c079404c30a8f03f14035e170e00d7845e8035e063600d783218035e0ba600d7815b8035e04ca00d781928035e084a00d7845d8035e119200d781fd8035e027a00d780df8035e0dee00d781ab8035e06b200d781178035e175e00d785aa8035e071a00d785948035e01ae0261836f8098608220261845980986081a026182048098606f2026181ba809860442026182dc809860902026183aa8098605ba0261816f80986053a026184698098605320261807b8098604d2026185c880986137e0261813080a8e0db602a3829880a8e0cae02a3809b820ba053302dd014cc0b04053302df014cc1764053301030232409b605ba026d815d809b60582026d816f809b60daa026d8459809b6081a026d8204809b608b2026d8305809b608da026d807a809b6080a026d82bc809b6004a026d84d3809b60206046480a9c2b4402a7053700a9c2b3c02a7098f00a9c2a5c166d00cd816e80336057600cd81608033605be00cd806780336053a00cd856080336175e00cd846980336045600cd845e80336117600cd80a980336017600cd836a80336116600cd820680336081e00cd82048033608b200cd830580336005a00cd826880336080a00cd813580336091200cd82368033601ea00cd84f380336011e00cd808180336134e00cd81dc803360af200cd822780336019a026d8363809b6174a026d845182e4a04d70b870135c0c9404d704250135c2dd404d7031f0135c0c8c04d708bd0135c22ec04d7025b0135c1b7404d70aab0135c074c04d701bf0135c23b404d706f702004096e170e025b81928096e084a025b845e8096e1176025b80e28096e037a025b836f8096e15d2025b85548096e0466075280a9c2e1c02a7032500a9c109402a708c900a9c0c6c02a702bb00a9c0b0402a700cf00a9c0a7402a708bd00a9c22ec02a7026500a9c1d5402a7025d00a9c190c02a703fb00a9c174c02a7041100a9c0adc02a708b300a9c103402a7040900a9c182c02a7040500a9c04f402a7037500a9c0dec02a701bf00a9c06f402a706f700a9c1b7402a7035900a9c0d7c02a701d300a9c098c02a7046d00a9c054c04b7015d012dc080404b70023012dc15e404b70ad103694057609a2015d816e8057605be015d841780576011e03ea80a9c086c02a7048500a9c2c740af1013d85c3804f6117a013d845d804f61556013d8209804f60dba013d8312804f6038a06f68067c2e1c019f029d0067c2b04019f0baf0067c234c019f08bd0067c22ec019f0ba90067c0574019f00cf009ec1b74027b0387009ec0714027b01bd009ec0e2c027b096f009ec2d34027b06df009ec2ae4027b0abd009ec1ed4027b0b21009ec087c027b0b3f009ec12ac027b0233009ec0804027b0afb009ec2394027b07e3009ec08dc027b0153009ec1afc027b013d012dc22d404b70269012dc097404b7025b0135c1e5c04d700af04ba4054e170e0153834e8054e15d20153845e8054e11760153805d8054e016a015385c98054e0826015381728054e05d2015381a68054e0b76015383298054e056e0153837e8054e0bea0153822d8054e11660153845a8054e084e015382068054e081e015382108054e07ee015380a9826ea027b0b87009ec1a74027b0ae9009ec1774027b06bf009ec1bf4027b08b3009ec22d4027b040d009ec103c027b048b009ec1024027b03f7009ec25d4027b0079009ec02bc027b05f1009ec1094027b010d009ec116c027b0703009ec109c027b02b7009ec1084027b06bd009ec054c027b02e9044640436117a010d845d804360692010d805f804360c16010d81fa80436080a06fa8067c0a74019f0ac10067c22f4019f08bb0067c08a4019f0aab0067c0e34019f0b4d0067c1a74019f013d0067c033c021b010d0135c0d2404d703470135c0ecc04d700bf0135c10f404d703f50135c0bbc04d706fb0135c2dc404d704050135c22cc04d7060b0135c10340811) (ReplayFast.packedGroup 3 0x25785c38095e09120257835f8095e1166025782068095e0812025785608095e117a025782dd8095e0d6e0257837b8095e0c160257812b80986080a0261837d80986076a026183c78098611c20261816a8098613a602618154809860d520261835980986084202618253809860cde026180ac825da04b70b87012dc22ec04b708bd012dc1b7404b701c5012dc1b7c04b70233012dc089404b7068b012dc06f404b7025b0130c0adc04c307390130c1bdc04c304130130c0bd404c3064901fd4096e170e025b845d8096e117a025b836e8096e038a025b836f8096e0466025b80de8096e15d2025b835e8096e082e025b81438190a02e30b8700b8c22ec02e3029d00b8c054c02e300cd00b8c033c02e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x25781128095e0d160257835f8095e11660257855d8095e1572025785748095e053a025781158095e04b6025780788095e04ae0261815b809860c660261835e8098607f6026181738098605d2026181298098607e60261817e809860cda026180878098604c2026b845a809ae0916026b8298817ba04c302fd0130c2cb404c306010130c0804148d) (ReplayFast.packedGroup 1 0x95e170e025785d78095e11a60257845d8095e117a0257836e8095e038a0257836f8095e037a025785548095e0e6e025782448095e0466))))
def a1 : List (Nat × Nat) := [(95,0x6b0338192086033816809c012), (102,0xdd067028013a013), (103,0xdd067028013e09d), (107,0x1d60e006b03380c004e), (134,0xba00ce043019c024004), (158,0x6ee06b03240ac04e), (169,0x37418e0af0500274122086), (174,0x3700c005e026010007c02600e), (184,0x3741b60ce057828013a04e), (299,0x1d081ba0da06702bc13a090033013803e012), (301,0xe840da06701980b404e), (332,0xba009e03e81840bc050026808002600e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41300a4c194c02930aa900a4c10340293040900a4c0334029306fb00a4c10140293060b00a4c16ec0293040100a4c08ac0293029d00a4c046c0293015300a4c101c02930a7700a4c2ebc029308d300a4c1224029300cf00a4c1634029300f500a4c269c0293010700a4c040c0293034500a4c1bf40293002500a4c11f402930aab00a4c1b74029301c500a4c1b7c02930abb00a4c08340293082b00a4c082c0293014900b8c168c02e3091300b8c0fdc02e3053905a040526170e014980ac80526019e0149806680526081a01498204805260b1a0149845e8052611760149805a805260826014983298052615520149837d80526080a01498305805260b76014982008052601ea0149814e805260236014980a980526080e0149853b80526004a0149823e805260456014985d78052611a60149824480526134e01498081805261056014981058052602be014980b78052615560149836e80526038a0149836f8052604660149805d80526068a0149837e8052608b6014985c480526158e0149855d80526152e0149855e80526157201498106805260d52014982998052603c601498210805261682014983f1805260faa014981fb8052604760149827880526094e0149843d8052610760149820180526029208c6808dc2e1c023700cf008dc03340237040d008dc10240237058d008dc22ec023708bd008dc0564023700bd008dc02d40237029d008dc2b0402370baf008dc234c0237022b008dc08340237069d008dc103c023703f5008dc00b4023704d1008dc1bec02370405008dc182c02370345008dc16ec02370171008dc080c02370ad1008dc27a4023703f7008dc129c023704a5008dc207c02370093008dc042402370913008dc2614023703e9008dc046c043b0931010ec0fcc043b0439010ec194c043b0327010ec0a44043b0543010ec263c043b0aa9010ec1004043b0489010ec11b4043b00f50419405c6170e01718204805c6019a0171845d805c6117a017180ac805c6017a0171814e805c60d3a017181fa805c60df601718202805c60c16017182dd805c6069a017181a2805c6019e017182c6805c609a201718016805c6080e017185d7805c611a601718115805c60fa20171853b805c6090a017182df805c6011201718084805c602e2021d832980876043a02598554809660802025982448096601ea09a6810ec2e1c043b08bb010ec22f4043b0159010ec02f4043b029d010ec1a74043b03f5010ec02ec043b00cd010ec2b04043b0baf010ec08ac043b0375010ec0de4043b01bf010ec06f4043b06df010ec1b74043b0229010ec074c043b038d010ec1cfc043b09bf010e405c6170e0171823e805c6117a0171845d805c6016a0171814e805c607de017181f9805c6082601718420805c61312017180df805c6037a017180ff805c607ee0171836f805c60dba0171856e805c6155e017181c782b1202b30b8700acc033402b300cf00acc0a7402b30ac100acc2ebc02b308d300acc08ac02b308bd00acc22ec02b3017100acc1a7402b3010d00acc056404b303fb012cc0f5404b303d7012cc104404b30643012cc22cc04b3040d012cc103c04b30409012cc163404b304d1012cc02dc04b30221012cc06fc04b301bd012cc1b7c04b306dd012cc08a404b301d3012cc0e3c04b30ba3012cc1cfc04b300d7012cc096404db04890136c11b404db070b0136c16a404db032f0136c0ccc04db07070136c20cc04db02530136c042404db002302df402de170e00b78268802de082200b78459802de081a00b78204802de053a00b78086802de175e00b78469802de045600b7845e802de117600b78555802de155200b7855c802de082600b7836e802de05fa00b7817f802de016e026d80e2809b607ea026d836f809b60df6026d839b809b6080a026d8244809b608da026d8305809b6106e026d8173809b605d2026d81a6809b60212026d8087809b6084a026d812d809b604d6026d8129809b613d2026d81fb809b6094e026d8252809b60bde026d840f809b6116a026d8100809b615be0b2e8135c134404d7002302df40566170e0159814e80566019a015980b8805660d3a0159808680566019e0159856080566175e015984698056604560159845e805661176015983198056611960159815b80566084a015982dd80566048e0159845980566081a01598207805660812015982c6805660c1601598202805660df6015981da805660f1e0159816a8056605a2015982d48056604c2015985558056615520159836e8056604b6015981ff80566038a0159807880566091201598236805660dee015983338056600ba015980ac809ae12ee026b82a4809ae094e026b8360809ae0d8e026b8154809ae141a05788130c2e1c04c308cb0130c109404c306330130c0adc04c308bd0130c22ec04c301bf0130c06f404c306f70130c0bd40c61024785c38091e1196024782128091e0c660247815b8091e117a0247845d8091e0d7e024785b88091e037e0247817881bda021b08bd0086c22ec021b03b30086c0434048f04090123c1034048f08b30123c1044048f06bf0123c2dc4048f03fb0123c06f4048f02ef0318405c6170e01718066805c6019e0171814e805c6175e01718469805c6117a0171845d805c602a6017180b88091e0dba024780de8091e15520247835f8091e1166024782068091e0812024782c68091e04ae024781a48091e0c4a024781ac8091e06ae024781ae8091e021a024782098091e058a024781618091e078e024781218091e1162024781fd8091e0902024782448091e0c66024783438091e056e02478123809860d6e02618354809860d6602618210809860946026184a18098602c60842812bc2e1c04af08bb012bc22f404af06dd012bc06f404af06bf012bc22cc04af040d012bc102404af01c5012bc1b7c04af0233012bc2ba404af0225012bc0a7404af0ac1012bc1a2c04af02570130c109404c3034d0130c232c04c3060b0130c0fec04c304050130c0fcc04c306fb0130c02dc0769) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8bd00a4c0564029300b900a4c02f4029300b500a4c02ec02930ac100a4c2ebc029308d300a4c08ac02930aab00a4c2aa402930abd00a4c2a5c0293041300a4c1b740293065300a4c0714029306df00a4c08cc02930ac700a4c0524043b03d3010ec0ed4043b078f010ec1eb4043b060b010ec0b14043b02f7010ec0be4043b062f010ec1ccc043b0405010ec116c043b06f5010ec2e24043b047d010ec07d4043b0217010ec129c043b04a3010ec2904043b08a1010ec045c043b0101010ec058c043b07a7010ec1aa4043b0533010ec078c043b0669010ec2534043b0421010ec1f54043b09a7010ec1404043b03ed010ec0f94043b04f1010ec1c3c080101f5836680fda02930b8700a4c046c0293029d00a4c22ec029308bd00a4c2aac029306dd00a4c0714029306df00a4c2b1c0293023300a4c0564029300b500a4c104c0293065300a4c2aec02930aa900a4c054c029300cf00a4c03340293040d00a4c10240293058d00a4c101c029300bb00a4c2ebc029308d300a4c08ac0293020d00a4c1bec02930a7700a4c10140293047d00a4c00940293060b00a4c0d14029305bb00a4c1bf4029302b700a4c10040293045b00a4c17d40293048900a4c03d402930b8900a4c269c0293010300a4c05c40293082b00a4c052403eb020b00fac086c03eb04a300fac2d0407ed0171810f805c60a6201718280805c6116a01718210805c603ea0b3c80a4c2e1c029308bd00a4c22ec0293015900a4c02d40293) (ReplayFast.packedGroup 1 0x2930b8700a4c22ec0293029d00a4c046c0293015300a4c033c029300cd00a4c10340293040900a4c16340293))))
def a2 : List (Nat × Nat) := [(91,0xd340dd067032013a04e017807c024004), (134,0x19c0860338138024004), (141,0xc400dd06702b814009d), (164,0xc400dd067032014009d), (172,0xdd067028013a04e), (184,0x3b599c81d60aa04e821807e01f), (250,0x17e01ae0ce0550218058022), (291,0x6b133983380cc04e), (299,0x1ba0da06702bc13a090033013803e012), (304,0x6b106703240cc056), (309,0x12e017808c03e011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd81cc8033611ce00cd81c3803360d3a00cd85a680336078e00cd817c8033605ee00cd815e80336058600cd816280336071200cd857780336155a00cd805c80336016e00cd828380336042200cd825e8033612fe00cd8347803360fa600cd846b80336158600cd809280336046a00cd85808033616a200cd85398033611a600cd80b380336048200cd81f68186a016f0b87005bc22f4016f08bb005bc08ac016f0baf005bc234c016f029d005bc033c016f06df005bc08cc016f00cd005bc13f4016f0507005bc0844016f0513005bc1454016f0757005bc1324016f04c7005bc0664016f04bd005bc065c016f011b005bc2ba4016f0ab9005bc2af4016f0a97005bc239c016f0b0f005bc0894016f0389005bc0e1c016f097f005bc0524016f00b700acc02d402b3041300acc056402b701dd00adc129c02b7015300adc0af402b702f700adc0be402b7062f00adc1ccc02b7066900adc116c02b707a700adc235c02b7011700adc127c02b703ed00adc260c02b7015b04474054e11760153845e8054e017a015385608054e02a603f480eec2e1c03bb03f700eec18ec03bb06c300eec09f403bb027f00eec094403bb028100eec103403bb058d00eec034403bb09d900eec009403bb047b00eec03f403bb050100eec22cc03bb014103b04054e170e015383298054e0dbe015381198054e11a60153845e8054e1176015382538054e02a601dd8200807760b7201dd82dd807760d6e01dd839a80776120601dd85c9807760d7601dd824f8185a02a708d300a9c122402a7015300eec191403bb024f00eec09d403bb027300eec29ec03bb014102b6405660faa015981d78056603c6015983e882b1202a70b8700a9c194c02a708bb00a9c22f402a700bd00a9c1b7c02a7023300a9c234c02a7015300acc168402b30b9300acc1bf402b305a300acc244c02b3010704ec4054e170e015384698054e0912015382538054e0df6015382028054e0ca60153836f8054e0632015381908054e0c72015382128054e02a60159815b805660bea015983ba8056611660159821080566081a015982808056608120159830580566068a0159837e805660eca05a280a9c2e1c02a70b7b00a9c1adc02a7073500a9c1bdc02a70a7700a9c108402a7047b030b402de170e00b7814e802de019a00b78108802de0eae00b78264802de098e00b7825e802de023600b78289802de0a2a00b78067802de0dbe00b78587802de09fa00b78283802de117600b78473802de070e00b781c4802de12fe00b780a4802de044a00b7854b802de157a00b7855c802de155600b780cb802de033200b78119802de175e00b78469802de045600b7839b802de0d7e00b78345802de091200b78459802de081a00b78204802de07ee00b782c6802de04ae00b78207802de0fa200b7805b8054e165a015385628054e07f60153845a8054e075e015383198054e1196015383ea8054e056e015382128054e0e6a0153812d8054e022e0a3880a4c22f4029308bb00a4c0d24029300bb00a4c0d640293035d00a4c0434029306c300a4c0b14029302c300a4c0f1c0293024300a4c22bc029308b100a4c0924029304a300a4c250c0293016304214046e170e011b80668046e097a011b83ab8046e0a2a011b827e8046e019e011b836f8046e053a011b85d78046e117a011b845d8046e037a011b85aa8046e0d2a011b81148046e0e7e011b805d802fa019b0b870066c033c019b06df0066c0a74019b0ac10066c22f4019b08bb0066c0564019b00bb0066c02d4019b00bd0066c046c019b08b30066c17d4019b02b70066c0334029303b500a4c0bcc029302f900a4c1bdc0293042500a4c232c02930b6f053a4033e170e00cf845e8033e117600cf80e28033e037e00cf855581b72019b0b870066c0564019b011b0066c22cc019b05f50066c0adc019b05bb0066c0334019f06fb0067c1014019f060b0067c22ec019f08bd0067c02ec019f029d0067c033c029306c100a4c18ec0293073f00a4c2b74029306cd036e4033e170e00cf81198033e02b200cf808d8033e116600cf82fa8033e056e00cf82dd8033e019a00cf837d8033e080a00cf83058033e081200cf8067805260c8a014985bd8052611760149845e80526017a0149805a8052601760149814e805261582014985d78052611a6014980a48054e14ee015380a9807760d3a01dd832080776086a01dd82528077603ba021d80de80876174606dc80eec2e1c03bb04a700eec0adc03bb05bb00eec08ac03bb020d00eec2ba403bb0aa900eec1b1403bb093100eec0ffc03bb035100eec0d4c03bb03df00eec122403bb015b044240526170e014985d78052611a601498253805260732014980ac80526023601498459805260bea0149815b80526117a0149845d8052601720149805e80526016a0149805d80526019a0149814e8052615820149811580526004a014980a4807760dba01dd80de80776155201dd853a8077607fe01dd846580776091201dd807a80776084a01dd84d3807760dee01dd80af825da029304a300a4c129c0293039900a4c17540293038300a4c08a402930aab00a4c074c0293064f00a4c16840293070b00a4c0ffc02930b6f00a4c0d8c0293048900a4c034c14dd011b85c38046e117a011b845d8046e02b2011b805c8046e017a011b805d8046e019a011b80678046e053a011b85608046e175e011b84698046e0456011b82068046e0812011b82038046e0b1a011b808d8052602a6014980a48077606ea01dd81bc80776037e01dd80de8077604c201dd836f807760dba01dd820c80776046601dd856380776045201dd80e980776072201dd81c7807760e7e01dd82998077603c601dd82c1807760fc601dd811f8077609ee01dd811a8077603ba021d83eb8087607ee021d810080876094e021d810e809660df60259853b80966080a02598251809660c16025982dd80966130a0259820080966020e0259807a8269a043b05a1010ec0f4c043b03b5010ec1994043b0245010ec11f41481) (ReplayFast.packedGroup 3 0xcf85c38033e05f200cf815e8033e0dea00cf81228033e080a00cf82128033e0c1600cf837b8033e081200cf815b8033e081a00cf82fa822ca019b08bd0066c22ec019b00b50066c104c019b02330066c1ccc019b045b0066c2e24019b03990066c239c019b03870066c1a74019b0b4d0066c0be4019b02f70066c0af4019b03890066c2bbc019b0aad0066c02e4019b00b70066c1e9c019b049f0066c0334019f06c90067c2b0c019f0b010067c0ea4019f03a70067c2d44019f08d30067c1f2c019f01670067c04e4019f04870067c235c019f056d0067c0494019f03ed0067c186c048100cd8119803360e6600cd822d803360f4e00cd824f80336117a00cd845d80336016a00cd8209803361712))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11b00acc20ac02b3049300acc127402b3020b00acc219402b30ac500acc01cc02b30acf034940496170e0125845e8049611760125805a804960bea0125853a80496056e0125846580496084a06f6808dc1a740237062f008dc0f1c023702f9008dc22cc0237040d008dc10240237040b008dc1634023703c9008dc067c0237094d008dc2664116d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x409008dc1634023703c9008dc136402370213008dc0be40237062f008dc2534023702bd008dc182c02370405008dc1a74023703c7008dc0b24023702c3008dc0b140237) (ReplayFast.packedGroup 0 0x23708b3008dc10340237))))))
def a3 : List (Nat × Nat) := [(91,0x37419c09d), (102,0x10007803ac19c0c804e824010c06602780b4024005), (103,0x7303381200660278048020005), (141,0x19c823c0fe06502a814e09e04c023010c04f01f00b4024005), (146,0x19cc1cc0ce06401980c804f), (164,0x3f81c00ce06402b013c090043019c040012), (169,0x1a6c1fc0fc07803981c00ce04f024010c06602e015809e04c0168080024004)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x350085c279c0217005f0085c22fc0217084f0085c128c02170493049940356015200d580b680356105600d581e182e3200eb0b87003ac2b1c00eb08bb003ac0e6400eb08e7003ac0e1c00eb0b4d003ac22f400eb00bd003ac025c00eb03f5003ac1bec00eb0405003ac2ab400eb00b5003ac104c00eb0653003ac08cc00eb00b7003ac22cc00eb040d003ac102400eb058d003ac182c00eb0345003ac16ec00eb06fd003ac0adc00eb045b003ac2e2400eb0421003ac05c400eb00fd003ac01d401ab0503006ac141c01ab04c3006ac14d401ab07f5006ac0f6401ab08b5006ac22dc01ab020b006ac100401ab04a1006ac16bc01ab04ff006ac11b401ab00a9006ac05b401ab010f006ac20ac01ab05a7006ac0f0c01ab0a5b031c401d6170e00758563801d61176007581cc801d611ce007581c3801d6169a00758459801d6081a00758204801d60b1a0075845e801d6016a00758209801d61712007580b8801d6017a007581fa801d60df600758202801d60c16007581a6801d6080e00758577801d6155a00758574801d6016e0075803a80356074e00d580f180356075a00d5856180356085200d5859e80356093e00d5828880356116a00d582508035601aa010b82178042e09b2010b80858046e0992011b825e81f4a021706c90085c14dc02170acf0085c1fac02170ac50085c1ffc021707c70085c082c0217019f0085c16bc021708b70085c137c118900d5845d80356071600d581c280356071200d5828e8035602b200d58364803560a6e00d58567803560fd600d583ff8035602fe07b8803ac2e1c00eb08bb003ac0e1c00eb0b4d003ac22cc00eb040d003ac102400eb058d003ac03f400eb08bd003ac02f400eb03f5003ac1bec00eb0405003ac182c00eb05bb003ac0adc00eb0345003ac0ba400eb02e3003ac0b9c00eb0407003ac0e0c00eb0ac1003ac194c00eb00b5003ac02dc00eb020d003ac059c00eb0075006ac147401ab0b65006ac0f6401ab08b5006ac100401ab04a1006ac13fc01ab046d006ac046c01ab0639006ac0cb401ab032b006ac169c01ab0103006ac042c01ab082b006ac21cc01ab020b006ac0fe401ab052703fa401d611760075845e801d6017a007581fa801d6116600758206801d6081200758203801d6070e007585a6801d60b1a007580b3801d60df600758202801d60c1600758174801d605ca00758217801d600ea00d584fa822da00eb0b87003ac22ec00eb0387003ac2d3400eb08b3003ac103400eb0409003ac163400eb0407003ac22f400eb00bd003ac0fd400eb06fb003ac10bc00eb04d9003ac101400eb060b003ac16ec00eb02b7003ac0d1400eb02e9003ac0b9400eb02e3003ac0b9c00eb0383003ac2b0400eb0653003ac02d400eb00b7003ac083400eb015b003ac22d400eb04a1003ac046c00eb0651003ac18e400eb032d003ac035400eb05a5003ac1f5c00eb019f003ac2b3c00eb040b003ac29dc00eb0493003ac002c00eb049d003ac219400eb0075044f40356170e00d5837d80356080a00d58204803560c1600d582dd80356069a00d58203803560a2a00d5810d803560a6e00d58299803560a7600d581ec8035614ee00d5821480356081600d582008035601aa016b824e8294202cf020100b3c009402cf07d700b3c14dc14ed011b82508046e042e011b83ac8046e082e011b821c8046e0236016782f78059e0402016780128059e015a016783eb8059e12620167810d81a1202b704cb00adc2ac402b707e700adc1f0402b701b3035a4046e0942011b85c08046e015205ee804bc22ec012f0399004bc239c012f0387004bc0e24012f02bd004bc0be4012f069d004bc2b1c012f0125004bc22cc012f040d004bc0334012f009700fa40336096a00cd80f281f6a012f08bb004bc0e64012f08e7004bc0e1c012f069d004bc2d34012f02f9004bc0494012f08b3004bc1034012f0409004bc1634012f062f004bc0f1c012f02c7004bc0b0c012f038b004bc0e24012f0aad004bc02dc012f094d004bc0334012f0097008dc0f24023700cf008dc22dc02370535008dc0f8c02370473008dc11d402370561008dc1ad40ff100cf826c8033e09be00cf801a8033e133200cf802f8213a012f00cd004bc0be4012f08bb004bc0e64012f08e7004bc0e1c012f069d004bc2d34012f0125004bc22cc012f040d004bc1024012f058d004bc18bc012f094d004bc08cc012f0733004bc116c012f08d7004bc22f4012f00b5004bc104c012f0b89004bc0e2c012f0385004bc0e24012f0aad004bc02dc012f051d004bc2d94012f08b5004bc0564012f08b7004bc025c019f00cf008dc11bc02370471008dc11cc0237060f008dc2b8c0fe900cf828e8033e0d3a00cf85638033e0d9600cf840a8033e0bf600cf80c28033e0a6e00cf85678033e07f200cf859b8033e172e00cf847d8033e0ad600cf854c8033e046e00cf81d68033e02d600cf840881e62012f051d004bc0af4012f040d004bc1024012f060b004bc1014012f02c3004bc0b14012f08bb004bc0e2c012f0385004bc1544012f06cb004bc2054012f017f004bc0614012f00cf004bc0fe4012f04a3004bc11f4012f056b004bc025c0d2100cd81cc8033605f200cd8092803360d3a00cd856380336117a00cd845d80336016a00cd820980336046600cd83998033608b600cd85c48033611ce00cd81c380336169a00cd845980336081a00cd8204803360b1a00cd80b880336071600cd81c280336071200cd857780336155a00cd805b80336023600cd828e8033616ca00cd80ac803360f7200cd82a8803360a7600cd836580336035200cd80bf80336019a015b80f182c4202b3051d00acc14d402b3055f00acc0f0402b3081500acc0614119d011b81098046e1166011b82068046e0812011b82c68046e0d3a011b81638046e0586011b81e48046e09b2011b808d8056600be0159803b8056602b2015b82058056e033e015b845b8056e09be015b801a8213a02b302c900acc0b0c02b3049300acc127410c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xfd8119803f6117a00fd805d803f6016a00fd803a803f601fa010b82098042e0582010b815d8042e05c2010b82f48042e0bf2010b85c98042e056e010b80548042e0d6e010b843c8042e173e010b811d8042e160208108079c081401e703990079c239c01e702250079c2b0401e708bd0079c22ec01e706bf0079c163c01e700bb0079c02f401e706d50079c17d401e701250079c025c01e702b70079c0ffc01e703450079c168401e702970079c0fd401e70b7b0079c13fc01e7046d0079c03cc021704330085c1b0c021706fb0085c10140217060b0085c10240217040d0085c18d4021706370085c1284021701570085c0354021708790085c02540217063f0085c06140217042f0085c137c0217) (ReplayFast.packedGroup 2 0x3f6170e00fd8261803f6117600fd81cc803f611ce00fd81c4803f6070e00fd8066803f6043e00fd859f803f60a6a00fd8556803f6016e00fd8283803f60a0600fd83fc803f607b200fd83fa803f6041600fd8079803f6116a00fd8459803f6081a00fd81fb803f6094200fd8560803f615d2))))
def a4 : List (Nat × Nat) := [(58,0x67208003f81d60ce06402bc13a086033013c05a012), (75,0x2000eb067032013a086033013c024005), (102,0x2000ff07b03ac1bc0af), (103,0x17806e01f00c805001c008), (106,0x4ec10007f02f016c09e03e01d808003e01a), (121,0x33984001fc0eb07003381900ba05b02b013a09504300f803e01a), (126,0x8003ac19c0c805f82bc13a08603f813c04001f), (173,0xdc05f02ec16e0aa04e8260118086)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b844a805ae0af2016b8243805ae127a016b85ad8210202cf0b8700b3c056402cf022d00b3c22ec02cf013f00b3c0bdc02cf069d00b3c2dcc02cf03b700b3c0fec02cf06df00b3c239c02cf064900b3c0e2402cf00f100b3c03ec02cf08b100b3c092402cf04b500b3c12b412fd015985c380566117a0159845d805660382015980de80566027e0159836e8056605e60159817b8056604520159832482ca202270b870089c22f40227011b0089c22ec022709e70089c20bc022708310089c0f1c0227022d0089c0ccc0227011300acc03dc02b300fb00acc055402b3015900b3c059c02d7013f00b5c0c9402d7031b00b5c232402d7075700b5c099402d7026300b5c109402d7064300b5c0fec02d705d300b5c0adc02d7012100b5c0dd402d7037700b5c2d2402d700b7040540486170e01218208804861166012182068048608120121830580486080a012181e38048604020121845e804861176012182098048605fa0121818080486060601218312804860e720121812d804860dee01218119804860706012181cf80486073a012181d28048602d6012182bc80486004601218207804860cfe0121858b80486172e01218292804860a660121857280486160e0121839a8048616fe012180908065e1736079080b5c2e1c02d70aed00b5c1b1c02d70acd00b5c15d402d70a9500b5c085c02d70b5300b5c26e40f610159845e8056606660159807d8056602aa015981e38056604020159845d8056606de015980e08056600520159835f8056602b2016b8459805ae11c2016b8206805ae16d6016b8204805ae0af2016b830581012027f0ac1009fc0fd4027f010d009fc10dc027f06fb009fc24e4027f0405009fc0884027f060b009fc1afc027f0409009fc22cc0819011385c38044e045a011381e38044e117a0113845d8044e0226013f8191804fe0452013f8078804fe0dba013f80e3804fe0712013f80e2804fe037a013f81fa804fe02ce013f8086804fe0dbe013f835f804fe0df6013f839b804fe1166013f8202804fe081a013f8204804fe0c16013f8147804fe095a097e8089c22f4022703330089c08b4022703c70089c0804022701550089c05ac022700290089c2b04022703f50089c044c027f010d009fc1bec027f0437009fc1014027f0939009fc182c027f0221009fc1024027f06bf009fc22cc0819011385c38044e117a0113845d8044e064a011381708044e0636011384648044e04d2011381328044e084a011383218044e07f6011382e98044e08220113815b8044e0226013f8209804fe037e013f80de804fe1692013f836f804fe0dba013f805b804fe155e013f856c804fe03e607fc8089c2e1c022708b30089c22f4022708bb0089c0bf4022703010089c1894022707390089c096c022706f70089c0e840227039f0089c1f2c022707db0089c08ec022701eb0089c07dc0227023f0089c12a4022708d30089c22d4022707350089c122c02270113009fc1d6c027f0879009fc04fc1099002985c3800a6078e00298100800a6117a0029845d800a60392002981b9800a603820029836f800a60d7e00298459800a6081a00298204800a60c1600298202800a602da0029837d800a6076a00298470800a60052019782bc8065e081e0197829b8183a02db0b8700b6c22f402db08bb00b6c071c02db01c100b6c2ba402db06b900b6c0adc02db01c900b6c1b7c02db023300b6c0c9402db08c900b6c109402db03fb00b6c1ce407e5016b85c3805ae078e016b8100805ae117a016b845d805ae02ce016b80e3805ae06de016b80e0805ae15d2016b835f805ae0d72016b8459805ae056e016b8206805ae0d6e016b8204805ae0842016b8305805ae096a016b8202805ae081e016b8011805ae16d6057880b3c2e1c02cf08bd00b3c0ccc02cf022d00b3c0f1c02cf050700b3c13dc02cf08bb00b3c2b0402cf03f500b3c059c02d7037500b5c06fc02d701bd00b5c0ddc02d703bd00b5c1b7c02d706dd00b5c04f402d700d700b5c2b6402d7022900b5c0adc02d700f700b5c055402d706b700b5c1b4402d7042100b5c02dc02d70aaf00b5c07cc0ff9016785c38059e117a016781998059e045a016782838059e09ee0167845d8059e0d7e016784598059e081a016782048059e02b2016780b3805ae0646016b8114805ae01e2016b837d805ae0dba016b8202805ae0c16016b8144805ae0d02016b854b80f6202cf0b8700b3c1afc02cf08b300b3c103402cf040900b3c2ba402cf03c700b3c080402cf08bd00b3c22ec02cf015500b3c182c02cf040500b3c1bec02cf032500b3c0c6c02cf08c900b3c09a402cf026500b3c109402cf064300b3c0fec02cf04b500b3c12bc02cf05d300b3c0fcc02cf025d00b3c0adc02cf062500b3c1ce402cf002300b3c1bdc02cf025b00b3c08cc02cf057900b3c0e8402cf039f00b3c1b1c02cf07cb00b3c085c02cf039700b3c1f141695015985c3805660d7e0159845980566081a015982048056615d20159845e8056606660159811680566078e015982838056609ee0159807b8056601f6015980aa805660c1601598202805660df601598192805661192015980858056604c6015982128056607f60159845a8056607e601598261805660c4a0159812e8056604b6015980118056616160159854a815e202ab0b8700aac16ec02ab028700aac0adc02ab03d103214046e05aa011b8168820ba02170b870085c141c0217021f0085c13dc02170ae90085c22f4021708bb0085c0c8c021702df0085c0c94021702dd0085c0b840217031b0085c2324021702650085c1094021706430085c0fec021705d30085c0fcc021702b70085c0bf4021703010085c1894021705b90085c1bdc021707030085c096c0217039f0085c0e9402170b610085c0554021702670085c1444021701210085c2a0c0217022d0085c03dc021702630085c2c2c02170a950085c092c0217047b0085c15ec021701370085c04fc0217082f0085c222c021702010085c008c021702150085c2e5c081d) (ReplayFast.packedGroup 3 0x8d836f802360452008d83188023605ea008d815a8023607e2008d80f9802360c9e008d81af8023606ae008d81ac802361196008d81198023615d2008d835c80236056e008d83a5802360b72008d835f802361166008d8116802361132008d806b80236023e008d835280236095a008d839a80236011a016b8315805ae0fb2016b845a805ae0a0e016b825a805ae0c46016b8599805ae081e016b8044805ae0276016b8267805aa011b0a930046c2bac011b02330046c1034011b04090046c0e9c011b01e50046c103c011b04cf0046c0fac011b00890046c0234032f013b00cbc05ac032f0b3300cbc2b0c032f04bd00cbc07fc032f06830394405ae170e016b8574805ae0446016b854a805ae0af6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11f836e8047e0392011f836f8047e03e6011f85758047e1532011f808f805ae0d52016b84af805ae0d82016b80f0805ae095e016b810b805ae154207e2808fc2e1c023f0223008fc08bc023f05b9008fc1cd4023f07d3008fc143c023f06c7008fc20dc023f049f008fc05040af5008d85c380236117a008d845d80236038e008d836e802360392) (ReplayFast.packedGroup 0 0x11f85c38047e117a011f845d8047e038e))))
def a5 : List (Nat × Nat) := [(20,0x6702f810e04e011007c01e006), (70,0x35895f8aa80ce064021c0fc06002f815809c03e010006801c00b), (133,0xc400ce06402fc0fe04e01d808003e013), (137,0x47819c03e010007c034016), (141,0x47808e03e010007c034007), (143,0x1c0c1fe0de068833819008703901b80d006102e0160044020), (144,0x1d08e0669a070837819c0c805f028010c07f03201800b404e011008003e00f), (159,0x6702180ac04e011004800c004), (170,0xce02d015809c023), (172,0x3381920560270088024006), (179,0xce043017c0ac04e011007c024006), (182,0x67021c09c013)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8bb007bc071c01ef01c9007bc1b7c01ef0233007bc2ba401ef06b9007bc0adc01ef074b007bc1b7401ef0aeb007bc0dbc01ef0371007bc1afc01ef08b3007bc103401ef0409007bc182c01ef0405007bc08b401ef00f700a6c035c029b0a9300a6c058c029b057900a6c0534032f072500cbc1b04032f0aff00cbc13d4032f021700cbc2b0c032f09cb00cbc12f415e9014d85c38053615d2014d845e805361176014d80e3805360d72014d815b805360392014d836f805360dba014d8575805360d7e014d8459805360a22014d823d80536029a0197841e8065e053e0197809a8065e03f2019784258065e109a019783fe8065e024e0197811a8065e0326019782f98065e15ea0ac280b1c12e402c7078b0407405360a22014d81b48053606ca014d81b18053606ce014d823d80536107a014d805280536026a014d80a58053610f2014d84f980536109a014d84418053609ca014d83b780536046a014d81568053611e203f8808fc2e1c023f0369008fc0d9c023f08bd008fc0c0c023f0301008fc0bf4023f08bb008fc071c023f01c9008fc1b7c023f0233008fc2ba4023f06b9008fc0adc023f074b008fc0dc4023f0373008fc1afc023f08b3008fc1034023f0409008fc182c023f0405008fc08b4023f011f00a6c08dc029b014d00b1c0abc02c700f700b1c035c02c70a9100b1c2a5402c7073500b1c15e402c7012700b1c11ec02c708a700b1c103c02c700a500b1c2e5c02c701af00b1c085402c7088b045a40536170e014d854c805361536014d845d80536117a014d80e4805360dbe014d80e3805360dba014d8575805361166014d8206805360812014d830580536080a014d80f9805360fc6014d810a80536029a0163839a8058e02c6019783ec8065e0c56019782828065e0a0e0197845a8065e12b2019784458065e0af2019780528065e08f6083c80b1c2a6c02c708bb00b1c13ec02c704fd00b1c12b402c7095903e940536170e014d845e805361176014d80e3805360dba014d80e4805360dbe014d83548053612be014d836080536095e014d810b82a82023f0b87008fc2a64023f0365008fc0d9c023f0ae9008fc22f4023f08bb008fc071c023f06b9008fc0adc023f01c9008fc1b7c023f06dd008fc2bac023f0229008fc0dbc023f0371008fc0dcc023f06bf008fc22cc023f040d008fc1024023f060b008fc1014023f022d008fc047c029b03f100a6c07cc029b014d00b1c1c9402c706a900b1c257c02c706c100b1c078402c704af00b1c085c02c70aa103f140536170e014d836e8053603e6014d81198053615d2014d835c80536056e014d83a5805360d6e014d835f805361166014d8206805360812014d830580536080a014d811c80536029a0163806b8058e0fa6016382878058e0406016383638058e16d60163824f8058e033e016384258058e081e0163809d8058e00f6084480a6c2e1c029b0a9700a6c2a64029b036900a6c0d9c029b08bd00a6c22ec029b04ad00a6c2a54029b057900a6c11ec029b083d00a6c0294029b013500a6c212c029b055700a6c121c029b087900a6c1d34053d011f85c38047e0466011f85748047e0d72011f815b8047e0e96011f807b8047e01ae011f85488047e152a011f839a8047e0af2011f82888047e08f6011f841e8047e02c6087c8046c2e1c011b08bd0046c22ec011b01c70046c0724011b06df0046c08cc011b0ae90046c1ae4011b02b70046c1d2c011b05b90046c1b74011b02290046c0dc4011b03730046c0b74011b06bf0046c22cc011b040d0046c1024011b060b0046c1014011b06fb0046c016c011b022d0046c0cdc011b08cb0046c18c4011b064f0046c0d64011b03570046c0d7c011b008d008fc08f4023f00f7008fc1ab4023f011f00a6c088c029b0a9b00a6c2a64029b0a9100a6c2a54029b073500a6c15e4029b051100a6c11ec029b057b00a6c04d4029b013b00a6c2104029b0a8100a6c2d6c029b040f00a6c0fdc029b08fb00a6c06ac029b053904034047e170e011f845e8047e1176011f80e38047e0dba011f85498047e1196011f80e48047e0dbe011f81b88047e06e6011f80a68047e023e0197847c8065e101e0197827b8065e09f6060e80a6c2e1c029b08bd00a6c22ec029b01c700a6c1b74029b0a9300a6c0bd4029b01c900a6c1b7c029b0aeb00a6c2ba4029b06b900a6c0a9c029b057d00a6c1b04029b0aff00a6c272c029b021700a6c2b0c029b04bd00a6c12e415e9011f85c38047e0d7e011f84598047e081e011f845e8047e1176011f80e38047e0dba011f85498047e047a011f815a8047e0392011f836f8047e15d6011f81148047e081a011f82048047e0c16011f85748047e0a22011f82678047e0b02011f83578047e0276011f82798047e1122011f84e58047e046a011f825e8047e1586011f83948047e03fe06b08046c2e1c011b08bd0046c0cdc011b08bb0046c0724011b06df0046c071c011b06dd0046c08a4011b064f0046c0d74011b035f0046c0d5c011b03590046c18c4011b032b0046c0c9c011b02f50046c0ca4011b08cb0046c0ad4011b02330046c2ba4011b06b90046c0adc011b074b0046c1adc011b05b90046c0dbc011b03710046c0dcc011b02dd0046c1afc011b08b30046c1034011b04090046c182c011b04050046c1bec011b005b0046c08b4011b03f10046c07cc011b008d008fc047c029b016b00a6c1cd4029b050f00a6c065c029b019f00a6c103c029b04cf00a6c0fac029b019900a6c04ec029b014d00d4c13f40353065700d4c220c0353097f00d4c1d8c0353040300d4c079c03530035045b4067e03ca019f83078067e09f607d880ccc2e1c0333050f00ccc1094033306b700ccc16e4033304cf00ccc0fac0333013b00ccc195c0333089100ccc15e4033306d300ccc1b1c033307ed00ccc1e2c03330abb00ccc14940e85019785c38065e096a019782e68065e081e019782bc8065e099e019781f58065e0276065680b5c257c02d70aff00b5c078402d704a900b5c14140fa9) (ReplayFast.packedGroup 3 0xf7817f803de060200f78181803de0c4a00f78226803de023e00f7807b8052e07e2014b80f98052e02d6014b839a8052e029a014b806b8052e0a1e014b80a58058e0af2016383638058e0b9a016383c58058e093e016380cf8058e0fb2016382078058e046e0163803d8058e10960163809d827b20297036900a5c0d940297036300a5c0d9c0297047b00a5c20f4029700a500a5c04d40297014b00b1c212c02c7084d00b1c220c02c7023700b1c08d402c702ad00b1c1f8c02c704b300b1c085402c7062b00b1c222c1169014d85c3805360dba014d854980536095a014d859980536101a014d828380536097e014d84bf80536085a014d83de8053603ce014d801a822da01ef0b87007bc22f401ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8d845d8023602b2008d8574802360d7e008d845980236081a008d8204802360c16008d8202802360df6008d80b3802360392008d80e38023606e6008d81b88023606de008d836f802360dba008d835c802360466008d81148023615d6008d815b802360e96008d81da80236011a00f781fd803de07aa00f781eb803de07e600f78321803de05fa) (ReplayFast.packedGroup 0 0x8d85c3802360226008d802d80236045a008d845e80236066e008d816e802360236))))
def a6 : List (Nat × Nat) := [(70,0x11e067017c09c03e011008003e01a), (207,0x7f83e81d60de05f02bc14c08e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23845e8008e02260023819b8008e05ba0023808d8008e11760023802d8008e1056002381008008e078e002380118023602b2008d809f802360d7e008d81b7802360052008d845980236081a008d8204802360c16008d8202802360df6008d84708023616d605788011c2e1c004702010011c22f4004703370011c0b740047020f0011c22ec004703d30011c16ec004702870011c0554004702b70011c190c004702290011c18cc0047041b0011c0fec004701c70011c0714004701bd0011c1044004706df0011c22cc00470aef0011c1034004704090011c101c0047008d0011c09ec00470add0011c2b6c00470ac50011c02ac0047054b0011c14e400470a770011c008c050500ab8581802ae15b600ab8587802ae12d200ab826681f0a011b0b870046c081c011b02010046c22f4011b03370046c0554011b08bb0046c0a1c011b06430046c16ec011b02b70046c106c011b01c70046c0e24011b01c50046c06f4011b008d0055c0a3c015700f10055c1b7c01570aef0055c18cc015703fb0055c104c015703010055c0bfc015702fd0055c1044015708b30055c08a40157034d0055c1094015703490055c0d14015702e90055c0b740157020f0055c047c015707010055c13fc015708350055c04140157010f0055c0504015700e50055c127c015700ab0093c287c024f084d0093c1414024f02370093c049c026702350099c103c02670ac70099c2c7c026707e30099c22d40267023b0099c128410f100e585c380396117a00e582dd80396056e00e583198039607f600e582098039605fe00e5817e80396051e00e5827f80396106a00e5808780396021200e5808080396082200e5845980396081a00e5820480396080e00e5857780396060600e581a680396069600e582ee80396068a00e5837e80396069200e5822d80396084e00e583938039607a600e581748039605ca00e5815f80396040200e581458039615fe00e58072804ce083e01338099804e604a6013985a1804e6046e013980f1804e605060139825281812026702170099c22cc0267040d0099c128c0267083f0099c07fc026705d10099c02dc02670b2d0099c147c026708b50099c187c026704a1043c4039609fe00e585748039601ca013380a8804ce14c6013384d9804ce046e01338185804ce168601338099804e614ee0139801182172023f0b87008fc085c023f05bb008fc0adc023f0633008fc0fec023f0411008fc22cc023f040d008fc1024023f0407008fc22f4023f08bb008fc071c023f01bd008fc0714023f06df008fc2bbc023f0413008fc0c04023f02fd008fc0d34023f034b008fc1774023f0345008fc1bf4023f0349008fc116c023f0427008fc1094023f03d3008fc0afc023f00fb008fc1234023f00f7008fc0a2c023f0aff008fc2a44023f0681008fc2d9c023f0507008fc12e4023f0729008fc2694023f0a77008fc006c173100fb85c3803ee117a00fb845d803ee038e00fb80de803ee038a00fb836f803ee15de00fb820f803ee156a00fb8580803ee07b200fb84c9803ee0e9a00fb8289803ee097a00fb854d803ee102200fb83e1803ee07620ac4807bc127c01ef0913007bc045c01ef01390426403c6170e00f182dd803c6056e00f18319803c607f600f18208803c6116600f18206803c6117a00f18209803c6060200f1817e803c60dbe00f181a5803c60bba00f181a2803c60dfa00f181a4803c608b600f181a6803c6047e00f18355803c607ee00f18078803de0e6e00f7827a803de09de00f78214803de11a600f7824f803de122600f7808b803de0272084c8078c2e1c01e304f70078c08fc01e304770078c22f401e303010078c0bfc01e302fd0078c16ec01e302b70078c18cc01e303fb0078c104401e308b30078c0d3401e3034b0078c177401e303450078c1bf401e303490078c116c01e304270078c0ba401e308350078c041401e3010f0078c053c01e3015f0078c02ac01e3028b0078c13b401e304f10078c234c01e304030078c039401e309f30078c054401e304a70078c252401e308b50078c20ec01e302850078c050c01e303c10078c06cc07f100ab85c3802ae117a00ab8181802ae060200ab82dd802ae056e00ab8319802ae07f600ab8208802ae116600ab8172802ae05c600ab824f802ae143e00ab842f802ae046e00ab8093802ae04f200ab84118103a011b0b870046c16ec011b02b70046c18cc011b03fb0046c1044011b08b30046c1034011b08bd0046c22ec011b02870046c190c011b03370046c106c011b01bd0046c104c011b02ff0046c0bf4011b01c50046c071c011b034d0046c1094011b034b0046c1774011b03450046c1bf4011b03490046c116c011b008d0055c08fc015704ad0055c12a4015704b10055c1aac015707010055c10a4015708d30055c0fdc015708350055c041c1225008d85c3802360b76008d815b802360c66008d81fd802360822008d845980236081a008d820480236080e008d845e802361176008d8143802360c86008d819b802360836008d80de802360826008d8181802360602008d80e2802360dbe008d81c3802360712008d80e3802360e4e008d81748023605ca008d81718023605ce008d81008023612fe008d806680236167e008d825780236096e008d81418023607ee008d845a80236116e008d801180236094a008d8250802361112008d801a8023604a6008d805580236085e008d85b58023610be008d80bf809e200b70b87002dc177400b708bd002dc044c00b70337002dc22ec00b7022d002dc016c011b008d0078c0b9401e302e90078c0d1401e303490078c0d2c01e3034d0078c16ec01e302870078c055401e306fd0078c116c01e304250078c0adc01e306430078c03c401ef00fb007bc0cf401ef0427007bc1c0401ef0633007bc106c01ef0421007bc12b401ef03fb007bc071c01ef0389007bc071401ef01bd007bc104401ef06df007bc22cc01ef097f007bc033401ef040d007bc2cfc01ef04af007bc0a0c01ef03f7007bc26ec1169) (ReplayFast.packedGroup 3 0xc5002dc22ec00b700b5002dc072400b706df002dc02ec00b701c7002dc1b7400b70229002dc193c00b70a75002dc22cc00b7040d002dc102400b7060b002dc101400b706fb002dc1eb400b7036f002dc080c00b706c7002dc2dac00b7005b0046c0ed4011b05a10046c18bc011b069d0046c2534011b01e50046c14dc0d4d005b85c38016e1176005b81b78016e0406005b85b58016e117a005b80e38016e0dba005b80e48016e0dbe005b802d802360436008d829b802360a86008d8207802360cc6008d803d802361452008d84228023603fe008d800c802360276008d8218802361316008d85d08234a00b70373002dc183c00b7040f002dc28a400b701ff002dc006400b70959002dc13240861))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x40d0072c0dcc01cb09530072c183c01cb03f70072c13ec01cb021b0072c14cc01cb053b0072c2d6c01cb06630072c19dc01cb01350072c26ac01cb098b0072c01f401cb08d30072c22d401cb01f10072c2acc01cb0b0104ad40236045a008d817c802360c5e008d834e80236129a008d80f98067a00b70b87002dc117400b703cf002dc22f400b7) (ReplayFast.packedGroup 1 0x72c2e1c01cb06f50072c1bec01cb08bd0072c22ec01cb00b50072c072401cb06df0072c02ec01cb01c70072c1b7401cb02290072c193c01cb0a750072c22cc01cb))))
def a7 : List (Nat × Nat) := [(17,0x47819c04e01f008003e01a), (45,0x19c0c8048823810e05f02b013c07c02200f8068024006), (70,0xeb06d82f814c08e02f813c03e005), (85,0x7583681900b00568278136086), (114,0xafc0ce06402f815e090047021c0dc056028013c09402000d004801c00b), (123,0x2000fa071034014005a023), (125,0x76b08003841b40d7067027811c07c), (143,0x8003841b40d7067027811c07f02700b4046012)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1430076c101401db01190076c15e401db06e30076c1c6401db05370076c1ca401db09250076c034401db00210076c278c01db08b50076c1be401db02150076c251401db06ef0076c12e401db09b90076c159c01db00ed03c14052e05d6014b85748052e0dfa014b82ee8052e0ca6014b83ae8052e026e014b80818052e011e014b820a8052e0baa014b84598052e081a014b82048052e16ea014b83be8052e0e66014b82078052e09a2014b82678052e0252014b840f8052e0c16014b82028052e0df6014b80a18052e0232014b84518052e0d46014b85228052e08c2014b84248052e0892014b8286824ea0287073300a1c1bf40287041500a1c1754028708b300a1c10340287040900a1c182c0287040500a1c15e4028705dd00a1c0fdc0287071b00a1c29fc028704b900a1c1ca4028700d1037c403d60dfa00f582ee803d60ca600f583ae803d6011e00f5802e803d608a200f5820a803d60baa00f58459803d6081a00f58204803d616ea00f58399803d608f600f584e2803d6107a00f580a5803d60e4e00f5837d803d614f200f58305803d607ee00f5807a8050e07e6014380a180536081e014d82688053602520b84807ac2e1c01eb047b007ac04dc01eb0103007ac1bf401eb0415007ac175401eb08b3007ac03d4029b023f00a6c13dc029b09cd00a6c242c081d014b85c38052e0dfa014b82ee8052e0ca6014b83ae8052e0206014b80478052e08a2014b820a8052e0baa014b84598052e081a014b82048052e16f2014b82028052e0c16014b81718052e05ca014b81358052e081e014b80a18052e07e6014b80068052e060e014b832c8052e085e014b83398052e121a014b837c8052e09ee098c80a1c2e1c0287010300a1c0174028706fd00a1c17740287045100a1c1054028705d500a1c22cc0287040d00a1c102402870ae900a1c00740287098900a1c0c4c0287072900a1c0fdc0287061300a1c242c028706f900a1c13dc0287050700a1c243c02870709036e40506170e0141837e805060bba01418329805060eba0141822880506082a014182ea80506116601418206805060812014183998050607a6014183d6805060c1601418202805060af20141823e8050608f6014183bf8050600ba0141808180506140e0141841e8050601ea014181f98050613b60141818980506085a0141830980506131a06f8807ac2e1c01eb06fd007ac177401eb0653007ac1d7401eb000d007ac0c1c01eb042d007ac19cc01eb098d037c4034601ea00d182878034601a205e4809cc1ccc02730a03009cc28ec0f09013385c3804ce0842013382ce804ce0ea206c08093c144c024f02110093c141c024f04fd0093c07bc024f09810093c06b4024f022b0093c1f94024f020b043f40456170e0115800d8045608420115835b80456056e0115828a804560a260115827e80456082a011582e4804560eea0115837e80456084e0115820e80456120a011583a8804560a1e0115850d8045608a6011581158045601ce011584f080456082e0115811a80456022a012784088049e03da0422808dc1ca40237055d008dc017402370085008dc26140cf9011785c38045e06ee011781be8045e0e3e08ba8082c1d24152100f98253803e6131600f9808b803e602c209c08062c2e1c018b03f70062c13ec018b05150062c181c018b02550306402ee08a205dc8046c0b6c011b02d7033d401c6170e007181e9801c6081a00718204801c60c1600718207801c6090a007181fb801c608fa007180fd801c6076a0071807c801c608ba007181e7801c60b62007181dd801c6041e0071845d801c6117a00718546801c60d820071805d801c6016a007181b9801c606de007180e0801c60392007180e3801c60dbe0071836e801c60c9e00718581801c615d600718331801c614ea00718037801c600b60071802e801c6011e0071841e801c6170a0a068037c2e1c00df06df0037c01bc00e300710046c0854011b007f0046c1f8c011b08b50046c12bc0f9d00718282801c60a060071827b801c608e200718242801c60cf600718422801c603fe00718009801c601120071809d801c612d200718218801c6107a0071845a801c6016e00718408801c611a6007183b9801c6091600718425801c6118600718118801c600e206208037c141400df05030037c07e400df03b10037c22d400df08070037c01fc00df01ff033d4016e170e005b845e8016e1176005b80118016e016a005b80898016e066e005b80e48016e0dbe005b805d8016e038e005b836e8016e0452005b83278016e14ea005b84598016e081a005b82048016e0c16005b82028016e05ba005b808d8016e0df6005b83d68016e1056005b802d801be0dea006f822e801be079e006f8062801be045a006f81b7801be06e6006f8046801be076a006f8072801be081e006f8242801be01e2006f8360801be07ee006f8331801be00de0105811d8041603f2010580f680416116a010584698041600fe0105850e80416091601058057821da00df0b870037c1b7c00df0b030037c22cc00df040f0037c121400df040d0037c102400df060b0037c101400df0aeb0037c08cc00df0ae90037c22f400df08bb0037c02d400df00bb0037c01bc020b01ff0082c0b64020b00130082c2114020b04310082c0224020b00af0082c04ec020b00b70082c20f4020b08210082c1ff4020b0ac30082c064c020b07d30082c22d4020b07cd0082c234c020b04870082c122c020b084b0082c230c020b05f10082c08c4020b0a7d0082c01c4020b0449049d401be170e006f8459801be081e006f8242801be081a006f8204801be0dbe006f845e801be1176006f805a801be0176006f82b9801be0cf6006f802c801be0112006f809a801be042a006f803f801be07d6006f8410801be0fc6006f845a801be0f9e006f8290801be0fca006f81c9801be0326006f84ae801be0e52006f8469801be0d06006f82ac801be090e006f821d801be1096006f8460801be0462006f853e801be00de093a8078c2d6c1451) (ReplayFast.packedGroup 3 0x141845980506081a014185ba8050616f20141829680506099e0141831480506093e0141824880506081e0141845a8050607ee01418205805060de201418374805061216014183af8050609ee0141829a8050611aa0141845b8050614ee014080a1c040c028700a900a1c1bf402870b7900a1c2ba40287014b00a1c05340287014300a7c127c01d9014d85c380536082a014d82ea805361166014d8206805360812014d85ba8053607a6014d853b805360e32014d829b805360e52014d849280536116a014d829880536008e05bc8076c2e1c01db06e90076c2ba401db01030076c021401db00610076c1bf401db04150076c175401db08b30076c103401db04090076c177401db07330076c182c01db))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd1820680346081200d182ee803460dd200d1829b803460e8e00d183a0803460e5200d180688053e0df2014f83778053e0972014f848a8053e13d6014f85ac81b720297041500a5c1754029708b300a5c10340297040900a5c2dd402970b7900a5c1ccc0297057900a5c29dc0297040500a5c0f4c0c15014185c3805060dfa0141820a805060baa) (ReplayFast.packedGroup 0 0xd185c3803460dc600d1837e80346082a00d182ea803461166))))
def a8 : List (Nat × Nat) := [(45,0x47819c0c805f023810e03e011008003e01a), (55,0xce45f82d315f81e00ec073036c19c0ca05f82b815a0a604802200e206e02800f805e0200088038016004), (56,0x1880afc55406702b812008702f813c07c02c00f8068022004), (70,0x15f812006e02800f805e02000d8038016004), (93,0x1bb00be01f), (98,0xbf00fe05882b012007e02780c003a004), (104,0x7160b0033c1900af04881c40c801f), (118,0x1c5823e0cf05781c40c804d018008803e010), (120,0x155010e06e02500f805e02d00d004401c00b), (122,0x71608f833c0e2064010007c02200e), (124,0x1f40f407103701700a002d), (130,0x3c41c20d1), (138,0x1b142e00fe05081f80f8064030817809e02d00e804401c004), (139,0x10007883641920b0), (141,0x174023e09c04801b00a004f01800b4024004), (147,0x2380fd07603ac1760ad05080f003a00c), (153,0x73f07f03f416007e03901c0058022), (156,0x1c58ddc55408f017809e02f010007c03a00e), (160,0x1c5819e07103200c403e010), (161,0x71608f833c0e2064026807c02000e), (165,0x38b1bb0120010), (166,0x6ec2d404e819e0c9057808c03e010)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19382a28064e0e8e0193840f8161a02ff06fd00bfc177402ff002d00bfc141402ff021f00bfc105402ff05d500bfc22cc02ff040d00bfc102402ff0b7500bfc1df402ff073300bfc2e0402ff082b00bfc280c02ff08b500bfc014402ff072900bfc131402ff074700bfc22dc02ff014b00bfc16ac02ff026b0225405be170e016f8236805be0bba016f8329805be0b2a016f82f5805be0a0a016f827b805be0706016f81fe805be082a016f82ea805be011e016f8084805be1702016f82ec805be116a016f83c4805be0e1a016f847a8167202d70b8700b5c1bf402d7038300b5c0ff402d7021f00b5c2ddc02d70ae900b5c03b402d7050700b5c13dc02d7070900b5c1be402d7016300b5c11b402d705dd00b5c00b402d700e300b5c194c02d7059500b5c17ac02d7050500b5c105402d705d500b5c05ac02df066d00b7c176402df054500b7c13fc02df00c100b7c023c02df0b8100b7c22d402df078900b7c1c3402df08f502ce4030608da00c1837e803060bba00c18016803060ca600c182ca803060bd600c181c18030607fa00c18060805be044a016f85bb805be15d2016f8076805be082a016f82ea805be1166016f8206805be0812016f85ba805be0efa016f8399805be1706016f840e805be108a016f8065805be0286016f838d805be00f6057080b5c177402d7002d00b5c105402d705d500b5c22cc02d7040d00b5c102402d70b7500b5c1ccc02d7010300b5c042402d70a0300b5c2e0c02d7072900b5c121402d7074700a54058e08da0163837e8058e0bba016380168058e0bd6016385bb8058e15d2016380768058e082a016382ea8058e1166016382068058e0812016385ba8058e0e66016380688058e0cd6016382678058e02520163808482e0a02c30b8700b0c1bf402c3038300b0c0ff402c30b7700b0c2ba402c300ed00b0c141c02c304f700b0c1c2402c306f900b0c038c02c305dd00b0c194c02c3059500b0c17ac02c3050500b0c087c02c3041500b0c175402c308b300b0c103c02c300c100b0c089402c3040d00b0c102402c30b7500b0c1df402c3073300b0c163402c3094b00b0c12ac02c3076d00b0c142c02c308b500b0c22dc02c3015f00b0c058402c7059d00b1c143c02c704cf00b1c046402c7014b00b1c009c02c709a700b1c042414d901198543804660e8e011981fb804660b0e0119808c8284a02c305eb00b0c105402c305d500b0c22cc02c3040d00b0c102402c305dd00b0c055c02c304ff00b0c292c02c3085100b0c1ca402c3016f00b0c1d1c02c309a700a54057e0252015f80988167202a300e300a8c161402a3046b00a8c13fc0b39014382428050e0dfa014382ee8050e004e014380718050e0ca6014382ca8050e0bd6014382408050e05d60143820a8050e0baa014384598050e081a014382048050e16ea014383be8050e0e660143802e8050e011e014380818050e0ae60143841e8050e0b7e014383368050e10720143800b8050e0c16014382478050e080a0143837d8050e13b6014385c28050e1466014384a08050e025a0444807ac2e1c01eb06fd007ac177401eb0383007ac0ff401eb00c1007ac2ddc01eb0ae9007ac03b401eb0415007ac175401eb08b3007ac103401eb0409007ac2dd401eb08d1007ac242c01eb08b5007ac13dc01eb0507007ac142401eb04b5007ac1cc401eb0709007ac235401eb058d007ac1be401eb014b007ac114401eb0053007ac11b401eb00e3007ac009401eb058b007ac26c401eb00d1007ac055c0b3900ed845d803b6117a00ed80de81932018f0b870063c1bf4018f04150063c1754018f08b30063c1034018f05dd0063c0174018f09890063c0fdc018f090b0063c12d4018f04f70063c1cc4018f059d0063c14d4018f08b70063c141c018f021f0063c2344018f08b50063c2ba4018f04090063c0094018f04510063c2dd4018f01650063c1df4018f060b0063c1014018f06fb0063c03b4018f05450063c151c018f0a530063c1dec018f03cd0063c04ac018f00c7007ac10fc01eb00f500a1c1be4028706ef00a1c2634028706e700a1c1c24028703bd00a1c267c0287042d00a1c10640287022700a1c288c123900f5823e803d600ba00f582ee803d6004a00f58329803d607de00f5850a803d605d600f58228803d6020600f58050803d6041e00f5815c803d6056e00f584d3803d6062600f58071803d60fba00f583c2803d6028e00f5801f803d60cea00f5842d803d6059a09348076c2e1c01db06fd0076c105401db05d50076c22cc01db040d0076c11f401db005d0076c177401db00250076c194c01db03ef0076c2dd401db04090076c182c01db04050076c1bec01db0a150076c102c01db09890076c0fdc01db090b0076c12d401db04f70076c1cc401db059d0076c14d401db08b70076c141c01db05030076c087c01db08d10076c22d401db05390076c1ba401db06f10076c086401db04510076c040c01db00cb0076c028401db0b770076c1df401db07330076c210401db083d0076c276c01db01ff0076c005c01db030f0076c10b401db03b50076c2c5401db003b0076c0b3401db02cf0076c2b4c01db09d10076c268c01db0b970076c201c01db057f0076c1dec01db03cd0076c04ac01db01a30076c067401db091d0076c110c01db06df0076c0fe401db099f0076c24ac01db01df0076c139401db04e10076c1be401db061103bc403460dfa00d182ee8034601a200ed823e803b6004a00f48068c040c01a300a90068c1bf401a306530068c2de401a301410068c052c01a301430068c034401db0b130076c053401d90143837e8050e0296014380a08050e0206014380478050e0bba014382288050e082a014382ea8050e1166014382068050e0812014385ba8050e0e66014382078050e005a014382688050e0252014380a180546103e0151830580546080a0151837d80546029e015183b18054609720151832381be2029f06e300a7c1bfc029f08d500a7c0fdc029f0a4500a7c102c029f054d00a7c1da411f9) (ReplayFast.packedGroup 3 0x38300a1c0ff4028700e300a1c1054028705d500a1c22cc0287040f00a1c17740287013100a1c04a4028703c300a1c113c0287016100a1c2ba402870b7700a1c03b4028701b900a1c08940287010300a1c050c02c7066d00b1c052c02c7023f00b1c151402c7096500b1c207c02c7059d00b1c1c840b0d0161837e80586082a016182ea80586116601618207805860706016181fe80586044a016185bb8058615d201618076805860bba016183298058609ee0161810f805860a0a01618283805860e120161837c805860bd6016182ca8058601c6016180b08058e005a016382368058e02c6016b80b5805be0262016f8096805be025e016f80b7805fe02fe019380818064e0286019383368064e0296))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x40d00a1c102402870b7500a1c1df40287073300a1c050c02d70b8100b5c115c02d7082b00b5c280c02d708b500b5c014402d7072900b5c058c02d7014b00b5c121402d7026b00b5c111402d7044b00b5c00cc02d702cb00b5c20f402d7010100b5c19b402d7083900b5c123c1281016385c38058e0dfe016383968058e0e42059c80a1c1bf40287) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5d500a1c22cc0287040f00a1c04bc0287012d00a1c04c40287012900a1c0f3c028703c300a1c113c0287016100a1c089402870b7700a1c2ba4028700ed00a1c0bac0287) (ReplayFast.packedGroup 0 0xa1c11b4028706fd00a1c0e0c028703fd00a1c038c028705dd00a1c10540287))))))
def a9 : List (Nat × Nat) := [(96,0x38b04b81ae0a003701900c204d01f00c005e01f), (99,0xe2c11f06782bc0e0064026808803e011), (104,0xe2c11f06781c40c801f), (118,0x3760338192054), (122,0xe2c0d705782b40c804d), (140,0x2fc033c16009f04881c40dc056028013407c02f), (161,0xe2c12e06b82b80de064030813407c01f), (167,0x2fc155025c0cf057028012206e01f00bc01c004), (168,0x16007f03c00c205b028013c09a020), (175,0xfe07801bc09e02f), (176,0xe2c0d705f82b80c804d), (177,0x67832417c0bb04e82440fc070)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa780418029e029600a7820a8029e0baa00a784598029e081a00a782848029e121600a781fb8029e0dd200a783898029e0de600a780208029e0dba00a782ee8029e0efa00a7833f8029e13f600a7827e8029e13e200a7825d8029e145600a7837c8029e01d600a785088029e0b3a00a7830a8029e103600a781d181b7a01070b870041c14240107053704b040106170e004185bb801060dfa004185748010601da0041820a801060baa0041845980106081a004182048010616ea004181c180106044a004181fe8010600820083807a8020e07ee008380538020e0b1a008382848020e12e6008384868020e0e52008382c38020e0816008380748020e0aba008380108020e0926008381f48020e010600ad805680306042200c18241803060e7a014a8056c2e1c015b04690056c21fc015b08b50056c082c015b091704924029e170e00a7837e8029e082a00a782ea8029e116600a782068029e008200a7807a8029e07ee00a781c18029e07fa00a781128029e16ee00a785748029e01da00a782ee8029e0ca600a78053802b607de00ad823e802b6094600ad84c4802b6003e00ad805680306010200c18080803060a5200c182988030607d200c1845a803060b0e00c184928030609f600c1848d803060a6600c183868030602a206f88053c2ddc014f0ae90053c03b4014f06f10053c1054014f05d50053c22cc014f040d0053c1024014f0b790053c052c014f06e30053c1c64014f05370053c1ca4014f05870053c28c4014f00e90053c1574014f00210053c0124014f014d0053c029c10fd00ad85c3802b60dfa00ad82ee802b608a200ad820a802b60baa00ad8459802b6081a00ad8020802b601ea00ad81fb802b6070600ad81fe802b616ee00ad8574802b601da00ad8204802b608fa00ad84c4802b6004a00ad802e802b6020200ad85c0802b6105600ad845a802b6009200ad8492802b60e5200ad827d802b6123600ad8299802b60e1a00ad80a881be200830b770020c1bf400830ae90020c03b4008304150020c1754008308b30020c1034008304090020c2dd4008305dd0020c194c008307330020c103c008301610020c038c008300ad0020c04c40083002d0020c1344008300c10020c11440083014b0020c0fbc008304850020c11f4008300410070c09ac01c30b830070c182c01c3005d0070c101401c305730070c20f401c306fb05c2401060dfa004185bb8010615d2004180768010602c20041820a801060baa0041845980106081e0041807180106015a00418098801060182004180a58010608fa00418242801060bba004183298010607de004182288010609a200418016801060706004181fe801060372004181128010605d600418206801060812004185ba801060e6600418047801060112004180848010602d2004182e78010608ae00418415801060ae60041841e8010605aa0041819d8010600a20041819f80106062a004181da801060df600418202801060c16004181738010606920041817d8010601c2004180208065e0df20197825e8065e0396019783848065e104e0197811f8065e095a019784e48065e14c2059c8020c20e40083046b0020c0104032f048f04a040306170e00c1837e80306082a00c182ea80306116600c182078030616ee00c185748030601da00c180b08030601c600c1805680306026200c1826880306070600c181fe80306037200c182ee803060ca600c18264803060e8e00c183908030609f600c1810d80306123600c184b2803060df200c182ca803060182019782368065e021201508098c2e1c026304150098c1754026308b30098c1034026304090098c2dd40263097302c6402b6070600ad81fe802b6044a00ad85bb802b615d200ad8076802b6082a00ad82ea802b6116600ad8206802b6081200ad82ee802b60e5200ad82c3802b605ce00ad8171802b605ca00ad8174802b6026200ad80a5802b6033200ad83ef802b6005a00ad80bf802b6032e00ad845a802b6015a01a9826a806a60ab605ee80ccc17740333008f00ccc024c0333019700ccc11440333053f05014065e082a019782ea8065e1166019782068065e0812019785ba8065e0b1a019780bf8065e150e0197845a8065e0ab6079280c9c1774032704510501405fe170e017f820a805fe0baa017f8459805fe081a017f8204805fe16ea017f82c6805fe0a2e094a8098c1774026306530098c0fbc026300270098c1214026304830098c0074026307df0098c0224108100e385c38038e0dfa00e3820a8038e0baa00e384598038e081e00e381c18038e07fa00e381128038e16ee00e385748038e01da00e382068038e081200e382ee8038e079e00e380988038e01c6017f837c805fe0e92017f80e5805fe0dde017f80a1805fe0296017f80b5805fe09fa017f825e805fe101a017f8394805fe0b0e017f855f805fe0db2017f80b7805fe0976027480b7c11f402df0a0300b7c023c04d5016b80e5805ae0e12016b8413805ae095a015e80a1c2e1c028706ef00a1c1d24028707b300a1c1d1c168900e380b08038e0dfa00e3820a8038e0baa00e384598038e081e00e380718050e09a201428071c2e1c01c703830071c0ff401c700e300b5c08dc02d70ae900b5c2ddc02d700ed00b5c06e402d7022500b5c105402d705d500b5c22cc02d7040d00b5c102402d70b7500b5c177402d7058d00b5c25cc02d706f300b5c1ca402d7058700b5c0b9c02d702e500b5c05ac02df014b00b7c164c02df0b5700b7c2b9c11fd016b81e7805ae089e016b800e82932028706fd00a1c0e0c028703fd00a1c038c0287041500a1c1754028708b300a1c103c028705dd00a1c165c0287013100a1c04a4028703cf00a1c0f0c0287044f00a1c058402870b7700a1c2ba4028700ed00a1c10340287040900a1c11b40287014300b5c023c02d7008900b5c042402d70b8100b5c280c02d7066d00b5c176402d708b500b5c1ca402d7023f00b5c058c02d7070d00b5c052c02d7059d00b5c241402d7098900b5c1cbc07ed) (ReplayFast.packedGroup 3 0x7e10060c24a40183051b0060c1be4018309550060c164411dd00ad85c3802b6082a00ad82ea802b6116600ad8207802b6090a00ad82ee802b6004e00ad8389802b60de600ad8206802b6081200ad85ba802b6041600ad81ca802b6032a00ad854f802b6116a00ad80dd802b609aa00ad82de802b612d600ad8305802b602be00ad8202802b6143a00ad837d82c52014f0b870053c1bf4014f04150053c1754014f08b30053c1034014f04090053c2dd4014f058d0053c0104014f06dd0053c2ddc014f0ae90053c03b4014f05dd0053c1ba4014f05090053c04c4014f07290053c020c014f014b0053c029c015b06090056c245c015b039704ef4029e170e00a7837e8029e16ee00a785748029e01da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb870052c1bf4014b05dd0052c1054014b05d50052c22cc014b00a70052c103c014b040d0052c1024014b0b770052c2ba4014b00ed0052c04c4014b07290052c120c014b06530052c0fbc014b001d0052c15cc014b01010052c0294018300890060c2dd40183058d0060c1c4c018306f30060c0104018304190060c1b74018307330060c02b40183) (ReplayFast.packedGroup 0 0x14b))))
def a10 : List (Nat × Nat) := [(32,0x38b035c0c804d), (65,0x6782bc13e091), (82,0x1c581fc0be032013403c011), (83,0x716057819009a01e), (86,0x6ec09d04b81fc0db067832415c09f04d8074022004), (152,0x6ec06782f813a01e), (161,0x1c20da06c033c192091), (181,0x70835c19e0c905001bc09e02f), (183,0x2f016c09e02f011807c03a011), (191,0x6ec06782ec12201e), (201,0x1bb023c05b017808003e01d)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8db007ac150c01eb08f5007ac1e5401eb0729007ac164404e100e980af803a60b3a00e9827f8176a00430b870010c1774004306530010c1654004306ff0010c2ba4004304150010c1754004308b30010c1034004304090010c103c00430b250010c1c64004305370010c1cf4004303f70010c1ca4004309250010c27c4004300210074c03ac01d308b50074c293c01d304ff0074c143c0b3900e385c38038e008200e3836e8038e16ee00e3837e8038e15d200e380768038e00d200e385708038e0dc600e3820a8038e0baa00e384598038e0bba00e380748038e01c600f58207803d60a6e00f58504803d6161a06de8074c2e1c01d306e30074c1bfc01d3078d04b54038e170e00e380348038e01c200e380478038e014a00e382688038e0dfa00e382ee8038e005a00e385bb8038e15d200e380768038e0dc600e3837f8038e008200e3836e8038e082a00e382ea8038e116600e382068038e081200e38071803a60c1600e98173803a605ca00e9840f803a60fbe00e98252803a602be00e981fb803a611b20a0e8071c2e1c01c700690071c038401c701030071c023c01c700a50071c134401c706fd0071c177401c7002d0071c086401c700410071c1b7401c70b770071c2ba401c700ed0071c2b8401c706ff0071c106401c704150071c175401c708b30071c103401c704090071c2dd401c707330071c101401c706fb0071c038c01d3042d0074c03a401eb0747007ac1ca401eb0591007ac1be401eb0967007ac12e401eb08ff007ac08dc029d00e9810c803a60dc600e9837f803a6082a00e982ea803a6116600e98206803a60bba00e9827d803a60a2a00e98507803a602be014e8071c086401c706e30071c1bfc01c704150071c175401c708b30071c103401c705dd0071c146401c707410071c053c01c704fb0071c283c02bd00e180528038609a200e1837e803860bba00e1801680386158200e185bb8038615d200e18076803860dc600e1837f80386008200e1820c80386082a00e182ea80386116600e1820680386081200e185bc803860c4e00e1807180386080a00e18217803860c1600e1828c803860e8200e1846a80386043600e181fb8038601c200e980498207a01c70b870071c029401c706fd0071c010401c704190071c2ddc01c70ae90071c03b401c704150071c175401c708b30071c103401c704090071c2dd401c705dd0071c1ccc01c707270071c1bec01c7060b0071c0ed401c7042d0071c00f401c709cf0071c1be401c7099d03a040386080a00e18217803860c1600e180c0803860f7e00e180ff8038615a200e181f4803860aba07288034c2e1c00d30b770034c1bf400d30ae90034c03b400d306e30034c1bfc00d305dd0034c029400d304510034c010400d304190034c1b7400d304150034c175400d308b30034c103400d306530034c07ec00d301770034c237400d30a0f0034c038400d307190034c132400d307470034c29fc00d307210034c243c00d3040f0034c175c00d3021b0034c0fdc00d3015f0034c1be400d3002d0034c134400d3040b0034c165400d3046d0034c01a401c7008f0071c042401c701690071c199c01c703390071c0cc401c709430071c19cc0b390069837e801a616ea006983be801a60e660069840f801a6108a006981f5801a611460069803d801a600d2044a8070c2e1c01c30b770070c1bf401c30ae90070c03b401c301770070c237401c30b2b0070c07fc01c305dd0070c029401c304510070c010401c304190070c105401c305d50070c22cc01c3040d0070c102401c30b750070c2de401c307330070c1ca401c30af90070c2d7401c3053f0070c235401c3090b0070c1cc401c307410070c144c01c304b90070c103c01c306f90070c00b401c304d10070c03ac01c309ff0070c22d401c300e10071c189c01c70a3b0071c10bc0df500e1837e803860bba00e18329803860b2a00e180528038616ee00e185748038601da00e1820a8038601a2065e8052c2e1c014b00410052c1b74014b0b770052c1bf4014b0ae90052c03b4014b04150052c1754014b08b30052c1034014b04090052c2dd4014b058d0052c1bcc014b00a50070c052c01c30a870070c029c01c300e10071c164c01c70a9f0071c2be4165500e185c3803860a2e00e1834d803860dc600e18389803860de600e18282803860b9a00e183a08038611fa00e180bb80386077e0b4e8053c1054014f05d50053c22cc014f040d0053c1024014f0b750053c1634014f05170053c04c4014f0505048840296170e00a5837e80296082a00a582ea80296116600a5805380296081e00a5820680296081200a585ba802960b1a00a5802080296083200a5836e8029616ee00a585748029601da00a582ee802960ca600a583be802960e6600a581f780296004e00a5824280296014a00e1827b80386043e00e18255803860eda00e18260803860a1600e180af80386116a00e1845b8038614da00e1804480386021200e180b480386018200e1839480386121e00e1837c803860bd600e185c5803860b3a00e1827f8294a0183001d0060c120c0ae500a585c3802960dfa00a582ee802960ca600a581f780296082a00a582ea80296116600a5805380296081e00a585bb8029615d200a5807680296081a00a582048029616ea00a582c6802960e2600a5802080296083200a5836e80296026200a5839480296003a00a58241802960ae600a5808080296014a00c18370803060bbe00c1806080386072e00e181c980386033600e1848c803860dca00e1811f803860df200e182f581e6a01830b870060c0294018306fd0060c1774018304150060c1754018308b30060c029c0183040f0060c1034018304090060c2ddc01830ae90060c03b4018301310060c1ca4018304830060c194c018303ef0060c0074018305730060c040401830b750060c1634018307130060c1bcc018300410060c1064018307e10060c24a401830b8f0060c1b5c018306d90060c1be4018305eb0060c2e2c018305910060c176404dd) (ReplayFast.packedGroup 3 0x218399800860dfe002183718008600420069827b801a60a0a00698283801a60b9a006983a0801a60e8e0069846a801a60bae0069847e801a606fe00698394801a61462006981fb801a60816006980ff801a612da006982ae801a609260069837c801a6164e0069837d801a6080a00698217801a60c16006982c8801a6020e03e88010c2e1c004306fd0010c1774004300a50010c1144004300410010c106400430b770010c2ba4004300ed0010c1054004305d50010c22cc0043040d0010c1024004306530010c01a4004300e30010c171c004306ed0010c1bbc004306f90010c16540043046d0010c008401c304d10070c038401eb0103007ac034401eb097b007ac176401eb00e9007ac1c8401eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4510034c105400d305d50034c22cc00d3001d0034c03ac00d309ff0034c22d400d304c50034c180400d308b70034c210400d3003f0034c01740b35002185c380086014a0021837e8008600820021820c800860dba002185bb8008615d20021807680086082a002182ea80086116600218206800860812002185ba800860bba002183298008616f2) (ReplayFast.packedGroup 0 0xd3021f0034c177400d300250034c11f400d306530034c0fbc00d3))))
def a11 : List (Nat × Nat) := [(16,0x38b02440c804d), (52,0x37602fc0c2057026807c03a011), (82,0x38b019009a01e), (83,0x6ec067827412201e), (96,0x4400a004f02680bc03a011), (116,0x47c1fc0f003801840ae05002780f805e020)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x331022b40166170e0059820a801660baa0059845980166081a005981fb80166094600598374801660de2005980408016600ba005982ee80166004a0059823e8016608a200598574801660812005981158016601d600598188801660e520059802c8032e076a00cb801e8032e000600cb82d48032e0b3600cb84d48032e0a5200cb81098032e112600cb810a82e5a00b30b87002cc2b0400b309d7002cc2bcc00b308b5002cc2e7400b3051504924007e170e001f837e8007e16ee001f85748007e01da001f80528007e0042001f80a58007e00d2001f80208007e0dba001f820c8007e003a001f800b8007e018e001f80808007e0112001f80408007e00ba001f82ee8007e004a001f823e8007e0ca6001f81f78007e08a2001f820a8007e0baa001f84598007e081a001f82048007e16ea001f83be8007e0e66001f82688007e090a001f84ea8007e0cce001f82f08007e04d6001f850b8007e1706001f801e8007e0662001f811f8007e0aae001f83a78007e025a001f80978007e0b2e001f841c8007e0896001f82158007e0622001f83988007e13ca03f6800bc2e1c002f05dd000bc052c002f0025000bc11f4002f0653000bc0fbc002f0451000bc2ddc002f0ae9000bc03b4002f0415000bc1754002f08b3000bc1034002f0409000bc2dd4002f0733000bc005c003f001f002cc0c4c00b303f7002cc242c00b3040f002cc275400b300590065c199c0197003d0065c0cc4019703b50065c20e4019706fb0065c0424019704050065c09ac0c15005985c380166082a005982ea8016611660059848580166081e005980a58016608fa005982ee801660ca6005981f78016608a200598206801660812005985ba801660efa0059839980166011e005980818016604d6005981dc801660c160059811f801660e9e00598202801660e6200598215801660df60a70800ec2e1c003b0069000ec0294003b06fd000ec0084003b014b000ec11f4003b05dd000ec1144003b0041000ec1064003b06dd000ec2ddc003b0ae9000ec03b4003b0415000ec1754003b08b3000ec1034003b0409000ec2dd4003b0733000ec1be4003b0059000ec07fc003b0017000ec00740197001f0065c1ca4019703f70065c12f4019701d30065c13340197090b0065c1fd40197040f0065c082c01970aaf0065c178401970b150065c023c019706fb0065c09ac0197060b020240166170e00598574801660e92005982ee80166004a005983298016607de005982288016616ee0059807680166082a005982ea80166116600598206801660812005985bc801660e66005980638016600ba005980408016600b200cb82948032e0a5a00cb82988032e09a200cb845a8032e081e00cb82f98032e0de200cb84928032e07ee00cb827d8032e123600cb81f48032e141e00cb851681ca2018f0b870063c11f4018f05dd0063c194c018f03ef0063c1054018f05d50063c22cc018f040d0063c2624018f05730063c0fdc018f090b020740166170e00598377801660e920059823e80166116600598206801660812005983138016610560059822b8016604160059810380166007e0059845b8016601420059825f80166131a005980e8801660abe005983918016610160059840a801661082005981c88016603a6005981028016600b200c783948031e045600c784598031e113a00c784a28031e13de08b48050c10b40143042f0050c1c9c0c15006985c3801a6014a0069837e801a60bba00698010801a6029600698012801a608fa00698228801a600820069820c801a60dba006985bb801a615d200698076801a6082a006982ea801a6116600698206801a608120069827b801a6043e00698283801a600d200a1837c80286121e00a1837780286103200a1839480286045600a1800e8028613fe00a180508031e116a00c7802e8031e098a00c7822b8031e007e08b68034c2e1c00d305070034c140c00d3021f0034c13dc00d300a50034c1bf400d305dd0034c008400d3014b0034c009400d3047d0034c194c00d303ef0034c114400d300410034c106400d306dd0034c2ddc00d30ae90034c03b400d304150034c175400d308b30034c103400d304090034c2dd400d3077d0034c1ccc00d300690063c1ca4018f00e10063c2624018f03f70063c1cc4018f00a10063c07fc018f00170063c0c3c018f03130063c031c019700e30065c166c019700a90065c032c01eb0103007ac034401eb03b9007ac20e401eb0557007ac13fc01eb0661007ac0cbc01eb059d007ac2e7401eb07f5007ac268c01eb04b5007ac22d401eb020b007ac2abc01eb040f007ac299401eb05af007ac07ec01eb012d02254038e043e00e382ee8038e08a200e3820a8038e0baa00e384598038e007e00e381988038e116e00e3841c8038e0a6a00e3825b8038e0b5a00e380af8103a018f021f0063c1774018f00250063c11f4018f04510063c1054018f05d50063c22cc018f05450063c1214018f06010063c269c018f040f0063c22d4018f01030063c14d4018f077f045b40286170e00a185bb802860dfa00a185748028601da00a1827b80286082a00a182ea80286116600a18206802860bba00a1805280286004200a180a580286131200a181fb802860e6200a1810f80286004a00a1823e802860ca600a181f78028608a200a1802080286083200a182b980286108200a184e280286081e00a182a3802860c0200a1829a80286096a00a1845a80286116e00a182ce802860efe00a1801f80286028e00a180508031e018e00e381748215a01c3021f0070c029401c306fd0070c177401c300210070c052c01c300250070c11f401c306530070c0fbc01c304510070c010401c304190070c105401c305d50070c22cc01c30b750070c1df401c307330070c017401c300890070c032401c301010070c115c01c3003d0070c00fc01c303310070c0cdc01c308b70070c20e401c305350070c131401c3030d0070c103c01c308b50070c268c01c3026b0070c275c01c3012d0070c04bc0895) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2183298008607de0021822880086002e002181f98008616260021820a800860baa0021845980086081a002182048008616ea002185bc800860e6600218080800860212002182b78008610820021841e800860b66002183948008603fe0021800a80086001a002180028008608160021855580086076a00218050800860df60021828e80086080a002185ce800860c160021845a8008604d600218298800860efe0021820780086116e00218378800860dd20021829a8208a003b00d9000ec0fdc003b04a3000ec0094003b047d000ec1024003b0081000ec0324003b0101000ec2774003b0673000ec14bc003b0557000ec1224003b082b000ec115c003b003d000ec0074004306fb0010c10140043060b0010c0d2c004305c10010c26140043093f0010c047412a1001f800782192003b020f000ec19e4003b03b5000ec0114003b09e5000ec24fc003b0361000ec047412a1001785c38005e0dfa0017820a8005e0baa001784598005e081a001782048005e16ea001782ee8005e0ca6001785bb8005e0e66001785748005e01da001780208005e0dba0017820c8005e014a001782288005e0042001780a58005e07de0017823e8005e004a001780348005e003a0017800b8007e018e001f802e8007e0102001f80808007e003e00598207801661216005984868016607ee00598205801660946005980658016606220059802c8038607ba00e1837d803860c1604048065c0ee4019708390065c14bc0197) (ReplayFast.packedGroup 0 0x2185c38008609460021837e800860bba002180128008608fa))))
def a12 : List (Nat × Nat) := [(11,0x1c580c804d), (14,0x5f808f044415806102f01740b4057028013c09804900f8048022004), (15,0x9401240700300148098048011), (16,0x7160b084781b60cf03200b403e011), (80,0x2e816a0130018), (101,0x2c011e03081780b8057028008003e00e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6385c18018e01120063809d8018e02d20063841e8018e0c36006384e68167200b30025002cc11f400b308b3002cc103400b30409002cc2e0400b308b5002cc17cc00b305e1002cc280c00b3020b002cc1ca400b30aa5002cc2aa400b304bd02e140086170e0021837e800860bba002180128008608fa002183298008607de0021822880086002e002181f98008616260021820a800860baa0021845980086081a002182048008616ea002183be800860e66002181fb80086094600218010801660dba005981fe8016617020059845a801660082005984158016604160059819d801660092005983948016609960059802c8018e081e0063803180326047e00c9827e8032600d200c985be8032616fe00c9827a8032603fe00c980af80326108200c9804482e0a00c70b870031c018c019306fd0064c1054019305d50064c22cc019300210064c1b74019303fd0064c17740193047d0064c009401930b810064c22d4019304510064c1df4019306530064c005c019303f30064c0fbc019300410064c20ac0193033b0064c1034019304090064c0124019307290064c01640193040f0064c0fdc019304a30064c2c4c0193070d0064c031c019306f90064c01a40193050f0064c123c019304ff0064c12240193059d0064c1bac01930b110064c2c6c019308f50064c1b7c019301d901594031e170e00c781178031e0dde0b688034c1bf400d305dd0034c009400d3047d0034c114400d3082b0034c014400d3033b0034c194c00d303ef0034c005c00d303f30034c2dd400d3077d0034c1ccc00d306f90034c291c00d3066d0034c187400d30a6b0034c040400d301090034c04b400d3012f0034c20f400d3026b0034c00140895006385c38018e0dfa0063820a8018e0baa006384598018e00420063836e8018e07fa006382ee8018e08fa006380128018e17020063845a8018e08a2006383be8018e0ca60063800b8018e07e6006381f78018e0082006384158018e0676006382068018e0812006380248018e0e520063802c8018e081e006380288018e07ee006382518018e16ea006383998018e09f60063848d8018e0e1a0063837c8018e00c600698336801a6148e0069830e801a6020200698084801a614d60069841e801a604d600698096801a6025e006980028112a00c706fd0031c177400c700250031c11f400c706530031c0fbc00c704510031c005c00c703f30031c105400c705d50031c22cc00c7040d0031c102400c70b750031c1df400c707330031c155400c7050f0031c13fc00c7059d0031c150400c7040b0031c16cc00c700890031c040400c7026b0031c2e0c00c708390031c04b400c7012f0031c0c1400c70a69022540166170e0059823e801660dfa005982ee801660ca6005981f780166002e005981f980166082a005982ea80166116600598206801660de200598374801660986005984928016610460059827d801660a660059848d80166081600598474801660df2005982d9801660202005982358016613860059827f8167200830b870020c10340083021f0020c14ac0083052f0020c1344008305010020c13740083040f0020c1bc4008306e90020c208c008309250020c102c008304fb0020c14cc008308e90020c167400830a210020c28d4008302130020c0b940083035b0020c048c00830b970020c110400830ac90020c07ec126d002185c3800860dfa0021820a800860baa0021845980086081a002181fb8008608fa002182ee800860ca6002181f780086002e002181f9800861626002181c18008608320021801080106008200598297801660a62005982688016613ba0059845a80166081e0059837c80166124a00598377801660dce005985498016609f60059828a8203a00830b790020c1bf4008306530020c005c00830b130020c0fcc00830041002cc020400b30383002cc106400b30415002cc175400b308b3002cc103400b303f7002cc128c00b305dd002cc009400b3047d002cc114400b30409002cc2dd400b30733002cc189c00b3082b002cc115c00b300a1002cc081c00b3003d002cc00fc00b30331002cc22dc00b300590031c1ca400c7001b0031c011400c7055d0031c0ed400c703e90031c1bec00c7060b02024016604160059804480166010200598039801660dfa0059832980166002e005981f9801660bba005981c18016608320059805880166082a005982ea801661166005982068016607ee005982518016607de005985898016616ea005983998016615560059828e8016600b2006382058018e001e006384d68018e0222006380528018e07f200638031801a603fe006983fa801a60a0600688052c1474014b05270052c06140b3d0063837e8018e16ea006383be8018e0e66006382748018e00c600a581f48029608aa00a584358029605b6044a8034c147400d3055f0034c1f0400d30b9d0034c061400d303f90034c233c00d306a10034c084c1025005985c3801660a3a0059855580166081a005982048016600b2006980bc801a6155a006981fa801a60fea0069837d801a60a0600698202801a6121a00698305801a604d6040e802cc2e1c00b3051d002cc2aac00b3055f002cc1fcc00b306cb002cc061400b3079f002cc016400d30aad0034c069400d307f10034c200c00d305050034c246c00d3065501f140166173a005983fa80166119e0059827c801660a060059829280166078200598487801660caa05b48020c0e0c008304150020c1754008308b30020c1034008303f70020c128c008305dd0020c00940083047d0020c194c008303ef0020c1144008304090020c15bc008308410020c20f4008305b30020c1ca4008301ff0020c07f40083000d0020c102c00830aab0020c0284008305510020c147400830b9d0020c22d4008305310020c1dfc0083082b0020c115c008308b70020c082c008302070020c1f04008307f50020c1b2c008301850020c13e4008305030020c14940083079f0020c233c0083090f0020c16d4008303c10020c07a40f5d) (ReplayFast.packedGroup 3 0x5d50064c22cc0193040d0064c102401930b750064c1df4019307330064c1344019304850064c199c019305e10064c119c0193026b0064c2e0c0193003d0064c0b5c0193012d0064c04bc0895006385c38018e00420063837e8018e0bba006380128018e08fa006383298018e07de006382288018e002e006381f98018e16260063820a8018e0baa006384598018e081a006382048018e16ea0063815c8018e056e006385bc8018e0e66006381178018e0dde006383738018e00b2006383c28018e07fa006384568018e1662006385498018e1216006382078018e09a2006382428018e0bc2006383138018e0416006380508018e0ffa0063825f8018e131a0063811d8018e16660063827a8018e02be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd98207803660be600d9848580366116a00d9810f803660a6a00d983bf822da019306fd0064c1774019300250064c11f4019306530064c0fbc019304510064c10540193) (ReplayFast.packedGroup 0 0xd985c3803660bba00d980128036608fa00d9822880366082a00d982ea803661166))))
def a13 : List (Nat × Nat) := [(16,0x1c5823c0cf056019003e011), (32,0x310035c19e0bb03901900a004f02480fc03e011), (44,0xce411e070832015a05e02d813c03e011), (49,0x38b04781c20cf040019003e011), (52,0x1c5823c0e004001900b603e01800bc03e011), (82,0xdc05a8274134099), (99,0x100070833c19009d), (100,0x716097047822006402b80bc03e011), (108,0x1bb023c0cf05680b803e011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb790012c1d04004b00a10012c1364004b06e30012c1bfc004b0b130012c2dd4004b0025001ac141c006b0535001ac1c74006b08b7001ac07fc006b0abb001ac1da4006b00350029c137c00a709450029c1cac00a7040b0029c166400a708bf0029c03fc0df1002585c38009602060025803b8009600be0025837e80096082a002582ea80096116600258206800960ca60025800b800961626002581f9800960bba0025801f800960042002580a58009616f200258204800960a6e002583a0800960142002580128014e09b2005383a38014e0e52005383748014e0dfe005382288014e121a005383eb8014e0ad2005382058014e0426005384c88014e130e0053824e8014e112e0053837c8014e08be005381828014e01ce08388012c2e1c004b06ff0012c07f4004b00110012c2dac004b090d020540086170e0021837e800860bba0021832980086002e002181f980086007e0021820a800860baa0021845980086081a002182048008616f2002181f78008608fa002180128008600420053802e8014e01a2005382d98014e0816005380298018e047e006382a28018e107a006380068018e0142006380648018e09fe0063803180386081e00e18378803860dd200e18411803860ed600e1825a8167200c70b870031c11f400c706fd0031c177400c706530031c005c00c703f30031c00fc00c700210031c040c00c700250031c0fbc00c7005d0031c014c00c705450031c20f400c703070031c114400c7023f0031c2de400c704150031c175400c708b30031c103400c704090031c003400c700a10031c032400c708390031c08ac00c704890031c13fc00c705b30031c102c00c705510031c001400c708410031c07fc00c7052f0031c034400c7008f0031c080c00c7020f0031c2dd400c7077d0031c1ccc00c7026b0031c182c00c704050031c1bec00c70a550031c29e400c70b850031c0fd400c707290031c0fdc00c7012d0031c04bc00c704cd0031c147400c707f50031c154c00c707310031c111c00c704790031c167400c7093f0031c12bc00c7022905514014e0dfa005382ee8014e0ca60053800b8014e07e60053801f8014e0042005380818014e011e0053802e8014e004a0053823e8014e07de005382288014e082a005382ea8014e1166005382068014e0812005385ba8014e0e66005380298018e09a2006382428018e08ce006381358018e016a0063841e8018e1486006383058018e0df2006382028018e09ea006382568018e0df6006380af82e1200a70b870029c1bf400a704150029c175400a708b30029c103400a706530029c005c00a703f30029c177400a7003f0029c008400a7005d0029c16cc00a7040b0029c103c00a706f10029c1ba400a708230029c1dac00a70b870029c1bf400a704150029c175400a708b30029c103c00a705dd0029c194c00a700170029c0fcc00a7003f0029c1ba400a7040d0029c008400a7005d0029c16cc00a7040b0029c1bc400a708230029c130c00a708b50029c0fbc00a7047d0029c040c00a700690029c014c00c704b50031c087c00c700d10031c059400c700a90031c009400c704510031c2dd400c7077d0031c1ccc00c700630070c0fdc01c304a30070c167401c305f70070c20f401c304a10070c28fc01c305af0070c0f3401c3012b0070c0014089500b5837e802d60bba00b58329802d607de00b5800b802d607e600b5801f802d6082a00b582ea802d6116600b58206802d6081200b585bc802d6090a00b58233802d6107a00b58521802d6001a00b580648028200c70b870031c085c00c706fd0031c105400c705d50031c22cc00c7040d0031c194c00c700170031c0fcc00c705dd0031c00fc00c700210031c017400c705b30031c102c00c700d10031c059400c701030031c02a400c7047d0031c0fbc00c704510031c2c4c00c702b90031c0adc00c7077d0031c103c00c705f30031c1bc400c706e90031c242c00c708b50031c087c00c705350031c12d400c708b70031c167400c707770031c179c00c703cd0031c04ac00c7077b0031c01a400c700530031c055c00c70063005ac26c4016b087b005ac122c016b04e5005ac08ac016b0145005ac2424016b03f9005ac2474016b0ad70478401a60dfa006982ee801a60ca60069800b801a607e60069801f801a616260069815c801a6056e006983c2801a607fa006984ee801a6166206f88031c014c00c701570031c16bc00c708770031c110c00c702150031c24ac00c70b970031c06841581003f845d800fe016a08bc8010c2e1c004306fd0010c1774004300250010c11f4004304510010c083c004306530010c005c00430b130010c1054004305d50010c22cc0043040d0010c102400430b750010c0ae4004302b70010c1df4004307330010c0084007f00d9001fc1344007f0485001fc199c007f05e1001fc018c007f023f001fc1cc4007f003f0034c022400d3026b0034c2e0c00d3060b0034c04a400d305970034c057c00d304050034c10ac00d306fb0034c04e400d307870034c1ca400d308b70034c031c00d307110034c12dc00d306f90034c1d3c0db9003f811f800fe090a003f837e800fe0bba003f8012800fe08fa003f8329800fe07de003f8228800fe002e003f81f9800fe082a003f82ea800fe1166003f8206800fe0812003f85ba800fe0572003f815b800fe16f2003f8399800fe08ce003f841e800fe05ae003f8006800fe060e003f8002800fe076a003f8050800fe0df6003f8202800fe0c16003f8135800fe0212003f8064800fe1072003f8034800fe0676003f845b800fe007e07848064c2e1c0193098d037c401a6170e0069811f801a60a1e00698247801a609fe00698149801a60b3a00698376801a60dc20069825b801a603ce07da8031c1bf400c700210031c036400c704850031c134400c705dd0031c009400c7047d0031c194c00c703ef0031c005c00c703f30031c0ae400c702b70031c018c00d306f90034c01a4019307850064c277401930a170064c04240191) (ReplayFast.packedGroup 3 0x53801b8014e0df60053822f8014e080a005385058014e0c1600538087816ba004b06fd0012c1774004b06530012c005c004b0b130012c0fcc004b003f0012c0084004b014b0012c14dc004b00350012c1be4004b05950012c1054004b05d50012c22cc004b040d0012c1024004b07470012c1ca4004b04510012c040c004b05e50012c15140049003585c3800d6122a0035855d81caa004b0b870012c1bf4004b04150012c1754004b08b30012c1034004b04090012c1774004b06530012c005c004b03f30012c00fc004b00210012c052c004b05370012c1d1c004b07290012c2494004b08b50012c011c004b05310012c02a4004b05bd0012c182c004b04050012c0184004b005f0012c156c004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x25832980096002e002581f980096007e002580108009602960025829b80096124a0025845a800960a620025845980096081a00258204800960e8e00258394800960ab6002580238009616f2002583a08009601420025826c8009608a2002585898009616ea0025801a800960df2002582ca8009601be002580128014e1052005384f38014e0f5a) (ReplayFast.packedGroup 0 0x96170e0025837e80096082a002582ea800960bba))))
def a14 : List (Nat × Nat) := [(16,0x38b019003e011), (18,0x71608002bc0c801f), (26,0x2000e10678320160091), (31,0x33809e049), (52,0x38b058017e08003201680a0020), (90,0x1c582c011008002000c805e017808002200e), (100,0xe2c10006782640c8060)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f0008c2a1c002308b50008c0fdc002300790008c1354002300110010c0284004307410010c1414004309170010c258c004301890010c061c00430a9f036e40046170e0011820a800460baa0011845980046081a001182ee80046007e001185438004607ee00118252800460a2e0011834d80046116e0011837180046041a001181048004609b6001185428004616ae0011848f80046070600118205800460832001180328004601ba0011801c80046108e0011804581662001306fd0004c1054001305d50004c22cc0013040d0004c1024001305dd0004c0ae4001302b70004c2de4001300210004c052c001300250004c103c0013002d0004c1344001300110004c0844001304c90004c1464001307290004c0284001300090019c023c006701930019c25e40f09000985c3800260dfa0009820a800260baa0009845980026081a000982048002616ea00098004800ce0df600338202800ce0c1600338172800ce05ce003382ee800ce0ca600338010800ce029600338008800ce09720033837c800ce0b2a003385bc800ce0a3200338050800ce099200338394800ce008e00338012800ce081e00338268800ce005a0033800b800ce07e60033801f800ce0dc600338228800ce16260033840f800ce0fbe003382a2800ce094a003380a0800ce046e003384be800ce07ee003385b6800ce0206065c8004c1bf4001306530004c005c001303f30004c00840013014b0004c0044001304b90004c1be400130b790004c1054001305d50004c22cc0013040d0004c1024001305190004c0284001300df0004c1774001305950004c1324001307290004c0844001300250004c103c0013002d0004c00fc001306e30004c1bfc001304510004c2c4c001302b90004c0adc001307330004c04e40013005f0004c040c001305e30004c282c001305450004c1554001307850004c00dc001309870004c214c0013040b0004c002416bd001185c380046008e0011837e80046082a001182ea8004611660011801280046081e00118268800460bba00118016800460ca60011800b8004607e60011801f800460042001180a5800460dfe0011822880046162600118206800460812001185ba800460e660011846a8004607ee0011825280046002200338394800ce166a003383a3800ce12e200338063800ce03fa00338282800ce0a9a0033837c800ce0816003382ca800ce08da00338019801560c1600558202801560df60055802a8018e029e006380af8018e0e5a0063848c8018e116a0063811d8018e0942006382318018e0c5a0063803380ed200ab0b87002ac1bf400ab0b75002ac105400ab05d5002ac22cc00ab040d002ac102400ab0653002ac005c00ab03f3002ac177400ab0451002ac009400ab040f002ac00b400ab04d1002ac00fc00ab0021002ac052c00ab08d5002ac0fdc00ab04a5002ac2c4c00ab0011002ac1ca400ab0b35002ac07f400ab0047002ac031c00ab06f9002ac1d1c00ab054d002ac102c00ab0595002ac11b400ab0033002ac182c00ab0405002ac1bec00ab0525002ac25c400ab0aa7002ac083c00ab02b9002ac0adc00ab0733002ac023c00ab0109002ac20ac00ab0787002ac082c00ab08b7002ac1fd400ab022b002ac2aac00ab03b9002ac17f400ab06dd002ac13fc00ab071102ce400ce05c600338172800ce103e00338031800ce012200338084800ce0aaa0033842f800ce060a08348008c1bf4002304150008c1754002308b30008c00940023040f0008c1034002305dd0008c194c002300170008c0fcc0023003f0008c00840023014b0008c2354002303f70008c1294002300470008c13440023002d0008c1144002304090008c2dd4002302b90008c0adc00230b790008c14fc002306030008c1574002300530008c1414002305250008c1534002305430008c102c002300110019c0284006700c90019c165400670033002ac1bec00ab0405002ac182c00ab081f002ac023c00ab0093002ac042400ab082b002ac064c00ab03e9002ac0154019700cb03c2400ce0dfa003382ee800ce0ca60033800b800ce07e60033801f800ce008e003385bc800ce082a003382ea800ce116600338206800ce081200338012800ce081e00338252800ce0a7e00338016800ce0c0600338008800ce014200338064800ce0b2a00338228800ce05720033815b800ce0e660033809c800ce076a00338047800ce01a20033832f800ce00ce00338231822d20023053f0008c1bf4002304150008c1754002308b30008c00940023040f0008c1344002305dd0008c00b4002304510008c194c002300170008c0fcc0023040d0008c102400230b750008c0ae4002302b70008c1ccc002300110019c1274006700630019c182c006704050019c1bec006701390019c0ed4006700b30019c00cc01c3006704d74018e05c6006381728018e103e006380488219200a706fd0029c105400a705d50029c22cc00a7040d0029c177400a706530029c005c00a703f30029c00fc00a708d50029c0fdc00a706e30029c1bfc00a70b130029c102400a70b750029c2de400a707330029c1d0400a707ed0029c23f400a700a10029c07f400a701ff0029c2b3400a707690029c2c5400a7040b0029c1bec00a7049d0029c101400a7060b0029c0b8c00a702e50029c0fa400a7008704324011e0dfa0047820a8011e0baa004784598011e004a004782078011e09a2004782ee8011e005a004783298011e002e004781f98011e007e004780108011e0296004783718011e0dfe004785898011e081a004782048011e16ea004785bc8011e0e660047811f8011e09f60047827e8011e11b2004783a08011e0e8e0047847e8011e07ee004780508011e0e52004785668011e0ed2004782528011e0aba0047826c8011e0c06004782058011e162a0047824e8011e0df6004784618011e080a0047840f8182a004b0b870012c1bf4004b00210012c052c004b05dd0012c194c004b00170012c0fcc004b003f0012c0094008f04f70023c13f40e79) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5770012c182c004b012d0012c04bc004b006b0012c1014004b044b0012c1bec004b004b0012c004c004b09ab051e40086170e0021837e80086082a002182ea80086116600218206800860812002185ba800860012002182c6800860bba0021832980086002e002181f980086007e002184a580086116a002182ad800860d360021845b8008616f200218589800860022002180a580086090a002181f7800860efa00218399800860ade0021800d80086146e0021803c80086010200218044800860bce0021809680086025e002181f48008608c60021803580086089600218025826aa00230b870008c1054002305d50008c22cc0023040d0008c102400230b750008c1634002305dd0008c00fc0023) (ReplayFast.packedGroup 2 0x12c2e1c004b06fd0012c1054004b05d50012c22cc004b040d0012c1024004b0b750012c0024004b058d0012c1774004b06530012c005c004b03f30012c00fc004b094b0012c22d4004b04d50012c1a6c004b08b70012c2de4004b0b130012c0044004b014b0012c1214004b02190012c1df4004b07330012c16fc004b0a6d0012c211c004b))))
def a15 : List (Nat × Nat) := [(4,0x1c580c801f), (8,0x6ec2d40320122049017807803a00e), (16,0x1c5814006401780b403a00e), (18,0x38b04b814006401780a803a00e), (41,0x38b02c014009103200f006000a)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa10015c1b2c005707f30015c0df4005707a30015c06740b690021846880086041a002181c1800860f8600208013c1264004f000304d040086170e0021815c80086056e00218002800860c96002181c180086082e002180078008611a20021845a800861216002182838008609ee00218569800860de2002181eb800860ca60021854e80086004a00218562800860e12002180ff800860b8a0400800dc005c00370005000dc192c003702b9000dc0adc0037000f000dc22cc0037040d000dc1024003703d7000dc17a40037040f000dc00440037058d000dc172c00370345000dc182c00370405000dc1bec003707ab000dc120c00370203000dc128c0037001b0010c1574004300210013c0f7c004f03830013c0214004f00810013c105c004f06910013c0124004f02cb041640096170e0025859f8242a00430b870010c003c004308b30010c1034004304090010c0ae4004302b70010c0014004303d70010c17a40043040f0010c005c004300110010c16340043064b0010c106c0043003d0010c1b74004301fb0010c1ba4004306f10010c172c004303450010c182c004304050010c1bec004307ab0010c120c004302030010c128c0043001b0010c1574004303df0010c0214004300810010c20a4004304570010c19bc004306910010c22d40043021f0010c000c00430b3b0010c24340529001780028005e0686001781788005e068a0017815c8005e056e001783998005e1172001785ca81af2002302b90008c0adc002300050008c0f5c002305e90008c192c002303450008c1ccc0023060b0008c1014002306fb0008c0044002f08bb000bc22f4002f00b9000bc02f4002f041b000bc071c07e9001180078004611660011820680046000a001181a2800460e660011800680046170e001180078004611660011820680046000a001181eb800460ca60011815c800460a0e0011825d800460802001180698004600120011848580fda001f00050007c0bc4001f02ed0007c0ae4001f02b70007c18cc001f0b6f053a400260406000981068002605720009815b80026000a000981eb800260bd2000981a2800260e6600098251800260036000982ae800260cfa0009804080f7a000b0b870002c2de4000b077d0002c1ccc000b06fd0002c1054000b06530002c1774000b0b750002c1754000b08b30002c1034000b04090002c005c000b03f30002c00fc000b00090002c1634000b06f30002c1c4c000b00050007c103c001f06e90007c1424001f00830007c04c4001f090b0007c2434001f014b0007c1ca4001f03f70007c102c001f03ef0007c120c001f04a30007c006c001f055d0007c003c002308a10008c010c002300810008c0404002305c10008c0034002304fd0008c1454002309f10008c146c002304bb0008c28ac002307d70008c0284002306f90008c037c0023049d0008c17ac002305e30008c16640023052f0008c081c00230a510008c1ed40023059d0008c2494002305df038a40036170e000d8284800360dd2000d8389800360de6000d853380036128e000d84fd8003613be000d827d80036072e000d838b81b72000b0b870002c1bf4000b04150002c1754000b08b30002c1034000b04090002c2dd4000b00090002c1634000b05dd0002c194c000b00170002c0fcc000b003f0002c0014001b03c30006c00ac001b00270006c1ea4001b014b0006c1bec001b017f0006c145c001b0a870006c029c001b04050006c22d4001b03f70006c1ca4001b060b0006c156c001b04d50006c1294001b0a250006c014c001b020b048b40016170e0005810c800160dfa000582ee800160ca60005800b8001607e60005801f80016082a000582ea80016116600058206800160812000585ba800160012000582c6800160e2600058379800161626000583be800160e6600058002800360e52000d809880036124e000d80538003609ee000d8255800360eda000d826080036116e000d80a580036018e000d80af80036116a000d8242800360df2000d8536800360bd6000d8240800360112000d80848003613ee000d805a8003609fe059c8002c2e1c000b06fd0002c1774000b06530002c005c000b03f30002c00fc000b04150002c1754000b08b30002c1034000b04090002c2dd4000b00090002c1634000b07130002c1bcc000b0b130002c0ae4000b02b70002c2de4000b00110002c052c000b03ef0002c1214000b04830002c0014001b04fd0006c141c001b05150006c146c001b04bb0006c0284001b06f90006c0034004305eb0010c037c0043083d0010c010c004301010010c25f4004306470010c2a2400430a0b0010c1554004307850010c0ff4004308530010c02c4004302070010c26b4004307b50010c08c4004303970010c1c7c0043091902ce40016170e0005837e8001616f20005832980016002e000585898001607e600058004800160022000580a580016090a0005810c800160bba0005801f80016082a000582ea80016116600058206800160812000585ba800160b1a00058389800160de6000583be800160e66000584a5800160d360005845a80016116e000580108001607ee000580128001605ce0005810a8001600fe0005830580016080a0005837d80016147a0005858a80016076a000580448001615b60005805980016000a002d8035800b61352002d8536800b61632002d8103800b60dba002d81ed800b61646002d838b800b60eda015e8012c2e1c004b06fd0012c1054004b05d50012c22cc004b040d0012c1024004b0b750012c0024004b058d0012c1774004b06530012c005c004b03f30012c00fc004b094b0012c22d4004b04d50012c156c004b069b0012c22dc004b0b790012c2c4c004b00110012c052c004b04830012c1214004b03ef0012c1c4c004b06f30012c0094005b00890016c028c005b00af0016c0424005b0a3d0016c1bec005b04050016c182c005b02e50016c0ba4005b05af0016c17bc005b020b0016c1f84005b07b50016c01a4005b02070016c15541101) (ReplayFast.packedGroup 3 0x675000dc089c003701fd000dc1fbc0141000185c380006001e0001845980006081e00018374800060de20001800b80006000a000183258000605720001815b80006081a000182048000607ae000182f4800060022000182c6800060b96000181a2800060c1600018202800060df6000183d580006041a000180fd800060036000181fb80006121600018468800060a72000185698000608e200018283800060a6a0001845a80006172e0001845b80006105200018109800060076000180308000600ee00018013800060816000180d1800060dbe000180128000600420001820d800060f6e00018000800ae0b5209ae8000c003c000308b30000c1034000304090000c2de4000301fd0000c00040057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7ab000dc120c00370653000dc2de400370733000dc242c003708d1000dc11c4003704f7000dc087c00370507000dc12d4003708b5000dc1cc40037082b000dc156c003709ff000dc017400370061000dc040c0037022b000dc281c0037089b000dc1e040037059d000dc0814003700d3000dc1714003704ff000dc2a24003707dd000dc1e140037) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x64b000dc0ae4003702b7000dc003c003708b3000dc103400370409000dc0f5c003705e9000dc00440037058d000dc172c00370345000dc182c00370405000dc1bec0037) (ReplayFast.packedGroup 0 0xdc2e1c00370017000dc00140037))))))
def a16 : List (Nat × Nat) := [(0,0xe2c0cf0170074022007), (2,0xe2c064), (4,0x1c58ba005002780b403a011), (6,0x2fc033c15e0a004f813c044004), (7,0xe2c673), (8,0x1c58ba00af04f813c03a011), (11,0xe2c04e), (13,0x38b033c15e0ad00e806802200c), (18,0x1d60cf06402bc15a086), (19,0x2500650148098022007)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3981fa800e6005e00398374800e60de2003985cb800e603560039836f800e60152003981da800e6009e0039810a800e610ee0039811d800e6006e00398205800e60932003980e1800e600ee0039827b800e60e6200398283800e608e200398266800e606aa003981a7800e616f20039845f800e610d2003980fe800e60016003983f4800e60142003980c6800e6030a0039836e800e60ff600398330800e6036207f8801bc13dc006f0471001bc1334006f019d001bc253c006f0801001bc13ac006f017d001bc076c006f079d001bc2adc006f0ad70408400ce06aa003381a7800ce093208a88017c2e1c005f02b90017c0adc005f00050017c0f5c005f05e90017c0d14005f000f0017c22cc005f040d0017c1024005f060b0017c1014005f06fb0017c1ccc005f002d0017c0fd4005f00170017c0044005f040f0017c0004005f07290017c001c005f05790017c1eac005f00150017c0fdc005f090b0017c087c005f05090017c1634005f047d0017c192c005f05cb0017c14d4005f08b70017c1a7c005f00770017c0d54005f034f0017c084c005f01a10017c102c005f04990454400b6170e002d8007800b61166002d8002800b6081e002d8206800b6002a002d81fb800b611a2002d845a800b60022002d8485800b60a6a002d845b800b6002e002d815c800b6056e002d81eb800b60bd2002d81a2800b60812002d8305800b6080a002d837d800b60e66002d8000800b60e52002d8003800b60af2002d83d5800b6043e002d8284800b60b1a002d823e800b60c96002d82e5800b60d3e002d804d800b60036002d81fc800b600ee002d8266800b60a72002d8374800b60de2002d80fd800b615a6002d856a800b6172e002d82bf800b60426002d80ce800b6004e040a800dc0d5400370353000dc1394003704e1000dc025410e1001585c380056002e0015815c80056056e001580028005607ae001582f480056068a00158007800561166001582068005608120015830580056080a0015837d800560e660015800880056081e00158000800560e5200158003800560af2001583d5800560dd200158378800560ca6001583258005606aa001581a880056069e001585bc8005609460015800a8006e124a001b845a8006e0942001b800d800b609ee002d810f800b60a12002d829a800b6096a002d82c6800b6116e002d82e5800b608fa002d834f800b600ba002d803b800b6010a002d8054800b6026e002d80b2800b610c6002d81e5800b610c2002d80ff800b616b6002d81da800b6042a002d801d800b6172e002d8109800b61152002d8205800b60ed6002d80d1800b60dbe002d854e800b6158a002d8105800b6155e002d836e800b6082e002d8015800b6144e002d8050800b60f92002d8200800b6120e002d82ce800b609fe002d80ab800b614ae002d843d800b6013e08788015c005c005702b90015c0adc005700050015c0f5c005705e90015c0d140057000f0015c22cc0057040d0015c10240057060b0015c1014005706fb0015c1eac005700110015c030c0057002f04d74006e170e001b80078006e1166001b82078006e0022001b800a8006e124a001b845a8006e0942001b83998006e000a001b81a28006e081a001b82048006e0c16001b82028006e0002001b83948006e000e001b82bc8006e0946001b800b8006e0572001b815b8006e07ae001b82f48006e0df6001b83d58006e0dd2001b83258006e0ece001b84868006e0e0a001b82e58006e08fa001b82988006e0816001b810a8006e0bda001b80428006e010e001b84158006e0006001b802780ed2002b0b87000ac1ccc002b0005000ac0d14002b000f000ac22cc002b040d000ac1024002b060b000ac1014002b0011000ac103c002b0001000ac1ca4002b0007000ac15e4002b04a3000ac005c002b02b9000ac0adc002b03d7000ac17a4002b06fb000ac1eac002b06e9000ac1bc4002b0653000ac192c002b0355000ac0d44002b0505000ac14ec002b091b000ac1d9c002b040b000ac1004002b05cb000ac11f4002b00d3000ac2924002b005d000ac01cc002b0081000ac2964002b08b7000ac000c002b03b5000ac0fd4002b0015000dc069c0037086f000dc0854172d0003823e8000e06aa000381a78000e0006001b80138006e10d2001b81698006e0a5604568003c14dc0e8d000185c380006001e0001845980006081e00018008800060de20001800b8000605720001815b80006000a000181eb800060bd2000181a280006081a00018204800060c1600018202800060df600018325800060e66000180008001e0af2000783718001e01060007829b8001e0b1a000784928001e0b96000783d68001e116a000784148001e0ab60007803b8001e010a000780108001e07ee0007800d8001e076a00078003800ae0a0e002b838e800ae03fe002b83b4800ae07be002b82498102a000f0b870003c003c000f08b30003c1034000f00110003c0084000f03f70003c2de4000f04090003c14dc000f07410003c0284000f06e90003c1bc4000f00050003c15a4000f090d0003c084c000f040b0003c124c000f000704d040086170e0021846a800860a0e090a800dc156c00370355000dc0d440037007d000dc006410d90011800b8004605720011815b80046000a001181eb800460bd2001181a280046001e0011845980046081a00118204800460c1600118202800460df600118325800460e660011845d80046117a0011805c80046017a0011820d80046038e03f48000c2e1c000300170000c00140003064b0000c0ae4000302b70000c003c000308b30000c1034000304090000c0f5c000305e90000c103c000300110000c1634000305cb0000c0d140003060b0000c1014000306fb0000c1eac000304830000c1ccc000306f10000c1ba400030001000dc0ed4003703f5000dc011400370013000dc006c004303f70010c128c0043055d0010c0024004303df0010c17fc004300850010c26dc00430a590010c0854004308b70010c069c172d) (ReplayFast.packedGroup 3 0x398000800e60e5200398003800e60af2003983d5800e6043e0039823e800e60c96003982e5800e60d3e0039804d800e60036003981fc800e6015200398466800e60a720039843b800e604760039801b800e608160039824d800e6170e00398399800e6000a003981a2800e6001e00398459800e6081a00398204800e60c1600398202800e6002200398207800e6000200398394800e6000e003982bc800e6002a003981fb800e612160039829c800e611a20039829a800e6119a0039845a800e6116e0039800b800e605720039815b800e607ae003982f4800e60df6003983d5800e6043e00398284800e60b1a0039823e800e60c96003982e5800e60d3e0039804d800e60036003981fc800e6005a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x398207800e6002200398374800e60de200398017800e6172e003980d5800e60dbe0039810a800e611a20039845a800e608120039815c800e6056e00398002800e607ae003982f4800e6121600398284800e60b1a00398399800e6068a00398305800e6080a0039837d800e6005a003981da800e6009e003981fa800e60a6a0039845b800e6002e) (ReplayFast.packedGroup 0 0x3985c3800e6001e00398459800e6081a0039800a800e607ee))))
def a17 : List (Nat × Nat) := [(0,0x1c5805c01d), (1,0x25011e032817806002900f804401c007), (3,0x6782bc13a091), (8,0xe2c0ce), (10,0x1c5805c02d), (13,0x13403280ec06e035), (16,0x6782bc15a091), (21,0x38b047c0a202600b004401a007), (22,0x1c5805c007), (23,0x1c5814e02e), (25,0x25006501b80a404c011), (27,0x3e81ce0bf05a82c81600ad054829813a087), (28,0x1c5807802e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf001cc22cc0073040d001cc10240073060b001cc1014007306fb001cc1ea400730011001cc192c00730039001ec1d9c007b04d1001ec1364007b0627001ec196c007b005101e8400e6002e00398000800e605720039815b800e6000a003981eb800e60bd2003981a2800e6001e00398459800e6081a00398204800e60c1600398202800e60df6003983d4800e6002200398399800e6043e00398282800e6108a003983a3800e6089e003982bc800e608fe09c6801bc0004006f000f001bc22cc006f040d001bc0fdc006f04a5001bc1ccc006f02b9001bc0adc006f0005001bc0f5c006f05e9001bc0d14006f0409001bc182c006f0405001bc1bec006f0b15001bc01ec006f0355001bc0d44006f01ff001bc21bc006f0093001bc005c006f07a9001bc0044006f051d001bc00dc0073021f001cc141400730577001cc1d04007309b7001cc2bcc0073020b001cc2aec0b3d003785c3800de000200378007800de116600378206800de07ee00378252800de002e0037815c800de056e00378002800de07ae003782f4800de068a00378204800de0c1600378202800de0df6003783d4800de0e660037858a800de00f6003781aa800de06a2003780ff800de10de00378049800de140200378106800de0022003783b3800de09a200378422800de0aee00378094800de136e00378105800de009e003782cf800de116a0037855d800de02c60af28017c2e1c005f05270017c0834005f00170017c0004005f02b90017c0adc005f00050017c0f5c005f05e90017c0d14005f000f0017c22cc005f040d0017c1024005f060b0017c1014005f06fb0017c1ea4005f00110017c194c005f064b0017c2de4005f07330017c29fc005f05790017c00bc006f0767001bc172c006f047d001bc00e4006f00a1001bc1474006f0185001bc158c006f0037001ec1fcc007b07ef001ec081c007b018d001ec199c007b06dd001ec0174007b003b001ec07fc007b0aa5001ec15cc007b01d1001ec034c0801003b83fc800ee072607f6801bc158c006f0185001bc1474006f0733001bc0014006f0345001bc003c006f08b3001bc1034006f0409001bc182c006f0405001bc0044006f0a7f001bc15e4006f047d001bc005c006f064b001bc0ae4006f02b7001bc172c006f0527001bc0004006f03d7001bc194c006f036d001bc00dc0077017b001dc20540077023f001dc2a9400770227001dc1fe4007707f7001dc075c0077020b001dc1004007705e1001dc034c00770103041a400e6170e00398000800e6001e00398459800e6081a00398204800e6041a00398008800e6000a003981a2800e6005e003983b3800e609a20039800b800e60c960039815c800e6056e003982e5800e60e6600398305800e6080a0039853f800e60af200398293800e607ae003982f4800e60df60039858a800e60f5200398016800e60816003982a9800e6033a003982a7800e61002003983f8800e60702003980fe800e606da00398552800e60afe00398404800e607560039856b800e60dbe003980ed800e60736003983ce800e607c60039840b800e6116e003981028033a005f07330017c0014005f03450017c003c005f08b30017c1034005f04090017c182c005f04050017c0044005f0a7f0017c15e4005f05270017c0ae4005f02b70017c0f5c005f05e90017c1bec005f0b150017c0004005f02190017c2de4005f04710017c13dc005f021f0017c1414005f05070017c00bc00730037001cc02840073002d001cc102c0073019d001cc05f400730aa5001cc15fc00730809001cc0eac00730b63001cc06d415e1003781b6800de03fa00378000800de0e6600378002800de068a00378007800de116600378206800de081200378305800de080a00378008800de14fe003782bc800de090a00378293800de002e0037815c800de056e003781eb800de0bd20037837d800de0f5200378329800de0c96003780c2800de02f60037840a800de018e00378552800de044e00378200800de0ff200378069800de090200378115800de15560037841e800de082e00378080800de01de08388017c141c005f021f0017c11c4005f07330017c0014005f03450017c003c005f08b30017c1034005f04090017c182c005f04050017c0044005f0a7f0017c15e4005f02b90017c0adc005f03d70017c17a4005f06fb0017c2c54005f00170017c0004005f07a90017c192c005f0b790017c0054005f040b0017c00b4005f00a10017c0614005f07f30017c081c005f018b0017c061c005f08b70017c1634005f00650017c172c005f047d0017c199c005f00770019400b60002002d8242800b6002e002d815c800b6056e002d8002800b607ae002d82f4800b6068a002d8007800b61166002d8206800b60812002d8305800b6080a002d837d800b60f52002d81aa800b6069e002d823f800b60016002d824e800b610d2002d8039800b60122002d8412800b60d2e002d8227800b605b20844800ac1414002b0471000ac06740fe1000185c38000600220001800b8000605720001815b80006000a000181eb800060bd2000181a280006001e0001845980006081a00018204800060c1600018202800060df6000183258000616f20001839980006081e00018378800060dd200018000800560e5200158003800560af2001583d580056002a002d81fb800b61216002d8468800b60a72002d8266800b609ee002d810f800b60a0e002d8284800b60a6a002d825a800b6116a002d8398800b60b1a002d845b800b6119a002d82e5800b608fa002d834f800b600ba002d804d800b6026e002d80b2800b60036002d81fc800b6005a002f81fa800be005e003785cb800de03560037836f800de03860037801c800de0a92003782ab800de091600378455800de0f06003782ce800de14b600378227800de107a00378502800de03fa003780ff800de0fd20037801d800de0142003783dd800de104a003781e2800de006e040a801dc2e1c0077018d001dc0614007706dd001dc07540ff1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x47816b8011e0e3a004783b38011e09b2065a8021c2e1c008705270021c1474008701850021c158c008707f90021c00ec008706dd0021c0634008708150021c1fcc008701cd0021c073c008701790021c2adc0087079d0021c1e84102d003d8007800f61166003d8206800f607ee003d8293800f60e66003d815c800f6056e003d8002800f607ae003d82f4800f6068a003d8204800f60c16003d8202800f60df6003d858a800f616f2003d80ff800f60072003d8050800f6030a0036801cc2e1c00730001001cc12940073007b001cc001400730355001cc0d440073086f001cc024c00730081001cc02140073020d001cc086400730017001cc0ae4007302b7001cc0f5c007305e9001cc0d140073) (ReplayFast.packedGroup 2 0xbe170e002f8399800be0572002f815b800be000a002f81eb800be0bd2002f81a2800be001e002f8459800be081a002f8204800be0c16002f8202800be0df6002f858a800be0002002f810c800be0022002f800b800be16f2002f8106800be005e004781fb8011e007a004780218011e01420047801c8011e16b6))))
def a18 : List (Nat × Nat) := [(0,0xe2c02e), (10,0x17e0b505682a414c088), (22,0xe2c03e014806402200b), (23,0x71605a829813a087), (27,0x38b02f015809d04c825011a087), (28,0xe2c09d016806401800b), (29,0x1b60bc050027412808c), (30,0xe2c0b5056027411a087), (33,0x16a0ac04e8264118087)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x733002ac004c00ab00550030c281c00c309c70030c113c00c3045d0030c17fc00c300d30030c100400c300530030c12b400c304f50030c13cc00c304ef0030c08fc00c3059d0030c248c00c302b10030c134c00c304970030c156400c30a5f0030c159400c3007f0030c01441169005585c38015600020055800880156001e0055845980156081a005582048015605720055815b80156000a005581eb801560bd20055802e8015600e600558027801560b1a0055828d801560d360055845b8015600ca00328029c2e1c00a700110029c001400a703d70029c194c00a702b90029c26340801005185c380146002200518007801461166005182068014608120051815c80146056e005180028014607ae005182f4801460b1a0051828d8252a009f00170027c0004009f02b90027c0adc009f00050027c0f5c009f05e90027c0d14009f000f0027c22cc009f040d0027c1024009f060b0027c1014009f06fb0027c1ea4009f064b0027c172c0271004d82b180136001e004d845980136081a004d820480136005e004d8394801360e66004d815c80136056e004d80028013607ae004d82f480136068a004d830580136080a004d837d80136162a004d8008801360e8a004d80bc801360af2004d8241801360032004d82a980136033a07f08023c003c008f08b30023c1034008f04090023c00bc008f07290023c1ccc008f02b90023c0adc008f00050023c0f5c008f05e90023c0d14008f060b0023c1014008f06fb0023c2c54008f00170023c0004008f07a90023c192c008f0b790023c0284008f04db0023c011c009b058d0026c172c009b01390026c1344009b005d0026c01dc009b004b0026c102c009b054f00244012e0002004b80088012e000a004b81a28012e001e004b84598012e081a004b82048012e0c16004b82028012e06aa004b81a78012e0e66004b824a8012e005a004b824e8012e0af2004b84348012e0dfe004b83718012e03fa07be8024c1ccc009302b90024c0adc009300050024c0f5c009305e90024c0d140093000f0024c22cc0093040d0024c10240093060b0024c1014009306fb0024c2c540093002f0024c0064009307290024c005c009300010024c1ea4009305530024c0674009307f10024c07f4009301750024c15e4009304850024c004c1085004785c38011e0e660047815c8011e056e004780028011e07ae004782f48011e068a004780078011e1166004782068011e0812004783058011e080a0047837d8011e162a004780178011e0e52004785bc8011e01420047826d8011e0032004783d28011e00020047810c8011e0022004783798011e0e26004785438011e0af2004780248011e008e004b83da8012e08e2004b810f8012e0a0a004b80168012e0096004d80ce8102a008f0b870023c2de4008f000f0023c22cc008f040d0023c1024008f00a10023c0124008f00010023c1ccc008f00050023c0d14008f060b0023c1014008f02b90023c0adc008f03d70023c17a4008f06fb0023c2c54008f002f0023c1ca4008f04db0023c0064008f00110023c2a1c008f05790023c1214008f07130023c1bcc008f07a50023c0864008f00170023c1ea4008f06530023c0d54008f034f0023c011c009b099b0026c0f6c009b04010026c11d4009b05150026c034c009b09fd0026c01cc009b004b0026c0674009b040b0026c002c009b049d04344012e0a46004b83fd8012e0afe004b84048012e036e004b81d582bc2009307330024c0014009303450024c003c009308b30024c1034009304090024c182c009304050024c0ae4009302b70024c0f5c009305e90024c1bec00930b150024c00bc009307290024c136c009300190024c004400930a870024c15e4009300010024c0db40093018f0024c22dc009304d70024c00b40093040b0024c154c0093019d0024c153c0fe1004785c38011e0e66004780028011e068a004780078011e1166004782068011e0812004783058011e080a0047815c8011e056e004781eb8011e0bd20047837d8011e162a004780178011e0e520047826d8011e0032004780088011e150e004782bc8011e0e26004783798011e00020047848b8011e0f6a004783f08011e06da004780c78011e08ea0047845b8011e09ae004780168011e0816004780ce81fc2008b0b870022c1ccc008b02b90022c0adc008b00050022c0f5c008b05e90022c0d14008b000f0022c22cc008b040d0022c1024008b060b0022c1014008b06fb0022c2c54008b00170022c0004008b07a90022c0044008b06530022c192c008b020b0022c0114008f004d0023c012c008f02d70023c0b6c008f058d0023c105c008f08b50023c1bcc008f07130023c2a1c008f08f70023c1ed4008f04c10023c15e4008f07310023c063c008f09290023c22dc008f04010023c135c008f00d30023c19ec008f015f0023c07dc12310019800780066116600198206800660812001983948006600020019810c80066002e0019815c80066056e001980028006607ae001982f480066068a0019830580066080a0019837d800660f52001980088006606aa001981a88006607ee00198252800660aba0019803d800660032004783018011e10c6004782c68011e0102004780238012614ba004981058012600960049845a801260982004985c3801260022004983798012600020049825280126002e0049800280126068a00498007801261166004982068012608120049830580126080a0049815c80126056e004981eb801260bd200498329801260e66004982c9801261252004982bc801260cfa0049806981002008f0b870023c0014008f03510023c003c008f08b30023c1034008f04090023c1ca4008f00190023c0004008f04a50023c0d54008f055d0023c218c008f00930023c0204008f02b90023c0adc008f03d70023c17a4008f058d0023c0864008f00170023c0d14008f060b0023c1014008f06fb0023c1ea4008f00110023c1ccc008f05e70023c17fc008f0a1d0023c19f4008f08b50023c145c1295) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf0023c22cc008f040d0023c1024008f002f0023c1ca4008f00110023c0014008f03450023c182c008f04050023c1ccc008f00470031c013400c7040b0031c018400c704830031c15e400c706ff0031c1b8c00c7017303df401860412006180078018611660061820680186081200618394801860e660061815c80186056e006180028018607ae006182f480186068a0061830580186080a0061837d80186162a00618008801860032006180228018600aa006182bc801860ec608d4802ac000400ab0495002ac086400ab0017002ac0ae400ab02b7002ac001400ab03d7002ac17a400ab0345002ac003c00ab08b3002ac103400ab0409002ac182c00ab0405002ac1bec00ab07a9002ac194c00ab) (ReplayFast.packedGroup 2 0x136170e004d8007801361166004d8206801360812004d8017801360e52004d800880136000a004d81a2801360c16004d8202801360572004d815b8013607ae004d82f4801360ca6004d839980136009a006182058018600c2006381088018e09060063829f8018e0a7a006382bc8018e0b1a006382008018e0dc60063834481d02008f))))
def a19 : List (Nat × Nat) := [(12,0x716056027004000b), (34,0xe2c0ad043808003a01b), (35,0x71605a8298118087), (36,0x38b04401700b5054829810e020), (37,0x1c5825008c01f00a403200b), (38,0x71605a8298132087), (39,0x71608f008003e01d), (40,0x38b02ec13201e), (41,0x38b0400132060), (42,0x38b026405202000e806802200b)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := ReplayFast.packedGroup 5 0x9c0ae4002702b70009c0014002703d70009c17a4002703450009c1034002704090009c182c002704050009c1bec00270b150009c2de40027020d0009c120c002700130026c1e8c009b00190026c0114009b00310026c0284009b00550026c2de4009b000f0026c22cc009b040d0026c1024009b00050026c120c009b07330026c0ae4009b02b70026c0f5c009b05e90026c0d14009b060b0026c1014009b06fb0026c2c54009b00130026c0834009b00190026c0114009b00310026c0284009b04e70026c0004009b04850026c080c009b01fb0026c005c009b07a90026c192c009b03410026c0bb4009b040b0026c0124009b058d0026c172c009b04d10026c013c009b005d0026c023c009b09c70026c1a44009b044f0026c034c009b09350026c2a04009b00530026c01b4009b092d0026c08fc009b04e102b24012602f2004982a880126030e0049828d81fca008f04e70023c0d54008f03530023c226c008f0099043a400c609ce003181aa800c606a6003180188011e09c60047844d8011e013208748017c2e1c005f07330017c0ae4005f02b70017c0014005f03d70017c17a4005f03450017c003c005f08b30017c1034005f04090017c182c005f04050017c1bec005f0b150017c005c005f00010017c1ea4005f00110017c2de4005f002f0023c1ca4008f00470024c07fc0093004d0024c0284009304db0024c0064009305230024c0114009300570024c15e400930af70024c121400930a9b0024c2c2400930b050024c002c0093040b0024c153c00930049002fc154c00bf019d002fc017400bf0089002fc04d400bf07f1002fc201400bf004f002fc0dac00bf036f002fc085400bf058d002fc248400bf0a8b002fc26ac00bf06f3002fc179c00bf05ff002fc24bc00bf0821002fc1b840b39000b80008002e090a000b800b8002e0572000b815b8002e000a000b81eb8002e0bd2000b81a28002e001e000b84598002e081a000b82048002e0c16000b82028002e0df6000b83d48002e06aa000b81a78002e093a000b80058017e10d2005f80398210a00af0b87002bc1ccc00af02b9002bc0adc00af0005002bc0f5c00af05e9002bc0d1400af000f002bc22cc00af040d002bc102400af060b002bc101400af06fb002bc2c5400af002f002bc1ca400af0b79002bc013400af00a1002bc136c00af0019002bc011c00af0001002bc004400af0017002bc194c00af064b002bc0d5400af034f002bc1bfc00af06e3002bc235400af0a87002bc2b2c00af08d9002bc11d400af0507002bc060c00af04b9002bc163400af01bb002bc1cc400af0401002bc172c00af04d1002bc013c00af07e9002bc017400af005f002bc01dc00af0103002bc081c00af0049002bc102c00af0495002bc127400af0867002bc019400af08b7002bc064400af06dd002bc106c00af0a0f002bc036c00af0997002bc167400af0855002bc13fc00af0833002bc015c117d
def a20 : List (Nat × Nat) := [(5,0xe2c029010006402200c), (9,0x38b188016808701a8074022004), (23,0x38b02d414c087), (24,0x19406a02000e806803200c), (35,0x3280e006a02000e806802800c), (36,0xa904f8264128087)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1499 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1499 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1499 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1499 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1499 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1499 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1499 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1499 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1499 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1499 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1499 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1499 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1499 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1499 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1499 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1499 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1499 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1499 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1499 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1499 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1499 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1499 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1499 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1499 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1499 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1499 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1499 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1499 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1499 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1499 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1499 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1499 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1499 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1499 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1499 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1499 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1499 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1499 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1499 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1499 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1499 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1499 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1499 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1499 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1499 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1499 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 43, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1499 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<2987) : outRef i%2≠0 → outRef i/2<1499 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<2987 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<2987 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<2987 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<2987 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<2987 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<2987 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<2987 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<2987 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<2987 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<2987 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<2987 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<2987 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<2987 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<2987 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<2987 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<2987 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<2987 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<2987 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<2987 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<2987 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<2987 → wantedMask (newAt (1280+i.val))=get4 s21 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<2987 → wantedMask (newAt (1344+i.val))=get4 s21 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<2987 → wantedMask (newAt (1408+i.val))=get4 s21 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 27, newAt (1472+i.val)<2987 → wantedMask (newAt (1472+i.val))=get4 s21 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1499) : newAt i<2987 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
