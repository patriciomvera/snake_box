import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit000356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 24 z).toNat +
  (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 24) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,mult] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;> rcases Bool.eq_false_or_eq_true (adjacent 24 z) with b|b <;> rcases Bool.eq_false_or_eq_true (adjacent 40 z) with c|c <;> rcases Bool.eq_false_or_eq_true (adjacent 48 z) with d|d <;>
      simp only [a,b,c,d,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) := ∀ z ∈ columns true, ¬bad w z = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,24,40,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) = 16 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0,24,40,48]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 24 (by decide)
  have h2 := bound 40 (by decide)
  have h3 := bound 48 (by decide)
  exact List.countP_eq_zero.mp (show (columns true).countP (bad w) = 0 by omega)
end Q7.Orbit000356
namespace Q7.Orbit000356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0,24,40,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit000356
namespace Cert000356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert000356
namespace Cert000356
open Q7.Orbit000356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,24,40,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forced : ∀ x, x ∈ columns true → 2 ≤ mult x → ¬present f x
  filled : ∀ x, x ∈ columns true → mult x = 0 → present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem forcedC (x s : Nat) (h : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid f (neg (slot x s)) := by
  apply negOk
  intro yes
  apply m.forced x h.1 h.2.1
  have := h.2.2
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · exact Or.inl yes
  · exact Or.inr yes
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem filledC (x : Nat) (h : x ∈ columns true ∧ mult x = 0) :
    Valid f (both x) := by
  exact (m.filled x h.1 h.2).elim (fun a => left (posOk a)) (fun a => right (posOk a))
end Model
end Cert000356
namespace Q7.Orbit000356
open Cert000356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 24 40 48 = [0, 0, 0, 3, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x hx h2 yes
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    have mem := (h.present_iff bx).mp yes
    apply cut true x hx
    simp [bad,mem,h2]
  · intro x hx h0
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    apply (h.present_iff bx).mpr
    apply Classical.byContradiction
    intro no
    apply cut true x hx
    simp [bad,no,h0]
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 24, 40, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit000356

open Q7.Orbit000356 Cert000356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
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
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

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

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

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

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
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

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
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
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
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

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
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

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s700048 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359083) (lf 90119) (lf 90119)) (lf 56628003282983) (lf 963883583378350214) (lf 66527500738633)) (node (lf 13624270987) (lf 1071952929991475342) (lf 62127843418185) (lf 17248952559)) (node (lf 114358941237384) (lf 106115288719513) (lf 66526426767385) (lf 16980549821)) (node (lf 86322065875085) (lf 69823350956079) (lf 69825364451407) (lf 3416479))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (lf 3825541129) (lf 972891882211819656) (lf 16040943787)) (node (lf 112711552835723) (lf 4362444817) (lf 123709085556881) (lf 1135043461982748852)) (node (lf 1237015) (lf 9150449853405433594008) (lf 9150593986187843240088) (lf 9445881518900173848766)) (node (lf 86441664369572064459407374) (lf 105015911243935) (lf 140202699612319) (lf 3162419))) (node (node (node (lf 40133852209157) (lf 1245208) (lf 40133852209157) (lf 40133852209157)) (lf 102816082649227) (lf 100344237589254090412032012) (lf 16980222125)) (node (lf 1171471) (lf 12416622757) (lf 14564368581) (lf 66528305946681)) (node (lf 84628054252196339615170568) (lf 1548349) (lf 1810525) (lf 70926621089889)) (node (lf 2080612377) (lf 141300197744825) (lf 141302345441489) (lf 3359055))) (node (node (lf 6198790635083801870468) (lf 12684992653) (lf 131406606491847) (lf 132507192090799)) (node (lf 113810124955787) (lf 12819292311) (lf 14564384919) (lf 69827377979451)) (node (lf 87421711769739) (lf 139100906021021) (lf 123709890928845) (lf 141304224555201)) (node (lf 4362280977) (lf 117111478853765) (lf 1876165) (lf 3375457)))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 1138823) (lf 1138823)) (lf 10847144912192706764806) (lf 40136939708425) (lf 62129453998121)) (node (lf 1155085) (lf 4362461229) (lf 62128917192777) (lf 140753663541456)) (node (lf 10182981059645284720644) (lf 136901614297241) (lf 119311441666201) (lf 69827243728959)) (node (lf 121508719730843) (lf 69823216672815) (lf 69825364418591) (lf 3178773))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (lf 92919873962120) (lf 58829174317131) (lf 16175161549)) (node (lf 95118293082253) (lf 7583834153) (lf 132505178546321) (lf 69827109511271)) (node (lf 87421443301511) (lf 8254873643) (lf 8255135771) (lf 70927023841377)) (node (lf 122606218076303) (lf 140200551833775) (lf 140202699514015) (lf 3326259))) (node (node (node (lf 110510650499207) (lf 1409068) (lf 110510650499207) (lf 110510650499207)) (lf 4094009387) (lf 14832771277) (lf 1135039062795190444)) (node (lf 43433863536647) (lf 12685058197) (lf 16443482325) (lf 113643749955258445145505848)) (node (lf 101715094462601) (lf 68723839311925) (lf 68725718605853) (lf 141304359002305)) (node (lf 2080579601) (lf 1153027620231151800) (lf 1153045214564909264) (lf 3539279))) (node (node (lf 7379454317793767399558) (lf 91277957943849737030778894) (lf 8191291231262545068174) (lf 140203907735759)) (node (lf 113811198828687) (lf 16577388695) (lf 16577650887) (lf 140204713140411)) (node (lf 120407060603019) (lf 106115557073053) (lf 139103322218653) (lf 141303419248833)) (node (lf 1351717) (lf 1026937276964839556) (lf 1892455) (lf 3490145)))) (node (node (node (node (lf 10000343173) (lf 3539313) (lf 10000343173) (lf 10000343173)) (lf 127005875314855) (lf 99135754527527676485861384) (lf 8255299691)) (node (lf 42333143932933) (lf 3154452497) (lf 132505178595529) (lf 68727597867061)) (node (lf 99516071190661) (lf 101716973658265) (lf 123709622493337) (lf 115457138711704186634616894)) (node (lf 846763051944411276) (lf 106115691405471) (lf 123710025195679) (lf 3522847))) (node (node (node (lf 13355786375) (lf 3473789) (lf 13355786375) (lf 13355786375)) (lf 1400875) (lf 1053962173398221003) (lf 16980517093)) (node (lf 112710479093893) (lf 1499317) (lf 185823505596500) (lf 140204444672231)) (node (lf 118207768879239) (lf 16845873339) (lf 16846135515) (lf 70927023808577)) (node (lf 122608365592727) (lf 9371806279240076607646) (lf 9371950412022486253726) (lf 3342663))) (node (node (node (lf 92918464454789) (lf 1671244) (lf 92918464454789) (lf 92918464454789)) (lf 11068316684945203691532) (lf 8117504253868195217548) (lf 62129856700463)) (node (lf 113809185431691) (lf 16443154581) (lf 16443416725) (lf 1153058410315284664)) (node (lf 828746454143238280) (lf 68723570810909) (lf 68725718556749) (lf 141304358904033)) (node (lf 6509813777) (lf 1613893) (lf 1925349) (lf 3342675))) (node (node (lf 2885902347) (lf 131404458746027) (lf 1712209) (lf 131407411798191)) (node (lf 1187857) (lf 66524279136281) (lf 66526426882121) (lf 2072701)) (node (lf 120409073901723) (lf 139100905971885) (lf 9298167940976811278492) (lf 3219847)) (node (lf 95119098552453) (lf 43435608825863) (lf 16577847527) (lf 3228003)))) (node (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (lf 819750800968704134) (lf 972891882211819716) (lf 1925323)) (node (lf 95117487743115) (lf 7583686673) (lf 132505178595473) (lf 136905641205973)) (node (lf 117108525670533) (lf 136902151184553) (lf 123709622395033) (lf 9445881521099734106334)) (node (lf 8117414155484147122316) (lf 140200686117047) (lf 140202833862863) (lf 3326251))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (lf 96218878664843) (lf 1679437) (lf 16980517037)) (node (lf 7526974222789667537028) (lf 1482805) (lf 14631485652) (lf 1144050661371592886)) (node (lf 963870386419851398) (lf 12550758555) (lf 14967070875) (lf 70926889590897)) (node (lf 999903581552459926) (lf 532541) (lf 123710025179345) (lf 3457353))) (node (node (node (lf 92919001391241) (lf 2031736) (lf 92919001391241) (lf 92919001391241)) (lf 12684992683) (lf 100948774286038799349235726) (lf 69826438291535)) (node (lf 96217938927759) (lf 12416639143) (lf 103367511432038939215052822) (lf 1153058410180837560)) (node (lf 972878684850667656) (lf 106115557187741) (lf 139103322218715) (lf 141304224751841)) (node (lf 6509797401) (lf 55531042054213) (lf 7852597349) (lf 3359067))) (node (node (lf 11476770955) (lf 131403384938639) (lf 53331750412361) (lf 9372026984762366017742)) (node (lf 114908697043081) (lf 66524279119897) (lf 66526426865689) (lf 14020102025498824769596)) (node (lf 1286173) (lf 9298010295745849426076) (lf 53332690001999) (lf 3293443)) (node (lf 1026919682362613892) (lf 127007486189767) (lf 15503777959) (lf 3391845))))) (node (node (node (node (node (lf 141837671120900) (lf 3285391) (lf 141837671120900) (lf 141837671120900)) (lf 56628540153895) (lf 1035945575462789254) (lf 66527500738601)) (node (lf 11476885643) (lf 1071961176664260750) (lf 44535388905489) (lf 16175194321)) (node (lf 114358941221000) (lf 136902151184567) (lf 123709622509769) (lf 16980353213)) (node (lf 103914386186389) (lf 69823350956063) (lf 52232909873183) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716168335497) (lf 972891882211803272) (lf 16846250187)) (node (lf 86321394720901) (lf 7583834157) (lf 132505178579089) (lf 1117027413064843444)) (node (lf 30238247673863) (lf 9150418326558640242840) (lf 9150562459341049888920) (lf 2105473)) (node (lf 87421577519247) (lf 140200551866543) (lf 140202699579599) (lf 3227955))) (node (node (node (lf 40134926082057) (lf 1277980) (lf 40134926082057) (lf 40134926082057)) (lf 1053944578930204810) (lf 12249052440094493458444) (lf 1135039063198040268)) (node (lf 43432789794827) (lf 12416622741) (lf 16443449557) (lf 113643749955258445950943320)) (node (lf 84122774184073) (lf 68723839311931) (lf 53332555817037) (lf 70926621089857)) (node (lf 2080612369) (lf 141300197728441) (lf 1013431976714764496) (lf 3408207))) (node (node (lf 7379382255801213173892) (lf 846771849111306380) (lf 122609439662223) (lf 140203907735783)) (node (lf 113811198697611) (lf 16577454263) (lf 14967038151) (lf 68727732002907)) (node (lf 102815008792731) (lf 106115557138605) (lf 139103322218709) (lf 141303956250849)) (node (lf 6509764625) (lf 125907571875973) (lf 1876133) (lf 3408225)))) (node (node (node (node (lf 9262121092) (lf 3457393) (lf 9262121092) (lf 9262121092)) (lf 100617059377319) (lf 99135754527527676485877828) (lf 66527500509225)) (node (lf 42333143932939) (lf 3154485265) (lf 62127843385361) (lf 2007157)) (node (lf 86321931657349) (lf 106115288703145) (lf 136903762043033) (lf 69827243532351)) (node (lf 103914386137229) (lf 69823216672799) (lf 69825364353055) (lf 3277079))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (lf 828755251310133384) (lf 43435877294091) (lf 16175161517)) (node (lf 112710479126669) (lf 7583637521) (lf 132506252353681) (lf 69827109511255)) (node (lf 100615985504407) (lf 12819341499) (lf 104576584825608357357895706) (lf 70927023841345)) (node (lf 122608365592731) (lf 140200551833759) (lf 9371954918371161194702) (lf 3244349))) (node (node (node (lf 92919001325703) (lf 1425454) (lf 92919001325703) (lf 92919001325703)) (lf 33538124898317) (lf 14027432077) (lf 1957999)) (node (lf 43433863667727) (lf 16443220149) (lf 14832803989) (lf 113643749955257345633878072)) (node (lf 119307280507017) (lf 68723839311917) (lf 68725987057741) (lf 141304358969585)) (node (lf 4362330137) (lf 140750441922748) (lf 1153045214430691536) (lf 3227987))) (node (node (lf 7379454317793767399556) (lf 96218744414351) (lf 8781587041621250719886) (lf 140203907735727)) (node (lf 6420178585566483398790) (lf 9076653869361651826838) (lf 14430036119) (lf 1144052860663447770)) (node (lf 120409073885339) (lf 139101174472877) (lf 121510330736797) (lf 9482770506747171700960)) (node (lf 55528894308389) (lf 1630279) (lf 7986815079) (lf 3514795)))) (node (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (lf 127004935774343) (lf 110514274869385) (lf 13355992209000575352874)) (node (lf 42334217674757) (lf 7583686697) (lf 114912858284177) (lf 68727329300565)) (node (lf 117108257235077) (lf 136901614280873) (lf 119311307448473) (lf 115457138711704186097745982)) (node (lf 990878240020267148) (lf 140200686117051) (lf 123710025162959) (lf 3326245))) (node (node (node (lf 10134610055) (lf 3506557) (lf 10134610055) (lf 10134610055)) (lf 32438613270539) (lf 1053955576194228362) (lf 16175112397)) (node (lf 112711552835717) (lf 1532085) (lf 1761493) (lf 140204444672215)) (node (lf 100615985488007) (lf 12819325099) (lf 14832853147) (lf 70927023743073)) (node (lf 122608365592719) (lf 1581121) (lf 1843297) (lf 3375433))) (node (node (node (lf 110510650499205) (lf 1687630) (lf 110510650499205) (lf 110510650499205)) (lf 103915460059301) (lf 1695823) (lf 69826438324303)) (node (lf 87420906365063) (lf 9002857885867424645268) (lf 9003002018649834291348) (lf 9445854497302812229816)) (node (lf 972861642219094152) (lf 68723570745373) (lf 68725718556701) (lf 141304358904001)) (node (lf 6510092319) (lf 46734412161093) (lf 1925351) (lf 3391829))) (node (node (lf 5033517067) (lf 131403384971407) (lf 44535523156041) (lf 140203773452463)) (node (lf 79724190736521) (lf 66524816023605) (lf 48934106505241) (lf 68727732084797)) (node (lf 981871590655615114) (lf 139100905971869) (lf 9298154428528259072156) (lf 3227907)) (node (lf 125905692598437) (lf 56630687948871) (lf 16040911047) (lf 3260771)))) (node (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (lf 1035927981128999046) (lf 7969930299079227113608) (lf 1925291)) (node (lf 112709673787531) (lf 4362444841) (lf 123709085556937) (lf 136905641074869)) (node (lf 117110136348821) (lf 136902151184537) (lf 136904298930329) (lf 9445881521099734106302)) (node (lf 990895282651824268) (lf 106115691307167) (lf 123710025097375) (lf 3391789))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129204361732267) (lf 51132458688581) (lf 16174915757)) (node (lf 7527046286980976582794) (lf 4094107701) (lf 1744981) (lf 1144050110474928310)) (node (lf 1253401) (lf 16845856939) (lf 14698504347) (lf 70926889590881)) (node (lf 999903581552459918) (lf 532537) (lf 141302345490649) (lf 3375437))) (node (node (node (lf 110511187435657) (lf 2064508) (lf 110511187435657) (lf 110511187435657)) (lf 11611234445) (lf 100949364644900102929465358) (lf 69826438094895)) (node (lf 113810124972175) (lf 12416639127) (lf 14967054551) (lf 2056315)) (node (lf 972878684850651272) (lf 139101174472891) (lf 123709890977949) (lf 141304224751809)) (node (lf 4362313745) (lf 55530236715013) (lf 7047258181) (lf 3391835))) (node (node (lf 13624254603) (lf 131404458745999) (lf 62127843434569) (lf 9372022478413690945710)) (node (lf 79724123619464) (lf 66524816023577) (lf 66526963769417) (lf 16980599005)) (node (lf 33537051025421) (lf 1564735) (lf 69825498701903) (lf 3318163)) (node (lf 1026919682631049348) (lf 113812943986823) (lf 1108016365720617126) (lf 3359079))))) (node (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (lf 56628540203047) (lf 1035945575865442438) (lf 66528037642313)) (node (lf 13624369291) (lf 1071961176664227982) (lf 62128917192781) (lf 141303419363537)) (node (lf 1220629) (lf 101717107875993) (lf 136904298930391) (lf 9445872513900345000124)) (node (lf 103914386186381) (lf 69823216705583) (lf 69825364451359) (lf 3547567))) (node (node (node (lf 1105927) (lf 3244411) (lf 1105927) (lf 1105927)) (lf 101716168319113) (lf 1663051) (lf 16846250155)) (node (lf 95117487743109) (lf 7583670289) (lf 132506252353737) (lf 1135041811574325428)) (node (lf 47832446984199) (lf 1531963) (lf 1794139) (lf 70927023841401)) (node (lf 105014032031895) (lf 140200551866527) (lf 122609976598687) (lf 3277107))) (node (node (node (lf 84122371432583) (lf 1294366) (lf 84122371432583) (lf 84122371432583)) (lf 1053944579064422538) (lf 12249052440094493409292) (lf 1135039063197843628)) (node (lf 43433863536651) (lf 16443187381) (lf 14564368533) (lf 113643749955258445950943288)) (node (lf 101715094462613) (lf 68723570860077) (lf 68725987057755) (lf 70926620958785)) (node (lf 4362330141) (lf 106115624304824) (lf 1153045214564942040) (lf 3457359))) (node (node (lf 7379454313395251101828) (lf 1433647) (lf 131405532684431) (lf 132507192058063)) (node (lf 96217938911367) (lf 12282290327) (lf 16577716439) (lf 13946306040904549089338)) (node (lf 120407194837147) (lf 106115557138589) (lf 123709890928797) (lf 141303956250817)) (node (lf 6510092313) (lf 1026932878649892996) (lf 16443547813) (lf 3440993)))) (node (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (lf 96218610196615) (lf 99135754491495030974873608) (lf 108807751456828358694338600)) (node (lf 42334217674763) (lf 7583686701) (lf 62128917192721) (lf 68727597867109)) (node (lf 99516339658901) (lf 106115288703129) (lf 123709622493385) (lf 115457138711704186634747998)) (node (lf 121508719730837) (lf 69823216607263) (lf 123710025195727) (lf 3522841))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (lf 101166412513416) (lf 113813212455051) (lf 16980467885)) (node (lf 112711552868493) (lf 7583834129) (lf 8855446076609906966728) (lf 69827109511223)) (node (lf 118208171548823) (lf 12685107371) (lf 14967087323) (lf 70927023808625)) (node (lf 105014031999119) (lf 140200551768223) (lf 9371954918371161129118) (lf 3350935))) (node (node (node (lf 110512261111943) (lf 1572928) (lf 110512261111943) (lf 110512261111943)) (lf 4094009357) (lf 13758931085) (lf 69826572574799)) (node (lf 87420906365067) (lf 12148056213) (lf 16443416773) (lf 136905775554745)) (node (lf 119309428007063) (lf 68723839311901) (lf 53332555702301) (lf 141304358969569)) (node (lf 6509813785) (lf 140750441922744) (lf 194620672491620) (lf 3277139))) (node (node (lf 1138699) (lf 131403384971431) (lf 8781650092566125297806) (lf 132507191861423)) (node (lf 7600842263877932630150) (lf 1515577) (lf 16577650839) (lf 1135045110511911098)) (node (lf 102815008776331) (lf 139101174472861) (lf 139103053717661) (lf 9482770506747171700928)) (node (lf 10773348927599102173188) (lf 47834058006599) (lf 7047274567) (lf 3539297)))) (node (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (lf 127005875364007) (lf 119310502125705) (lf 1958123)) (node (lf 42334217805837) (lf 4362461201) (lf 132506252353743) (lf 139104933028069)) (node (lf 117110136316053) (lf 136901614280857) (lf 136903762026649) (lf 115457138711701987074490430)) (node (lf 990895282651873428) (lf 106115691372719) (lf 140202833862871) (lf 3326247))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (lf 10994736881380184383498) (lf 1053962173263995018) (lf 16175112365)) (node (lf 112711552966797) (lf 1532087) (lf 1794261) (lf 140204444672183)) (node (lf 118208171532423) (lf 12819325083) (lf 14967070923) (lf 70927023743041)) (node (lf 855771350710796430) (lf 4362592317) (lf 106390194929471084095537232) (lf 3408201))) (node (node (node (lf 92919001325701) (lf 1835104) (lf 92919001325701) (lf 92919001325701)) (lf 95119232770189) (lf 43435743043599) (lf 69826438324271)) (node (lf 96216999387271) (lf 1499191) (lf 1761367) (lf 1121531563521802424)) (node (lf 972878684850667668) (lf 95507501207548606221221916) (lf 68725718491165) (lf 141304358772929)) (node (lf 1946361873) (lf 55530505183301) (lf 15705358564) (lf 3359063))) (node (node (lf 9597722763) (lf 105015105872015) (lf 53331750412365) (lf 131407143362735)) (node (lf 114908697059469) (lf 31339638497305) (lf 66526426882073) (lf 14020102025499227619388)) (node (lf 981886983818403978) (lf 139100905906333) (lf 9298167940976408625308) (lf 3260675)) (node (lf 99517145063557) (lf 12027736550504451858438) (lf 16040911015) (lf 3309923)))) (node (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (lf 1035927981531652230) (lf 936859236700815496) (lf 16846282987)) (node (lf 95118293049483) (lf 3020234769) (lf 114912724066449) (lf 139104664461493)) (node (lf 954862087250813060) (lf 136901614182553) (lf 136903761928345) (lf 9445881521099733975230)) (node (lf 1302559) (lf 140200686117039) (lf 140202833862815) (lf 3359023))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (lf 102815948431499) (lf 42336231399437) (lf 16980418733)) (node (lf 7527046286980775231620) (lf 7852204085) (lf 102762974726248130400518164) (lf 2039929)) (node (lf 3825410071) (lf 16845856923) (lf 16846119067) (lf 70926889590849)) (node (lf 999903581552427150) (lf 106115691421881) (lf 141302345490641) (lf 3391821))) (node (node (node (lf 110512261177481) (lf 2080894) (lf 110512261177481) (lf 110512261177481)) (lf 12684992677) (lf 100949364644900102929432590) (lf 140203907735787)) (node (lf 113811198713999) (lf 16577405111) (lf 14564384967) (lf 69827377979499)) (node (lf 1269787) (lf 103916399599773) (lf 121510733389981) (lf 141304224686305)) (node (lf 6509797393) (lf 55531042086981) (lf 13134604255219358924836) (lf 3473755))) (node (node (lf 10403045515) (lf 855780147877691534) (lf 62128917192783) (lf 1974385)) (node (lf 936828446616682632) (lf 66524279021593) (lf 53332287234073) (lf 17249050845)) (node (lf 33537050976269) (lf 69823350956091) (lf 53332689936415) (lf 3326211)) (node (lf 1368103) (lf 118210990497927) (lf 66527500755017) (lf 3424615))))) (node (node (node (node (node (lf 1138821) (lf 3408241) (lf 1138821) (lf 1138821)) (lf 56628540137479) (lf 1646665) (lf 66528037642281)) (node (lf 7453250302387237781643) (lf 3154485289) (lf 53331750395921) (lf 17248952529)) (node (lf 46731190509573) (lf 136901614297257) (lf 123709622509721) (lf 2089087)) (node (lf 121506572230797) (lf 69823216705567) (lf 69825364418639) (lf 3383707))) (node (node (node (lf 2617319431) (lf 3277179) (lf 2617319431) (lf 2617319431)) (lf 101166412513444) (lf 50033081294923) (lf 16980517099)) (node (lf 112709673787525) (lf 4362412049) (lf 123709085524113) (lf 2023543)) (node (lf 10256777044238889312262) (lf 8254906427) (lf 8255135819) (lf 70927023841393)) (node (lf 105014032031887) (lf 105015642808479) (lf 140202699579551) (lf 3309875))) (node (node (node (lf 92918464454791) (lf 1376296) (lf 92918464454791) (lf 92918464454791)) (lf 1417261) (lf 14027432139) (lf 1135035764260307116)) (node (lf 43432789794823) (lf 12685058213) (lf 14832804037) (lf 113643749955258445950812216)) (node (lf 119307280507029) (lf 68723570860061) (lf 68725718605901) (lf 141304359002353)) (node (lf 6509813789) (lf 1153027620231151800) (lf 1153045214564942032) (lf 3490127))) (node (node (lf 7379454317793297612932) (lf 4228243471) (lf 8781650092566125297862) (lf 132507192058031)) (node (lf 113811198697607) (lf 16577388711) (lf 14967038103) (lf 140204713140459)) (node (lf 102814874558603) (lf 139101174472885) (lf 123709890863261) (lf 141303956119745)) (node (lf 6510092305) (lf 1026937276696404100) (lf 15369543845) (lf 3473761)))) (node (node (node (node (lf 9463472261) (lf 3506545) (lf 9463472261) (lf 9463472261)) (lf 127005338443943) (lf 99135754527527676485877768) (lf 1925227)) (node (lf 42334217707533) (lf 4362461225) (lf 114912858316945) (lf 68727597867093)) (node (lf 117108525703317) (lf 136902151184565) (lf 136904298930389) (lf 115457138711704186634747966)) (node (lf 121508719730829) (lf 106115691405487) (lf 140202833862875) (lf 3391773))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (lf 101166412497032) (lf 129207314800843) (lf 15772262573)) (node (lf 95118293049477) (lf 168229171806260) (lf 745559) (lf 66528440148023)) (node (lf 100615582834823) (lf 12685107355) (lf 14832853195) (lf 70927023808609)) (node (lf 122606218043535) (lf 9371810785588751548574) (lf 9371954918370892693662) (lf 3211591))) (node (node (node (lf 84122371432581) (lf 1638472) (lf 84122371432581) (lf 84122371432581)) (lf 33538124849165) (lf 14832738445) (lf 69826572574767)) (node (lf 96216999387275) (lf 16443154597) (lf 14295802005) (lf 1153058410315284696)) (node (lf 119309428007049) (lf 68723570810925) (lf 68725987057693) (lf 141304358969537)) (node (lf 4362330129) (lf 140750441906360) (lf 1892581) (lf 3293523))) (node (node (lf 1812062219) (lf 105015105904783) (lf 8781650092566125265038) (lf 140203773485231)) (node (lf 7600842271574514024582) (lf 66524816023607) (lf 1777753) (lf 1144052309766652090)) (node (lf 120407194820747) (lf 103915996946589) (lf 9298167940976811344076) (lf 9482770506747171569856)) (node (lf 99517413531813) (lf 56630151028807) (lf 108203214782563847118569510) (lf 3195235)))) (node (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (lf 127005338427527) (lf 119310502109321) (lf 2056427)) (node (lf 86321394720907) (lf 7583834159) (lf 123709085573265) (lf 139104933028021)) (node (lf 99516339626117) (lf 106115288604825) (lf 136904298930377) (lf 141304358887647)) (node (lf 990895282651873420) (lf 106115691372703) (lf 123710025162911) (lf 3244331))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (lf 102816082665643) (lf 1053962173398212746) (lf 16980517069)) (node (lf 6346382602072256233604) (lf 12483739828) (lf 1794263) (lf 136905775440055)) (node (lf 963870386017198214) (lf 16845889723) (lf 16846151899) (lf 70927023611969)) (node (lf 999886538786652302) (lf 4362592313) (lf 123710025212113) (lf 3424585))) (node (node (node (lf 110512261111941) (lf 1966192) (lf 110512261111941) (lf 110512261111941)) (lf 11611234469) (lf 100949364644900102929465414) (lf 61030076637231)) (node (lf 113809185431687) (lf 12819308727) (lf 6376054807) (lf 1153058410315055288)) (node (lf 7969822186296669536392) (lf 106115557187757) (lf 123709890977997) (lf 141304224751857)) (node (lf 4362313753) (lf 42336097181701) (lf 1876069) (lf 3424599))) (node (node (lf 10403029131) (lf 131404458746023) (lf 62127843434573) (lf 140203773255855)) (node (lf 114908697059465) (lf 66524279119913) (lf 66526426865737) (lf 14020102025499227422780)) (node (lf 981886983952621706) (lf 9298023808194401697964) (lf 1826911) (lf 3285391)) (node (lf 125906229502117) (lf 118211393167559) (lf 16577781927) (lf 3342691)))) (node (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (lf 1384489) (lf 972888033719779464) (lf 16040943819)) (node (lf 112710479093899) (lf 7583670313) (lf 132506252353741) (lf 1135043461982748884)) (node (lf 954862087519248516) (lf 9150449853405433594024) (lf 9150593986187843240136) (lf 9445881521099197104318)) (node (lf 34636696838159) (lf 140200686117023) (lf 122610245034143) (lf 3522863))) (node (node (node (lf 40133852209159) (lf 1179664) (lf 40133852209159) (lf 40133852209159)) (lf 129204227498123) (lf 12249052440094493458500) (lf 15369609389)) (node (lf 7527046286980976582788) (lf 12685090997) (lf 14832836821) (lf 66528440393785)) (node (lf 31337759301641) (lf 9224227824150619963546) (lf 9224371956933029609626) (lf 70926889525345)) (node (lf 8191210140077751713934) (lf 141300197744829) (lf 141302345474257) (lf 3457357))) (node (node (lf 110512261243017) (lf 11611185293) (lf 131406606508239) (lf 132507192090831)) (node (lf 96217938911371) (lf 12819292327) (lf 16577667287) (lf 69827377979483)) (node (lf 50029859676187) (lf 139100906021037) (lf 139103053766813) (lf 141304224686273)) (node (lf 6510092317) (lf 125908377215173) (lf 2007269) (lf 3318163))) (node (node (lf 11476787339) (lf 1071961176664260774) (lf 53331750395977) (lf 13577380161132323209296)) (node (lf 114358941237388) (lf 106115288719529) (lf 66526963769369) (lf 17249050813)) (node (lf 85837127663780156267462668) (lf 69823350956087) (lf 69825498701855) (lf 3350935)) (node (lf 25841275035655) (lf 127007083520135) (lf 66528037642341) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p700048 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x58418f84b509661fcc3a885b111a2134c3bc85c291a30024003810f11a2170a3f9c009000e0c7c3f984d3021e172c468c4a50956018a3f9c5cb0ef3001c25286d78c6a0f9218fc4c309a20c7c36b819b116e1de41848763120a05523bbc7770fe51b5e18f84d1098625143b1819b116e0d7436b85ca91031a2431588808daf1d8c25284ab00d621a436b82e711a12566018841880d701ac0028068928b0c7c268819b0ef30b2c4a240038b9a1de400149578ed20a54426493d8a02180420847958bca0b3c3b1875d0d410c7e18f800f013a002c01880a9098613343ca893c928f0b3c0fc47958f2a003c04e800b005e097c1134795863e003c04e800b006200ac01780a9098613344a3893c8eff1dfc3ca49558e261c5436e86df12a71aac35487cc92a30fb4401494789a225344a380a9107e0b144a888691289254642688c5129f08dc13e4947858a134416b88b7128e0ada4a6c76906d20f2c4388947866a065249ec06b094a106218fc00f013a002c054883f09a2130c0258847127a0c7c38dc3690d990c7e423831f0ed21b36153884c863f130c2e285cb092a13440ca82c5128e0b1425a84b3056a0cd419e8163079616c418f86cd0d061c6a4a5c33512930f2c4264947856e0c244a2c6390c6a1a824a1c40f1283246440e493f907e21040f081c9109a21143b489290b961294035493d82aa056c016893b801e002a02ac04b00aa002a49cc1551081240612d82809007109c21487cd8962173440187cc88770f4421d890109a524de2ce871e926b1c7c42e4933895617223c0c7810f7a110a498c3cb079a0afc44488c30a0a164415b832f037206ec0198136925f0d5c1b182b6925b109c215888b088924ae494836706b60adc43888a892530f3c1e5839110e11fce3f985cc91870e5c46147f18fe21732493c59b10a5249618682b692470e440b181b892430554008810f022a0194004802b123d0f261ad83910791247e0ba82b7072e06d247ec0ff0206033445e47a98f5212c43bf87d08f4b1e9415747218e422172107c20f044e095c14047af819a23f23c8c7850f211df6001877f0ef91dc63b887ae923b0e9c15b491b855e17343d2880390061fca48cc7830f71245e141884a922b0ba409b491382c2064a488c05909811fd638d885c8ef31de43ef87f4921f20343e244c181b203ea0a8c81b0f6d008e197816102ca227c0ad8151025204b4095800b09720adc26082c7004524361428283041608dc15b46b38d662172485c57b0e2919063208848920f214448388488aeb0abc3bf87a88ae315d425a8570921320dc3e049078c76215a482c2e90dad1b6636c80450205240e11d884a90e721cc42b49018d161be247fc46910a5227e022889e91f723ec45848fd81a6002a45ec047117923ee25f84b891f30eec42646d981fe040c066889e899312fc26486d88dff1bfc42d48f7916e2122319c6290c6523d6156829510ae23ce42586618cc21a22478c62b0ba923be42888ef054218ec42448ef855a215a476c4a5109d23ae19582b691370afc195889a91d30bac473c8470416212a472c62b11a919a633488528ee71dcc00148e387260e6415b465f8cbe19942ea48e186b20d9415b48df8cd60e8c13f425384a6089a46ec7c1106e1eca46dc74710dd18ce31985d491b30a3c425465d8cc61972334c6690d1112a6254884e91af18e442447a18f420aba3bac7750005168e2d1866908cd1986333866111ab18d42ea48d382a60b6c0ad48d184ba089a467c6670cc2175202fc05f108d233638385aa919713b427281b891931b4426f86d8918f0a9c42348c5852a212a461c3030799230636b88588cbb19742ea46cf8d9e216245fc6d910b11e7641b879c917b014400548bb90261e8a2b7c4b3096e15ba405c80d101522e6429866910ad22de1b7835d056d22d60dc81bb01a604da458c15502b600b409c474b8e96216238ec7eb0fd1187632588b110960a1413f80cf0c36090a2cac5950e3a1c8430e86ec916720dc41a48b18c96193c42b84ab0d1122be02d884e915b20b441548ab80a6213a454c3970799229e38e885c914b15dc2bd81bb01b6214a451c39702560c040dc81550a5a12fc450c4db0971227e027800a913b08b4423489b85ae0ada44cc059108d225e1bd8383108a03640de489587960f3c1c88397061e0ada449c8930b92171c2ac8888912716442cb88890ac6172a448c5990cee037424b846e8753098c42443a387460ea22b1c5630ab212e231ec63d10910dce1b98361056d223e0a88840911b19bc373871a9113141444443a987520ada445c3d707a621de00188770961163e2e385cb09b6163c444c50f0971221e06a80cf0015189e31886270ba919ce33786730ba9221634686ca902f1be4365882b105a205a441c615084610842f088818be617521cec39d109521fe41687bc90fb037407e463790b618dc428487b90ae19ac34448798fea17322abc557097121ce43986888ef7000c3bd877890ef1f343bac8030ee921d638c885c90e71854117822d0bc617d42ea487185fe0c2c15b486f8c4e18c42ea886d8cc61a22435c66110951e3e416878e90d30c4c18382b68e8718143a186ca90cf140c28684b88d4718cc42842d189a20b44351486585520a5c431c847041e212a115c22b108d2186040843690bf119c23780810869) (ReplayFast.packedGroup 6 0xa02200c84d0a220ebe0eb8840850700ac42684b50966134c008828180160a042d885c28503033406f861e84771d742ea802b0ed221343a887630f2a1a8415882b305961ae4131807f048a002c13585fb0802014c46840b9801e01d407980b881db0f943b4884d0ec6231c423875d050208ec015800b002a004c00780110c6a18ac07684d30d420b2c141826281db211c07680dd11b10a0e159824501ba234211dc63b075e212c3368281092a0f943b4884d118e211c25a823b0016003c14188d1854e20fa11dc02f006208ea1d7c3e50ed22134463828f108d0a0e24a80fe85030f943b4884d118e211c3a884b50c7623640048007092a19b4071823905060a0416f821b0b9e174c2fc885f08d6166c03d83af05660cac0fc8262918f018442183e50ed2213402cc1d703b6210402c883e918b1efc406883091531b7436f87cc87cb018442183e51152144442088b783ae070442688450f771e1c3dd48a980c2210c1f285cb09560e9c41f481587021c4a3ddc92f12511e1e17f88a8874f070c0ed81d5108a21344208929074e1a661cb892e8cc31a6442c463987de17f420745b987aa11121f2c4b507ca211c0308843097612d4259803d109e16e4420806b0956171c2e5857709de222442c82fd0c1618ec428820b0d121984429864b0c5618e431a884b08e6216c2ea865d0aaa17a442e85b103561f0c40a808901fe00ac06681b3051e21320d5c725109e11cc423860b0aee01ac420803d018203fc044800f04c21f043d980670f0e00b441a87bb12aa06ac1c089488f771c9423980c101fe06d404487c10f660dec45989548f6711cc3d987bb081e1154221481588e61f043c047c388ba2374207478188e60fbc1f688b710061e043e147c187aa24f4222878390fe1ed20d9c0c110a611cc2bb884b01de16740d9885d0796196c39283410e120f54346893d0df222b43da47098e4a22dc3e087c50f0e1e0c40a882910761b2437b870912a922de239845b12a211722dcc0610a22172c2e284ab0b711fce0d781b105091c1636b8301061a24bc47183ca8daf0f3c1e6836311c516e641f88430386076c42280651099118e382885a80cb019428884b5074e06cc0d88391123e0c3449043a787960f34180892e863f18d432e420f918e20fa0d4c5f30831046e142884a816b001c004806680d30fe44724065800e0024032406180d2021441f81a9063e083c030800f001600bc01684b5016a046c0c0818509a603b41d3817706720cd413e83cb08c50e9e0c28085107e24a442683a7037a16e447a43a7925221340d585c7052a212c3418900823701a4042883f03520184007800b005a1b5c0da811b116e0da41d38463918a213208dc0610352003c005802d00d206d4042883f08c6083c0ca810f023601ac494884d052a1de642583a112391b5e03480850352003c42286d7021e13140c5893e8daf01a4042883f016a0c7c26985110392210205ac463035202d400786d68e370c2418a82b688c7083c25a83e590ce12942e5423b850211ac11d8434841f01a403081a9001e002c0178085107e255c425825b0d020a020d4c1a90d0e06a424f84a5063e083c4208511021e134c00a86d6841f06a42528069010a04ec035820f109a0da41e583e5032e0cd4438420f896a01a404281a9094a04ec03584b3092a11a4030820f0446089438d877904c618ac31a8683046e1754231828510d217ec15b86b902360eb40bb81988ef301a40d484a502760214035871b116e0dbc16b868312191c6e042861f918a20fa107c1a9094a01a4042813b00d620fc341862b0c6a175414a820f10950f961b483ce835301a4042883f03520f942e584c511ea21341b4894d079d0f9603081a900aa0f94420404d80ae0134005446980621002231c2b1056a0b5c486824488630a0442543e580d2021441f876903c221321efc46908de187c21a420b8d1218d432f41a980d2021403080ed0352043c08c84cf00d6256400541a980d20214423883f0e36066a076c4b510ce1444035408581521fca034c061063e12d4015800b002a003c00884d310ce144404281930336069c0d488b706d22134034805101b223644234069805620fc03480ed0b8e2314105868104b209fa076c49501da082c12c868304fd0216030802b0016004425a800f0326066c1ae817680c312d42598007013a018404284ab0fe6064c3d780d1098a172c2e187510b61021604e806107be0024003883f00c60f9404244138d1a1be21f2c4a5096a219c25981930b96170c26787690ea2106442684630b62037c46243df821e064a042c009000e018c042823f11aa0274003800900c6021411c884b00c212d443384a507ca17cc1ef841887cb20fc4ab8688810b129425a886700c20274043808507bf133c0c940858c761064315863508620fe42ea4061813a059c03088b7056e046c0cd4061813a021431d807d0fe6020c0048007063e12d41f2841310ce12943bc88d107be018426982250306098a209c009000e018c182806487cb18ec04e807d0fe602140418009000e0c7c25a83e510ce12943bc88d100c20f7c269841903060fe413181f311e10f7e1ef84130cbe11aa468c4a5096a219c042807d063e043c2e584d308261a0423543e58012001c18f806300ca1444087815509a60b941f281f3044d1fce25580fe8ef3)) (q (ReplayFast.packedGroup 6 0xf861f0884e87c70f8c427476b8de21af42d987070cfa1daa117c22f108d1b4e369885882b7056c420415782ae21020acc15910811e364398846878b0f1442643cd879a213236ac6d510b11b463688858883f107c427441d883a213a211c423109d1086210884e8833106442746898d12215a31ec63d10b50f3e1e7884c878f0f1c42640678276101c10f8066895b16cc22984390cfa101c256405d909e20fc02e884681e703cc41f40f981f220fa07bc0f7107d089611288468297052c420405b909e20fc02d88408f0b22ac41f404f907e013c4204057909e015c423405f80be213a028c84700a220fa023c83f008e211a031c0f10276101c03141f9843e07e2219c453087210ca21ac439086910de2298436885b21442168852888f111c42840bd848e05e421c80bc816f05e412380f1016d03ae132819d01e203aa07dc0fb107d06ee0dd8844837f06fc42241bd837a2112080c101107d11b6236885287d310e41f4411f82f2047a08ec13b02390f9e20383e68a0b21542828858826b04d4422412d908a04b4420464190a2190442d425984b221221b4c84d10920da4421436f90860dbc4244375908621241ba885a86d7216c426836b109102be42480af108502a60548842815b214441f80ad109102ce42480b310a1029641f80a5109116c62298707033a16c2077c26508a6067407740ff81fe20fa07ec0fd107d040e081883e8edf21644228895109911262248850816321440588842891f214441f848f10a5112e22588508143214405088488137214404d883e814f2144053883e8d471a8c42b449d909e20fc24e88508943214442a84a1107d18de31b8856893f214442b849f10a9128e42b883f094621423b6c85911122152227c44f10a115b642d856d108515a6421885b0ad221522b1c85b0ac621522b5c8510ad6210a37ec6fd10b516fe2df88548abf216c2af88428abb21442ae88428acf2144421856710a915c637881790b6610e42b8459390a6164c42a45a790ba169c42245b78b6e21521c9c4530b661c1c0ce83928ecf16cc22988cc8b3f21142cf88528b4b21142d288528b53214c42e85a91089168642e85a1108906be0d788448b3b215442e859d10891d3e42a89271089165e422859710a91646422859110a9172e2e588548b87170c42a45c98b9221522b9c6f102f210e42b9437787661bc412383768e3f1bc435e83b30e0e19f43b647198de21c1c1d985b30d7a1dba36cc84510b2216c44988548d9b216442e874f109919c642688590ece21522d5c6710cea17520dac1bd036a14e42d540a9907e02a442446c58df21bdc34886e1055d1ae63f286a19036206234cc71f05c61c62288c5110a0e12e228cc51910811a062e485cb0b26158a31dc30f06060ada317c311021a056a30fc68f0d1a254a2fdc75d0ac6171a2d7c7eb103d080610081ff000516b63c2879e8b3718bc424415382a6210227cc4e70d8a1b0c17c84f90949158637b86f90aaf1b8436f84e78d1e1a4425244cb80ea24ea264c5610aad131e2348037036912ee08180a70f5e0402252c7a9055d11a60da81bb09ce04da200c237071e09fa1e5c02b00fe002a116c22d044e004c0fd43938b5a12dc2d742858ba6085413f828500fe090a10cc30112490556200884480d7121c23f88af107d01860da884480a7014c25284ab072601ac42384b3092a11a441f80610b7e18ac31a86830baa055442c84c906361b320aac84709661af410c86cd097e132c0aa84b509660f340d982e111f5086642382a7109a1c14180830d0d7224bc15b85fb079600bc1c78218875f07bc16943a781be05b41d081ba872701842b280530956210c41f85bf074d06ae4a7884a80cb1b5c438835707260f2a029c0610aca210c0298059109a1da43dd88b7075e2102029c05300c2159442184bf03560ebc200883f03b621343b480650351100644f80990db10ebe0308565108612fc25a84b3108a070c0e2883f109a227c3b480990b921c1407f80d10b6106ae0308565108621040eb81c1109a21143b481b303560a0c44a41b3879e1a641e641ab80a601ac0d980ff001e019c016808910b201842b288431082070442284bf03ae21343b489330b3a21742cd8853016a158442884b30ac6216c2a084bb096a0ebc1b183cb0736212c32d8841109e1404423860b08e615dc01e81ab0f820f963c087c2875f0c8c15a891e83672104029884f10b2140442382fd0c1601842b0885100d612fc2b2884303ae21343b481c1108a24cc2cd885308e6167442e8577016a12cc2b1885b0a8212ec01e80c100560364425865b0f860fbc0d9431f8f0a1e32141c303125d098e131863505030b040fc41b7836e21120dcc1b91089083e18f868883531da42e440b98e4a2552029c061098e12fc4ac805280d30a9c14a88471096038c026405380c212fc263805310a601a420c405380c212cc26384bf08a606a4029883f00c21594421876903b6213202fc05f1081014e030856510860124029805b0016210404c80b9038221120d4c6890352101420c40b9819a03fa030c0b9041e12ac03080fe847722a437b4061841e0f943b4884d00c2210c04c889f075d083e1f28769109a231c10740ed8db2211205cc02b01da0f943b4884d118e211c03088430ea212d4259863b0c5618d43408687017208ec2008283002a) (q (ReplayFast.packedGroup 6 0x118442943f9909e0fe442946b38d66216233bc853109619dc42e46e990ba1ba442d43ab90ba0eac4224301909a0c0442043179082213418b8846860f21641838846861321641848840862721641898846861b2104186884c862321041888846862b216418a8840863b2164423831d108105260a48840861f2164187884c86072164181884c828b0514420414d829a210218dc85910820c6c426437190b60dc4424436390920d8c426436790b60d9c426437390860dcc42d436d90b6210c1b6884c83130624421435d90860d74424436190b60d84421435990860d64426451d909e216428e884083e721240f9884683ef07dc424441b8836213a113c227108d08a6114884683df211c0f7884883e321240f8884683eb07d4423430b908e0c2c42642ff909a0bfc423486f908e21c4426486990b221a4423486d9082226441f431990b2211c18c884c90cf215c436885c90c3215c42e886f10b504be097884087fb0ff44274131826221021ffc3ff109d01264278049107d012e420804b108d01164208045107d059e0b3884282db05b4422416f82de21120b0c84302c22112067c84b019e20fa06ac84b01aa20fa06bc85301ae20fa068c85301a220fa073c85301ce212a071c84b01c6214a066c83f019a211206fc84b01be2112072c84b01ca2112069c83f01a62112070c84501c2214a06cc8451096036441f456590aa15944214513909e144c420451590b21454420459990aa21742cc885287ef214c1fb884e885f10bc42943fb909e0fec42940dd90a6212c06e883e8ccb214c332885690bf22e442e466d90a6215c336884a81d3214c42580e91089036e429883f01b62112335c85d109619ac42b455b90aa156c421458d90a6163442a416982d2210a228c45110a1163e42e88590b1e21522e2c5c510a9171e2e388548a33213c28c8854828f051c420414f829e2102284c8410a12213a285c8410a162162283c8550a0e2102281c8550a06213a35ec84f10ce215220bc417109d105620a884e8a37216442a851b1081143e42a850f10b1143642a850d109d145e42788550a2e2162290c13b0b661af4290451f8b66101c35e851e8c7f212431f88508b37166c42848199106213a381c70310b51bee37d885a8e031c0442d462d909218b442d425784ae212212ec25d109118a642b862910a118c642b863110b51a0e34188568c6b215c31a88488c57215c31588488157210c42880ab107d03d607a883e831f063c421425b84b6212212ac2551091062e0c5884284c309844244185830a210a12fc25f10910276424809d108502664248099107d061e0c388428303060442140a39086028c41f40979086025c41f409f90a2027c421455990b6156442a476990ae235c42d4493909e20fc249885288bf117c429449b90a2215424d884e894f215442784a7107d1d9642a88ed10ad124642b884f0922214a24ac85710aa125442944ab90ae2154255883e892f21544298497107d12a642b84a9107d126642b883f0932214a2ddc5bb10a90efe1df884c8b7b16f442a45c18b822152343c68710ad1a16342885687870f0c42647178e2e21723a5c8570e9621723a6c85910aa1d3442e475990b2216c3ac88548ec7216442b876510991d8642b88590ec621523abc85710b21d5c42d475b90b2216c3ad884c8e93213442e874910b51d1e42b885d0e8e216a3afc85710b61d7c426475390ae21743a9884c8ea3215c42e875110a91d7642b88550eba216a3aac84d10b61d8442a469f909a21543b488568a47213442a875510b90b4635e82d083f71bc435e869e82f31af4203813b0a4503c612381fa817f091c0bc80f1087202fa33ec84b110e20fa05dc179048e10e407880ba8cf3114c33e87070cf11aee38386ba8807101c201440588a61012313c8570c4e216a339c85d0ce6212a324c2470de219f421c86488c871bc433e84390c85191e37882470872191a352c6f10d4911ae235885284ff09fc425419b8336210a3e0c43910be214a376c6f10dd91bae37887070dd519ee229886084cb099422987070cf51bbe38386ee8c8b1bc421c82470cfa19120bac17902e905ce0ce817902e51ea6425885b111a21720ccc199108506560ca88428323064442141938326210a0cbc1971085090e12382428f3f240c424427384e6212a138c271109508fe11f88488473212411c884a84830904425423d847a2122122c265048909e613c884a84ef09dc425426b84d6212a136c26d1095088e1118846841b212c10688468437087c10d4217842e212a109c213108d0876132821c842b085442542118422211a1d8c265033a1c1c1d84139833a04e209bc13b026d0de60bc86f1048e0de21d1c85d0746212a190c6bd02760ecc19043238d7a087c09d832286bf216c1af884886af21241ab884c846f212c11b884886b7216c1ad884c82d705ac421417182e221121ccc84d073221721dec3bd109909be137884a84f709ec425427584ea212a1c7c84b071e21321cac84d072a212a0d8c1b1108906b60d68844834f069c42243c1878221321d6c85d108a0eb442543a590ba0e9442243a1908a0e84425439f909a21141cf885c873b21341ce885c87372134422839b10950e5e426839710890e4642683911089119e233885288df11bc429479590aa217441f884b1122214a226c44d10a1) (ReplayFast.packedGroup 6 0x8bc46a82b505620b7c4a3c379078d251600780bc9043035c20147a190421e8249fc28b0e021d8c18d83cf079a0cac1bc82b1059624fc3b1831b079a1b4444486bb038e0e7a49fc5d30b9e191c36884a30be21a2249dc6bb073d24de49c811f126305640088938925f038423647018ec6189c4978701079d22ee1c889308f570abc45d87aa8e031c041ad83670da21adc15b493386da0f3a1e4c3cf109e0f241b382b692630e5c15b492b883224ac210492f8c760d6c3b183190ed22524143838e925700541f44929913a0b940ab49278ed2152c483492584ae08dc48949238a6a11aa138c20d046e09c4437822703de07cc15b82eb0ba9248616785e501e1247e1c78395056d24761ce811a922b10c408d83330485244e4378226922300441d7490d813a02bc0054905846e0954437822a909306f44248060899700ac2654903845a1794113490182b2223c262811e843f179410f43cb84fe0f2c08d42eb8be2227401682ea91fb07bc47e82b7071e0f1247ec3950789112e35286d480c70a94150829d051618cc35186290cce218c47d80630896027c0588689001623f4116889d056600ac121843091fb0f04185811b01e200ac11448fb86ca0d640ccc86f0459018e0cc88fb00c609fc1218339032d018e1c7839510de0adc44e822703ea013402a802b00c523ee03e81968333046c218838f072a090c43786f1056e020c11382cd033123e62fa821a8d2f0c3c34b875b117d23de351865d0d1123d636f86f6908f0264423479b905a1e6a479c7570d1123c62758404919b079c0ef81d3119a040a476c5910a21237e0f381df03ca074c02288de91cb13bc2e548e38a3622fa470c1610321237e46480ec91bb02c400548db80f2002a46cc19b00ee065246bc03704392356017821c91a715b42af84b891a30b141678226919f18c445c48cd8202028c3d748cb8d1217d431347c1896e136c3e048c9812e028c00548158cb62052463c2c5059e08aa461c2bf058e08aa45ec8630c4d21762d0817490b30434447485782c206ea02cc2b11082215c14482a10546189c431866710b2216c45a80cf0862020c02c8373012e064242dc2290582227242cc2c3059a089a42bc84106e218f43b4862d03de1754156829710c6214c45a822890ab029433e4853847202641d4484d809a08ba425c7310d521c52421c44507a6210a424c53902e9211e05288b5001608341144845811203ea421c44508860f54401484185520a6c3b4470783de16ce43182268b5725241e7838f10dd114e42985ab109506d638384530b6606d442246998d322172288c8410a222152340c85310b61a0442a463b90b218ec426462f9086210431788468bf7215c42a85fb10b5087e10f89468503087c1404283909a2124141885880a7215c424805310a922e642b88cf10951c6e420871b10b1213e42c88451186213209dc84510aa04ec42c8931109906a642b884d03522152026c84f009a211a02cc059108d20fe426884710b624ac422465f908621344918844810b21544218849107e021442b4069909e01a4429443990a6197c42b43df90a610e41ef465d90ba197442b4469827611a442244c78276131c42247798ef221121d7c847075e2122200c84b109a100442441ab83562122440c84d125e2122428c85711022122032c84d10ba211c032884882ab20fc420815510911eee424884d108a1eec423420b90ae21241058852841f217442b820f10911b5e424884d0dae2172142c84510aa24dc42e42479096091c142426390ae212410f82628fe721143f9884a874f212c1d388448367212442681b310891e1e42688450f0e211a382c84d108a24a4423422d848e08b442343c9909a216c1e488448977211442884bb107d08664208219109901564208055108d1326424884d10ba1c14420406b80d62102203c8510992215205ac21f080e04ec05a40239082211441f8023108522de424884b121a211a45ac83f117a211a44fc83f113e2102458c8451226210a457c83f108e23f442243b3876623e2076c84101da20fa455c13b122921f6429883f10fa212a452c8411096211c41f89111089130641f884b098221123d7c83f0f5e21120cec841033a22c22d1c85710ba168c429463390ae18cc42848a3908a2104451884c9133215c42e88db10b5094e4248253108d225e42688e310b91bc642188e11099165642e86f10b2a215244ac8cb108921ee42e887b1095224e42b88f31091224646988408cd3215c334885c911b23dc421461d90aa20fc123861c9113232442c4887907e04ec45a88449107212c44b883e90e720fc452884490e3215c42588df10b915be2d984390de215ba33ac8530cea212a331c8570cc62172333c8570cce212a337c84b0cde2172435c86b10ad1b9e42d86e710b9060e0c18842831b06344214117822e210a08cc11910851ade35b88588d632174358885882c7210c0b1884482cb210c0b288448d3b1a7442d469590b21a5442d41a3834621120d2c1a5108909f613e884a8d6b216435a885c826704cc422469790b21a5c42d469b8d3621621b2c84d06ca210a0bbc19d02ed044e0898840821721040858842821f21040878842821b210c0868840822b0454420411182222102094c841025221120a1c143108104ae420812b10890c16423830510811196232885288c3)))) (q (q (ReplayFast.packedGroup 6 0x76434f426182020984081481980921e143d7800b013203fa3e7c3690152040c07f80d90f5e004c00883a912ce1ede19c81908f4f22bc4ac8261814a1eba079c4c3120e1da409d899501e6132449d8725071a261c1308471095612a424c89270afe13ec305865b019616d43f387e10fd2203441b87eb0f8a1ee441a881f08ba116c38a871307da0fc421584270d5a1b8444584e70822088436546c584c6227c0808989020517a6052800a84c7026406880fe84c31da44838635098603cc4c98555130e265449d84c9071a04ec392862b0baa17a4344820b0c96162c0e388190c1611cc1318101020602241308099079e03bc1768219004a0c9400187bf101a20ec40e88310e2a1c4c35586ad0dbe1b1427387a70d961f7c27b826f8f9e12c2131c13b130e130c07989950d12132449d86351326082c0e388190c16032c2c5864b071a241c3b4803d009e227c029806d013203fc03f826f04320d5c131426f88e615542648725079e0f341a0888106c60b8408f893909de14443e1852507da0fc444584110f6a09bc3db481980b6146440c498781e626544c340f3898603cc4cbc1cd095520e634886f884bb0b5c19182b3076103ce31584c3132a03cc0e0825c866712dc0bc426f905a206c41588390df2104c347895484bb0da405483cf129203fc131833304de01fc12240f3932a130c31586350baa1a242fa825d10de0d5c4ac8949066603cc081825f045103ce11280f307510976113825d079d265626186350d3e1a1c4c881c713270da4054810301fe21b4027889f00fe01f41d48191059a07e24c8c1cd0d3d263e04c8989814a035c0054959820203fc04c88b4898725644c4898d09861d4a4c6c1b304320d5c375c3911291130e09d8769131225643158635120e1a7c0ee8369131a097c12d890d0252130c10c83c102c6197c19f85370dd5130e1e28391072e0adc08682d31272130c0fd498d931a08641e08163032e06442b7810f028a12e429681b8931b0f141c88397056e04340cd81910ade14cc0d284b9097e24e24c5c10b032126264ac81d10d3e24ec1488987862e0f3c1e6825d11020b7c113493b8bc208641ab893a930b0c5c44e43ff87fe10724bfc369129125660e481e30d3e1eec14889588d8b1b141a38351055d256634f862b0c6a175445c839b12b1259e1d4819102c20912301c603110925664ac89488e0307bc11746b790de218c200413b8ec61c0409d862b0c6a17544b3831b0d6d259e09d876312de259c09d862b0c6a175438087630d6e07044bf400388861114214842b07aa0f5c001426382060ea40098262930311c423a820a92ff0a0c31d83190ec602a44b88335066606441d4801d04c51ade35b83ce92df06cc141876e92cf259c4b78763027607240d946b791020d8c35b88c10da2130c352496f85220c624b4c369079d259e09d8763129d256612c8881042a09fa4a7c5e10c760a0c49dc38f129117861e783cd072a220209dc7630bc204ec4a7831b1276071c4a8c39b0799251e15a82b1072a251a4a7c13b0bc225363b181d911c524fe332868892770c6c4b883cf11130e5437846d38cce1a2209dc6d30ec61c042f088890c660e6c3b783cd063218ec18d832d127e1a0c09d46d38ec61784471870112760c6c28d83cd079e0e3c1ca837905920b2c49c819d09da1b4a4a5c4950cda1a2249fc3cd04fe245c1818035043524ee3b185e10382238e4b8838f072a18ec4ac48898ba6173c3338647093e1a22367c30f112d17862f086330d4624fc24f8951050e1d8c34485f10bea1b44468822c87cf11440c9801f07cd17862f0893f0e021d8c18d86cf11121dbc1e6839106f20b2c471488986361d8c4b446cf927e146c18d87010ec61b3c4b88975079e0cac1d8836505c20b8c4b346cf927e146c380876306360f3c1e6832b06f20ac416482cb0762067435986d28bc325fc4a585e1050e253209dc7630ede213c38086890c2a191c2e785df11120ef409d85c90d9e16742cb86ba9113213c1e686d1111224ea4a6c7010ec60c643828689079a213c30a8391056e191c16385cf129917864bf894b127e1c043b1828b129e17844c1898112de185432385cf0bc625324c1c103020201d405e800501dd260605a894501fe25ae01580ee8bc31c043b1851712de172c2e486150a5a191c2b985cf0bc212cc4b5494f927e252c145876312de10e42f1893f0e021d8c4b78665129d25fe49f828b095525f64bc876d0ab625ee2c885c692f3172c2e485650ab625de2cb84b8929724fc14584ab1295164e2e585c90aca156c2c984b892eb25c41cc88970de225ce18783ce92e30f344a483030de1252e49f87010ec61a2430a86470b9e177c4b8850f0eda156c4a585c704ca16324b8c5cb0b921b3c296856509ca12e24b7c4ab0d1124fe4a8893e92db1e9c157496b8832108c018840492c700440c8493f927e1d8c4b18969879e213c3784963839a24fc380876306360f3c1e683650de20b8c17089670a2a258c36849678da624e4087896292cb14b429c819492c7177c352496185c623024a5c94b0c760f3c1e68365112d252e15983591296255a4afc335076205924aec4b709b621d439083370dd9256e20e84cb08a1256637883ce92af065c0ca8017023924fe0ec893e92a30a1c18c494f850e25323c0c78108b9253618c8763044e) (q (ReplayFast.packedGroup 6 0x2f40e4899684f703cc05e868705160a7413bc8890b560bfc3784275817a1d940e884a8831f0d9c1ad82b6817b09dc13a80f30102063c05e8753029e09e446186f084f30f3c4a4830d112d09d60798277017a1d4c0c7886d050e21ea0a7c301073102f6040827701e609e43c180bd0c4e053c3de89a284cb172c2e3858d0a21053e05e86270f0602040798279012a063c13b813b007a21b402d860b127e162c2398275029e10f41e983d51346032c32d83e4829f15042a685cb029e09941e6427589f62394381894904cb0a1c47d40bd8f0602040798279012a063c13b813b09861c942aa835304ca040408180c100ea02f40028019083609d430586890c96185432385d70fd6162c4c1847304f60f3417685b1102e1a3c38487810d5216bc3e345b189f616c213ac3170f7e09d220dc27704ca040c0798081020201d413c80bd002e006c00c80050986063c3d987b908361424202841c8837106c47881528f731fac08047b3862e2132132c2790102155409d872501e6130c3c18095031e09dc01e804510da227c02d860b0d12192c30a86470bae099403a80790f72162c2678473038e16c421e83d30f6625541bd83cd04fa0c0447c47b388e610f41e98835107620dc40687b30f8a1e022d8c4ef11ca16c42e447b981e61e0c0c7827710da1a24143866c84cb03fc1f3826501a11e0e13c81c70d3d0b4623182d1032909e60c7827701e609e43c1810102061ee44644783808a232414383e684f321b408087830205063e13b818f01e602043e182790ea6230e43d89830cd11f0e0c782790ea609dc0808103119200d43e180d5050e03ca3e1c56d11861bc444b82ff07991ef64c1893e84f3070409d8279031e09dc08081031322020407988c901aa266c06b4279831e09dc0808103132201d404080f30f7a02f400c8279119608a213cc277031e040c0798081020201d43de80bd003200144c884c304f109d61e6827504551efe1e6822b05be087213cc6890f1a08a417f821d04f11ef60c782770202040c3c180f28f6b11cc3da47b9850e03523c1c8c9014600d4114885b0bc603c230ec949079a0afc1bc82b50645063e0e0818e8adb0f3c4a4830b112d09761f8840e831f063c3a9887b01e609dc143825c887b11143c1841084bb22d404b80ff00fa09741dec6f105fe0e661cc83cc84bb0f3c4a481910586225a0c7c1c1031e189c4c88277027624cc1b68949077a097436943bd86da22d4028886f0616025c19a8197032215b408e418f838203cc040813b133a14044c8803d04ee1ee430583bd0112232401281cd0d12192c30a843d0c8e162c23989a90bae15042b2855b031e12e44a484d506f618743dac92d0885187639287bf0f7a2034416883b0f6a25541e98410887b03cc143894a877b26743dc80b50276182c2808991007a020413b80f301fe030401581cd001600444d2858b08e603bc4d488890a8215942ad84b909aa26ac1a086f106b20ef416a82d90c3a15843e1883107de10f24d5c94903220e3c0bb49a581fe1fae14380dc8f7303cc04084c3132209dc45a8051012e03fc33e87eb01a110f640687c50f721efc22d8411087a210a4cec277009226740e088c88b6314b42b984b30b6116be2d786c8933b09dc3c2805d01e603fc143867c9337097426187eb899e1a222b0c7250ac1133e30a826484bb24cc1b6825d1291020613b8081085a1a8c07987eb0d3e133c0808103014e026c0058035050e266a4adc6ad0d91207e1e7888f0592047a3f5c277010203cc26781030fd3071c05545278e4a16d43f187e70fc21fa4416880d106e1fac41587c5106a207c22d87150e26149c30f899d0df1133e216828710d910b61f380a7013619f420bc89f02010f9e08180ff019e227a040c1c1134a1a8c13b80ab020603fc0e6869f0ace171c2e580810d7a105420b853512b50206015808101de002c00880150326114429d842c8103020403e845107ce133c0c949a581e609dc3198667027607044d249a98b8e172c26d8179134f12d42d849a58156091c08180ff019e19f445a8011033606442ae817705660ad41c783230789268e31888b90d11268614580f286770e743db87f5023601fc19d8242933f0a2c333499390c6089c44e822d03ea0f2a4c4c15b111e230c270820d0271261e4448219071e0d644a448fb872a0e3c10c82b706ce0f3a13bc0f304ee1d4c47d868884ef264c4c480f30392267c31389870d12185432382650bc60a7418b822704ee0f324cfc98901e607242e784c30ebe232c14e899a931303cc1458988933b1b2c1a082ed079d266e18b8227045a0b1c1e749898c66199c4c44999865a090a025c04b041a22724cac4b50a3d264e0798989051619b24c4c689130f074434f47718b9a0fd43b887ee91130f3c44483cc91f70a2c335481d87d610723dbc39d04fd10b60c9819b08a20d642168176848f1bc41ac8395048d130e2e985cf0c8d02c643188fb113a08a442d83c110de03c413f80b1003a1eda199c35902ed03ce26180f306662634343815582aa0982199c4c301e618ac09d83330d0e12ac0ec81b30f760da4054897f07360e441cb832305820b0c4b34333898603cc31589070ed204ec3e78261103220744c38053066625de2c889768667171c2e483330ae5261e26180f30c56249e0ec87ce903b130c079862b0f9e) (ReplayFast.packedGroup 6 0x13943fa491b821a0d940cd491582c6065a3e5c0490f9514ae08587ae87fb0ff4024842082bf1b7c0af852a8c531ebc09481b6894b1b8436f84a4870b0e1431444f387da13cc20746b58d1a1bd2359c51509711a6e35986b509721a6c15b490791760adc09581b49207058c0ca48fb8b4e12e2329c6dd0ca61c4a059c4f1016523de34784f70d9523d60da84db0379018e031890680bf146402f842091a323440cd48f192f61442472c7870de21c12442c74f0b8d18ce3008884810308a411782d90439018e04082a100c5127e36e86f680c7018c34f849f01021a244cf863291bf1b7438948dd8a32172a468c32f02ed233648b803504fd0b4e1b2830d021a0b4a465c1b7037a0cd40ba48c380be2612458c38d0e2922ae0a68149084522263bc88b6813f027c13248838ef2037c48b4873821a0642381c2df05c61c0c368486b83560ada1d2c3a507560ada42dc1f1045d212e0ad888f09c204e2422c8e702350bde34882f70d95210e094800a8b4b167c2d284b8906f08641e248358ebe164629383cb072e063a031c59100c520b6348882b8dc21b7448d42798cda09e2411c4c50a3d206e3af883e8ff30834072811a8f9b06f419a81b68b23241c15080808a8b0fb43e645058096002a251c4b30809113625d80490f0a1f643d780fe81030204251844d0a8a1d842c884070a0a165c2e445918b96171c2c8876c8a8b113448384a3010212ec22785450d3e1fe406c839b01fe0f344a4809b0fb20afc45a802f0646046c13e82b510d6090a3fcc4a30102241c25d87f901360a1c45a47f9894602044838287115d15162518081120e0a2406c80ff05361512226c44d0276128c2eb46d381b203fa331c22f03e21eba31bc3390485113622680628a8b020404d84a3116a12ea227c44f09751136251844d0cc618dc31987190da50ffe2a288f4810302f404083ff0ff1206632c884a8ff3128c040844d086d0ffe25183fe8c531b843894437820603fc3c2867c810302f404081c5015502063fc8081038a128c2b380cf085a040c07f80b50fa619f406e8451002218a421b853b0325204e147886c9003152447a47e98d96187c36445538d1e154c37c40818fd202023fcc44d01790206251808101fd1136144890681df001400380ee8103128c4838081089a0a2433e444d800e204c08143ff8fb20124319844d07fd106e42d841a8cc718cc33189070ff2128c314829b0512218c40080a7013619f448a4813853622d2406c59d0b8d200614d8289019d1ff6236828901b9184630886f6819f040c07f80cf11691fee28385c88ff31d4c25188f68fef148c13a47f1871e06aa2f0c5e10b560bfc44047ef8d6a23023f5c86304511f7e30284108fa700ac3e947dd84fa245c2fa86788fb7239c0c783c6816f001400480b7091e035c02381008fb3029c04d800a81a3035c068800a8d2b0c643ad88c10d2e22fc3ea869505ce17dc10e88d5000a03c411747d78d9a0192199c19b0666064a3eac703117d1f4e00a800a8fa303fc08180d701a21f2e3c2800a8f8f03fc08180d111691eb618c822e89eb13d4059c6ab0d91028605080b30015144e01a889c8a13144c28484b885070f3414189488047061401147938f5a1e4a3ccc7ad0f3109be3ef826e8f8b204c3f847a390261e8a157c813055d1dce40987728f7f208c3df45ef903617ba26cc81b09b1177641685dc8a5720b429544bd905a12f2309c8370c251f0e41b87c28f7320dc3dc47b3906e1eca309c8010c2517be3fe85ee8f871fec2f745dd8ff217722e6c7f70b991efe3f785cc8a571f6c29547bd8fba14aa3dcc7d90a5513663eb84d88f671f5426c44bd8fa612f2258c7d109611e8e3e584b0855f1e8c157478188e61e02001c473000509c631082708f0711cc42142eb84220baa2cac4b70b29008e0c180228ecb23ec2934759903209823a5c4df12b90f263ad83c8811f023c42247098afe21ca381c8d112051b661c0888283331d540cc456d8e9215b221ec74908791a8e33888e28d031b344ba46478e96083a318c7590db1163e3a6858e8c4f025c45845d791be23322d8c4ed115502c61cd891680c702c405e8063094612ec0ec844f81da026c44f40b1817a018c25180f3015603fc457828701b1018e07980b10892077403140b18c6603cc4cf80b0879725241e78391043102c6079829d0161091e072800a81631a8c31980bd01e61a240ee828b00c60e6c058824710c6264c13f844f079621bc19c8962813f027c46e456b821e12e22aec56b0aba12e21ccc4e70d9509ee09581bc84f30e6c074811a84cb066c0cb810b02c2002a0ccc2650d021564288414f823601fc12140bd833202f43438399029e09e4378827b038e12aa2b6c2790a4e0d9c44b443d8ada0d9c1ad889710de0f321dec29d01e509d61de856c833309d405e868701e610f40cc84ab038e149c47d89330b5f0a1c18b452792920f341ad8218887b02f40cc8996883703c411443e585ae065c0cd833505860ada0ccc2750c4e18c405e868701e60a2c14e85ab10c60d9c1ad819884eb04ec05e868708e20e6413a83e504f612ac24c854b0836071c4c3441b8e4a13ec2bf85b50fc220dc41a87e7101a1f143f1882d10560e34065865b0e26117438a86dd07da1ab429385610c160d0418b83ce84f7070c13d43e5817a127c0e884a28733))) (q (ReplayFast.packedGroup 6 0x55e09c81568923181446144898c0a19fa243c2f105f225b211dc553047511be11b83a8878f0f1c3f7888088d70c5c47e4465868e0d444b6441b90c6106a230c2ab00c50d7e1af82b688730e744a444358c9a162c22e442f87de1512211c1bb037a05944bd406b80c611c4243847500d6267a20cc54b08890fde46480fe8287050c26940e181c2215a1f1c14309110ef61de806287c31aac26b8714877b1084029892a8523118423281b705c206ea0c9c4ff027501a60d18190802b005424880690f0a271c4cf40eb817a267a034c1dd002b01a433680eb0516271400a40eb80d212443c2801508ca0402074c1930b86156c25c4069802a0fdc003849100d203a407584b907c2108c026829d00a5064e2b285c281d701a4248858d035200541fc89c3054203a60348491002a0fe41fb878508460f8c1f085d509721a24315869f085e16343fe406989221a2400a83f913861054248869f0542040408180dd0512029200ac491002a03ac07486bd0b1a064c4918467085e14bc2ea841907c61074034878483271244003819281d3124400380e9032719b421c83e3083a0134148878481d3124400a80e90f0a0ef420e846f12460f8445040e98922001c03180e908d6248c30c843481d3124400380e90922064c23380eb07c618642ea43bd938e036a0c9c491000e064c074c41d009a270414880e883270f844e640eb939e12441de841d07c2018c00a85d30cca1f0425c85490036007c00380eb0b4a119c4a5853b03ba064a075c4910cca0ef420e83e100c600542e987c10972248c4e78021000e001405e80eb054e1faa491c92308dd273e24883bd083a006c08149cd938e16922a4c491077a107400d80210cca174c00a800700c61af42c6846f08ce252c0818491000e00142a489cd01d61faa4e6c419052a03a21dec007009a0ef43c24549854e106634f8548877b0a9c1de40158842005420c49cb800a232408581929393042c0038005113e2324425819b03220ad42998176938f074c05e49c587f2270e31586350ba9270615380bc937f0d244b649bd8d221b2a4ddc8e7113926e63a98274936f0f5c20849b5859a047a2f3c0210bce0fa2202c5f9007210124d9c4ef09fe13ec02d84a90ff7040c080807582b6056403a80170ff526c608080ff009223224d7c7d11192012406b8100935b0d0437882d5105926ae07f8097082d20b620986f7105a1be23d0c72f0fc61f8445688b307fe1be430f87148f13152c2a6836c88b30c6c1e64441836610261e78109838e0da2037c7a10f4a1e243ba842b011611041e9840902121164037817e9353126436240c58cb60e143d28775018a10ac22d49a58afe15ec24c899f81b604024cdc99b11012676260839b0132220c1e288fb0315266e0528099031604bc005499386d202a41e280fb09820e5433e80d51325240615882e11201265e464812910b1264e085884a8317223c0ac84c50592005c08f818a93230f3c1e6832b05c20ada4c2c88107891ece27883ed0d561eca0b9c00b02e604a24bdc12d0971258e1c1838101b1241625587610b9517a604c85e891f704a40d1800b014a03ea441c0d90982018404c80a5108520de06d81ba8fe7223c0ac84c50a1612e2244c1910256223223fc47f0912018a3d4c10f0a2a056a35bc0a906ea065a2d1c8750c46168a31fc36d06ea0a8431f469d91da06da33ac7470f5118fe1b9837506da062c04b88c9113e04bc447829b060918de33e811a8837166c31f85d4801f106c37f800e845b0364473811b04fa1884121821500f206ec07f845f0cf2173c116400f8836063c00782a5073603644a882d905b6046c13e80610c420852272c2e70bee139435d45f58e9e06ea0dfc4e5037d16ce2d088fa8837003c15280a684e70ad4159800901be090444188f904f909c62758136842f09f447c80b0814f0e6c4ba800f01b20f144a48749042e21bc1388061037a0ce40b6827d016222d410680fb0202002c053801b08be06d447a84ad09c6107a138c2ff062e21bc1cd827103b2058a138c0d9037611a426387f3000a00b413e86210202117c33c85cf0835085e14f800e842b020c31b400f87360dac139800f042a09f405885f5042e0f144a482d90e92086c01b802f037a040422f86150fb9085e155800e842b003c155827106d60e6c11b8837047209cc1e289490eaa085408d86750b66002c12d80ff01f6085c02445b3814a03fc07d8785042f12b43204215842e085400582b7098e029416180ff01f6190437e8785033612b40ba84b70b3e04dc0de42718f3e1ada007c2730736003c2d98239001609c43fc45b3873609f405888631209003e0f885b3001e1fac34e80b1120b185435bc63d0ba91a761cd81f10b66003c35b88e70fd6005c1b582370f3e09b415b85d50d3a258a35bc90504f916ce1b583a90c7a18b411b85d510de16ca139c36b0736039406f800b12f607c431e862d0baa1fac26583c5075209cc35b49838c0a21324bdc2ab01b125d63aa894892c7222443783ae92bb14b43b3495585da0c5c30586c8929714bc21a48a391aa089a35cc4bf0a3d091e06f8246831b1bc40c688a28c0716d435c86028a4312fc290493f8de20f12442c9790b8e143628689768ff700cc00545858b2e1fea0dfc4ed037d152605e888482bf15242c2815e926b0e94390492d926a) (q (ReplayFast.packedGroup 6 0x1a401a854f0e5213443ed84ef0a3a11e42da87e7101618240ef82108c131934304867e8b3f055c3d7859f0c3313443ed459f82ae1ebc01a86190b3e223a30cc2d30b42051c0de839f051e0eb208ac11502b513b603481570f5e13b411f459f8252134400544ed80d2055c3d784ed00161f6c09482d30b3e06f40ef803501e6142e149839a89db055c3d784d1813203ea13dc5a9074a09ec219c3a5056e0cbc0dd43bf8c3210ca0abc0a5098200d40ab828f04231d8c4c641698222223a0abc0a502131304149803480d302a401a80fb00d21ebc33e828f020d01a605480fb006a042c0ad888f0a3601a4446812b06d20aa44e3406982162724034403590da0c74084889d045e07c40f981ef02ae02a43d480fb02061ebc33e8035077e002c0ac87f302d2142c34384d10422270a268c88d043a065c2fb88d30d4a1b420abc86d063a08bc0f781f102ae1ebc11fc0fb047e026442142138ec212ac3c6415790da0c74084889d0eae12cc28a821309da1b54268892902ad084e18e821311391d5e436831d0212227411781f103de07cc08f83bf111d084e10989c289db17dc4e143bf806e0b9409c84ed0a161b5446086a50ead08fe44781590a2a047a084c31d077e042418e886d113a0efc3d1886511ce083440f81f103e607bc33e800b0baa0adc11f86150c32245c19a8086903f0c743f6c86d045d1e8e18e886d020e26721dfc31d10da0a5c08381b30fae19c43b9888f02b21314285889d045e07c40f783bf0f5e22ec0da4773825622041e287011175147e24085b8833b18f40ce4333800e042c027810703360ccc37884b7096a147c448450589f613f4083448f8526003a23fc063053e190205bc0b7091e018c14980dd08fd02de24787730a0a1f1c05b87d88ee7123c05587c68dc70a3443e4505891e141236dc0dd02011a4e28087e88c1b0b7c44e45f98bf208a22a2c3191139141605687c688ff018c14f80ad01fd0806015803111fd07fe0ff82010efa1b8c25843db911e212c172822a83ef037407d41c390da03ea0cec62d0ba9042604c80a50a09041e0ce83db038602f4338831b020e0f140fb847f0a8a042444782e51139042618d81c3017a19c408383c503ee11fc2a2860d051a0422306c67d11ce18322a2c1c70de111fe027886d084b0a4c33e41f7838602f4338831b020e0f140fb842488970a7c1b4412f878a03e40974425878a21b4212412f825e062a212c0fb0316071c097c93f025e23221edc1c30ce20c6c08383c5017a07de14f8108820f070c3ad80bd0636247c083851d00b6056417082930a3a0c6c0fb88c2820f02f448f82930386247c083875b063621b40ac82e1113a07de01b821d0272173c2fb84b30895041e338847f0d9a02f4327837b0afe1d6c391831b09de142c169851503ee16d43f187ed0fce1f842d6890f11661c4c1c286db0dba0a4c436889d045e07f416f8107051a0efe43681f101a203ec04c80a9001626d401b888e820f149423f864f06f615fc1c980cb0a8a10d422d83ef07e21094134828d00e608d43cb87730f8a1e8c1df81070d260f6c25e43bf92be14fc054855d095a040a0fbc2d30ce202f41df875b063615042a7854b10ae2724055889f001603ec01a82931139070e18d8459079e247c44b832b07620b7c05e81c30a2a07dc40f828d06d1207e4c883cf06f20a4c436822b03e2207a0fbc28d06d5070e22c891f06360f3c195889712c20ec20cec31b033a0f3c46380bc833b0ac4159831b017a1b3446383c50762070c15886cd05660c6c05e88c7078a0ec4338857f0e4622dc14f88cd009e016c44f80450cfa11fc304809910a608e41f382cd03ee23f433f880f0e3a06742a0854f123506762da84ef038e06740cd856f089123f6325864d0862123c10d85d30c85233615886cd05660ec4338831b038e264a0e1c86d0385231e1588881053e0a3443681d0916f0ac418d818f0eb60f3a450c10f021a0e94211454388ea150c21384428caf10a432b845a90af05a404b81968fff0a341ce414f829e09fa2a2c47f0ca20fb42bc845c82e7151428385110972056c0ac8113025605cc0b682b68a8b141c0b2854489171a7c18b88bb0799120e245848300c5100e2f984028a8b14442a284b88a0f04b428381588ffb1e140ca47db82b6056408888428fab1854321433f919a09fc005886311ce01f42ea8881056e185c19f46b383de07cc48f86b28f6f1fd41ce87b7023601fc31282428d67114c45b469b8b9a1ab42ba46978eb61a5c3ea891f0fb5162630a88b688d70a9444043af917e1a6c46042d38a161aca0fdc9bb110107a61ca81c3123d074615882c91311073e0f4822e8387012c11782cd109502760e881c3039e163404e858904ee0726152869e813b16340e781c30392074449d869f0ce21d5404e856505560da418b846b078a247c16985df03f502760e781d10b1a072449d81c306d20a0404e890d0ffa0f0448f810d0ffe015410688c7075d1ffe0e481cf0b1a0744332893a8ffb24ec34f87ef878a0aac18b428186d2246c0cd891f02160f1418b821908de178c14047bf86d20f123c2c55b0f09162615585888f0b159425c466585561a7a306c01d0455163614c8295017916260e780bc89c7138c21045498d56162438a4545821e056a26bc7bf0ffe1832269c4b3134d05de19c808302ed) (ReplayFast.packedGroup 6 0xcbc1e5414d814e0e440d788ed037205341e681c9035e05ec15a888106ae0362227c4a1089d0d5e1c880a711da06e40a68406835f0ad40bd8881014e0e4413980d9035e0d5c203c3cd051a1a7a1e8c4070942170a0d7c977035e044a1abc0a7062e0f0c2e4832d852612aa139c2b502f6220405382b304e60a742454273856a11ac0bd41c9814e0ad40bd81c91101044e06687af113e044c0a9417b814e0e440bd83c51292199418b417b814e0e4406c83c512920c5c0a3c2930d3d01d60538391056a1bc40b1817b0cbe06ec09687850ffa065c0a2814700e905ee4bb8597021e1ff2053c391056a0d5c05386f102c6050c3d7823d037604a413288c90a5a027a0a1c0a31315029e1ab806b07220c941598143014e018c28a854d106a0f144a4873b05da0c5c3a9832d07a215ec2da87e30fc21f94456859f10fe1a8413986490c1623dc4aa80b30d961aa435688031152139c3dc83ff02f6150a139c0a706ae20d415985150e760e440a183c5065a01ac031854d12921d4c1e8857b0b6a1f9435087e310fe0c5c17688ad06a602541ff87a30a260a1c30580d904e612a420b43d18722050c1ab80a7078a126407583d102da036c20b432d89de13ec02d84a9020203b43d78017003622ac0a940a7814e0e440a183c505260c5a18dc0fb009e1212053c39102860d5c06c80a7078a252418b831b0ed60cb414f8236865b0e4415a80b104fa1c5c47c81290379050e1ab8391056a0cbc440818f065a13940a1851d0252153c06c80b104fa06ec47c856a8a9f050c15a828d11011476030828d01b1050e19783570722050c030851d01b1050e1ab839102860f3418b832d056a2204094854f01b2085a075c49901d5153e2d783cc8a3b0e440a183cd056a16bc44043d1809e052411e4143856a063c0318571110202541ab84e50e76153c197834100d60e441e1875313661c242da87e30fce1f8443f88ad121e22cc22286f907a21a2c28e85d101b620dc24c80610b4a04040a581428ba3104c2a9875300c6025432d8287017221b4133845d0f020fac254841c8a3b0cb41978391056a0364058827d00c2199c3428129043621b408044e586ae0acc27285158ec61d5a272c31b056a0cb4440832f06ae0e44159851d01b620dc13d85a50a2a0a342d280db072202c413e845309ca198436a451d86360cb415a818f11020cbc1ab839105660a3414f895101b221b445286cd020206ec03087dd04fa04b409485d109ca1d9c3ec84b5095a1a9428e86d48fbf0a94031435787220ad40ee86f106ae0c5c1e2456b862e0e444a883c50ed60cb438b80b086af0a741ab80f28a5b065c0c8852d0ade15aa3edc427085621da1abc39106ae1fba04fc12d0aba027a3e8c29d062d1f0634f83cc8f670a944c241158972144408a409f825604a4378809e8ddf0e6c1e246eb86b61d54375461788c6185c37747a9837206f403e81748c2b1f7430a891684cb04b4095812911a60dcc46482648f4710a4221478d912a229a3abc10711761162381c8cf11e5145e14787a6877b145c31a88510779192625487588c8b196c4854629844e08bc17388d488e7239c15b406f80de02fe084847300c502ee05d8007017d186632485d10c8908b611682b684771c9411d4609935a0db2301c7251059167e39d860282af0ad40ab451b8e4e1822289c7250fd100ae015851289db0b5c38144d189ba1f0224fc727093d124630384908993161c3d9448d85ae2402241c60713050ffe39483fe88f304243ef446f86ae11ba03ac4cb00e90e8624989ae84e70e84139444d894e23721f2c523101906360028628831306240c6435d8a461322184c4930fa10b2e24e844c843f226c1f2421180d21342035c06900d507e600e89b48213120c1ae4069891a042201ac1f90612084401a8069009e227c2cf82cb112613b411c867d13861a0c48b843105be17dc44686d1043e214a165c211020e0a3c01a4211861200d4108828f05950f8e0b083e300c10b2e1848155095601a402787af0c3207e444f8045006a08e423c877905961a0c4e18687086217dc36842cb843e0b2c4294479922e09f4342866b11f20b9c17288f511810c260fc8069008a227c01a830901ee11e414982a90472041c4a886cd073609cc23d80b10f7e0f1413e845f06c62204172851b120d1c6e32586510a5708e448b451b91ea12cc49b4481825605840304479806a11e4154867088f706f448b827d025623e223cc1f908f200d415481b2861300d41548308862b1d342ce85c88613041c0aa41f980d2227c022804f006a1c6c18d831506120a3c0fc435d890211ec05b423d8f5e01820fcc23d0cfa055c44d81f910a5055e0d5811f91f2245a034c0690e360c6c08f815703be0d74054816301f614ac0c8415780d20c6c0e9811f82ae186403483150a3612ac3b08905047e191c0aa85c9015202942f4852d09a6047c25c46198932082c0aa859f938e1d820abc06902ae0c6a242c3a903f3178c0fc447d87ce04c642a8100823f12cc098811f02a5042623e8485016d01a6084806909db0714083420b8932082a268c98100c511e60838157855200d2084c1570a36056409485e9021208fe25581028213055c28d8159025217a4084415780d2055c3d7823f09da055c3d784790c32147407d80ad0ed212b40aa447989da167c2bd81570f5e))))) (q (q (q (ReplayFast.packedGroup 6 0x8c3b28755038e020c076886d008a008c1b681e90789043614f80a881db047c01187650eaa05240e3804501060f1448f8765021a264c076889e823f008c05e829f06d501160418219062e0c040a1804f113e01140a5838f0cfa090408f827c82970c5c015c2930055050e0a5876902960c5c0a1875502d30a4c49d41438046071c0a1415b893a10b20a2c083092e06620a1c317004602f414f83170046020c0a280bd04320d6c05480fb02b6050c212415b866a1bf4293414584320d6c18683170106008c0a2815b02ee052c05483a903360074242415b81061adc0a5c317029304ac011414584320c5c011808302d61adc095c29f017904a623185df05a10456311846681db1bf446c40eb873a1efa04fc11b00fe09fa041c09d004501d618b862f123e01ae4dd893e805702f4011c02b004601d410c8299054a0aac041839b11ce027c015802305560a6403a821900d60a940fd409f80aa037c11c827c81070a94440806b85321bba015c0f300460a7403a821900d6254434f802303ba01ac1cd8075043200ac041805501be027a015c06b00ea08641cd83c50de2239c13c812b12a21d4c34f88f501be0154015406b8516008a015c075043201ac42c888f1176042c1e2800b030600ac030406b827601d410c812b02520adc378893f001605240fa806b1099027e03a8219090224fa041c15b02b2043409582b680d712dc4ca40238106008c0b4806b006a01d410c809f0ec60f141bc82c7053e1fb204fc08300ea08641e6408380d600d41cd828d0275008e03a8219004622ec08683650106216444f809711c1020e09481a511920642035c06b013e04540b480eb00ea08643b583cc80d7027c035805b009e1ebc075886d0106045403a8219078a0a7c0aa8363095a09ea035c11500ea08641e28075043205a4035811500460de416380eb053e08ba035c341010605a404f854b00d603ac08a873900ea08640aa81b31102266c1b4876b05aa04ac07d84c1111e056406080cd0f5e036c082801d09de120c00684ad0ca2142433f822f0a4a16844038811101e06e43c788ad0b5a1c740ae855308261bdc37c85b502fe15e404584e703fe0c9c1948268813f045403a8219013e0f341e280ed02aa22042e0812b02b103b60b48115004601d410c83cd078a027c1bc82c902b61704080840701b1027e04f812b01d6013c3d7886d008a227c08a81a2813f013c3d7811500ea08640de809f0b7a0f3204fc04f022a227c11e807701d9020e22780b7022a01d410c8083013e05144478159021e042c0b987af0972108c47a85a6828b013c0b8889e810704540b480eb00ea08640a58145009e227c022886d0f5e020c09581a38526085c14f8238810701840de808305262544058876b0e2d052e04d87d90252034c424414581d601d410c84c1051a0a4c3b98188822b068c2388075043222ec0a282b9073603ac1cf864f06f605a439c814b01f602244cb81ad0aaa06c425384970a0e045430285250cfe201c402880910fe22cc22184450a3e10a41e98953017210bc38785871152129410285ee836305a4075839f07361dac146898c835b0a3405641a380ea086445d8145029604020cac8f10b95052e075850b10d90516066889f028903ae03a8219032a0e7c45d839b01d612ac076814b099605120a5c8bb00ea086434f83cf059212ac0768101082e01dc0a5869d1271052e0d8814b0b91065603a8219079a1a7c3a980eb0346065425441a381b2008c03a8219078a05a408080ed02aa105c022886d06f201e41588216832b01d410c83cd0ea61a7c07580d9136601ac03183c50f120d04391802302d21264342857b0162046c2da81fd0fc61f844568413032a0484264823b0cb21aa41f785fd0f85065603088f50106227c0ac418990da08bc4478159098a07e2075c075043226cc031806b02d203cc075802306f622ec15c818901b612644d541898a961ca42bd865b0b6a1f8c3f0887f115a22cc1c2890b0e26065435586a90d5a1b7422287a5094a0f743bb402380ea08641e2893f0312008c09589cb0479065632d854b0e52242c35586ad049a1582075c16900c60d4c04a816900c6152c03a821913661ca4035828710da03ac4d2865b0b6a1f8c3f3887f115a243c3d187a104ce0e2422e856107e6180a0b4c5910ebe003c146816882e7042c0b2823c82e3058411e416982d216443af800f00ea08641b583c5117605c40a280fb0bd204a444782cd02e505ee25b88ca82e70a4c1174171852621b20b4c5910ebe055e14c800e829b14f429b81b88293043442c815b025a069416985090d7206520a2c1ad02d21eba053c555088610ac3ba877b0f4a119441c407580ea0e44053898d0fa20f32053c075014e0e4415a869f028a0c5c3d94145814e1a7c1558074822708dc0ab40758226029c0a680750d3e16f40808155053e21b203ac113072201d40bd806080eb05c4053814d11da1d3c2ce8977022601d41c8894908b20f341a08725062e05240a2810101f611c42db84ab094e1284044851b0aaa201c43f88ad088610ec2224171814e1baa0a6c391022606ec0538171056605b444f81730a22072418b81bd02520ce4149847a822701d4053814d02da05c419c832f0346144413980d90f5e227c089893102a607e418b8017050e0ea20e4c4ab035106be00e83a882f7) (ReplayFast.packedGroup 6 0x764340400d801a01460e68000801b02f4328800d0196000414980470fee014445a805d1192162c1c680bf051a0da402f80230e461d54280860500e6256425085bf032e19fc0ae8811100a20243c889090d4206840388657027a144a039c07d00fe065c0c883a90aca07bc08e4071884e160c22d400d801a12ac146800d0956194425384a108e2032c0008369015203ec077832d0fee162c1c680230c0a1cb402f87550b7e065c33f815d10222014404879112121a840d0865708b604f4213869280bf0da40008969129221bc185821f066a159408e819080470c6433883ce803b1e1428184e30b91003608180a9051a02f2000c023017a0034146800d003a0004011829f01e2071c291401d803a047c000839d0106003402f80dd053e0c5c09781c280bf008c0008083003a261c291839d001a017c0ad80ab053e0c5c436807503860f1433e835906660444270855c80bf000400e89870a46047c1ce800d095a0a7c041805b062e01aa00ec28d0019005e27386cb05ee08842ba841107a612c2006c00106ba008c0e3808300020da4006831710da0f143808896801b0a4c000808306ba0e7400e8017009e016c44f867d01321c6c1f384ad0019005e000808306ba008c00b81c7015100761ce867700e1005e0418103002e017c0418001003a03ac1b480a904320c5c180830d08de08dc2f1831b0ce6190c06a84010ba6086a038c08301ba245c11b82390432227c1e2899b03ed017e0118001038e0d72015c6af0d91005e000835d0046071c00b400d801a1f9c40580230106041c0ad860500020d74034801d0e7219fa00bc083015a1124140400d810600041ae802302b6141405b857d015a01a400e81070e72071c2da85410501000600e80230106041c00b800112761dac01484a10046020c083801d002e000449d876b0052129c30285bf01da19342c5802b0e7219fc4038805101221fc48488b302a2017c00680890bd202a4012855500061ed41f785490992067c21a400d915a21fc041801d0046041c14080fb0aaa030433e845d08b600341f883ed0856109c3ed888b0f6a1a3c27b855302fa12f202fc87f0046162c00e8083020e00f444f80f900da0a042aa805f018e01c422b840f081a109c278888a80e3031c2aa887f08aa0fb40af888b087d017e22e845b07e20fb4213888b0f6a104404884f70fb500a61f3847d0132227a000c0ed0c9a008c2c5802b003a020c0838739071a032c14980010e2620ec487880b08ba0fac014867f0c0a129c02f4029803a008c0418107002e0a4c18b876b081100060118083020e007401580ed0c9a000441d880b0272162c065890f08b6117441e85ad0dba1b841c680170e7200a4039809480531e5c3e285ed0cfd000600e86dd0dc2008c0418107005603b400b829301960e34326858b0e7222c42a486a90d5a00a43e489090f2216b440281390eee17343c5877f0f3200040938209034209a403882348003007436e80230106041c076864d0b161ce445886a9005600a44848805027217343cc87c90b5a1b8400b80cb071a000411a809584d207f4248867e8053008c041810701da19342c5801d0e7222c435686a9071a152436e86e10056005c14980cb08ba116c0a180290f3a201404a813909121dc20a1c01d0dbe008c04181070dba03b4326858b0e7222c430f86a9071a1524015829310da0c5c3d885cd096217fc09c8807012a0fd41ec81cf0bb900a63bf879900e609a4014820880e701cc11a41398e7217fc33f40958106008c083801d01da005c149886d062e00941f885e90206129c3b58440802f0a340118083012a0f9c14f831710da040406a867d0032005c1ed411f81060f9c4d580d51191025614f8083003a008c18b886d012a09dc2d58947079a07444754095810621b418b801d01da19340158023020e1ce43b585c1094e128403a81590c0a02542aa8353024219fc403880510fe22b426487830f6a15841f786a9040e1f0a078c3170106007409c802281db00740118083020e03c418b886d01da047c36d84970ed604e613b85ab079a231c1958378823f0a34076c0f1003a020c0158023020e1ce43628493092e03b4302876b0fce1784405864f0cfd03c600e80230106041c14f86c5092e1dac0b440ed810602dc00e80230926125c282857f0a9616d2015c08308e20424034805b0a3203b4015829f0d8900ae23880830212016c034851901da11dc149802a81db020c18b87fa808b02b4081402b810610b200ec01d005603b200ec045003a149c37f83c4803b050c08f808310da03b4022856d004600741b683a1072603c40ac850902720ec416f88c28273157c42b8335066e065c29f83bf015503c600e836d008a020c01189c91266050c08f886d01da15b417083b1045e0acc19a813901e2230c2e788d682731bf435b401d81da15b40118143023e020c436804503120b841d882b3045e007442580371185007600e81f90966178c09c80f10066097c07d4143810621b4076804500461d540a283cf079a24cc1b3818f091a2644077818b01f5047e041856d004603b40228107017a01a43a0857f0a0a193c302811f06b60f1419a867f101e1c742da81c70a820a3435b411f81da15b4011808310da01140e3836d078a18341d84111810621b40118107111e05640888823123e0adc26f88e881db)) (q (ReplayFast.packedGroup 6 0x67e0cf81450159067e0d081a3033e166c0f281cd124d067e03182ab033d068e0cf8063055200020d0c063033e021c155849c833f021c0cf814500ba040a0cfc087028a12720ccc30511190656156800080730c6401c418b8b560f341ca818e82fb0d3c1a2896c8293021c16540df89da063a043c08700c60a340a4818b032a128406787d9008e02de06a810080cb148c0324087831602dc06f808702fa00040e0800c81bf037c0cac17d00a2021a06fc18b015a052406f418b813a021a0bfc2ed06f61efa0bec063054623bc0be80ad0292018c14b80de800b0bb417d886d019600140f8810b07b505f60e9808681bf128406740ab8746245c08d824108e5021e031818b02fa018c0a480df031605fc00080870292037c0c5817f032a00040ec80d9073605fc03180ab04ee0024260876b0de222d44738161123a1c5c0dd4195831600040a480df02fe018c0ca8087851a076404341958292037c0c5817f00c600040ec8192810f0da404341938632254436686ef01b20e6c0ae835906ca08b20c5c0df029205fc0f2818a807f00fc12e418b81be0524031886d052e0a8c05684c083071a4417987428303198c07d417f894212ec45780470fb1037e031829911de0524031839b054a028620d87bb01420f0c0bf80e501be002c0f8822682ff094c13e411f87360c6408f417d801e0a34320417383b200020b8c19702c2058c45a886f01f6069c1e2400980020e6c37784c110de0bfc45a81630011021e05587a7010e03ec45a81610892065a043c0870f4e02ac3d780cd03e20ea404a8449122a0912043c7a70156036407d88b502c208e4223808681431bbc20d886f0fe2039406f80a1001607c4237416981ca08340b4804a82a706040a9416b8356059a0b4c31102ce1de40d54167860a0c4415b414980c60aa40a4415f81b213041f1889e8293052423f414b879a0d6c31d414980c60a4c0af806302ce118414f80b709420004056810301fe052c05a87d3029211442cd867b096e12d429a817907a1059e0af816700c504e609c88a682cf0a7c0a6415f800207340318293028a00040ec80ab00c6036407f80fb016a057c03f876b053e0e6c00087bf06d2059c19182c30892066a0b3c39b05b60b640de8717123901fe06c839b12fe25244a886f105b201fc08d86211331057e14f815d873600043df863b0606056e0b184c70355052e07f8103002619f20a4c06302920ab40a4806308920aa406741498ace052c0a48159838200020a6c671129d052e03182a5055611bc20d891282931284369414583c6079c000414386de025209ec599016e125c2e485c7027a158c26884df0dce21d209ec4bf016e00040638573096e14c4297817910ea11b423386b1104104e60dc814d067a1ea2097c75d0b0a158c0ca412b8e6e0e043224127914608ba070c85b0015032e33e81c280d321b4109405f87760af415d82b905da000417c82f5019622ec093813b000202942a580690e7e1be4419871d0b6a15dc0f181d90d02017c1e2870901b603840c288b501f5049e45d811f8ce20f32065c00105f20ae417680510ce2032c48f83cc819702f4176800105f2014433882f5079a0ae4011832b056e0b8c16f828d1182089c368850f019504461ea85dc821b1dbc427818e808301044db4107800a07c42fc808081f30a243b440f18bd2211c106825504f903b61a189be81d7218c0ce40e78c7a114a052c1e500410246073820d113a08a443481f3046e114c218402183b20082041c63d0ce5002600480cd08d101ae45d8293053e036411b8614804313fc010863b06060c3c18c819309fa1bc404186cd0eb60f0403583a1012207340b182cb0ade2574443409181220a4c086819b032e05ac0b381770f9603ec33e829f035d02460b1809112ad020e27f8021061e020c45d8970812312cc25a8767110d020e27e84ff00d60e8400688e280d713fc010819305560c62010c02103260a7c0108193052607340ec804d87361efa010c02109fa01aa01cc09100ba08bc44e81ef03e2218c48f867d0b121752010c4ef09fe13f4010808301da07c40f9804d01d6017444e85f705ce029435d803909660ff420f83e9093903ae14c8192809b008407681f303de13bc27f84fd010601340c988c10daa1d6c35284b3099a03ac44e8405083d03b627f84fd03261eb4075c29900b9020e366808311820e7444b86b103de18a2026c02109fa0134117807d0326227414c81f303e207bc48f84530d6609ac19f404d804213fc026875b06d60f3a026c4ef09fe064c27e802100fa013414c823901c61acc113841b10c6239c44083a900ee07341cd80b10faa177c36a81bf0d75008627e84ff032613bc07580ed054a017400a822f113a218c473820d01e2248416785e500421a94251841e81e31b5445f86cd0d7612cc2748421083e179c24e406b839a078c0ec839b00ba01aa076c28d032503ae27f84ef0d2a1a5a068c979110a140c3c240cb83e61a92063c07d0256005203ac093011a1dea00ac3a100ba124c00a8074814b0b9c2fb821c802b017403e8493002a029400c86e2814b001402e849306121b6c00d808107f2107204ac61b0751024602e81f3045d020e36683c680ff0e5413e82d9079901f6184849304c602943e5807581a20402038c3fb026d017e000806907921cfc2a585b50af6) (q (ReplayFast.packedGroup 6 0x44c2c5803903ba19340a6808b0c0a042433f88090d420004280837b070e0e2c3df82ed09ea0e6201cc055020a02a4089864d029a022c30281090cfe202435088051166201c45680390002104c37c849f0dee1a3c36f80b902fe1a4a0abc4b703f504160798055007200040ac81a5020a02b406d84970e9e040413180ff0bd200b410088cb028314ec0db40ad8c0a140408481c70c9a19fc4038805101222b40a886a108261be437b849f1002154c37086930c3e10bc17884f9081e04fc264408b80aa129c0488099015a17a201cc0f30282022c01c834102ae056c3b58133852601540548319078a22ec1cb81ef026607cc2e7812682b7015405481b3129222ec1c882c3058202da0abc19f011505060b9808b81e60d0401c808b02630a4c006c055015201ac00687bb0f4e16fc0b8408b81e600e4149808a820b19c44b7408b82b2069408480390c9e0d04000802300d61404302867f100e202443f88ad02a21a8401f80410116029e178895a81170d1c23280a701161dea035c055092e25644c787c6807301541a0806b007203641cd815d12fe0134058c76b01e5013602a80a901b203ec01e80ff08e20134176839b12fe05740048001034a044c04285bd0b7e140428d81bd033620440908105028100e60cf806b0d4603cc02a806b0152044c2c5800100720244021850105fa181c08480870c9a146c402880911661a8405888f70171044e02a80dd092e03fa048c055094e10da01cc05500d602a41a080cf017a044c01c802303fa0242089c05500d6178405e80a9019e11c4000876b015e04c42c5864d0a02181433f8805101222cc35080b10e261c5436e86df0dc21ab434982f9035502c6035837b070e0e2c3df81ab05da26f2035c0550682056406c839b078a25240ad8157061e18ec3b182370fe2044c058802f006e09840de806b08bd055e0ac834107360f140ad82ed12920d1c1a8800103b201541cd80d900021a7c3038157039e193433f880510121a840d285010c661b240d1860f013608c43ee41a580aa129c3ac415b80aa036443787f1041a088c2f484c082af015406e849701fe04042f4802f0349024602a831901ba1acc42988b5012104c602a805d094e04c408140af80aa037424b895880cb13ac201405580aa0a9c032409d83ce0774258406580ca02740578054828b1db41d74065855a015602a813b054a0514032829901e501960a68055828a015414e806481771d442ce849510be25e42e3878509be13742d1874a80cb0154153806501e5015604e805500ca02ba02ac09d00aa019434f80bb034d047638886f30d8d03861ce866b079a2524378836506d20b7416c88710fea189419d4065855a019404e815681431d543824065855a028415582a5028a019205dc0bb0f75028604e815b01c21c7c00082ab0141038604e82ad05560a943dd40578b6624d2019c1bb006606e200fc11d00ae007c20f4091812203820cac76112f9056e0ea819481cb176c26b40e381c614aa050c299054a056c072890d0141056e1cd804d10de0bfc0ad41b183c2160436f81b10f7901c6297853308da06dc47f829100e108f625b8136806700cc2d84235917a046a116c27f046e059a113c36d017a1d7c1cd8948844b1d744d140eb817a206a01dc0eb007608a20cec37106bd017e0f787eb0339011602f804480eb01d4022422188320112088c1110089005e00b804480830104022421d8fb60112053c0a7008902ee05d804484371864022421989a2011210bc5b900890316062804480df01bc0224213928a0112104c7b500890816261804483ff1e04022400380060112047c08f008907f6256804483f715cc02241f98ade01120fac783008907ce321804483d30f7c02241e78aa201120f1c3d300890786213804483bb151c022408d811a0112045c08b0089076e21480448127024c02241d387ae01120e7c4770089073623a80448393152c02241c78aaa01120dfc88b008906c62c085290e2502be0ed80ae835f22cc1f084c8815f0a5415080ae835b01142b088c50f6902be02a80af121a091c106825b086218d445c41a584b609f202ac055053206944d0805483571eac1aa41a78d3e23920d2c29500a905262b485c6828701142b08551094a1c3c35f86f4826707bc0a140b7812a259a02ac055016e0a940a280010d3e075413b40b78542015204fc5bf033500ee0f781f100761de4123886a80ab02dc02a809f001d00ee473877903e607c4123888904fa19cc22982390f3e00ec33c40b780aa027c050c04501421f540f9846f10de089c473826d016d02861cd87f9014202c413f824711ce07c405bc8810751028602282390f3e08dc12c892504ae002c321886f11ce177c1178911056d027e15680548077002c2f9813305d6089401d405580aa03ca031c761112501564e180631386218c31a88b90ef2027c13f82570fd6078402a409b808a10a436e8612810f011428083d50c66250449e40638e0e0784188404580c6026c14980630136021c14c8044810f018c146809a808b021c02e81490936011204dc0870292126c05081a501361f64056c7cb016d02863ef80a1015a06960438149093610da050c09d0141068e354869a8143018c47782ab073602820a0c31f028106862c6800c829305240cfc1cd03a600020a4c1490fbe067a040c0190101) (ReplayFast.packedGroup 6 0x400b858b011605640d080bd0d4600bc0e7864d0a02181433f8807100a2024456890902a21a8401f80390082029c2b081e7013a08743be80c308b5024614680048117000400b800506820d4c1a2834f0046068405e81cf0c9a00bc28086050cfe201c402880910fe0544350803f0072029c03dc17d0aea01d404e8208805f04c404881e1014603d200bc017000a0a6c0174065821205fc0df8097028d00be032810900f6005c00280bd01b6035c0f5802f050e09e203dc017000a0a6c0b98005002e0194045829b0e9e036c0998001035203ec036821300f602d420a88fe811701940028017053602f2032c01700a30a7c002401780a2005c00282890546042404580ce80a301440ef801680a3005c00280ef00a2036c3a78133000a040c0368213008e017403b807b125e06dc03288fe81af00a403680d702850146002801700a203be14481330226022e1118073808e050a028c1c5002f0014039800d0266042400b8073001a01440994085908a24fa039c00103b2000400281330406018c3a780db00da084c023807700f617d40db88ff072e09c2031c0bd00ab086c002401791ca1dac1468192801b080c04b814301fa035c0364005801a001401a81e5002d013605480fa804f01540664017800a00d400b806302561d840268027015202140ca820712d601cc05a83bc80e702a41038053025606543b0804d010a25ac07780350d1201cc31a836f111a270c35283070be21b42031c00d052e005e00280170256018a00bc00d002e036401380a9011602b4154805581b203f400e877903de0dbc076400980aa00220c0c0550301064e02a8192827b015409e40c780aa031a00ac055002903c602a80f080ff015403f40cb80aa032a03ec05500f901a602a80688447015436d421180aa17a201ac0550069062602a818884170154132420780aa08fa0e1c055038507de02a81f6840701543e341f380aa272a0f5c05507ed078602a89b083bb01543e541d580aa27220dfc055133d06e602a86b68367015447d418d80aa06320d8c05512c506be02a8882835701544d441a780aa18da067c055019d060e02a826282ff01541f3417180aa09820afc0550f9d057602a895882b701543d3404980aa012206bc05501ad035602a80d481b7015406d40d380aa034a0aac0550f5d028e02a80a2828f015444f40a980aa02a2023c055008d016e02a805a80bb015402e414380aa232209fc055110d04ce02a849682630154253412b80aa12aa08ec0550951042602a849881ef015407b410580aa1e52081c055115d040602a88a481ff015443640fd80aa22d207dc05501fd03d602a867c810b015404240ed80aa214a06ec05501b9036602a80d8819b015426040b780aa189a059c055019902c602a80f48133015404c409780aa025a056c05501f501b602a8100809f015407e402980aa040a013c055001a00140eb8034803b015445a82390c29005e02a8005016200d2002c055001a001401381c90e32013c324821109f6005c1c081e5135215ec32d85b50fc61f843f288ad116606bc350812b003a20541c286ad0aae1be42bd84fb06920ecc014404f801a0a5c00bc055000a01b40548027001a036407d81e502be070c44f804f0ef208e40b0836f002d01b600681df004d013602a820a804f0154002800d004e01b4026406f80aa02a40c88163016d01b60068297004f015401380a9000a003406c80910116021407d81cf0c9a181433f8807100a202445688b30d4202b40d783b900de015432681cf0c0a19fc40281af10121a840a888b3007a23dc15488a5116a140401f808700da11e405c8581037d02b602a860501520014006837b076a0dfc1be83b702be02cc2808561030615d404e406f85de0bcc0a1402780aa00340138005052e01362558516804f0154006834d009a071c002802703ae055423884ab092e1814326867f100e2014405887f115a22cc0d781b10aa6104c24f85610476254c21787c30406081c45280890411009e0068005004e015406c84ab04c203fc02985e912ee00b436c402780aa00341be837f069a01340e380050c0a04240568155092e193433f8807100a20243c7887f115a24240a886a11002154c209849f0df21bdc30185610166254c21786910d821c2c31c840b0f86009c0e9806e815b00341a6804d015a0aa4057404d834a00160cf8004805318cc0d1811c803b195446f400580aa003400284ab009a02a411f80b1102600a200bc055015221cc242400780aa02a41d481910336156c0bb4005801a0a5c02a800d0e3e0134058801d0212181405483830116162c326867f100e201440488ad116606bc0a886a10e261c5436e86df0dc21ab430f8005017209bc252811101da060c0f5841309de032c2a085c5000e042c4e5853911a1001602a80a909ee23dc00b8004803b0154253805b003a1132058c1cb0019022e02a80a9022501360e2800d809a0da4006808b01e61d8c099805501b20572006c04d001a022c05880f386d225fc0ad839a8117067c006404d800207640064045808a26f201cc4c909e604fc27a400d820a0da401c804d02b6051c006403981e6015408280a906d20004098814d0116044c08485010c0a162c326867f100a202445986a10072079c0ee8171035e1c4c05c826f0dc2121c319417180aa04141b481310152)))) (q (q (ReplayFast.packedGroup 6 0x1b407d805100a602d41088977005a05ec2fd403b8082001414d803b000a0aa4020403181b21d3c0998183022605c41088031005a08040a081e88083001400180410086011c1438226808f05cc000800500061d54021812b008e0db42b4893312ea171c16b832305660b0c16289650c2d011e021812b008200140008003008a011c028828701b1014607d806d016a084a023c12b0eaa011c28185970351011e09585630bf614342e54045817a010e020829f000901060018769000a000c24780030082067c054836b0eaa25d42b4821f12650106002800302b2123a007c12b0c610026081806d01a6050a002c0050006003c004881b0512000c3b4800f800a0a34002803d000a0a5c0078009000a000c1b587bb02b602840fe805d008202a405680b302aa07c404a83a90dfa09140b181b880830024001836b03b20282007c005001e00f614b8000801f00141468005052e002406d80030f76003c05480ad01fa058437e81b8801f07640354009800a0024144800f0077000c3b4400f80120a5c0024009800a05640d0800d033e04ca002c003000a002400780eb00b200ec06c8779007a03fc06680410416018447a815280830024001800503be03aa01fc77901b2239c15b8163098d00f6002800300120794075402f83aa012c0a180ca801f002400180dd0cda00ec40d80590ef208d2004c003001200ec151800e804f057406780d5042100260018009015200bc013803b833e0012017c0a90c5a18f42ea886301ba039c218823901fa07da004c00903be0012004c003000a067c0074005800600140958224800b002400182a3000900260018769000600241b881ef01da03f402f4009815e000c0028009005e02a42b483750336072c010402f8006001405781c50011008608580ca803b07140eb801782d20844080400981b21de400e803a800b1d54002818b113616aa002c755079a25d417f818e8007001400482890005002e2fe877680070014004829b005e002401e800b00060c7400b81010096077c0a14017833e00ba001c017005e15ec0e48021017e0014004834b09f616d43f187e110fe22b445986f70df2104c32988190d1e180c43c88a90992049403a8002801700f407f8009000a0dec0d8838306fe070c02a806d007e0c74025889d045e050c4738863003206240058921025a01e435d89170d0a1b4201fc017005e15ec0e48021017e0014004834b09f616d43f187e1115a158426a84c9024206d201ec02f03ca002201cc0d9122e09f403082e511f100be00480050536002402a812b005200bc07f806d038a0362017c00900aa04ac0eb8029819e025c0a180fd01aa01b2010c0210012015408e85d680430024002829b0012006c0e2802e803703640614009800a0024143803d0052000400d894d002e00f42bd81c9000200840e685b50fca1a843f389190fc622b443f87e1001200143058039014e0bdc01f807b0ac1006e01e8001017a04740ec801a807b0014014803d008e005a01ec0290d3e04ac0048001002e0014020813b007a15040e385c70b96136c0bc84d3098a02dc03f403d8002002400280290082010c00b80bf007a04ac17e85010c16021c40b868f008a1bdc4188829105e2464350803f00c600e405381ad01b2022407d4045817e1b7436f8513085e250a020c69f000202f4017813b0736187201ec0290d3e0d044a480bd073500a6028800880370784059815503ba028c01440098002005c02081c90af6073401085b50fc61f9c3f0887f115a243c4598045017a006c004808d027600140e486f70dba1be41ff80170cb607342bd84130d22022c3478093085e02e401e845c811b002400b80410af607340e48001004216d43f3890f008a02f400d87e111661f8c43f800506820d3c38287630116093c046868d0c020442046c0170cb600142bd81c9039a16d43f087e310fe1f9c48788b3069e022c125809b070a1f9435081a30e1a242c37983890d8617f4415408b802e196c0e6857b0392088410b81d303c602e40ff803d871203240624009802e01042bd81cd0392000401085b50fce243c02280bd003624643f188ad10fe1f943f0800501b2022c1ff86f70df21b740ec82770ec6104c347861f085e0234044808f001200f431c8608811b1a8400b808d0bfa00fc01c8208811b180c0fa800302461362045c39b01b20d041a987050012025c0a180fd0ff21a14036401b823a0174081806d018203640aa865b0036207422e4045802e01042bd81c9000200840e685b50fce202c002864d051a19fc0228605011607640c9408b833e0102022c0410002076400b80410af607240008021039a16d43f3880b000a193433f87e3115a022c37c85d9093e017414687e1116609dc3b583190a8a135c47385eb008a24fa045c017008215ec0e48001004207342da87e710160014326867f051a1f8445987e310fe0d041a98249049a09dc04d82210ed6039418c85eb078a01161bd890a8083005c0028041008a011e095869f0d120814267404581220106045800101b2047c1cd80c3008204ac34f87c100da1e1c437804701fa05b423440418a02005c00281cf0c9a181433f8807100a20243cd887f115a0544350803f00720104053804500f615840f3809d094a1e4c3be85750d6a023411981ed04a101ee1a2807a818704c402e806c8117) (q (ReplayFast.packedGroup 6 0x3c00385a901b6076400b40078006003c011801d13720a34003401780060e7c0dd816102c603f443780ad030a0f12003c003000a0294004800f00760074003873b0392073400f880f0e3a16d42bb839f01520da41e2886f05fe058c00b401f80060014004800f007600744dc80230ca2001c39d81cd073e0a3433f80a906d218141e2805d10de0c2c056816302aa065c0c8810703f2148408c801e8047000c0078009073e036400e801504ea1c5c08d8085061600fa00ec1d90009006e001815b015202b40aa81f100de1a1c34189c30232045c11485f700ad005e0cb81f9027d005600180d9075a06ec0b0816300bd003e0f280048013067c002400780061a02002c003000e04ac3a880050c961a22003c007001200f2003c0470006001c2ce8009075a03640de81bb000a00c438d81470365001e0048001052e002400082a3000d003607f80550001001e0048001001a0aa4003400d80120714000400980060014004859d001a148c011865102660054022400d852e002400682a30006167406c83ad0376058c0b0801d037a001432580a9009a02b408d805f005a019c17285b10022223404f8720801b0a8c00180090b3a0eb406c81bd0376001432580310e36245c08d823705ca00dc11e81748013000c002864b0382072c29180090ca2166409985930b8e1e1426f84dd0432045443a400980060e7402083cd06d21bc41ac82d905ba1eda002c009001e04ac00b80050536003200bc0030c8d003e00b800d800600243a680350b3a013c095800f10ce010c18a858f00361a243b6865d001a178c1d283ab0626049a027c0470012001401a8297000616743a683ad01b206ec01980fd074e05bc4348144806b000c004874d000a00d409586470d120a243354043863a01a201ac0050546001400481cb00690076001859d075a036400e81bb02c2077200ec003026203442ce804f037a010c0a1813501d10026001800500121d44154800300121d4400282970039014e04c81b2803b000c004875100a6167400283ad01b2011c0dd801d0152058407e80cc80a7000c0048751000a0a5c00180090ea2001415480030012014c3a8405f800603641d680fd019a050c054820d0ff209f433782428013000c004805f0256218202fc0050552000c004805f0256226202fc005052e017a030c02900c203d4058810b0335018600181c3012e050c106827d023619bc12182150dd204a202fc0050546002402c805f0006009c03183a300da03d405881f100c201ac116822a80db000c1d180ad042208340b5889c80d7000c041405f800a002402c82a3004e017c031c00301fa03dc04180aa80c303d40f888e704d606741d4405f800a002402c82a300060e8c01980f503e208bc11488e7064100ce07880ac801300140198009002e0a3c00dc0030b3a04ac2e383ad01b219ac0dd80fb00da0a142998077030e084c19e862b0dd9005e15480048013000c019859d002e04ac43385c90b8e040c25f801b00c2017c0fd80730011017e00184bf0206219c25b853302f2063407f805f00d90186001859d075a036401481bb0a6607ea00dc12b0206030c02e801b01a6017e0408154802f00141518016808f0a8c00240178066001439e815b034a11c4302867f10121a8414b80030b3a1cf41d680d9002e06ec17d85010d921a9c39088a70cde0cf429e86ec806700140198047051e000c02f4047800a0aa4019c06100c604ac019804680c7001414b80618006014c02fc12b10f5014e00282a300a501560e8837680a7001402981cb000f02a407f81c30042032c06a81f1000e06641ed4053838a0012023c003041d00ce1448005800600142918033008e0a1c00182830d9e1b5a023c033000a053414f813a8067000c00285230fae0c6409d87ff079900160018523000a1674011803300760114149812a808b000c1cf859d0a460f940a485c90ac6138426f81388083000c21c403b800610f2019c0030a4600142ce80150256008c1498003073e16742918001079a21bc17f8705065e0cc43c6813e8047000c1cf895101b225240de82bf05b610ca00ac003073e1674291800107ca172425f800d03f612e427084df0cbe1652006c0030a6614c401988a6800b02f400180050a4605640d08277073a112c4a440058006148c2cc81330b8e172400685690ab2158c2708015027a001442f401580060e7c06d87cd0f5100160018523001a04cc2cc85c90b8e158c26e810505260012006c0030266148c2cc85c70b92001425f8001001a05e425b84dd03f6041414980bd017500360018523026616642e485c70002031c35e850301b601c2002c003097e000400a800d02f2055c21e4003800a000c0208023008a1cd4395803a808b010409d8041008a0a4c01140458006014c393813a8047010400180230e6a1cac09580f90e05008e02080030e460c6401183cd02761c9c06f836a8083015402082870089010602a80030e621cb43928723008e017c020839b06da25d202fc0030e5a1cc405e405580061cc439687250e4602f441f404580061cb43928768800b000c39b80030e5e1ccc09d4003800a000a01dc12b051e1c0a001c03b00061d6c022810c80a71d6c029891f06ce25ca029c75b029625d2028c0a90199001600280031081011e08e89a280871af42dd816503750106095812f01b2) (ReplayFast.packedGroup 4 0x5c3358011004a006c2a081c9001e1d1c02c83a300c20dcc1b088e710e2069c0a7862503e61a6429c8176802b001401285770afa0052008c00100360a24000801b0536001c00b802501fe0c7400c889d00960044473884a8033001c18e8003000e0eb433580d9122e03fc08087f9045e006446d401b8002005c004801f004a0a3c00380a9003e03fc01181990035009600081df0009008e00380ff0301007e00380030cd60eb406c8917047208dc0a38051003a21740d7400b8c02002a00bc0010546002400b401d8006001c1d680d9019a06bc02981bc802f000400b82a9052e001c001805b075a0364019400f800e003c05b81470416223c182816706e6240a007c007021e003a00bc001052e001400082a303fa0aa401340138112050c01282088023001c010804b0285003e0038003021616cc0aa88a080030004003c003001e004c0038753021219a2003c007053e000c0028009002616a4007839f01b606f4003807d003a02a40798369015a1d241e2802d00ce0b6c008813703f2066a009c003003a003c004839f00261d4c4bf8007050e0382009c007053e0014003801d002607f414980168027003c1b480a9001201340b8815f02aa004c04a4017800600241d680a90012001c06c80ad03ba012411c81610071001e00280030012))) (q (ReplayFast.packedGroup 3 0x9400d866b000a0d041a5874700b200641d1892d0df60182002c003000a00040038025002e19ac00f801109f61d1400a81cd001e16d43f286a10fce243c3f188ad0036004c26a83ed00320084005832502ce00340174021800200140088745039a076c3088456803f000c00383ad02021fe40a140198002001c00180170cd603fc008802500361d1c02c88d3074601841b983610c7e239c1828021029e223c1748674801700140018001095e13ec3a286f90dee1a443728825104e0abc00582ef0055004e0028001000e004427d8745002a073400785b50fc621fc009819f0201004e0128012801f001400080070006) (q (ReplayFast.packedGroup 2 0x400a4005800e00140324017800a038a00ac007000a06aa001c003000a19da009c003000a16a2008c0030759003e003814680030a5c000400d85460002005c28900010016000801b0512005c002811d004a003401440058002002c002400d8002002e14d801a800b000400d82890002001c00180170022) (ReplayFast.packedGroup 0 0x48001000600940068004800700440018013003a005c00740018016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700048 : (runProg 6 (evenMask 217) (s700048,get4 s700048 0) p700048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2314 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.filledC 7 (by decide))
  have Z3894 := (m.forcedC 8 0 (by decide))
  have Z3895 := (m.forcedC 8 1 (by decide))
  have Z3896 := (m.filledC 11 (by decide))
  have Z3897 := (m.filledC 13 (by decide))
  have Z3898 := (m.filledC 14 (by decide))
  have Z3899 := (m.forcedC 16 0 (by decide))
  have Z3900 := (m.forcedC 16 1 (by decide))
  have Z3901 := (m.filledC 19 (by decide))
  have Z3902 := (m.filledC 21 (by decide))
  have Z3903 := (m.filledC 22 (by decide))
  have Z3904 := (m.filledC 31 (by decide))
  have Z3905 := (m.forcedC 32 0 (by decide))
  have Z3906 := (m.forcedC 32 1 (by decide))
  have Z3907 := (m.filledC 35 (by decide))
  have Z3908 := (m.filledC 37 (by decide))
  have Z3909 := (m.filledC 38 (by decide))
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h16 h24 h80 h116 h118
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700048 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3801,(R u1 Z8 1),(R u1 Z8 1)⟩,Z943,(R Z1813 u97 97),Z2642⟩,⟨(R u65 Z233 65),(R Z1197 u88 88),Z2042,(R u118 Z2868 118)⟩,⟨(R (R Z404 u80 80) u88 88),Z1426,Z2243,(R u118 Z3202 118)⟩,⟨Z702,Z1562,Z2396,Z3331⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u24 Z1006 24),(R Z1869 u116 116),(R u113 Z2720 113)⟩,⟨Z283,(R u24 Z1215 24),Z2071,(R Z2994 u121 121)⟩,⟨Z512,Z1443,Z2272,Z3262⟩,⟨Z750,Z1593,Z2424,Z3553⟩⟩,⟨⟨⟨Z156,Z3896,Z156,Z156⟩,Z1082,Z1946,(R u118 Z2780 118)⟩,⟨Z300,(R u89 Z1316 89),(R u105 Z2145 105),Z3068⟩,⟨Z589,Z1500,Z2329,Z3281⟩,⟨(R u16 Z778 16),Z1639,Z2478,Z3680⟩⟩,⟨⟨Z188,(R u118 Z1141 118),Z2020,Z2817⟩,⟨Z341,(R u89 Z1379 89),(R u105 Z2200 105),Z3109⟩,⟨Z646,Z1536,Z2366,Z3306⟩,⟨(R u16 Z794 16),Z1753,(R u118 (R u113 Z2554 113) 118),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z960 u17 17),Z1822,Z2647⟩,⟨Z247,(R u24 Z1203 24),Z2047,(R (R Z2891 u88 88) u116 116)⟩,⟨(R Z483 u9 9),Z1430,Z2258,Z3224⟩,⟨Z707,Z1571,Z2401,Z3412⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1038 u88 88) u116 116),Z1874,(R u118 Z2763 118)⟩,⟨Z287,(R u24 Z1219 24),Z2075,Z3004⟩,⟨Z543,(R u25 Z1465 25),(R u41 Z2295 41),Z3267⟩,⟨Z765,Z1597,Z2428,Z3561⟩⟩,⟨⟨⟨Z174,Z3902,Z174,Z174⟩,(R u24 Z1097 24),(R u118 Z1964 118),(R u118 Z2786 118)⟩,⟨Z319,(R u89 Z1320 89),(R u105 Z2149 105),Z3077⟩,⟨Z599,Z1513,Z2339,Z3294⟩,⟨(R u16 Z782 16),(R Z1655 u80 80),(R Z2486 u80 80),Z3688⟩⟩,⟨⟨Z192,Z1174,Z2025,Z2821⟩,⟨Z346,(R u89 Z1383 89),(R u105 Z2210 105),Z3135⟩,⟨Z653,Z1540,Z2371,Z3310⟩,⟨Z883,(R Z1763 u97 97),Z2575,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3832,(R u65 Z63 65),(R u65 Z63 65)⟩,Z971,Z1844,(R u49 Z2692 49)⟩,⟨Z265,(R u24 Z1207 24),Z2062,Z2959⟩,⟨Z499,Z1434,Z2262,Z3234⟩,⟨(R Z718 u80 80),Z1582,Z2412,Z3467⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1042,(R Z1918 u97 97),(R u118 Z2771 118)⟩,⟨Z291,(R u89 Z1272 89),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),Z3030⟩,⟨Z547,(R u89 Z1480 89),(R u105 Z2308 105),Z3271⟩,⟨Z769,Z1605,Z2434,Z3651⟩⟩,⟨⟨⟨Z179,Z3908,Z179,Z179⟩,(R Z1120 u54 54),Z1972,Z2797⟩,⟨Z330,(R u89 Z1324 89),(R u105 Z2153 105),(R Z3100 u116 116)⟩,⟨(R Z612 u80 80),Z1519,Z2346,Z3298⟩,⟨(R u16 Z786 16),Z1712,(R u113 Z2507 113),Z3706⟩⟩,⟨⟨(R u1 Z211 1),Z1189,Z2030,Z2829⟩,⟨Z353,Z1404,Z2231,Z3158⟩,⟨Z660,Z1544,Z2379,Z3320⟩,⟨Z921,Z1772,(R u113 Z2612 113),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z983 u81 81),(R Z1865 u116 116),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z276,(R u24 Z1211 24),Z2066,Z2986⟩,⟨Z503,Z1438,Z2267,Z3258⟩,⟨Z722,Z1586,Z2416,Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1071,Z1924,(R u118 Z2775 118)⟩,⟨Z295,Z1288,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121),(R Z3048 u121 121)⟩,⟨(R Z564 u73 73),(R u89 Z1490 89),(R u105 Z2315 105),Z3275⟩,⟨(R Z773 u80 80),(R u24 (R u16 Z1620 16) 24),Z2466,Z3656⟩⟩,⟨⟨⟨Z184,Z3914,Z184,Z184⟩,(R u118 Z1130 118),Z1999,Z2804⟩,⟨Z334,(R u89 Z1369 89),Z2195,(R Z3104 u116 116)⟩,⟨(R Z616 u80 80),Z1529,Z2358,Z3302⟩,⟨(R u16 Z790 16),Z1726,(R u49 Z2524 49),Z3733⟩⟩,⟨⟨(R u65 Z226 65),Z1193,Z2035,Z2834⟩,⟨Z392,Z1410,Z2239,(R Z3184 u54 54)⟩,⟨Z671,Z1551,Z2387,Z3325⟩,⟨(R Z933 u81 81),Z1797,(R u113 Z2617 113),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3823,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,Z945,(R Z1815 u97 97),Z2643⟩,⟨(R u65 Z237 65),(R Z1198 u88 88),Z2043,(R u118 Z2869 118)⟩,⟨(R (R Z405 u80 80) u88 88),Z1427,Z2254,(R u118 Z3204 118)⟩,⟨Z703,Z1563,Z2397,Z3335⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,Z1023,(R Z1870 u116 116),(R u113 Z2724 113)⟩,⟨Z284,(R u24 Z1216 24),Z2072,(R Z2996 u121 121)⟩,⟨Z520,Z1444,Z2273,Z3264⟩,⟨Z761,Z1594,Z2425,Z3557⟩⟩,⟨⟨⟨Z161,Z3897,Z161,Z161⟩,(R Z1093 u81 81),(R Z1948 u54 54),(R u118 Z2781 118)⟩,⟨Z315,(R u89 Z1317 89),(R u105 Z2146 105),Z3073⟩,⟨Z593,Z1504,Z2331,Z3282⟩,⟨(R u16 Z779 16),Z1645,(R Z2483 u80 80),Z3682⟩⟩,⟨⟨Z189,(R Z1142 u88 88),Z2021,Z2818⟩,⟨Z342,(R u89 Z1380 89),(R u105 Z2207 105),Z3113⟩,⟨Z647,Z1537,Z2367,Z3307⟩,⟨(R u16 Z795 16),Z1754,(R u118 (R u113 Z2555 113) 118),Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3829,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,Z967,Z1839,Z2648⟩,⟨Z256,(R u24 Z1204 24),Z2049,Z2946⟩,⟨Z496,Z1431,Z2259,Z3227⟩,⟨Z714,Z1572,Z2402,Z3427⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1039 u116 116),Z1875,(R u118 Z2764 118)⟩,⟨Z288,(R u24 Z1220 24),Z2076,Z3005⟩,⟨Z544,(R u89 Z1474 89),Z2300,Z3268⟩,⟨Z766,Z1598,Z2429,Z3601⟩⟩,⟨⟨⟨Z175,Z3903,Z175,Z175⟩,Z1103,(R u118 Z1966 118),Z2787⟩,⟨Z320,(R u89 Z1321 89),(R u105 Z2150 105),Z3078⟩,⟨Z600,Z1515,Z2343,Z3295⟩,⟨(R u16 Z783 16),(R (R Z1656 u80 80) u88 88),(R Z2487 u80 80),Z3701⟩⟩,⟨⟨Z193,Z1186,Z2026,Z2822⟩,⟨Z347,Z1392,(R u105 Z2211 105),(R Z3152 u121 121)⟩,⟨Z654,Z1541,Z2373,Z3311⟩,⟨Z898,Z1765,(R u49 Z2577 49),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,Z972,Z1848,(R Z2705 u54 54)⟩,⟨Z266,(R u24 Z1208 24),Z2063,Z2963⟩,⟨Z500,Z1435,Z2264,Z3235⟩,⟨(R Z719 u80 80),Z1583,Z2413,Z3496⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1050,(R Z1920 u97 97),(R u118 Z2772 118)⟩,⟨Z292,(R u89 Z1273 89),(R u105 Z2101 105),Z3031⟩,⟨Z555,(R u89 Z1484 89),(R u105 Z2309 105),Z3272⟩,⟨Z770,Z1606,Z2435,Z3652⟩⟩,⟨⟨⟨Z180,Z3909,Z180,Z180⟩,Z1126,Z1977,Z2801⟩,⟨Z331,Z1340,Z2169,Z3101⟩,⟨(R Z613 u80 80),Z1520,Z2348,Z3299⟩,⟨(R u16 Z787 16),Z1723,(R u113 Z2511 113),Z3708⟩⟩,⟨⟨(R u1 Z213 1),Z1190,Z2031,Z2831⟩,⟨Z380,Z1407,Z2232,Z3165⟩,⟨(R Z666 u73 73),Z1545,Z2380,Z3321⟩,⟨Z922,Z1782,(R u113 Z2613 113),Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z986 u81 81),Z1866,(R u118 (R u113 Z2714 113) 118)⟩,⟨Z277,(R u24 Z1212 24),Z2067,Z2988⟩,⟨Z504,Z1439,Z2268,Z3259⟩,⟨(R Z723 u80 80),Z1587,Z2417,Z3528⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,Z1072,Z1929,(R u118 Z2776 118)⟩,⟨Z297,(R u25 Z1289 25),Z2117,(R Z3051 u121 121)⟩,⟨Z565,(R u89 Z1491 89),(R u105 Z2320 105),Z3276⟩,⟨(R Z774 u80 80),(R u24 (R u16 Z1623 16) 24),Z2467,Z3671⟩⟩,⟨⟨⟨Z185,Z3915,Z185,Z185⟩,(R u118 Z1131 118),Z2001,Z2807⟩,⟨Z335,(R u89 Z1370 89),(R u105 Z2197 105),Z3105⟩,⟨(R Z617 u80 80),Z1530,Z2359,Z3303⟩,⟨(R u16 Z791 16),Z1728,(R u49 Z2525 49),Z3735⟩⟩,⟨⟨(R u65 Z227 65),Z1194,Z2036,Z2839⟩,⟨(R (R Z400 u80 80) u88 88),Z1413,Z2240,(R u118 Z3192 118)⟩,⟨Z679,Z1553,Z2390,Z3326⟩,⟨(R Z934 u81 81),Z1798,(R Z2626 u116 116),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,Z954,(R Z1817 u97 97),Z2645⟩,⟨(R u65 Z238 65),(R Z1199 u88 88),Z2044,Z2874⟩,⟨Z459,Z1428,Z2255,Z3207⟩,⟨Z705,Z1568,Z2398,Z3339⟩⟩,⟨⟨⟨Z88,Z3869,Z88,Z88⟩,Z1029,Z1871,(R u113 Z2725 113)⟩,⟨Z285,(R u24 Z1217 24),Z2073,(R Z2997 u121 121)⟩,⟨Z532,Z1447,Z2276,Z3265⟩,⟨Z762,Z1595,Z2426,Z3559⟩⟩,⟨⟨⟨Z172,Z3898,Z172,Z172⟩,(R Z1094 u81 81),(R Z1950 u54 54),(R u118 Z2784 118)⟩,⟨Z316,(R u89 Z1318 89),(R u105 Z2147 105),Z3074⟩,⟨Z594,Z1509,Z2332,Z3283⟩,⟨(R u16 Z780 16),(R (R Z1653 u80 80) u88 88),(R Z2484 u80 80),Z3684⟩⟩,⟨⟨Z190,Z1148,Z2022,Z2819⟩,⟨Z343,(R u89 Z1381 89),(R u105 Z2208 105),(R Z3131 u57 57)⟩,⟨Z648,Z1538,Z2368,Z3308⟩,⟨(R u16 Z796 16),(R Z1761 u97 97),(R u113 Z2557 113),Z3760⟩⟩⟩,⟨⟨⟨⟨Z35,Z3830,Z35,Z35⟩,Z968,Z1841,Z2652⟩,⟨Z257,(R u24 Z1205 24),Z2050,Z2957⟩,⟨Z497,Z1432,Z2260,Z3232⟩,⟨Z716,Z1573,Z2410,Z3439⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1040 u88 88) u116 116),Z1901,(R u118 Z2769 118)⟩,⟨Z289,(R u24 Z1221 24),Z2077,Z3006⟩,⟨Z545,(R u89 Z1478 89),(R u105 Z2303 105),Z3269⟩,⟨Z767,Z1599,Z2432,Z3613⟩⟩,⟨⟨⟨Z177,Z3904,Z177,Z177⟩,(R u24 Z1109 24),(R u118 Z1969 118),Z2795⟩,⟨Z328,(R u89 Z1322 89),(R u105 Z2151 105),Z3082⟩,⟨Z601,Z1516,Z2344,Z3296⟩,⟨(R u16 Z784 16),(R (R Z1657 u80 80) u88 88),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),Z3703⟩⟩,⟨⟨Z194,Z1187,Z2027,Z2823⟩,⟨Z349,Z1394,(R u105 Z2212 105),(R Z3156 u121 121)⟩,⟨Z658,Z1542,Z2374,Z3312⟩,⟨(R Z907 u17 17),Z1770,(R u49 Z2578 49),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,Z980,Z1853,(R u118 (R u113 Z2708 113) 118)⟩,⟨Z267,(R u24 Z1209 24),Z2064,Z2983⟩,⟨Z501,Z1436,Z2265,Z3236⟩,⟨(R Z720 u80 80),Z1584,Z2414,Z3506⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1067 u17 17),(R Z1922 u97 97),(R u118 Z2773 118)⟩,⟨Z293,(R u89 Z1277 89),(R u105 Z2102 105),Z3032⟩,⟨Z556,(R u89 Z1485 89),(R u105 Z2313 105),Z3273⟩,⟨(R Z771 u80 80),(R u16 Z1609 16),Z2456,Z3653⟩⟩,⟨⟨⟨Z181,Z3910,Z181,Z181⟩,Z1127,Z1990,Z2802⟩,⟨Z332,Z1341,Z2170,(R Z3102 u116 116)⟩,⟨(R Z614 u80 80),Z1521,Z2349,Z3300⟩,⟨(R u16 Z788 16),Z1724,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z3716⟩⟩,⟨⟨(R u65 Z221 65),Z1191,Z2032,Z2832⟩,⟨Z383,Z1408,Z2233,(R Z3180 u54 54)⟩,⟨(R Z669 u73 73),Z1546,Z2381,Z3323⟩,⟨Z923,(R Z1789 u33 33),(R u113 Z2614 113),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z988 u81 81),(R Z1867 u116 116),(R u113 Z2718 113)⟩,⟨Z281,(R u24 Z1213 24),Z2069,Z2990⟩,⟨(R Z509 u73 73),Z1440,Z2269,Z3260⟩,⟨Z724,Z1588,Z2418,Z3536⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,Z1076,Z1931,(R u118 Z2778 118)⟩,⟨Z298,(R u25 Z1292 25),Z2143,Z3052⟩,⟨(R u16 Z571 16),(R u89 Z1492 89),(R u105 Z2321 105),Z3277⟩,⟨(R Z775 u80 80),Z1633,Z2469,Z3672⟩⟩,⟨⟨⟨Z186,Z3916,Z186,Z186⟩,(R u118 Z1139 118),Z2002,Z2815⟩,⟨Z336,(R u89 Z1371 89),(R u105 Z2198 105),Z3107⟩,⟨Z618,Z1534,Z2364,Z3304⟩,⟨(R u16 Z792 16),Z1729,(R Z2548 u54 54),Z3738⟩⟩,⟨⟨(R u65 Z231 65),(R Z1195 u88 88),Z2038,Z2840⟩,⟨(R Z402 u88 88),Z1414,Z2241,(R u118 Z3198 118)⟩,⟨Z688,Z1557,Z2391,Z3327⟩,⟨Z936,Z1800,Z2636,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R u65 Z20 65),(R u65 Z20 65)⟩,Z956,Z1818,Z2646⟩,⟨Z244,(R u24 Z1202 24),Z2045,(R u118 Z2880 118)⟩,⟨Z477,Z1429,Z2256,Z3211⟩,⟨Z706,Z1569,Z2399,Z3341⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3870,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1037 u88 88) u116 116),Z1873,(R u118 Z2762 118)⟩,⟨Z286,(R u24 Z1218 24),Z2074,Z2999⟩,⟨(R Z536 u9 9),(R u25 Z1460 25),(R u41 Z2293 41),Z3266⟩,⟨Z764,Z1596,Z2427,Z3560⟩⟩,⟨⟨⟨Z173,Z3901,Z173,Z173⟩,Z1095,(R u118 Z1953 118),(R u118 Z2785 118)⟩,⟨Z318,(R u89 Z1319 89),(R u105 Z2148 105),Z3075⟩,⟨Z595,Z1510,Z2337,Z3292⟩,⟨(R u16 Z781 16),(R Z1654 u88 88),(R Z2485 u80 80),Z3686⟩⟩,⟨⟨Z191,(R u24 Z1156 24),Z2024,Z2820⟩,⟨Z345,(R u89 Z1382 89),(R u105 Z2209 105),Z3133⟩,⟨Z652,Z1539,Z2370,Z3309⟩,⟨(R u16 Z797 16),(R Z1762 u97 97),(R u113 Z2558 113),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3831,(R u65 Z62 65),(R u65 Z62 65)⟩,Z969,Z1843,Z2681⟩,⟨Z263,(R u24 Z1206 24),Z2060,Z2958⟩,⟨Z498,Z1433,Z2261,Z3233⟩,⟨Z717,Z1581,Z2411,Z3452⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1041 u88 88) u116 116),Z1911,(R u118 Z2770 118)⟩,⟨Z290,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u41 Z2090 41),Z3009⟩,⟨Z546,(R u89 Z1479 89),(R u105 Z2307 105),Z3270⟩,⟨Z768,Z1602,Z2433,Z3644⟩⟩,⟨⟨⟨Z178,Z3907,Z178,Z178⟩,Z1112,(R u118 Z1970 118),Z2796⟩,⟨Z329,(R u89 Z1323 89),(R u105 Z2152 105),(R Z3099 u116 116)⟩,⟨Z611,Z1518,Z2345,Z3297⟩,⟨(R u16 Z785 16),(R (R Z1658 u80 80) u88 88),(R u113 Z2506 113),Z3704⟩⟩,⟨⟨(R u1 Z205 1),Z1188,Z2028,Z2828⟩,⟨Z352,Z1401,Z2223,(R Z3157 u121 121)⟩,⟨Z659,Z1543,Z2376,Z3313⟩,⟨Z920,Z1771,Z2600,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,Z981,Z1859,(R u118 (R u113 Z2712 113) 118)⟩,⟨Z275,(R u24 Z1210 24),Z2065,Z2985⟩,⟨Z502,Z1437,Z2266,Z3245⟩,⟨(R Z721 u80 80),Z1585,Z2415,Z3521⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1070,(R Z1923 u97 97),(R u118 Z2774 118)⟩,⟨Z294,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u105 Z2106 105),Z3034⟩,⟨(R Z562 u73 73),(R u89 Z1486 89),(R u105 Z2314 105),Z3274⟩,⟨(R Z772 u80 80),(R u16 Z1612 16),Z2463,Z3654⟩⟩,⟨⟨⟨Z183,Z3911,Z183,Z183⟩,(R u118 Z1128 118),Z1998,Z2803⟩,⟨Z333,(R u89 Z1368 89),(R u41 Z2183 41),(R Z3103 u116 116)⟩,⟨Z615,Z1528,Z2357,Z3301⟩,⟨(R u16 Z789 16),Z1725,Z2522,Z3719⟩⟩,⟨⟨(R u65 Z225 65),Z1192,Z2033,Z2833⟩,⟨Z386,Z1409,Z2237,(R Z3182 u54 54)⟩,⟨(R Z670 u73 73),Z1548,Z2382,Z3324⟩,⟨Z927,Z1796,(R u113 Z2616 113),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,Z989,(R Z1868 u116 116),(R u113 Z2719 113)⟩,⟨Z282,(R u24 Z1214 24),Z2070,(R Z2993 u121 121)⟩,⟨(R Z510 u73 73),Z1442,Z2270,Z3261⟩,⟨Z741,Z1589,Z2423,Z3543⟩⟩,⟨⟨⟨Z150,Z3893,Z150,Z150⟩,Z1078,(R Z1945 u54 54),(R u118 Z2779 118)⟩,⟨Z299,(R u89 Z1315 89),(R u105 Z2144 105),Z3056⟩,⟨Z573,Z1497,Z2326,Z3278⟩,⟨Z776,Z1636,Z2475,Z3675⟩⟩,⟨⟨Z187,(R u118 Z1140 118),Z2011,Z2816⟩,⟨Z340,(R u89 Z1378 89),(R u105 Z2199 105),Z3108⟩,⟨Z622,Z1535,Z2365,Z3305⟩,⟨(R u16 Z793 16),Z1752,(R u118 (R u113 Z2553 113) 118),Z3756⟩⟩,⟨⟨(R u65 Z232 65),(R Z1196 u88 88),Z2041,(R Z2861 u54 54)⟩,⟨(R (R Z403 u80 80) u88 88),Z1425,Z2242,(R u118 Z3199 118)⟩,⟨Z696,Z1560,Z2392,Z3328⟩,⟨Z942,Z1801,Z2639,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700048 ok700048)
