import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit344456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2563740 : Store4 := (node (node (node (node (node (lf 155659) (lf 3825639475) (lf 52232775721043) (lf 3162371)) (node (lf 14429659287) (lf 103366643826858) (lf 1810525) (lf 3547567)) (node (lf 1482925) (lf 5973352521) (lf 127558852821158) (lf 3359091)) (node (lf 12685025453) (lf 53331750412365) (lf 16175177961) (lf 126454307012636))) (node (node (lf 11342651529) (lf 9002857885867424759956) (lf 118761685827734) (lf 3490065)) (node (lf 10404224881745549475850) (lf 499757) (lf 123709890977949) (lf 3244369)) (node (lf 15503581351) (lf 58829979639883) (lf 132506789404873) (lf 3219847)) (node (lf 96218744414351) (lf 114912858284177) (lf 134156727894226) (lf 100067235512366))) (node (node (lf 43433863536651) (lf 100617260679318) (lf 123709622509781) (lf 3309863)) (node (lf 121506840682645) (lf 3825606689) (lf 1843297) (lf 3408225)) (node (lf 12416524425) (lf 7315497035) (lf 130307900137643) (lf 85771570872336)) (node (lf 3288670225) (lf 50033618214931) (lf 136355885252788) (lf 123159127523406))) (node (node (lf 7674638256168252850312) (lf 101717107875993) (lf 9150593986187843240136) (lf 3408183)) (node (lf 6509830173) (lf 56630687948871) (lf 194620672491619) (lf 3359083)) (node (lf 129205167055019) (lf 8707854109071898132620) (lf 13429734148749316948012) (lf 113259898847256)) (node (lf 32439284441139) (lf 6241853525) (lf 16711884985) (lf 133055537627226)))) (node (node (node (lf 1368201) (lf 7852204085) (lf 52232641470535) (lf 3260675)) (node (lf 1253401) (lf 102816283967642) (lf 6241869909) (lf 3293509)) (node (lf 56628540153895) (lf 14564270279) (lf 1908841) (lf 3506547)) (node (lf 15906349229) (lf 62128917192783) (lf 16174948529) (lf 1425454))) (node (node (lf 1812062219) (lf 11437260579666835947558) (lf 66526426882133) (lf 3277083)) (node (lf 14631010459) (lf 103916399599773) (lf 123709890863261) (lf 3359063)) (node (lf 3825541159) (lf 12175328519691929477130) (lf 1117024664621465800) (lf 3441021)) (node (lf 96768768688270) (lf 123709085556881) (lf 133605831098546) (lf 113261912113206))) (node (node (lf 113811198713999) (lf 3825655849) (lf 136904298930391) (lf 3326251)) (node (lf 6936696433977169445004) (lf 1441185969377509408) (lf 12986944728738600517712) (lf 3539297)) (node (lf 32438747504683) (lf 5436448781) (lf 1062978719843958954) (lf 113259361976336)) (node (lf 97318524526737) (lf 120410953392339) (lf 66528305946681) (lf 136353267253326))) (node (node (lf 3422773267) (lf 136901614182553) (lf 12765570287955625001034) (lf 3522871)) (node (lf 6509830161) (lf 13893181639) (lf 15705358563) (lf 3506539)) (node (lf 1417261) (lf 43435743043599) (lf 131957302051020) (lf 126454038577176)) (node (lf 63225878470707) (lf 14564368595) (lf 7852630077) (lf 131956428636256)))) (node (node (node (lf 1630351) (lf 12148170901) (lf 12617996333166656897046) (lf 3350935)) (node (lf 7969714099905612644488) (lf 4094124061) (lf 6510321741) (lf 3162443)) (node (lf 100617059377319) (lf 15638077641) (lf 66527500755017) (lf 3252619)) (node (lf 26941189349415) (lf 62128917192777) (lf 63228563054643) (lf 1753174))) (node (node (lf 5033385995) (lf 101717107957927) (lf 66526426882121) (lf 3178789)) (node (lf 85837127663781805736280076) (lf 516151) (lf 995415378645057692) (lf 3211609)) (node (lf 3825541129) (lf 129207314800843) (lf 1117024664621220008) (lf 3359103)) (node (lf 3288719405) (lf 132506252353681) (lf 66528306159669) (lf 136351656640566))) (node (node (lf 82209907429036952849055752) (lf 66524279136281) (lf 136903762043033) (lf 3457327)) (node (lf 8117414155484147122316) (lf 1679561) (lf 12986944727638820388896) (lf 3408231)) (node (lf 58827831894059) (lf 15906480331) (lf 1941613) (lf 128652524994576)) (node (lf 132503030849681) (lf 119861130461395) (lf 1693419988130136120) (lf 128657222615126))) (node (node (lf 116560313385109) (lf 33539064422427) (lf 121510733439179) (lf 3522875)) (node (lf 123705863938193) (lf 127008023109831) (lf 1612345848116297798) (lf 3285391)) (node (lf 4094042157) (lf 12322848423038629232654) (lf 1974385) (lf 136349643374616)) (node (lf 102816619602099) (lf 14832836821) (lf 208914994659388) (lf 131956831289446)))) (node (node (node (lf 891803995751956616) (lf 16443187381) (lf 119311441748119) (lf 3514795)) (node (lf 7969822190145161560200) (lf 4094124061) (lf 6241755165) (lf 3440975)) (node (lf 127005875314855) (lf 8560262142083443769480) (lf 13282160193960348811304) (lf 3449251)) (node (lf 11142112670088899674126) (lf 132505178595533) (lf 1666395090623021106) (lf 1917034))) (node (node (lf 112161729937549) (lf 101167352135846) (lf 66526963769417) (lf 3309861)) (node (lf 103914386186389) (lf 4228358193) (lf 6510338127) (lf 3490139)) (node (lf 15637749927) (lf 128657491869899) (lf 1630362445917470762) (lf 3473791)) (node (lf 3288719377) (lf 1728595) (lf 13724918087124272185396) (lf 126456320278586))) (node (node (lf 6493974569610265067656) (lf 8120639529) (lf 136904298930377) (lf 3162419)) (node (lf 2214830105) (lf 1630279) (lf 15101272273) (lf 3539303)) (node (lf 10994736881380184383498) (lf 14027432077) (lf 7315742797) (lf 85772107743256)) (node (lf 1080961229026328720) (lf 1744981) (lf 136905641238713) (lf 123159932829786))) (node (node (lf 47832447000599) (lf 11584834533905444192282) (lf 120960977617098) (lf 3440961)) (node (lf 434217) (lf 1646665) (lf 128108608643271) (lf 3457393)) (node (lf 11879686315) (lf 114363102478478) (lf 1657386792527921232) (lf 113260167282716)) (node (lf 102266796671155) (lf 14832803989) (lf 2040049) (lf 136355146301546))))) (node (node (node (node (lf 17314234378) (lf 7852171315) (lf 48934106587159) (lf 3187075)) (node (lf 118209782161559) (lf 103366643826842) (lf 53332555817045) (lf 3178821)) (node (lf 12081004712) (lf 7047094345) (lf 1044962122311188646) (lf 3391859)) (node (lf 11879686285) (lf 62127843434573) (lf 132507057856689) (lf 128653330300956))) (node (node (lf 13490135177) (lf 1499191) (lf 118211594469526) (lf 3277079)) (node (lf 10404368996933625331722) (lf 499741) (lf 121510733455517) (lf 3162451)) (node (lf 15503646887) (lf 50033081278475) (lf 132506789404841) (lf 3375485)) (node (lf 792729753094504590) (lf 132506252353743) (lf 134156727894194) (lf 102266258800686))) (node (node (lf 1216014781417381898) (lf 1515577) (lf 136903762043093) (lf 3162411)) (node (lf 121508719763613) (lf 1441185969646010416) (lf 53332555800609) (lf 3440993)) (node (lf 15637881001) (lf 5167996941) (lf 129207851638955) (lf 1179664)) (node (lf 7583703081) (lf 63227757748243) (lf 2039929) (lf 126457662455886))) (node (node (lf 7674638256168252833928) (lf 136901614297257) (lf 9150593986187708924056) (lf 3424567)) (node (lf 2214797329) (lf 1468220762757857351) (lf 194621209362531) (lf 3391851)) (node (lf 102266259734699) (lf 1695823) (lf 132507057873101) (lf 117657945423896)) (node (lf 63225610018867) (lf 7852466261) (lf 136904835801273) (lf 136354072559706)))) (node (node (node (lf 1630345) (lf 7852236853) (lf 52232641470487) (lf 3285391)) (node (lf 48930482233367) (lf 1548349) (lf 6241869853) (lf 3342661)) (node (lf 56628540203047) (lf 15638012103) (lf 66528037642343) (lf 3539315)) (node (lf 15906218125) (lf 53331750412305) (lf 1085497268139327664) (lf 1490998))) (node (node (lf 2885804043) (lf 11437260579666835947542) (lf 53332287348809) (lf 3293467)) (node (lf 14631256219) (lf 103916332548268) (lf 1008927827197329612) (lf 3424599)) (node (lf 7046766631) (lf 120410416455883) (lf 1117024664621465768) (lf 3473789)) (node (lf 96768768655502) (lf 132505178579089) (lf 2007157) (lf 123157516910646))) (node (node (lf 13892968591) (lf 3825655833) (lf 123709622509721) (lf 3359023)) (node (lf 8117288054694580748428) (lf 1441184869865881632) (lf 12986944728738600517664) (lf 3309923)) (node (lf 58827026571307) (lf 7315628109) (lf 129758144315562) (lf 119856431841296)) (node (lf 132503030849709) (lf 133605092925651) (lf 66527500640313) (lf 119861129461846))) (node (node (lf 5570256915) (lf 1116994424628740264) (lf 12765570287955625000986) (lf 3359035)) (node (lf 10625756950164750401552) (lf 127008023060679) (lf 16242229475) (lf 3539307)) (node (lf 3288703019) (lf 12322848423588720623686) (lf 131957302050988) (lf 128653061865496)) (node (lf 63225610002451) (lf 14832804051) (lf 7852499005) (lf 133055940280416)))) (node (node (node (lf 1368215) (lf 16443154611) (lf 12617996333166656798742) (lf 3416479)) (node (lf 7969822190145161576596) (lf 499771) (lf 53332555702301) (lf 3244363)) (node (lf 11745435815) (lf 15638143177) (lf 66527500754985) (lf 3375481)) (node (lf 26941189349391) (lf 62128917192721) (lf 1666395641519816786) (lf 1785946))) (node (node (lf 95118293082253) (lf 101717107957911) (lf 66526426882073) (lf 3195173)) (node (lf 88521223397525) (lf 516143) (lf 1008927826794610844) (lf 3359067)) (node (lf 7046897705) (lf 119860593524939) (lf 1925227) (lf 3383707)) (node (lf 62125695688749) (lf 8855446076609906966672) (lf 7852679221) (lf 113262180548666))) (node (node (lf 114910844559501) (lf 3825639449) (lf 136904298930389) (lf 3506479)) (node (lf 8117414157133615890572) (lf 1745097) (lf 15101305049) (lf 3424615)) (node (lf 58827026554891) (lf 13758980237) (lf 7584194667) (lf 131951059927056)) (node (lf 132503030833297) (lf 133055269994707) (lf 1693419987324829752) (lf 131955757547606))) (node (node (lf 116560313417877) (lf 11584834534455804051498) (lf 121510733439131) (lf 3350935)) (node (lf 123705863905425) (lf 14430101703) (lf 1612345848116297766) (lf 3375473)) (node (lf 3288702989) (lf 114912858300615) (lf 62129722695729) (lf 1277980)) (node (lf 133602945179827) (lf 16443449557) (lf 208914457788476) (lf 133056342933606)))) (node (node (node (lf 10268844169) (lf 12685058197) (lf 118211661586583) (lf 3547567)) (node (lf 1269787) (lf 4094074909) (lf 105180088500219139439820828) (lf 3457359)) (node (lf 15503532199) (lf 1663051) (lf 13282196222757367775272) (lf 3473785)) (node (lf 11142112670088899641358) (lf 114912858316945) (lf 134706483716307) (lf 1966192))) (node (node (lf 112161730035853) (lf 101167352135830) (lf 53332287234073) (lf 3326245)) (node (lf 121506572230805) (lf 4094107697) (lf 6376087639) (lf 3244381)) (node (lf 12416589993) (lf 1679437) (lf 1630362445917274154) (lf 3506559)) (node (lf 7583703087) (lf 50033618231379) (lf 136905641320661) (lf 128655343566906))) (node (node (lf 7674566190327676371080) (lf 8120639513) (lf 123709622395033) (lf 3277107)) (node (lf 53328528777241) (lf 47834058006599) (lf 1013430876934635680) (lf 3211625)) (node (lf 102816082665643) (lf 15906611405) (lf 7315742765) (lf 1245208)) (node (lf 1080961229026295952) (lf 5973385299) (lf 136905641107641) (lf 126458467762266))) (node (node (lf 47832446984211) (lf 103916399648939) (lf 120960977617050) (lf 3473729)) (node (lf 160532187676712) (lf 5436416071) (lf 128108608413863) (lf 3482023)) (node (lf 12684992683) (lf 114363102445710) (lf 1657386792527921200) (lf 117658213859356)) (node (lf 133053122248883) (lf 16443416725) (lf 2040033) (lf 133057014022256))))) (node (node (node (node (lf 1171593) (lf 4094107701) (lf 52232775721031) (lf 3195139)) (node (lf 14429905047) (lf 103366643761306) (lf 53332555817037) (lf 3195205)) (node (lf 1368103) (lf 7047159881) (lf 127558852591782) (lf 3424627)) (node (lf 15906250925) (lf 53331750412361) (lf 16175145169) (lf 131951865233436))) (node (node (lf 92919001391241) (lf 31339772796967) (lf 1777753) (lf 3293463)) (node (lf 120409073885339) (lf 4094009373) (lf 121510733389981) (lf 3293523)) (node (lf 1384489) (lf 12175256455500821782538) (lf 136904835915977) (lf 3391869)) (node (lf 96768768688294) (lf 123709085573265) (lf 134156727763122) (lf 131953073193006))) (node (node (lf 11745239183) (lf 3825655861) (lf 119311441764505) (lf 3244331)) (node (lf 121506572181645) (lf 1441185969646010400) (lf 53332555735073) (lf 3490145)) (node (lf 8560118009301034123400) (lf 6241787981) (lf 129758144512202) (lf 95667175669776)) (node (lf 7583703057) (lf 12470512451469814947858) (lf 66528306077785) (lf 128656685744206))) (node (node (lf 3422740499) (lf 136901614297241) (lf 1794139) (lf 3473719)) (node (lf 53328528744465) (lf 118211393167559) (lf 194621209395299) (lf 3441003)) (node (lf 128654538801323) (lf 44535523139655) (lf 132507057873069) (lf 119856968712216)) (node (lf 63225878454323) (lf 5973385237) (lf 1121530463204868280) (lf 126458870415456)))) (node (node (node (lf 1237135) (lf 12416622771) (lf 47834326425623) (lf 3293443)) (node (lf 101715631349911) (lf 4094124085) (lf 6510321749) (lf 3162439)) (node (lf 1324114368627277863) (lf 13490512009) (lf 62129454243913) (lf 3309941)) (node (lf 8707709976289488486540) (lf 62127843434513) (lf 1990771) (lf 1523770))) (node (node (lf 5033287691) (lf 11437260579666835849238) (lf 66526963769431) (lf 3490077)) (node (lf 1286173) (lf 103915929829532) (lf 1008927827197329564) (lf 3490135)) (node (lf 3825606697) (lf 129206509478091) (lf 1080992019110232232) (lf 3506557)) (node (lf 96218677297294) (lf 123709085524113) (lf 8121131123) (lf 128655075131446))) (node (node (lf 113261375783055) (lf 8120639543) (lf 136903762043081) (lf 3408175)) (node (lf 8117414157133615939732) (lf 630857) (lf 12986944728738600452128) (lf 3342691)) (node (lf 58827831877675) (lf 14027432139) (lf 1062978719843958954) (lf 123154966773776)) (node (lf 97318524493969) (lf 133605361361107) (lf 1693419988130267224) (lf 123159664394326))) (node (node (lf 99516339658901) (lf 1116994424494424216) (lf 12765570287955624935450) (lf 3391803)) (node (lf 88521223381137) (lf 14430052551) (lf 16242262243) (lf 3244397)) (node (lf 4094009387) (lf 12322848423588720623630) (lf 130307833036972) (lf 131951596797976)) (node (lf 11289920813158069854226) (lf 16443416787) (lf 208914994790492) (lf 136354475212896)))) (node (node (node (lf 1630359) (lf 12685090997) (lf 12617996332616565440534) (lf 3449251)) (node (lf 7969822186296669536392) (lf 4094124085) (lf 6510321693) (lf 3342667)) (node (lf 127005338443943) (lf 14564270217) (lf 66528037642313) (lf 3408249)) (node (lf 25841409253391) (lf 101553310987325458780586000) (lf 1666395641519816754) (lf 1835104))) (node (node (lf 112710479126669) (lf 100617327796375) (lf 66526963769429) (lf 3227941)) (node (lf 103914654638235) (lf 4228341815) (lf 6510338139) (lf 3391835)) (node (lf 11879653543) (lf 128656686547147) (lf 58830516477995) (lf 3408255)) (node (lf 3288719401) (lf 8855446076609906933904) (lf 8121131093) (lf 119859250413626))) (node (node (lf 114910844559497) (lf 8120639541) (lf 123709622493337) (lf 3522863)) (node (lf 1318945) (lf 1745101) (lf 15101305041) (lf 3457383)) (node (lf 10994520702001000833034) (lf 14832771277) (lf 62129722712141) (lf 133050571571216)) (node (lf 132503030800529) (lf 133055538430163) (lf 16712114361) (lf 133055269191766))) (node (node (lf 1237015) (lf 11584834534455804051482) (lf 121510733373595) (lf 3375425)) (node (lf 123156108116120) (lf 15503843527) (lf 1612345848116068390) (lf 3408241)) (node (lf 7315267629) (lf 114363102478534) (lf 62129722499121) (lf 100066027552796)) (node (lf 133603213615283) (lf 14564368533) (lf 778303) (lf 136354877866086)))) (node (node (node (lf 11342585993) (lf 16443220149) (lf 118761685926086) (lf 3383707)) (node (lf 50031738724379) (lf 499765) (lf 123709890978005) (lf 3490127)) (node (lf 12282355879) (lf 50033081294923) (lf 13282196226605859799080) (lf 3539321)) (node (lf 11142112669538808283150) (lf 123709085573321) (lf 134706483585203) (lf 1982578))) (node (node (lf 1171471) (lf 828762948696850582) (lf 66526963769369) (lf 3162407)) (node (lf 103914386186381) (lf 4094107681) (lf 6376087631) (lf 3318163)) (node (lf 11879653513) (lf 5436448843) (lf 1630361895557480490) (lf 3539327)) (node (lf 62125695688721) (lf 63227757764691) (lf 136905641320629) (lf 131953878499386))) (node (node (lf 7674638247921714299016) (lf 101717107974297) (lf 136904298930329) (lf 3309875)) (node (lf 2214830097) (lf 56630151028807) (lf 1859683) (lf 3309929)) (node (lf 129204361732267) (lf 14832738445) (lf 7584194637) (lf 100065759117336)) (node (lf 1080961228892078224) (lf 6241820755) (lf 16712016089) (lf 128657491050586))) (node (node (lf 1252030384833749010) (lf 103916399583387) (lf 120960977551514) (lf 3506497)) (node (lf 1417385) (lf 5973286983) (lf 127008828350631) (lf 3506545)) (node (lf 11611234445) (lf 113813011087502) (lf 1657386792527724592) (lf 119857237147676)) (node (lf 133053390684339) (lf 9003002018649834406036) (lf 1974497) (lf 136355548954736))))) (node (node (node (node (lf 1237129) (lf 3825639445) (lf 52232775720983) (lf 3227907)) (node (lf 117659959230615) (lf 846779546229620890) (lf 6510321755) (lf 3227973)) (node (lf 30239724216359) (lf 14027399367) (lf 127008761233574) (lf 3473779)) (node (lf 12684992653) (lf 62127843434569) (lf 16175145137) (lf 136349911810076))) (node (node (lf 110511187435657) (lf 31339772796951) (lf 53332287348821) (lf 3244315)) (node (lf 12483526811) (lf 103916399665309) (lf 123709890928797) (lf 3342675)) (node (lf 3288670247) (lf 12175328513094859710474) (lf 136904835915945) (lf 3416479)) (node (lf 792729753094504590) (lf 132505178595473) (lf 1099011914909499570) (lf 102266795671606))) (node (node (lf 13892722831) (lf 66524279136309) (lf 123709622509769) (lf 3309867)) (node (lf 121508719730837) (lf 1441185969645944864) (lf 53332287299617) (lf 3514795)) (node (lf 1400875) (lf 7315529805) (lf 129758144512170) (lf 102264245534736)) (node (lf 91882494582086001678942224) (lf 12470512453668838203410) (lf 66528306077753) (lf 131955220676686))) (node (node (lf 5570224147) (lf 136901614280857) (lf 50033349713947) (lf 3506487)) (node (lf 6509830169) (lf 127007486189767) (lf 133606435250403) (lf 3457387)) (node (lf 128655344107691) (lf 44535523106831) (lf 130307900154029) (lf 123155503644696)) (node (lf 32439284424723) (lf 7852499029) (lf 7852630109) (lf 128657893703776)))) (node (node (node (lf 1368207) (lf 12685058227) (lf 12617996333166656897094) (lf 3326211)) (node (lf 6789122479188201341064) (lf 4094124077) (lf 53332555767837) (lf 3211591)) (node (lf 1324114369164148775) (lf 14564335817) (lf 62129454243881) (lf 3342709)) (node (lf 1433647) (lf 62128917192781) (lf 64329148555315) (lf 1687630))) (node (node (lf 2885902347) (lf 11437260579116744491030) (lf 53332287348761) (lf 3293473)) (node (lf 85837127663781805736280084) (lf 516155) (lf 1008927827197264028) (lf 3539287)) (node (lf 7046832169) (lf 129207314784459) (lf 1117020816129196200) (lf 3539325)) (node (lf 1450033) (lf 132505178546321) (lf 66528306159701) (lf 131953610063926))) (node (node (lf 1187857) (lf 66524279136297) (lf 119311441666201) (lf 3440943)) (node (lf 8117414157133615939724) (lf 178126521466952) (lf 12986944728738332016672) (lf 3359079)) (node (lf 32438747488267) (lf 14832738507) (lf 129207784521898) (lf 126453501706256)) (node (lf 132503030849705) (lf 133605361377491) (lf 1693419988130267192) (lf 126458199326806))) (node (node (lf 117108525703317) (lf 1531963) (lf 12765570287405265141786) (lf 3506491)) (node (lf 123705863938201) (lf 15503794375) (lf 1892455) (lf 3309933)) (node (lf 7315234859) (lf 12322848423588720590862) (lf 131957301805228) (lf 133051108442136)) (node (lf 11289920815357093109778) (lf 14295916693) (lf 208914994790460) (lf 128658296356966)))) (node (node (node (lf 1630375) (lf 12416622741) (lf 119311441748167) (lf 3482023)) (node (lf 7969822190145161576584) (lf 4094124077) (lf 6241820701) (lf 3359055)) (node (lf 12282306727) (lf 15638012041) (lf 66528037642281) (lf 3424633)) (node (lf 11142112670088899674150) (lf 123709085573325) (lf 1666395641519685682) (lf 1884262))) (node (node (lf 94568470151309) (lf 828762948696850582) (lf 53332287332377) (lf 3260709)) (node (lf 121506840682651) (lf 4228309039) (lf 6510338135) (lf 3473755)) (node (lf 12416524455) (lf 128657491853515) (lf 1630362445917470794) (lf 3441023)) (node (lf 62125695688745) (lf 8855446076609772716176) (lf 8121131061) (lf 123157785346106))) (node (node (lf 114910844690577) (lf 3825541145) (lf 136903762026649) (lf 3211569)) (node (lf 18143888220177) (lf 14228750536) (lf 15101304993) (lf 3506535)) (node (lf 10994736874783114616842) (lf 15906513101) (lf 62129722712109) (lf 136349106503696)) (node (lf 1080961229026328744) (lf 133055538446547) (lf 136905641238745) (lf 136353804124246))) (node (node (lf 30238247673875) (lf 11584834534455803985946) (lf 120410684874907) (lf 3408193)) (node (lf 123156108083344) (lf 15503909063) (lf 1612345298024710182) (lf 3441009)) (node (lf 7315365933) (lf 936862535504150670) (lf 62129454063665) (lf 102265050841116)) (node (lf 133603213631667) (lf 16443482325) (lf 25636356158) (lf 131957099724906)))) (node (node (node (lf 13490069641) (lf 16443154581) (lf 118761685926038) (lf 3244303)) (node (lf 50031738707987) (lf 4094009373) (lf 123709890977997) (lf 3539279)) (node (lf 127005875364007) (lf 58829979623499) (lf 136905372803303) (lf 3187075)) (node (lf 97318524510375) (lf 132505178595529) (lf 133605898215603) (lf 2031736))) (node (node (lf 43433863553039) (lf 101167352037526) (lf 103972048137830297449857048) (lf 3211559)) (node (lf 121508719730843) (lf 4094042145) (lf 6376054863) (lf 3375457)) (node (lf 15637815465) (lf 6241755211) (lf 130307900334283) (lf 83572547584016)) (node (lf 7583703085) (lf 63228026216531) (lf 134706483601589) (lf 136351925076026))) (node (node (lf 7674638256168252850316) (lf 136901614297269) (lf 136903761928345) (lf 3359031)) (node (lf 53328528777233) (lf 56630687899719) (lf 63229100089443) (lf 3342697)) (node (lf 129205167038635) (lf 15906480269) (lf 7584194605) (lf 102264782405656)) (node (lf 1466419) (lf 7852433491) (lf 16712016057) (lf 131956025983066))) (node (node (lf 12282175639) (lf 102816351084699) (lf 120410617757850) (lf 3522881)) (node (lf 1482921) (lf 7047028807) (lf 127558852821190) (lf 3539313)) (node (lf 15906218155) (lf 1712209) (lf 1657386792259289136) (lf 123155772080156)) (node (lf 1482805) (lf 1761367) (lf 16644964576) (lf 136355683172466))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d12400c3cf0839 0xdaa3a2c1c50376 0xb5a401c3890972 0xc1c1bc4805861e) (w 0x1ccc367480786fa 0x202639986748d9f 0x124405c39b06f1 0x19fe30d867e901b)) (q (w 0x203e3cf843d0eb5 0x1c5a408c09b0505 0x205633c88138e32 0x205e38b87190ded) (w 0x13fa40cc1c50591 0x113c16b481b89ce 0x207e399864a903b 0xac43d048218e26))) (q (q (w 0x1c6436147a18566 0x142c2e647178e2e 0x187439885f69047 0x1c4a413c713104b) (w 0x1ccc35f48298e66 0x1afc39987309057 0x20be267882d8bee 0x208c27886cf0e25)) (q (w 0x1ccc33548318a16 0x1e6c1c987428cd7 0x1a2435e86389067 0x20de167883581f6) (w 0x13dc41cc6170da9 0x20f641388229077 0x197a325c8090c95 0xcc423c48299052)))) (q (q (q (w 0x21061888530907f 0xdea421c1390a61 0xd344024845801a 0x1ccc379484786f6) (w 0xb5a425c7311093 0x1882426c39b0742 0x5840d646218d8e 0x65a428c11d109f)) (q (w 0x7dc11d48538216 0x215e08e823e90ab 0x12c428485980fe 0x216e40f86f290a3) (w 0xb2242ec1f70501 0x1cec2fb485f8376 0x209e41385d090c3 0x218e3c481610f19))) (q (q (w 0xdf2432c0810841 0x50c11c4847908e 0x1e4a433c1190a0a 0x662434c795096a) (w 0x1e243c6886b82a2 0xacc15787a290db 0x21be2e5857e8f47 0xdea438c1210a09)) (q (w 0x1c7c32c4873874a 0x196607d81ed0c62 0xb0a43ac24d0451 0x8642e048778526) (w 0x16dc14a85ee90f3 0x6dc28b857a90f7 0xc1c187842090fb 0x174c40b857a90ff))))) (q (q (q (q (w 0x2042440c5530a16 0x8340fc48118516 0x221633586749107 0x1aec443c7110d0d) (w 0x140224dc49b059e 0x1c9c36046bb823e 0x98404748898e4a 0x223615782c69117)) (q (w 0x19f4447c6c70d89 0x1a6a449c4cd1123 0x1b1c34e469b8df6 0x198a329c6530d3b) (w 0x1c9c33b46158c2a 0x12ec3c946638e4a 0x225615a878c8cef 0x19ba44bc7330d65))) (q (q (w 0x1c9c336466f8c32 0x19be33786b89133 0xdd244dc39d05ad 0x127c44d489d85e2) (w 0x1cde39b85f69137 0x194240ec4451039 0xe5c16b489f8c2e 0x1e3c25f87909143)) (q (w 0x2296399865e9147 0x19d2453c8150ba1 0x22ae11688a9914a 0xb3c35887210d09) (w 0x22b60ef82748d63 0x1aaa333c6190ccd 0x1ccc35446ab8e32 0x194437d87388d53)))) (q (q (q (w 0x22be0cd86518bee 0x1e7a32ac61b0ca9 0x1c9c39248b1885a 0x1eac12687ec9167) (w 0x186436284cc916b 0x7bc305865a8c33 0x1a0c167460b8c6e 0x3ec308863a8c6f)) (q (w 0xb3c10388348c23 0x18ee158878a840f 0x1afa32dc4b70f29 0xb1a41ac19b103e) (w 0x5842a548b79122 0x22ee44c86609173 0x1afc45ec7330d2d 0x1ad639386b4917f))) (q (q (w 0x230608a85230a09 0x86c1fc80c700e5 0x19de33b87909187 0x6b2462c11f0a09) (w 0x202439848c7823e 0xa8c464c5f7058e 0x233615987889197 0x1e42467c50b09e9)) (q (w 0x137c3cc465b8cb6 0x1f9a469c79d11a3 0x84403948d589be 0x236625280ca91af) (w 0xeda39dc6c70e75 0xdec1be830f069a 0x237630b86f891b7 0x237e3bf848b0fb1)))))) (q (q (q (q (q (w 0xeda470c3570add 0x1b82471c2d305aa 0x239e38988e58e66 0xb22474c2f506f5) (w 0x7ec14048eb8372 0x1c1638c870491db 0x15ec477c8490dc1 0x1cce399870091e3)) (q (w 0x202437048f38cea 0x3f4080826a8dc3 0x23de179801891eb 0x1d0a331c6630589) (w 0x239439148f9808e 0x1bca47ec53711f7 0x1c9c33048ff8e66 0x1c5c26849018e06))) (q (q (w 0x240e0a1831889a3 0xdea482c7130ba5 0x854141490786fe 0x22cc38a4909841a) (w 0x40a485c5cf0bda 0x4ec081490d82f2 0xa240bd8164921f 0x1c7c30049118506)) (q (w 0x3ec00186311227 0x245e0a58153122b 0x1e7a48cc43d0ba1 0xa2c141491b8b5a) (w 0x247e3938702923b 0x1654490c7330e25 0x1654480822a9247 0x101c11549018bea)))) (q (q (q (w 0x184c38986610ba2 0x17d438087030c3a 0x8ac41485d0880f 0x101c2cb840b0802) (w 0x5440ce44078bea 0x1c0c39386d08817 0x1b4612687f88c27 0x180630186010005)) (q (w 0x77c30e865f0455 0x22cc37a46038e26 0x1bd600a837a8cbf 0x59a381c5ad0b2d) (w 0x1c9c326416782f2 0x59c0d5464d8cda 0x9343b84167835a 0x221413b466d8496))) (q (q (w 0x22160d687889053 0xb5a492c5530f35 0x7a413c4927873e 0x186c33849298bea) (w 0x19c612889188c37 0x13da268c43d09a2 0x185c33249198216 0x24b6198837c9257)) (q (w 0x15fa497c5ad080d 0x174a498c393037a 0x212434b49338a16 0x185e30b867a8d2f) (w 0x21263ca84b90f1d 0x1be249ac8690662 0x1be616486178c2e 0x22a616288a90455))))) (q (q (q (q (w 0x6a249bc6fb0dcd 0x6a249cc17b0302 0x24ac36a493b826a 0x1b8e39386e28dab) (w 0xfb41e946618cc2 0x24f61cf837a9257 0x66249fc61b04e5 0x216e0de893110b6)) (q (w 0x1a8e341871f0d45 0x226a348c71f0d21 0x17d440c489b893a 0x1e940dc87529033) (w 0x24c60c781bb0f4b 0x17ca3a2c7450f49 0x51c14447a58aa6 0xb9422082d69283))) (q (q (w 0x15f24a1c423083e 0x1c6436949458aa6 0x1c6624f82d68da7 0x251e00980170845) (w 0x107c4a4c3f105ad 0xdd24a5c35510fe 0x4040ee42e585ca 0x110422382d6929b)) (q (w 0x25461798422929f 0x174222cc45905ad 0x1c042c949539242 0xfac16b47018c3a) (w 0x255e24e871892ab 0x7624acc4330ba1 0x8aa0ecc1db01fa 0xdcc20e41db9176)))) (q (q (q (w 0x13d436a822c9177 0x23f647e85f28dab 0x22824adc9370a75 0x7a40ed48a1873a) (w 0x17ca0edc5f51252 0x1a0a30ec61d0e46 0x1a0e16780031226 0x244e0f081e71229)) (q (w 0x168a494c21d0b81 0x7dc120495d89ba 0x2586121823892bf 0x1bca4b1c1f70511) (w 0x22dc26549658cd6 0x12b416a84ae916f 0x12be36386fc895b 0x107a37ec1370205))) (q (q (w 0x20744324967879e 0x25a61fb85a090cb 0xdd24b5c3cd08f6 0x182c07d496d8662) (w 0x11fc1a7847a8c17 0x25c60fb85a892df 0x132a4b9c5ad104d 0x1ad439a482d905a)) (q (w 0x25de2fb846912eb 0x1a0a4bcc4b5090e 0x1412191c31d0646 0x11e24bdc311060e) (w 0xa8c162497d866a 0x229e45382c492ff 0x1876234861d0d65 0x1a824c0c5530a6d))))))) (q (q (q (q (q (q (w 0xe561ca82cf110e 0xeee1e083bb0d05 0xf0622d845505ad 0x1ada229c45308b1) (w 0x14f423486e70df6 0x1402f44558642 0xbc4211445980c6 0x1a86243846c88b7)) (q (w 0x1b12373c93b0359 0x70c2bd44af895e 0x1bee0fb85a28d8b 0x221e28683910af1) (w 0x1692362c5170d89 0x22fc1b5493b83be 0x199c3564983899e 0x24ee2d5893a8ccf))) (q (q (w 0x133a4c2c5230a01 0x1cec3564987870a 0x1cd42fb473b8bee 0x262e0bf81629313) (w 0x8fa4c6c4951059 0x20b24c7c11704c2 0x1c9c39a4991890e 0x17b4392c5f70e4a)) (q (w 0x1a2e34582ce8e4f 0x17ba39ac01b011d 0x46c4c249938e46 0x14b24c2c1030ade) (w 0x5fc2a749958bf2 0x20ac26449978ade 0x1b1c35647318e62 0x20ae30d873c8d5b)))) (q (q (q (w 0x19a213cc5f704f2 0x8ac39e86698d02 0x1e412886818bee 0x107400a841e9333) (w 0xde400883749337 0x267e006837c933b 0x26724d0c95105e6 0x109420e49a38746)) (q (w 0x269e1c4857c934b 0x26a611c80130475 0x40a425c84b0bed 0x142c27849ab84c6) (w 0x26be09d823e935b 0x14024d8c0150481 0x1a1c16749b38232 0x26d600b85008d0f))) (q (q (w 0xbd428349b789fe 0x13fc42185069373 0x26ee007837a9087 0x26722edc5db0475) (w 0x127c23c49bd865a 0x1a2416749bf865e 0x270626e85a08d13 0x16842d482130b81)) (q (w 0x271638b85cc9387 0xb3a398c7310bed 0x1b1c35c46a38d46 0x20ae41585f68d73) (w 0xff2359c8090d65 0x11044cd43fd80de 0x271e19985449013 0x11aa415c82b04e9))))) (q (q (q (q (w 0x25d423549c98136 0xb8440149758bee 0x2736178841c9397 0x263a4e7c24b0591) (w 0x12d4350498f80fe 0x21de15788768d43 0x21b243ac2b110e9 0x12e44c1486d8f46)) (q (w 0x264625a89909307 0xa306c60d0005 0x1814001460f8c1e 0x181e30380028c0b) (w 0x3ea001c6090005 0x18cc07d46098c62 0x18ce31a80fa8c63 0xb3a07dc63901f5))) (q (q (w 0x1cf42fb42cf8d0a 0x17de39c85f68c6b 0x1a32316c6c70c59 0x1c7c31e46398e3e) (w 0x190e38f86428c7b 0x18c2302c7210c09 0x1c8416746318e42 0x181e3888606859f)) (q (w 0x1a1a319c7110c65 0x1bc400146858e22 0x189635e86248007 0x18ba315c6bd0c55) (w 0x1af4352462f8d7a 0x183635e860c8d0f 0x1922344c6bd0d11 0x19cc30746498ce6)))) (q (q (q (w 0x10c421486888c1f 0x1a3611081028ce7 0x7e2352c2d906e9 0xbdc1e846bd8246) (w 0x1bc600782408d8f 0x20da388c1810205 0x144c41b471f8602 0x209433a47218a22)) (q (w 0x1cf6425857c8e73 0x19724e8c6170af9 0xcac4ce49d38c1a 0x275e334822a93ab) (w 0x16a24b4c3eb12d1 0xdd24ecc5a307da 0xa8430849db866e 0x27061dc89c093bb))) (q (q (w 0x1b324efc1430a61 0x274416349e18c1e 0x15f432f85ee93a3 0x279639c82c893c7) (w 0x205616488150ba5 0x20da4f3c3b90b49 0x77c4ae49e9829a 0x1cf62a9873c92bb)) (q (w 0xb124f5c2f70845 0x1c8c2f849ed8cfe 0x154c190861c93df 0x27c639c82c48c3b) (w 0xb2a4f9c2510b9d 0x5fc2b749f58cfe 0x27e64cb854493ef 0x1b724fdc0790821)))))) (q (q (q (q (q (w 0x1a2437746dd8d12 0x27f60bb86ef8ac2 0x1b6e31886db0a31 0x26024ffc33108f9) (w 0x16b426f882311ce 0x157c2ae883691cf 0x96c14988a69403 0x281642585789407)) (q (w 0x11e2503c5530af1 0x27e2504c3b90636 0x185c2bf49f98662 0x1c406946178592) (w 0x283600884229417 0x25da1e2c6a30789 0x223c26449778642 0x1cc61c48730941f))) (q (q (w 0x40a508c1330a31 0xb12509c1d503a6 0x22cc2f64a1581ce 0x28662a985ec942f) (w 0x11a416c83b90839 0x1bb42b04a1b9006 0xbac29084fe8ac3 0x287617584fe8ddb)) (q (w 0xdaa50fc4e70a89 0x183a510c345067e 0x288e1b7836b005a 0x103c2098067078d) (w 0xf1c51186a6944b 0xf1e207841300ce 0x1a9e2e68a110ba1 0x28462b1832f0a89)))) (q (q (q (w 0xdbc1b5802d0651 0x288e1a9805a8653 0x14da513c08513d5 0x1b7a514c34b067e) (w 0xbac20e4a2b8c22 0x17c444484ca945b 0x28be44884ca9113 0x2862518c9691385)) (q (w 0x940a24a198b5a 0x28d635484109467 0x28de283830b0a01 0x139c50f834f138d) (w 0x28ee17b84209473 0xa24142820f03f5 0x28fe17682d6947b 0x22b2520c6750591))) (q (q (w 0x22b623d85a50136 0x290e0e1825910ed 0x291614987391119 0xb0a523c2e1081d) (w 0x16d450082590386 0x29262f985f10b6e 0x153c2a2815f0add 0x29362ae85789497)) (q (w 0xcd423e43838706 0x29460fb8238949f 0x294e25284a305ad 0x15142a7835b13ed) (w 0x18cc322815693ef 0xca434886368c8b 0x295e176842094ab 0x146a30cc61910c1))))) (q (q (q (q (w 0x8340fe46dd8dba 0x151252cc241047e 0x110c16b4a5b8ac6 0x159c0b14443889a) (w 0x13fa226c5450a9e 0x149450e4a5d8a4a 0x297e0428a3a943b 0x298624684270991)) (q (w 0x117e22f845705ad 0x20161f883551009 0x11e2531c181121d 0x9a40814a6587a6) (w 0x29a614982c494cf 0x164a535c2931119 0x13fa536c7370e0a 0x9404b4a6f8a12))) (q (q (w 0x151a134c269004b 0xc6c2a64a7189ba 0x29ce0f881028a9b 0xefc5234a758232) (w 0x168a39dc73b148f 0x225c50d45db8bb6 0xa2c4f64a1b917a 0xd6c1a8847894ef)) (q (w 0x29ee1aa82d694f3 0x281a53ec1f70505 0x7d42d24a7f8712 0xcc02c4a818b7a) (w 0x2a160fb89a89507 0x1a9250ec4e71439 0x103c23486a58636 0x2992543c6a9112e)))) (q (q (q (w 0x2a264fc89f705aa 0x2a2e41f83e914c9 0x20fa546c2f109fd 0xcac5324a8f87d2) (w 0x71c318865694cb 0xbcc4228420838f 0x18dc34883268caf 0x18de21789fa864f)) (q (w 0x1a462d582430bc9 0xa0a4fdc3311511 0x99c5334a89843a 0x2a46529847c94cf) (w 0x2a4e2d981e30b29 0xdd2547c3f1151d 0xcb452d4a9585ce 0x2a5e2d685f094b7))) (q (q (w 0x132a54cc37308f1 0xb3c34747178e2e 0x6fc0e18610859f 0x144c08484f28d1f) (w 0x2a6e11285ce8213 0x1962543c3bf150d 0x1c342dc42018402 0x1424282470d8d12)) (q (w 0x82c1f1870c953b 0x2a862dd85a0953f 0x2a7e2f98a9f0bd9 0xdd2405c32d1015) (w 0xe644934aa3865a 0xb961cf82e4924f 0x2a9616882d508c1 0x16624aac34f12a9)))))))) (q (q (q (q (q (q (q (w 0x7a44544aa783be 0x2aa609189b89153 0x2aae09182f50a09 0x210a556c3e907a9) (w 0x133a557c4ff0626 0x1ab438449c5938a 0x29761738a5c9563 0xb22559c35705ad)) (q (w 0x19d426785d30aee 0x1cdc412888f1026 0xba41bd457790c2 0x2ade1df8410956b) (w 0x229a55cc3bf081d 0x186c13b4abb8b5a 0x2afe334822c957b 0x14c2560c1470a71))) (q (q (w 0x2802561c313027e 0xe2562c5b70b6a 0x4842744ac786a6 0x1082564c1610356) (w 0x190c0ac4acb85e6 0xf941034acd8c12 0x2bc09681730692 0x112c21040af8162)) (q (w 0xa8c24a88b68163 0x81e12d87b082e7 0x26421a4c1610511 0x224c53543e5887a) (w 0xe6c19b47b1890e 0xfa4423489386fa 0x2b3e4a882f30842 0x2b4628a85171401)))) (q (q (q (w 0x2b4e15482a70205 0x2b5612a829d0589 0xa7416282090be1 0x6c40da860895af) (w 0xa4c4148a6a95b3 0x12a425382d69053 0x6c40da80fa95b7 0x2036196880c95bb)) (q (w 0x2b7e142820f0511 0x1dd625482a30ee9 0x1682537c4dd14dd 0x6aa570c3f307d2) (w 0x5841424ae3808a 0x2b9e1f483d095cb 0x1c62574c0170359 0xd3419b471987e2))) (q (q (w 0x151c1a8833295d7 0xc6c45c4aed8a9e 0x2bc6005805a95df 0x6ec40ac50b1029) (w 0x287c273899695e7 0x7d42de85a2932f 0x17162e285ec95eb 0x6924e0c9c11301)) (q (w 0x61c01c4af7822a 0xb5a57cc0cb019a 0x17842104afb85ce 0x11443b345e1847e) (w 0x1e2245ac24b116a 0x5444424afd82ce 0x1d400681db028e 0x11dc04d894712a2))))) (q (q (q (q (w 0x1d6c221879f04a2 0x21a4424832b103a 0x76e49a87990cb6 0x246c24a890709a1) (w 0x254400680db0f3e 0x1e34052877305e6 0x1d6c221847703b6 0x21a4424832b103a)) (q (w 0x1d44eb40db8cb6 0x16ac33889510e3a 0x1e742d485a103be 0x17d427784e901b6) (w 0x1e7c1288477126a 0xcac40e875b0886 0x36e32d88691092 0xfcc2e986030b49))) (q (q (w 0x141442384ed0a12 0x1d44a3800d0a0e 0x36c3cb845b05e2 0x20743cf875b04a2) (w 0x24d419584770886 0x21a4424865b0bea 0x51c42d40db884a 0xe641ab854b0f36)) (q (w 0x1e2416b84ed0a12 0x21fc28385050e86 0x11c02583cf0792 0xf44d0800d001e) (w 0x17d444e82f106fa 0x76e43488490cb6 0x25b42a2887f1565 0x90c579879e89a3)))) (q (q (q (w 0x1e2c06f823f0bc2 0x66c052810b0ee6 0xe643cd81bd10da 0x12c16b87430f12) (w 0x21fc01e800f008e 0x1e5c2fa899d06fa 0x13443cc8421084a 0xf240ed83cf09d6)) (q (w 0x212443482f312a2 0x25143cc40df8cb6 0x207c0de84d10de6 0x76c06f879b09d6) (w 0x11f43a187890732 0x2014023804b05ae 0x26741be837f10fe 0x254421083cf0792))) (q (q (w 0x21a4424865b05e6 0x252c54c40df8f2a 0xfc44cd41db8846 0xb5c1e4847909a3) (w 0x1e2a2f0c65b10d2 0x201423d80db010a 0x76c2f08373083a 0xb5c1e487951092)) (q (w 0xe6c1d088690cb6 0xa643b941db9092 0xbcc02383768737 0xbcc023837a8bc3) (w 0x212432d81db0c07 0x19c62d4879c83b7 0x1e7a42dc0850cb5 0x142428583190886)))))) (q (q (q (q (q (w 0x36c42d878a90ff 0x36e32d841d0846 0x252e42482f30cb5 0x212432d88450845) (w 0x21244d0865a908b 0x2a6406d847a9533 0x1e544348845100a 0x196c179865b083a)) (q (w 0x6ac3c448459092 0x23fe47f85789533 0x1e7c48d850b0b26 0x2bfe02587889567) (w 0x164a1cfc39f06e9 0x96c2e846138c26 0x1d6c21287330e26 0x246c43286570b26))) (q (q (w 0xdd419585f90f3e 0x249c42488690cb6 0xf241dc88491296 0x21141e788d30f3a) (w 0x164a580c65b10d2 0x19fc39988190d22 0x7144a286ff0de6 0xb5c221831101d2)) (q (w 0x3406f46918726 0xcac42480df86fa 0x1d0c3ca88490d22 0x1e741e483b903b6) (w 0x1e6c32d8869079e 0x212419583748d23 0xc6c1ba4b0390d2 0x15e437988e51302)))) (q (q (q (w 0x76c3a183931092 0x21fa582c5530f2a 0x110c2108b05000e 0xf243488b0305ae) (w 0x76c3a183931566 0x1e6c3cc85530f2a 0xf3c3ce88d31602 0x21141dc865b10d2)) (q (w 0x76e424865b05e6 0xd5c47082e505ad 0x153c0bf894b12da 0xf3c1e484eb0a8a) (w 0x24d443488490cb6 0x196c0ed89351342 0x1a4a0edc4ef1092 0x1bb455742e58c66))) (q (q (w 0xcac276844305ae 0x76c3cb82f1126a 0x196c1e483cf1092 0x4c210469190d2) (w 0x1c741288abe8ddb 0x1d442d85cd0f16 0x116c3cf891b0eb6 0x10943488443103a)) (q (w 0x141c28481050dda 0x17d43ce84ed09fe 0x196c0ed879705e2 0x2124434832b126a) (w 0xfc400688468d23 0x200422d80db08f6 0x1e544348691079e 0x21240ed879705e2))))) (q (q (q (q (w 0xbc406f40db8cb6 0x36c0ed87971092 0x64429c40db8cb6 0x76e32a819881bf) (w 0xb2222dc20f0559 0x2ab4210465b9156 0x11f41f58a7a8d23 0x2bac1bd484588fe)) (q (w 0x216e2ad85ee9093 0x16a2434c8130b9d 0x84c2d4487f879e 0x8fa455c3cf0b42) (w 0x92c32d48e1823e 0x1eae45a87aa8cb7 0xbcc4a883e90841 0x24d626e853c916b))) (q (q (w 0x19360cc864d04e5 0x252e2a7898b0a89 0x141a4c5c3130a09 0xb6427b49a185e2) (w 0xde4183884494f7 0xbac16b4ab386fa 0x2bae198854e957f 0x1822580c4df0b25)) (q (w 0xb3c1714b038c86 0x2c1648f8596859f 0x8a2583c655032d 0x6ec4e74b0983d2) (w 0xfa420b8846939f 0x192e32581969617 0x2962586c1890add 0x442834b0f801e)))) (q (q (q (w 0x16b42e74b11801e 0x19362fa864c9627 0x2c560dc8293058d 0x24ba58bc0150a0d) (w 0x5c11f4b1983d2 0x2c761f583d29637 0x9ca49ec2e91279 0xa5615a81e1052a)) (q (w 0x205215ac2e71315 0x20562fa825b0866 0x153a58fc4df0b29 0x1d0a1a8c54706a2) (w 0x15fa01fc78f007e 0xa8c3bf4b21871a 0xcbc24f847c9647 0x2c9e2438792964b))) (q (q (w 0x151a594c4950995 0xe241b64b2b8aca 0x2cbe0708772965b 0xd442a784770665) (w 0x2c341424b3184fe 0x1792586c3510a8e 0x18d2599c30f0622 0x2cd6149893f927e)) (q (w 0x168c2d08b311619 0x2cde30686469663 0x22543c54b3982aa 0x2cee00781a4912b) (w 0x2cfe0ad8b3d8352 0x9744668b418206 0x18ec157878d04c2 0x1e64577836c9687))))))) (q (q (q (q (q (q (w 0x19d42a988bd15df 0xa8c06e82cb13c6 0x2bba4f1c38d0bea 0x1c1c46e869b128a) (w 0x2943c983bf0b2e 0x17d42d689e30ee6 0x2c43c849e3871a 0x12c3c785ff13c6)) (q (w 0x6b43ce803d0022 0x1d0c3cd81df03ee 0x72c140811d00fe 0x90c0bc81850392) (w 0x2d0c0d782650f3e 0x233431d82af0f1a 0x40c0bc8181050a 0x18ec130825d1686))) (q (q (w 0x40a4f1c2af0f1a 0x1a5c1b64aef82b6 0x2d0e1c68321128a 0x234c48d89230b9d) (w 0x1e7c0ef81f70f3a 0x2d162d1879c9247 0x2d1e08e807f0481 0x21e25a1c5f51685)) (q (w 0x174243cc5a313b2 0xbd400c47178e2e 0xc5c18685049693 0x2d2e2738506861b) (w 0x6925a6c2150501 0xf425a7c13b026e 0x8c0484b5187d6 0x6b40ae816696a7)))) (q (q (q (w 0x56c49c828496ab 0x2d361068b4c96af 0x2d661c583930f8d 0x2d6e3c3843d0eb1) (w 0x18445aec6cd09c5 0x2d86190836a96bf 0xcd623f896f0669 0x165a4b7c11d0481)) (q (w 0x12543be4b638e66 0x16b43aa477d890e 0x2bb60b08aec96cb 0x40a4f3c5ab13cd) (w 0x1df446f4b67969e 0x237e1c987948efb 0x2c445b4c1210355 0x2db60898ae296d7))) (q (q (w 0x6a25b7c15b0206 0x68a5b7cb6f008a 0xeb416b41a3808a 0x4c0d54b718752) (w 0x5fc0814b73801a 0x2dde0e5810296eb 0x61459f4b79839e 0x8141a2871e96f7)) (q (w 0x17b42bc8171025a 0x1e5a38fc57b0bde 0xb441da4b7d89e6 0xe2426643b38766) (w 0x2dfe285857a876b 0x18e43044b818376 0x2e0e0dc87428c73 0x1aba5c2c5a10f39))))) (q (q (q (q (w 0xc843c946af8caa 0x2e264698796970f 0xb5a5c5c32108d9 0x29423d43af875e) (w 0x184e30984f0971b 0x1e32502c5531409 0xa8c1498773014a 0x50c1898530971f)) (q (w 0x3e40f645e38bc6 0x1834320865d021e 0x65c139827700d2 0xb0c33a881f0cd6) (w 0xa413b40f982a2 0x19d440f866b0332 0x3e60a882c301f2 0x2a8a0f6c1510a71))) (q (q (w 0x149c28043998732 0x2e460a1823e8cbb 0xccc16a86c71385 0x2e4e27382f50d8f) (w 0x26c13980d10735 0x1e8c4c482791132 0x40c0be817b02ba 0x16fc1fd81f91722)) (q (w 0xb5c4b483cd0b42 0x26dc4518b93065e 0xbdc1778017002a 0x51c17a84e70f1a) (w 0x25ac16b40d183be 0xbbc36384e7065e 0xbd427380d104fe 0xb5c19783d081a3)))) (q (q (q (w 0x276417b82ef02f7 0x34627380d10b52 0x14c21cdc6530335 0x26144db80fd1656) (w 0x151c1e685a10b7e 0x3441a882ef05ae 0x3441a8833309ce 0x270a068c2f509ce)) (q (w 0x58a329c4e707a2 0x26142c181f50356 0x153c50f817f132e 0x139c4ec82d51622) (w 0xbdc4db84fb0ca6 0x2612329c0d109ce 0xb541e685a10b7e 0x10a421886848d8f))) (q (q (w 0x1aa4194840f0d26 0xe342bc86f3117a 0x4fc1dc805d0e86 0xd5c3cd85311386) (w 0xb5c19d8a1106be 0x1424588800b0d8e 0x14cc3c888a3136e 0x1e7c17a878f05b2)) (q (w 0x153c50f817f0aa2 0x194c23284e701a2 0x6bc02e40d185ee 0x194e0ce8197007e) (w 0x342342c5fd0f29 0x149c5ba40d185de 0x5ec4db8351143e 0x139c17b82ef05ae)))))) (q (q (q (q (q (w 0x5ee06885bd0b76 0x139c08185271369 0x8fc0fc469381a2 0x26dc27d85d9002a) (w 0xb5c1a8869302be 0x16a406885bd0b76 0x5ee0bd82ef09ce 0x25435686370eb5)) (q (w 0x17ec2ee88610f2a 0x834108878b112a 0xee42d18af503e6 0x8fa27dc4e70b42) (w 0x168c0fc85d98bbe 0x2cc231bc4e7136e 0x13ec081863702be 0x544db85270a3e))) (q (q (w 0x1e4445180170016 0xbd4273817b05ee 0x17ec06d40d181a2 0x158c29082d682f7) (w 0x14c4168899689f7 0x4840b144fb89f6 0x147a2b1caf50a3f 0x13ea28fc5a303ea)) (q (w 0x40c2b1851f0b7e 0x141c09c817f0a82 0x5fe068881b09ce 0x6cc0db80770c15) (w 0x19a40cb822d0452 0x9bc2e7871d0caa 0x1e240b187a104a2 0x41409181210f16)))) (q (q (q (w 0x19420d9c79f028e 0xd4c3c78653097a 0x148416b8a5b069a 0x6cc04a875a836f) (w 0x1e4c0db879b155e 0x2c44004828308ee 0x16343c481630f42 0x51c082881b0a12)) (q (w 0x16ac0ff817f143e 0x4c11d821f043a 0x84c10c85bf1386 0x141c08085630a3e) (w 0x141c09084e701a2 0xf420d9c0d109ce 0xb5c19786ed07da 0x27642e085250bae))) (q (q (w 0x5fc50f86bd0b46 0x4e40d9810302be 0x34440d84e70a0e 0x6de35e850682ff) (w 0x57c0db817f0b51 0x141c09c81b30206 0x5fe068881b09ce 0x40408f8b7b03f1)) (q (w 0x139c06881b68367 0x91c1278b0283ff 0x66c114802b02b2 0x1bfc32a8669032e) (w 0x1743a181bd0af6 0x7dc3c587a11622 0x6cc3c481ff04de 0xc5c2e085a303be))))) (q (q (q (q (w 0x1e7c29882d30622 0x4e408285090a66 0x1544068881b0a0e 0x6140b481010f36) (w 0x151c1a8856f0316 0x1e520ffc4e702fe 0xc6c3d085fb12f2 0xf343c983b90a9e)) (q (w 0x149416b85bb0b42 0x5fc1a880d11036 0x7dc0db421389ce 0xb5c4ec81b30426) (w 0x15bc08081ff0a4a 0x151c06885071036 0x1604273817f06a2 0x5fc2a380d11036))) (q (q (w 0xcc41bc40d189ce 0xe94024837882ff 0x39c12589e48367 0x137c41d85f6836f) (w 0x10b4219876683ff 0x1dc421787ec8427 0x10f43b142138426 0x87e10987d70f9a)) (q (w 0x1daa18bc50b0f35 0x1faa1f6c7e7085e 0x8e227dc76f085e 0x10b43c8451f83fa) (w 0x8404080968a43 0x158e068879c8a83 0xefc55b8ab10b31 0x4fc09c81aa8b03)))) (q (q (q (w 0xb6e16d86dc8b7f 0x175e3a180e90f29 0x99c31bc06d0131 0x111c38c465388be) (w 0x1af620c8ae68d27 0x25ba363c4bb156d 0x12dc53046dd810a 0x1c6625e8a46896f)) (q (w 0x20a239dc4bd0e75 0xacc58a476f855e 0x1f5e15889ce8f47 0xb6a0b9c0e102e5) (w 0x12f422a42db85c2 0x1ec625a87b088ab 0x196a40dc2af1489 0xabc59a465b8562))) (q (q (w 0x6de15881b69053 0x2ae241dc2b315e5 0x12e459648958976 0xed625c83b492df) (w 0x25da398c4b90e61 0x12ec5434977897a 0x11d623a8336930b 0x265e4ec85c10b45)) (q (w 0x29624dac00d1419 0xcc40d949cf823a 0x287e240847a941b 0x13ca522c177106d) (w 0xcc45594a4789be 0x15562aa883694c3 0x1e9227ac2e109e9 0x14c2543c6c11166))))))))) (q (q (q (q (q (q (q (q (w 0x1f92558c501146e 0x1241bd4ab78712 0x146e515851a9573 0x2bce3a6838d0f81) (w 0x1e5a58ac04b0de9 0x2cb616c82e1118a 0x2cc62a383510add 0x2cd63f7850b0ff1)) (q (w 0x1fac3ec86c70f99 0x2dd6190853c8f9b 0x2cf22d3c5ab0b4d 0xd7c01d4b9182c2) (w 0x2e56041823a9727 0x13a25cbc1f710f1 0x7dc52889970232 0x250604d89409733))) (q (q (w 0x1fea5cdc4a9129d 0x2a41424b9d8b5a 0x2e8628585ce973f 0x13aa5d1c1f50f39) (w 0x5c1bd4ba58242 0x18a60018628974f 0x266a2d0c3cf0b41 0x2a1c1da4ba9879e)) (q (w 0x2eae052847c950f 0x1e725d6c2a30f49 0x197c4a24baf8b4a 0x7440d4465f8f4a) (w 0xa141548a729763 0x1140d64bb38512 0x2ede42e879c976b 0x8ea5dcc015047d)))) (q (q (q (w 0x2eee009811714e6 0x40c539825f0471 0x141c45c84ec977b 0xdbc1b682d90636) (w 0x6940d68185007a 0x1e525dfc5f502b6 0x2f0e1c48bc18bf6 0x2f0c5e2c5f90f35)) (q (w 0x231c00885049787 0x2efa5e3c11f02b6 0x6bc5e18b210d2e 0x60442e81c90e86) (w 0x1e340ad811f034a 0x12c3c74697855e 0x1e6c5e385090d2e 0x47c46381a516f2))) (q (q (w 0x98c12f810302b6 0x6b234bc2af0f1a 0x2efe0ad88c78096 0x1e4c37f8b8f13e9) (w 0x38c1c68b43128a 0x8fc12189e30eb6 0x1d0c2a38799001a 0x6b4142803d0f1e)) (q (w 0x23324fac15b177e 0xf6c38f4b4396f2 0x1c8c2e685cf0b26 0x239440987050de6) (w 0x234c28585390dca 0xf6e3ce87990aa6 0x233431d8b7312bd 0x9025dfc2af0f1a))))) (q (q (q (q (w 0x18ec0ad8a7316e6 0x2f0e46682af0f1a 0x1c4c5e3c91b0ba1 0x2f2e3cf86a91793) (w 0x103c3c983b90669 0x18ec2fa8b2d0e32 0xabc3c688cd02c2 0xee421147198f1e)) (q (w 0x16643998bc8979b 0x6ac0ef8011179a 0x23345b9811d0dba 0x2f2631d879f0486) (w 0x2f1e3cf8243178d 0x2df25e6c37d0f1d 0x1c4c082811f0d9e 0x14240a185d31786))) (q (q (w 0x1e7c12188cd0c76 0x13a410c85a296fb 0x2efc088811f0206 0x56c0b0863b03ee) (w 0x2efe157878d119a 0x2f3e31d811d1199 0x2dcc00884250841 0x2c443cb88d31792)) (q (w 0x5845e784ed0356 0x163446682af0f1a 0x2ef61318bbc9793 0x56c31d8bcf1792) (w 0x2f26157878d119a 0x2ef61578bbd0f19 0x2dcc120827f0e31 0x10cc0a1804b1796)))) (q (q (q (w 0x1e5c5de879f1786 0x56c31d81ab1622 0x13b44f1875b0486 0xabc3c681610b1a) (w 0x1c665e48791119a 0xb64596831b1799 0x1b3c47284f70a7a 0x10cc5be8bc70e26)) (q (w 0x1e5c12f88d30f3e 0x44408f81a10206 0x51c31d8719020a 0x1e340b0879902b6) (w 0x278c3ad88cd055e 0x6865e487910b1a 0x107c21183091291 0x2cb605287728e33))) (q (q (w 0x56c0c08b3b1271 0xabc3c682150206 0x27d43cd4939919a 0x2d0c0c281c90462) (w 0x13ac5a08281035e 0x56c136885d0d2e 0x278c157878d0202 0x1e4a118c939119a)) (q (w 0x1aa416586c7171e 0x174438e87130cfe 0x1b7407187910866 0x1e6c03a81d10e86) (w 0x6bc0cf83db0482 0x2e5c3ce81a11236 0x1d6c121879709d2 0x5840a3879f13c6)))))) (q (q (q (q (q (w 0xb2e46682af0f1a 0x169438983b91469 0x10cc28484ed0ba6 0x543c888c50a0e) (w 0x47c12080750dba 0xa0414181610596 0x90c157878d0bea 0x1e7c46689e30eb6)) (q (w 0x29cc081825f0432 0xabc3c689390462 0x2efc0d0879c8463 0x233409d8137034a) (w 0xbdc28241378462 0x18ea118c4e90343 0x2e242ca4137826e 0x3c006823e8597))) (q (q (w 0x1a5e08e81ac87b7 0x18ec09b83db119a 0x24e600681ac8d53 0x151a4f1c0830eb5) (w 0x26a24facb31030a 0x4dc157878d04fe 0x1e4a51ac6a90c76 0x16fc5394b3b88fe)) (q (w 0x4dc08e83db0472 0x1e34466815b0c76 0x14e25a0c6a9055e 0x51c38389370aa6) (w 0x236c19a47078d52 0xefc2f287930bf6 0x16542cc85ab0772 0x5843cc81370e0e)))) (q (q (q (w 0x28d435482af0f1a 0x96c49147078f36 0x1e6c383879f0a16 0x545a181cd0f22) (w 0x77c0f88a73010a 0xf6c11c823f0356 0x1aec3cb88d3023a 0x4dc42c875b1682)) (q (w 0x13b43ce815b0c76 0xabc3c688cd02c2 0xc6c23f46a98d52 0x1c1e08f82388d77) (w 0xabc3c68a850d51 0x8fa09bc63b026e 0x2a5a354c23b14ea 0x279c2f848598e4a))) (q (q (w 0x1ae439188db88d6 0x8fa491c861104a 0x2bdc3c449e7810a 0x29d6170878e946b) (w 0x27ba1e3c2e1078d 0x3443cc49ef904a 0x17325a1c79d1683 0x2df65008ad10862)) (q (w 0x2d9a5c4c1e90455 0x97c4d54b67969a 0x2a2654486fa9357 0x1ea25c7c5fd01b5) (w 0x6923e1c7c30216 0x1b525dec105028e 0xabc58446d58216 0x2efe04e87729613))))) (q (q (q (q (w 0x14ea5e1c4bd0f1d 0xc6c29d4bc78dc6 0x2c1e58386349793 0xc2e18583131001) (w 0x20aa5e5c2af0bed 0x1be45c0482b855e 0x16ac4ae46f98376 0x1b4c2e7887509e6)) (q (w 0x243a4aec8130c2a 0x175437d4bcd82b6 0x57c42e45d5972e 0x26d44a3884e979f) (w 0x6ec1634bd1879e 0x2f565dd823e97a7 0x55a5ebc1e7045d 0xabc1398275005e))) (q (q (w 0xd7e1af856e82af 0x1fba3e6c6ad0f99 0x66c43587ad0216 0x2f6e09d81d697b3) (w 0x75a0f6c55303d9 0x2f7602f805b027a 0x16924f2c24d13c9 0xb841b74bdf83ee)) (q (w 0x2f8e1c6873c97c3 0x2f960c5818500bd 0x1a225f3c1130355 0x96c50a4be9891a) (w 0x277614e89dc942b 0x29325f5c5b50789 0x51c5e44a4d871e 0x2f2602481a906f2)))) (q (q (q (w 0x5625f6c68f0e1d 0x7340814bef8056 0x12343454bf18392 0x2fb42dc4bf38922) (w 0x2fbc0cd4bed8412 0x10e44c34bef832e 0x2fa62488be8930f 0x8fa5fac1250205)) (q (w 0x2fe60918bf780fe 0x2d7e2d685b716bd 0x23824dcc1211371 0x4cc28d48e196e6) (w 0x43e08781968a37 0x2fee28085bf1561 0x18422e2c5c50991 0xa525fec24f048e))) (q (q (w 0x1ac1e24bff828e 0x15ec2e385ee9803 0x27fe05289fe9807 0x30162e785e90af5) (w 0x301e304863d021d 0x3026285810b09e5 0x14e2605c04711d1 0x121c2664c0d926e)) (q (w 0x30460258166981f 0x12c609c11d0355 0x305e198899c982b 0x158232ec1150cb9) (w 0x2af431a45618c66 0x228c19886768c67 0x2c860e28b20957b 0x16a62d489d907a1))))))) (q (q (q (q (q (q (w 0x236e45986b511b5 0x3ea60cc39713a9 0x127c5324c1b97d2 0xe4c6074a6585aa) (w 0x307621a868a981f 0x8a231ec63d0c11 0x13ca60fc24f020e 0x10e42644c2189ca)) (q (w 0xabc0a8893e9847 0x309633a82c2927f 0x152a613c149032d 0xeba614c179030a) (w 0x54413943ab8756 0x9cc0348200875f 0x55a100c2af04ee 0x50c4d9415783ca))) (q (q (w 0x30ae18d83769367 0x10e303861f0085 0x137c4c486e30a79 0x83c10a82388c3f) (w 0xb7616e84f0985b 0x20fa617c1bb1035 0x1f8a618c8a1079a 0x12c0d54c33890e)) (q (w 0x2da60258b68986b 0xb2261bcb3d0f11 0x17c20e0c2490382 0x159c2a54c39890e) (w 0x30ee15187788acf 0x2ed261ec2e11231 0x57c2b34bb582c2 0x31062168756987f)))) (q (q (q (w 0x2d643a483890ea5 0x10fe358843e96b3 0x27ba358c5270a09 0x7240d449ef890e) (w 0x81c3ae4c4382b6 0x1e43ad42078cda 0x73408881aa8cdb 0x31160dd88c88ebb)) (q (w 0x22ba425c84b0afd 0xb6444a48af8216 0x269e0dd89a6988f 0x31264d384af0769) (w 0x1a2a625c2a30f09 0x2f82247c493091e 0x20aa1cdc10b0736 0x46428f449383be))) (q (q (w 0x414121823e8a3f 0x27c2626c19b0592 0x313e3cf878b049a 0x17b42f8834713f9) (w 0x11c0918b4893fb 0x312a5a4c01b00fe 0x151a628c2c510be 0x27745f94c5382be)) (q (w 0x315e151878698ab 0x23a62cc0350195 0x9840124c5b80da 0x9740f98b94804b) (w 0x317e036809298bb 0x2792630c3030e19 0x2b442bf4c638376 0x57c2b2818c98cb))))) (q (q (q (q (w 0x7a441545658066 0x31a603d804298cf 0x28630386270141 0x7dc3ce460780d6) (w 0x31ae09184e88c4f 0x308a636c10b0f2d 0x42c27a4c23870a 0x93421685d289eb)) (q (w 0x1f142a987c698df 0x31c633f82c28f8b 0x31ce0f483bf0b31 0x32a63ac4870fb9) (w 0x1e7263bc2ab030e 0xf41bb49d993b2 0x1a0e1de868298f3 0x165263dc10b148d))) (q (q (w 0x1e6263ec1e91236 0x5443fb4c7f90da 0xe243cd4c818f7a 0x3216073876c9907) (w 0x1fc2643c0e70eb5 0x10f43e44c8985c2 0x10f439f47c98ec2 0x13343e4838b0eae)) (q (w 0xb64282443d8996 0x1e1e24a87868f93 0x1e5a645c42f0eb5 0x1f142f94b419682) (w 0x33c1fc8070991b 0x24943cc4c8f8192 0x3246006895e924b 0x20ba649cae11385)))) (q (q (q (w 0x13f42114c958712 0x325e557842089fb 0x325a64cc047159d 0x21041bd4c9785e2) (w 0x32760098ab09937 0x108228fc0ff0a3d 0x20944824c9f85e2 0x211a650c50b120b)) (q (w 0xf3c3ce4ca385e2 0x3196632857c994b 0x2c7a425c50b1095 0x329e3fd87f7173a) (w 0x1c9a654c3931289 0x4fc2804cab8aa6 0x10bc3e94cad8232 0x1e943ef4caf8eda))) (q (q (w 0xdfc1bd8b589963 0xfb61f687d09967 0x32d63ac842f0ef5 0x15ac2b4835717c9) (w 0x11d61a784748ad3 0xd7a5c9c18b1725 0xabc13a418b8316 0x9de157827684eb)) (q (w 0x21aa139c2af04e5 0x12fc5f0435f855e 0x2d8625e8b6090d7 0x2a225f0c2af1049) (w 0x12e44c34a8983e2 0x2f9625a8c0e930f 0x702475c2b311d5 0x74c2b241c18562)))))) (q (q (q (q (q (w 0x22be15b88ae8acb 0x9e2607c2b718c5 0xabc5ec4279855e 0x1b5615b86d497b3) (w 0x18ca4f2c2b113c9 0x3fc5cc4633855e 0x22b615788ac9733 0x3e2627c137189d)) (q (w 0xabc5c440f98566 0x217e159885e9713 0x308a60fc2b7183d 0xaa42b244b98972) (w 0x12f625e8b8a8acb 0x16021d7c2af075d 0xacc37c44bb8976 0x12d625a89ee8b03))) (q (q (w 0xf1a1cdc2b70735 0x329c3f843c7897e 0xb5452744bf8ffa 0x1be619a83d307d6) (w 0x1a464da80110d21 0x1f9a4f7c17902c9 0x10cc3ad4a4f8aa6 0x29d653a87969717)) (q (w 0x2cc2611c38d10d5 0x205c4114c638312 0x47c558481796fe 0x32de2d6879c994f) (w 0x1e2265ccca70f11 0x2d6c3bf48e191c2 0x1c7e500871e8eff 0x268464b81391939)))) (q (q (q (w 0xf3c23c4139951a 0x28b651682d6951b 0x1d6c3b980d70e85 0x1f4c21687e881af) (w 0x2e2c3cf4b5b8ffa 0x325e2d887209717 0x20ea64ecc5d0205 0x6ec0cb4cbb84b6)) (q (w 0x1d7e073875e997b 0xb1a65fc4c10bfd 0x954522464b8c96 0x1ce44754a4584b2) (w 0x25dc3cc47398566 0x22543ce4cc18f1e 0x331609b89909987 0x4440d24cc7885a))) (q (q (w 0x2d5c0814cc9839e 0x22262d688889997 0x1e3a666c92706e9 0x2c9c667c799097a) (w 0x25a42554cd18f26 0x1a0e1e1868299a7 0xeba66ac3cd1141 0x19d4120866b03be)) (q (w 0x17d432582c7020a 0x154c47843af82a2 0x2f0c3c941ed83da 0x23c610a82368cd7) (w 0x9da5e1cc3102fd 0x154c1498b7f12ca 0x1d6a13bc1510376 0x6ec1d7881500fe))))) (q (q (q (q (w 0x16c0c181d6875f 0x1d6c00d898f00c2 0x35406e80d90e86 0x13a44b588a1075e) (w 0x1dcc1488a610f32 0x5ec3cf80db014e 0x2e3c3cd878d0f12 0xebe3c887971146)) (q (w 0x30644508ab505ad 0x13a413b809b12d6 0xebc2508bc30f32 0x5ec3cf80db0f2e) (w 0x228c5c7879b0f1a 0x7b43cc42778f12 0x141406884dd0a12 0x9dc09182f50a0e))) (q (q (w 0x228c5c7879b0376 0x13aa13bc78d0f12 0xcc4496894b05ea 0x6ec28581ec875f) (w 0x1e5c26f8b8f0f36 0x1e643ce817b0f3e 0x9dc1d784ed1552 0x7b63c488a30f1a)) (q (w 0x193213bc3e907a5 0x167c41f43af8526 0xcc44b6894b09aa 0x5441d7464d81b6) (w 0x24c43c6864d0f32 0x296412081df171e 0x3c023800d0022 0x228c3c481ed007a)))) (q (q (q (w 0x77400a89ae83db 0x59c2fe8a0d125a 0x47402581ab16aa 0x7b645180db03da) (w 0xebe20084050c25 0x2e5c5424401902e 0x234c48d8400880b 0x154c28584050f3a)) (q (w 0x1e443cd87970376 0x1e640bd879f09d2 0x184e3c481ed171e 0x2104326c1f710cd) (w 0x141c28288e909da 0x100240ac12305ea 0x137c48d85530a16 0x10143ce879b0f2e))) (q (q (w 0x4740d58791035e 0x1e7c40a84e90c26 0x7b45c7879902f6 0x246c1d744019146) (w 0x1e7428588d31102 0x1e7c3c8879b0f2e 0xf6c121879902f6 0x2e3c02580470e8a)) (q (w 0x3c006895f1146 0x13b458881ed0802 0x1004007800d12be 0x50c1ed41ed83da) (w 0xbd4282892d1082 0xf344fc84eb0246 0xe5c44d88a1107e 0x7b419889a3133a)))))))) (q (q (q (q (q (q (q (w 0x7b60bd80db1146 0x22ac2d084410b81 0x7b40bd80db1752 0x16864a780da8803) (w 0x28fa2e0c11d1821 0x253c4cd84210792 0x246c40b461381b6 0x1e743cc85530376)) (q (w 0x108421288158f36 0x2143c48a59002e 0x273c3cb817b0f3e 0x13a420081ed010a) (w 0x1e2449888809157 0x12fa4b2c79b0f32 0x1e2225fcb9d12a6 0x20563cb879f102a))) (q (q (w 0x1e743cc891b163d 0x24cc38989538e66 0x8fc0ef8243097e 0x109440a811d0dba) (w 0x1e5c0bd879f010a 0x217c4a98674897f 0x35c46b8090902b 0xd345b88845014a)) (q (w 0xb5416880d509b6 0x1e2206bc0db093e 0x20563cd8797102a 0x21160d58bcd0359) (w 0x7c412180d7102a 0x2c120823f03be 0x12fc21080170022 0x2140bd88ab0c26)))) (q (q (q (w 0x35e274840103da 0x35a200c0170841 0x141a06bc0db0bfa 0x289c17b83cf09da) (w 0x35e0f680d70246 0x36c1e789bf0c25 0x184c197844c897f 0x21406b84bf09d6)) (q (w 0x22844ce444d83da 0x9fc2b3481581b6 0x22ae042823b1776 0x30fc120827f1661) (w 0x174c410819692a7 0x90c5a68425028e 0x5c45581030842 0x6ec4a98105022e))) (q (q (w 0x1e7c3c4850b187e 0x2c9419787970f36 0x36c2fa844d0c26 0x35c25f84eb02f6) (w 0xd42226c1ed010a 0x4743098a5902c2 0x35c25f84eb089a 0x184a226c1ed010a)) (q (w 0x12fc275844d1422 0x11360f6808501ae 0x3f411e86a903f9 0x17f429885e301fe) (w 0x297c17b8505088e 0x35c25f844d0246 0x5ec06d81ed010a 0x28fa0f6c67701af))))) (q (q (q (q (w 0x253c4cd84210796 0x11c4b2444d81b6 0x90c136814111ee 0x1e7c120823f03e6) (w 0x108421280b102f6 0x7b404280db05e6 0x5ec0078b0a82f7 0xbcc21089510f2e)) (q (w 0x2c2a0bdc1ed010a 0x2544210817b0096 0xf540f6808505e6 0x35c33588b512a2) (w 0x25420bdc1ed010a 0x205225fc8b507aa 0x113433582d5065a 0x5ec0f6808501ae))) (q (q (w 0x5ec25f866a82f7 0x17f40f6808501ae 0x23cc381417b81b6 0x14142f1823c889b) (w 0x21433589a10b3e 0x11041ea82f70246 0x289c06b80db14be 0x35e5c781ed02f6)) (q (w 0xb0a0bdc3470729 0x19fc3798713180a 0x185a0f6c6d90d9e 0x178e2fa850b04b6) (w 0x250a410c41706e9 0x22ae1cb88a10796 0x1e5c3ce88e70f35 0x10243998b0091ef)))) (q (q (q (w 0xebc41188310e26 0x142c3ce88d31236 0x26921d7c7990f3e 0x2c042e682d90772) (w 0x1b3c3998813135a 0x142c26f87230e52 0x22ee45d84788813 0x28624a1c5fb0f3d)) (q (w 0x234c4c049538812 0x154c2bc86f311ca 0x1ccc1dc8b0092cb 0x15e418d86f308f2) (w 0x154c28585ad12ca 0x208a4b2c79d0f32 0x1e7c2d68b011242 0x248606d84250892))) (q (q (w 0x2424a9c5ad12a5 0x6a43c4496b87de 0x14dc47785789347 0x154c47f8b0091df) (w 0x2696149878c91ff 0x280a506c11f0f11 0xf244504a038bea 0x147e4d9851e9423)) (q (w 0x22a24d9c0d70f15 0xbdc42148a98bea 0x228c06d8447144f 0x14240828502888f) (w 0xd941ee82ce8a07 0x254c49088e705f6 0x253c19d83ff12ca 0x24cc38986cf135a)))))) (q (q (q (q (q (w 0x112c3ad8251084a 0x137c4d988a301b6 0x17ba167c79d0f32 0x228a1eec5f50cc6) (w 0xb4451346639336 0x1bb451b48e79146 0x239c16b892185d6 0x17ec22386630792)) (q (w 0x198a223c8a301b6 0x1c4c3998b010772 0x1e5c28582cf0b9e 0x1e6c3cc84ed088e) (w 0x9343ce85ad0bfa 0x26cc06d85fb0f3e 0x1c4c1dc8b62859f 0x10944a785d1137e))) (q (q (w 0xee4381444781b6 0x1d433a841f0e66 0x136c06a88a9058a 0x17d40f48293088e) (w 0x111e12685ad01b6 0x1c4c26e83b90e01 0x253c2e888e7137e 0x1e7c45180db084a)) (q (w 0x1f5c47985928e03 0x213c283878909ba 0x204009800d0eb6 0x198c1dc8a3b05ee) (w 0x1e6c38084db01aa 0x36c2fd879f049a 0x1e22380c9b31146 0x15140b085511702)))) (q (q (q (w 0x1e22454c32f06a2 0x2c3442f88e782c2 0x136c331847701aa 0x2374454894f1496) (w 0x173c38e871b0cfe 0x1c043cb84eb0a16 0x93416784470f1a 0x1e7c2fe879b0b5a)) (q (w 0x1e7445180db0bf6 0x9344d944479366 0x7a422688768e03 0x76c385444d849a) (w 0x51c3c48593007e 0x15142a588b909ba 0x1e742fa834d06ae 0x1e5c07185e283b7))) (q (q (w 0x4c04085050eb6 0xb5c3098311060e 0x714226878d03b6 0xee41e48b710e86) (w 0x1e7c3cd86630b5a 0x36c2fd85fd09b2 0xdfc4d9879d1146 0x253a0edc2cf088e)) (q (w 0x93458c42cf8656 0x36a06bc0d70f16 0x208423c4307859e 0x76a183c1db060e) (w 0x1e72183c3070cae 0x35e3c8878d01ae 0xebc3cb82f5155d 0x13b42fe87910f36))))) (q (q (q (q (w 0x36c0ed8a6508a6 0x2af45454447860e 0x111e183844703b6 0xa2c1518b2d0505) (w 0x19e45688868889b 0xf7445382c50852 0x24bc0ef81e3089a 0x35c126879d1236)) (q (w 0x1e4406a879b0f3e 0x111c26d85fd0bf6 0x36c2fa83071366 0x154c26f88ee81af) (w 0xe5c2d088ba860f 0x28440ed80db01ae 0xf760ed80db01ae 0xe74223c2f51085))) (q (q (w 0x36c06b83a309da 0x282447f445383b6 0xebc28587d5060e 0x35c1d1879b06fe) (w 0x1e7c65b81db01b6 0x1e5a183c3dd0f32 0x31c2183c30708a6 0x77c3c6870b089a)) (q (w 0x101c58c8593038a 0x1e44126879d0e86 0x20fc4fd83b909ba 0x17d43cf8cb7060e) (w 0xe8c3cd89b3074a 0xf740ed80db01ae 0x20c206bc0db0bf6 0x16b433588f70d4a)))) (q (q (q (w 0x1e743cb84df0f36 0x28a417e883683b7 0x1b3c47284f10212 0xa7415085cf0e26) (w 0x10241f085ef049a 0x142c26f81db12a6 0x1e6c09c85530f2e 0x26cc3358677171e)) (q (w 0x1e643ce879f0b5a 0x2c7a0edc4ed01ae 0x1ccc40984f31536 0x15e437986f70d9e) (w 0x154c3cb850b09be 0xdfc1d1879b0272 0x36c3cc84ed03b6 0x16b44d9866b0cee))) (q (q (w 0x76e06b879d0f3e 0x195c183c32d129d 0x1d1a196c0db113a 0x17bc15f8a031032) (w 0x153c2a88161102e 0x42c3c4880d0a8a 0x1b3c459894f119e 0x1c5412882d90cfe)) (q (w 0x1d6c1ba871d0e26 0x109422583071046 0x19ac4d9867701b6 0xa4c5c8878c875f) (w 0x217c16281af0f12 0x173c38e867f0592 0xebc26d80d5049a 0xcb43cb84eb0a16))))))) (q (q (q (q (q (q (w 0x36c2fa85fd0f36 0x16b44d9866b0cee 0x35c0ed879d0f3e 0xcb62d0867683b7) (w 0x14143ad850913e5 0xbc44d986ed10ca 0x1c4c19686770cd6 0x13741dc85930e66)) (q (w 0x1e7433b8139139a 0x35c196866b0f3e 0xebe584878c8273 0x15fc1eec1c50e85) (w 0x9342e7871b11ba 0x1e6c09c87970a16 0xdfc1d183a5072e 0x36c3cf85ad03b6))) (q (q (w 0x35c4d9879d0cd6 0x27aa06bc0db0bf6 0x16940ef822b00ea 0x19a440985d10b56) (w 0x10942fa86eb0dca 0x36c225875b04a2 0x17f43cd41399366 0x36c09c898103b7)) (q (w 0x35c1e784790636 0x270c26e84e91752 0x1e643cf897d05aa 0x2ea209cc0d7079e) (w 0x11e406d8139059e 0x228a09cc0d7079e 0x198429b42cf933a 0x13fc08284dd045a)))) (q (q (q (w 0x17d41898309056a 0x77c4eb86ea856b 0xfcc26e85a50a6e 0xc4e2fa83cd15c2) (w 0x1e5c44081c511f1 0xb5c18482b5108e 0xcac1e0866d0626 0x154c12682cf0636)) (q (w 0x36c2fe87910f36 0x1e644d988a301ae 0xad621281390f3e 0xad2189c66d0f21) (w 0x1dca15ac0db09b2 0x20644bf874301e2 0xfce06a80db0bea 0xb5c17389bb146d))) (q (q (w 0xb4c22344079146 0x1d0a203c8a3080e 0x1e240d781c51792 0x101c3cb858116fe) (w 0x239446e898109ba 0xcac1f986750cf6 0x136c16780d50636 0x228c2fe879b0aa6)) (q (w 0x26cc3cf80db049a 0x1e345c6877287e7 0x19fc40c887701ba 0xf340e289450dfe) (w 0xdfc1d288a10e86 0x17f43cd824d07e6 0x26cc3cc879f056a 0x35c06d81391146))))) (q (q (q (q (w 0x198a09cc0db0bf6 0xf3c41f89bf129e 0xad609c80d701b6 0x2af441f8cd5059d) (w 0x36c09c82b51146 0x3c282413981ae 0x1b9440985d30a12 0xc6c26e898105e2)) (q (w 0x22741788ca3155e 0xad606d8441084a 0x270c0dd8aff1615 0xad43cb84e91102) (w 0x1d6c12885fd0f36 0x19ac212844b0882 0x1e7c3cc80d71366 0x4e433b80db0bf6))) (q (q (w 0x4e433b866b0cae 0x173c0ef85a6856b 0x204c12685f50456 0x15e437f86f70cd2) (w 0x17ec2a9879f0a16 0x1d44e6879709d2 0x22ac3cd894f0796 0xdfc1d183971142)) (q (w 0x19ac06d8799056a 0x35c09c86771366 0x26b426e89c2856b 0x105c49987130d9e) (w 0xdd4128879705b2 0x1104183875b113a 0x35c4d984250896 0xad42fe879b0f3e)))) (q (q (q (w 0x36c33b866b0bf6 0x19ac33b86570272 0x1c043cf42b58272 0x1d0a167c0db0bf6) (w 0x19ac06d82b5074a 0x38c30b43078272 0xc1c04081c50eb6 0x17ec3cf850b059e)) (q (w 0xcb41e589cd0f2e 0xe5c45088ab0f36 0x19ac15a837f0746 0x17d406b81390cee) (w 0x140c2e740d781b6 0x1ca43348813045a 0x108450c80750e5e 0x17d42fe82eb0f36))) (q (q (w 0x26cc06b848101b6 0x1e5a09cc5ad0f32 0x1e7c3cd813912a6 0x1e6416785fb0bfa) (w 0x253c3ce848109da 0x35c24e849f05ae 0x247454b413981b6 0x77c0f487230f1a)) (q (w 0x13742c989010e66 0x11c4239807513ee 0x120420e84210772 0x16b424f894f1366) (w 0x1e2215ac0d701b6 0xbb415a43078692 0xb3c2fd85fd0f3e 0x127c3ce82d70272)))))) (q (q (q (q (q (w 0x4e606d80d7093a 0x1c4c115893b0b9d 0x13c436c86cf0cd2 0x1e6c126850b09ba) (w 0x17ec2fe879f1386 0x200416c82eb0f2e 0x17d44d9894f05ae 0x127c38c8075093a)) (q (w 0x4e41e780d701b6 0x36c25087728273 0x154c50b42b581ae 0x27ec2e787990e2a) (w 0x12043cb84eb0a16 0x1e6c06b8cb71146 0x142448542cf8272 0x13b43cc84ff0aa6))) (q (q (w 0x1c0416782e712da 0x120465b8b8f0f36 0x127c16b88a31136 0x4e406d80d7093a) (w 0x1e22167c0db1286 0x134c06b42eb834a 0xa8c47e432d81b6 0xc6c23889c309ba)) (q (w 0x226c24082e706ea 0x127424f82d71146 0x1e6c2a982cf056a 0x35c06d8139171e) (w 0xb5c17488a2856b 0x36c06b849d093e 0x270c23883750272 0x12743cc82b509d2)))) (q (q (q (w 0x36c45180d71136 0x205215ac139059e 0x35c24e82b50662 0x17ec09c80db1146) (w 0xcb432b413981b6 0x135409c86770cd6 0x27da06bc0d701b6 0x36e4b489c312aa)) (q (w 0x4e616a83cd12f9 0x16c03081830075 0xb3e26f8980856b 0x1ddc3dd8bad0f79) (w 0x1f445d687d2865b 0x85c03943f38ef6 0x1512203c091012e 0x32c43ee435786ae))) (q (q (w 0x35c45986b508d6 0x105e06b8c4e8813 0x111e008800d0841 0xee4226ccc10f25) (w 0x38e071875a88a7 0x12f224fc2af14d1 0x9c43d244d5912e 0x1ae4391853b097a)) (q (w 0x2f2c4308825126e 0x9c606b8553055e 0x1cb2281c0e70ed5 0x1e6c1c487a5141e) (w 0x16063cc80d70526 0x35c15784931245 0xd6c4b484b08927 0x12aa2d0ca3909ce))))) (q (q (q (q (w 0x6722d3c2d105a6 0x178e06b810b0ca2 0x28e4273835b19a5 0x16d425c83228beb) (w 0x12d44bc888f013e 0x1e3c3cf88610926 0x35c15782930f2a 0x12044cd83b90647)) (q (w 0x184e3c985f90bfa 0x9c2330c4dd1461 0x9c63cd87990642 0x124a30ec0d70c39) (w 0x1e3a04ec299013a 0x9c6309848104e2 0x124a14cc6130f35 0x198e2408293177e))) (q (q (w 0x290c56d82f91401 0x17cc2f885b70b6a 0x22cc31a867f0902 0xa4c06b82af1312) (w 0xa663cf82990cc6 0x1e3c3ca84b91589 0x17cc2f8879b1486 0x262445986350cfe)) (q (w 0x35c1578861111e 0x1b041da45f18526 0xa642f8879e8cc7 0xa663c986130902) (w 0x28742d08adb0be9 0xb722d0c29904e2 0x9cc101870d060a 0x15142a584dd028e)))) (q (q (q (w 0xa4c39884b507c6 0x1e5418d831d06b6 0x11a425587970f36 0xabc24083b907d6) (w 0x1e3c4cd80d70b86 0x1ad436982710bf6 0x18d44c487370c36 0x184c157858d0b42)) (q (w 0x29ba138c0d70532 0x2d8429b8a7f05b2 0x1cac45e88e511ba 0x1e942a983890e46) (w 0x9c43c942998642 0x35c157861884e3 0xf8e06b8a1a85bb 0x30e22d0c4d304e1))) (q (q (w 0x16043ca45f18e46 0x184e52787e88b03 0x16d425c83c50645 0x124c25a888f013e) (w 0xabc2c6879510c2 0x1e7c1ff829301ae 0x1e4c19d84810f1e 0x168413883f10956)) (q (w 0x1e3c2fc8580813f 0x27c2d084250902 0xe2416e432384e2 0x17cc09681750ac2) (w 0xa4c535849f15ae 0x19fc299833b055e 0x132c36088b30d92 0x321c06b8481084a)))))))))) (q (q (q (w 0x1144191878f0f2a 0xfc42d084ab013e 0x1cc43cd409f84e2 0xb76190898084e3) (w 0x2192191c79b0f32 0x140c3f343c585da 0x140e59787948927 0x1e3a2c0c1d10355)) (q (w 0x21452b45a19906 0x19b62d086188cd7 0x19b233bc1bb0585 0x321c3ca466d81ae) (w 0x19ee27389208cf3 0x18da352c9ad0f2d 0x1e220fcc1f91106 0x27943cf46cf918a))) (w 0x372c0d70eea 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,26910801930),(18,65288746528717261354746001),(31,113259361722383),(33,351290667613413386),(78,1094425293093298205),(79,8966113035201688485947),(80,261224173362364426),(87,386576056749472643801173466243810168381466),(88,1013428126947156118),(104,16309379303),(107,95),(109,74962367014719950027464904),(111,109411771653782901061181479),(113,10200817681),(124,2312459644814519774913872125100079),(125,222104838832168),(132,13208413748962376736809),(135,6126015639875800311292665824362536),(155,63),(156,8966171583096624423118),(171,6369414462570566893675908771987500),(179,1053944579131490446),(185,3579091737047298605085),(189,32946770737707701399781392),(191,1058466322915647630),(197,16108069005),(208,127558852731046),(209,792729753094504593),(217,1013423729169260689),(219,436900844592824345),(224,1441182120080048145),(227,33851841631294956146851856),(236,131953275027600),(237,1843312),(246,108505556931442742800089136),(252,534846318737317434148089176200),(255,34760565381074805980643366),(256,6368958884011645846577117779017768),(259,136351656902713),(265,1117015863091470423),(271,1117015867252736089),(280,1053969871388991654),(308,75263602025646816876478609),(312,8854874055127880818750),(313,1414163272303001642),(314,1414163272303001626),(315,133055471337683),(316,423370803921633306),(330,1414162722278776874),(332,571962454252289931798922256444),(346,62871669612204502599975048),(357,111834567592453638510764082),(359,13355960685452451438666),(365,297137346941367964621597106216),(366,13355951674954057736271),(370,181972664418344),(373,96768433111086),(387,1058448728715903022),(389,1094502817254269129),(390,127007083249801),(393,117657945169943),(395,131949516365927),(401,13356523701925722153039),(403,32039633624114613744893962),(404,6775141880085588885621298107613254),(406,114856808354489730037678138),(410,1053962723422486682),(420,1058448728716075162),(424,129207784546474),(427,1058470171273437386),(431,11142315338119512449038),(449,1657386792259280973),(458,29017319088589939268976656),(460,1085496716705767622),(461,2089320948200596116642836349575182),(463,1085481323207401670),(469,132505379938449),(471,11437819058456290058278),(473,1080987069898670224),(474,12987016787981905813536),(477,3357699280217553043466),(480,123709622419609),(482,118211191840921),(483,56831271426894235342291427456484769871),(493,12349530255),(494,9664602161),(497,8377170021389043374715695199281226),(498,4464548965033506504729),(502,8634085150470546735193),(505,114856808354505123200467030),(510,73752592536779443454320793),(512,118761685573782),(514,1117026313418793143),(515,65289816399338940839149704),(516,1032514536947242088814227193882),(517,91277847263391892178780174),(523,136351656149024),(542,7140022261010161706769271583637536),(543,36271316764167578900299800),(545,136903762043084),(547,14497276047),(550,8634058124470709272638),(553,8634058127227138834494),(554,32342381650910976496230442),(556,936845490254913676),(557,103915862720668),(559,136903761952921),(570,128657693171867),(583,1837521980522823709),(585,1053965468308422689),(589,29017651170518961222123548),(591,175925820325920),(598,123160135155868),(599,3023201),(602,522470889196339260),(603,1585320400987529296),(604,12987052816778924777545),(605,34760233285634986286137366),(606,12765628834750780792858),(607,1089990971021189270),(616,121510465020114),(618,15237492540627860709402),(634,108202698242195238399959087),(637,8929233021562488823895),(638,8523418197380820164758),(641,15033663521),(653,36271648864101102483046444),(655,8929264587446643253417),(656,117655865139289),(672,7969961814928823419033),(678,1062978719843696715),(682,279807396055062014500664606760),(688,33853944816841031007174696),(689,15772475506),(690,8892389092256384262289),(691,1058458625931321514),(692,8855504637145870639246),(699,299615645240557876847072182304),(704,1085463728604979342),(720,131955220553809),(723,123160135155913),(724,1094498968896454834),(735,128104850071694),(736,1053956124741918895),(738,7708187195749282681807231766986832),(746,1094498966815842487),(747,15033565217),(748,1121524412602171542),(749,75264598406563314047271062),(752,968388282987135121),(753,3800308532600788828174),(760,1855546824661360700),(762,73450914551758039910400206),(763,28454928446),(768,26105495562),(769,118211460325521),(770,26373931018),(771,373830656788226058),(772,213308745809960),(773,34456525915544702910005266),(774,27179237386),(775,27447672842),(776,224853617901608),(777,1080992568462647392),(778,3449143),(779,34155991687202664580775968),(780,3579091739247529934880),(781,3547451),(782,34156102421726247030218812),(783,34760565381074806249078826),(784,3514641),(786,3318039),(787,102816619585650),(788,18991955978),(789,3318043),(790,3514653),(791,3318049),(792,216057524879400),(793,423371354281426970),(794,28991799358),(795,65288783476248604570755208),(796,179773641162792),(797,1491007),(798,162181455118376),(801,3186987),(802,32038452888361113923944458),(804,3350827),(805,18740564029514220810059808),(806,8966158060200966676649),(808,20334755902),(809,75263159357832243644145800),(810,3547439),(811,118761685909711),(812,34456378341592113233592338),(813,2029358041783033077782),(814,1121523315976298665),(815,4169446096401391386672),(816,1117026313083437155),(817,15348200029416728420384),(819,2810167),(820,3547447),(821,118761685852343),(822,8855364950236311568416),(823,2842939),(824,124258908258418),(825,1824024375511933004),(827,11806425148020893351983),(828,15033630753),(829,8966176092743364436169),(831,3547457),(832,3468267139824309649430),(833,4243142995755611521034),(834,1974368),(835,3318099),(836,222656742391880),(837,224306009833544),(838,73751411801024293963628692),(839,224857711607857),(840,1089990971020722319),(841,1013431426891849943),(843,100617059385486),(845,3481935),(846,3514703),(848,1558298803491651610),(849,186372858675272),(850,13208904651218371756102),(851,931039717331005828323848421448),(852,8523238036351483216022),(853,3449175),(854,3514711),(855,2810159),(856,1121523314097201318),(857,2842945),(858,3416411),(860,3514715),(861,120410617364555),(862,119861331779735),(866,1657391190910009385),(867,12618090910408166268950),(871,1044962120432017454),(872,1117021357562339383),(873,3449191),(874,31435871654542306642878486),(877,33853797224871843798024232),(878,118209782366383),(880,2974017),(881,3416427),(882,614086269717286157803927765024),(883,96218677321870),(886,118761685827751),(887,33853944816845430664527916),(888,100617260548239),(890,114363102060686),(892,8929278094399113904282),(893,1099011914909311159),(894,101716906573991),(897,1666398390298755122),(898,3449203),(899,1040432681274720431),(902,36272091640008665385730100),(904,103915929870504),(907,299616551934922590019721297952),(911,517290344560671890502310452308502714417192),(912,36573880323514957748928556),(914,25569247294),(915,522476936711864382),(920,4169401060405654708286),(921,3383667),(922,6789122479188201341073),(923,28186492990),(924,423369154452783121),(925,34760417753075723381891134),(926,4169446097500903030832),(930,131953073455153),(942,824254950418817166),(943,837753100084658209),(951,265738769112760346),(954,8302030241399103266870),(958,123159933321309),(959,9150593952648576835612),(963,1116978477548707933),(976,12215238719),(977,1441184319505956881),(978,1711429987989159996),(981,8265118744350733107257),(984,3579078221850168655904),(993,8486430115490425069607),(994,1080992567254687822),(996,127558852329543),(998,1062225701984066208323351543830),(1003,11806425144171730042905),(1025,12322934001327489499206),(1026,14832836817),(1027,113813011112078),(1028,123709488275666),(1029,1058459725644046478),(1030,1058459725644292241),(1031,136349643186265),(1032,102816283074587),(1033,3449209),(1037,51681006321696),(1038,119311441690777),(1039,3383599),(1041,13872496542763753201752),(1042,27716730942),(1043,4464634535077439062072),(1044,51681006338090),(1045,423371354281492506),(1046,3579091739248066805792),(1047,3579091737048506679328),(1049,131951059804241),(1050,13023680565607273906190),(1051,3099395317540793450536),(1052,3481959),(1053,36574175471422334782791712),(1054,36574286196931022201487422),(1055,1058466873409683663),(1056,1117024664621293736),(1058,6899915548466227757198),(1059,977397681265098894),(1060,8634058125027915120782),(1061,36574175471425634928410672),(1062,116562259992721),(1063,1058448728514674830),(1064,1058459724436398255),(1065,91277699689437103546294314),(1066,1094477526137757846),(1067,101167352111254),(1068,4464630031478080127036),(1069,1711431637256339501),(1070,1094478076094898346),(1071,1441214006924009504),(1072,28723363902),(1073,129204092354606),(1074,118211191816345),(1075,1040440377856114857),(1077,12322888959833724805134),(1078,11142671185715952746510),(1079,111225640025567413313937456),(1080,127558852591791),(1081,1013423728900579470),(1082,1396182408629731366),(1083,175925820325936),(1084,1117026313418776754),(1085,1711434386102509621),(1086,13577348635934796931113),(1087,1094498968963571890),(1090,93469629595694),(1091,13577312604388663763017),(1092,299616249703467686362427654176),(1093,55314591967526261657600136),(1094,1441184870067208224),(1095,3514721),(1096,2892097),(1097,70730204169238078947467406),(1098,12618090910408166268998),(1099,3383643),(1100,3416379),(1101,1013431426891784399),(1102,1040449725382910154),(1103,3481903),(1104,123709286916303),(1106,3383607),(1110,777500098112323837167787278395),(1111,3800452647788931833870),(1112,136345952133207),(1113,3416445),(1114,118211795869846),(1115,240188780772721977534689181728),(1116,1062978718233223343),(1118,3383631),(1119,2892111),(1120,1085494517078286505),(1121,14832607381),(1123,113811198918822),(1124,423372453860212768),(1125,423372453054775325),(1126,1425471),(1128,128650578813027),(1129,133056611278947),(1130,8634085096041432768608),(1131,116560246309013),(1132,66196252509633430609363084),(1133,1032515441575013017177448480794),(1134,3481969),(1135,123152886276113),(1136,1040432681274703918),(1137,1080987070167130256),(1138,3383659),(1139,129205167022126),(1140,127007553347726),(1141,1441182670238515217),(1142,8929070911221921120426),(1144,6973693518111768363158),(1146,136351858475181),(1149,3121515),(1153,65289669010057027776749704),(1154,4464580491881910616120),(1155,113812742193233),(1156,102816753819802),(1158,98967926169768),(1159,101716906614956),(1160,1053945129088696474),(1161,2176963526717732093962),(1162,234211372563578890),(1163,3947837444795876573202),(1164,13208332681418425950255),(1165,16643956851),(1167,3416435),(1168,1040455773233799369),(1170,16108044397),(1171,132505379938511),(1172,136355885252797),(1173,134706416500947),(1174,1058466322848465038),(1176,131951059410991),(1178,1630427866859126826),(1179,3481963),(1180,96218677297303),(1182,132505044328590),(1183,3948026603128125538351),(1184,102816282927131),(1186,1657386792460615728),(1187,14430126247),(1188,121510599164104),(1189,1058470170803519662),(1190,1080963428250878096),(1191,123709622509772),(1192,118211594543254),(1194,121510196502728),(1195,123709890977992),(1196,13872496542762007986201),(1197,1914089222441615402),(1198,1042418959786412277014991396902),(1199,1094477526070509718),(1200,100617260679225),(1201,1094477526070542490),(1203,1094495120471548054),(1204,133605831188693),(1205,65289853522512868277403784),(1206,1058466322915647686),(1207,12322934001327489499150),(1208,1094498968359362743),(1209,4464630031477811691576),(1210,3468402267056396288026),(1211,3948017612972844769342),(1212,436899197137535038),(1213,127007620407462),(1215,1441185969377378333),(1216,1630365194696540234),(1217,29319698112943136233275424),(1218,1022601344229814078840305811543),(1219,12987052816778052313120),(1220,27918057534),(1221,1040450824424702118),(1222,3579091737047298474013),(1223,12282306713),(1224,436899197540089888),(1225,226507180834876),(1226,1121524415756566696),(1227,1117026313418735794),(1228,36573474423075646063656985),(1229,14497276114),(1230,13960339658),(1231,113813011087511),(1232,1040455773166624934),(1233,96768432914478),(1234,1523773),(1235,13577312604388260962351),(1236,12349530290),(1237,136901614297260),(1238,13208413754460270772294),(1239,824256049930616982),(1240,109413689344166),(1242,14430126223),(1243,15571149026),(1244,127008761307311),(1245,114363102445735),(1246,129206576603341),(1247,1058469622188753101),(1248,109416789780668749611425866),(1249,1117026313418997970),(1250,299616552193190518950048956448),(1251,8707921672962785788108),(1252,12765845008632473411666),(1253,100949475365906288218857546),(1254,1040450275608510671),(1255,1089973376687399062),(1256,34156139261155254525624352),(1257,20602568714),(1258,120410483581133),(1260,124259109585010),(1261,8634058125577939419334),(1262,27448025128),(1263,1117024664621220025),(1264,23823794186),(1265,118209782145048),(1266,544987235649716256),(1267,118209849516198),(1268,264944558653512676857186967592),(1270,1950092727538876448),(1271,128654740144299),(1272,423372453860278304),(1274,1080993118353236138),(1275,1080993118353596618),(1276,8855495625552529318092),(1278,940869492838205937824014409800),(1279,8670960626971927077021),(1280,4169455099202062680104),(1282,4169446102999400841278),(1283,1657386792460812368),(1285,544757697290793403921059741836),(1286,127005875298350),(1288,8302021239699354034383),(1289,132503232192657),(1290,11806461196059500052505),(1295,120410617364573),(1296,12322848430735546228806),(1297,62871706699349633019265160),(1298,6937420966373282454330931436748870),(1300,1630361895557636173),(1301,198465338834984),(1302,8523368657785053659340),(1303,11843246596168608317472),(1305,70124486732194071539032209),(1306,1040428282355720238),(1309,127008090284182),(1310,1089973926376063130),(1312,1855517135095595040),(1313,1441218408795824169),(1314,36574027811894756190429241),(1315,13208386729564038815782),(1316,940931148387079202435282485308),(1318,1657386792259428429),(1320,1094477526137757862),(1321,121510733349021),(1322,55497418992198156086805039802011418694),(1324,1089973376687325334),(1325,1085496717980852429),(1326,1121523315976560841),(1327,127008090284215),(1328,1058466322848104590),(1329,103916265439409),(1330,8929237562002467578061),(1331,136901614207129),(1334,4280162592940142247998),(1336,129758144053347),(1337,842273747646120104),(1338,126457662332999),(1339,1950162546661457952),(1340,130306826453197),(1341,1612398074918617126),(1342,1094478076094898330),(1343,13577312603838975057999),(1344,1121529911972421813),(1345,53199119357155448965939336),(1346,133603213639863),(1347,34156102444244794721402912),(1348,8966135536155247419546),(1350,1094495670428688586),(1351,1058466323519676623),(1352,986399382491603098),(1353,1666395090622799925),(1354,1040445877025063113),(1356,96768164479022),(1358,127006881923177),(1359,940870701837821535947617566792),(1360,1121529913046376658),(1361,1058460275534569670),(1362,1117015867454570701),(1363,1666430276136091730),(1364,127008761307319),(1365,127558852665527),(1366,133055538471123),(1368,9150666051479267508390),(1369,986402131404865678),(1371,8486511142352177471567),(1372,936862535235526801),(1373,36574249190830341827788832),(1375,1040449725651321031),(1376,1630397080600928354),(1377,1117024664621359281),(1378,4464639049123836264488),(1379,111611974123661),(1380,8375664079363223412878),(1381,118761685901462),(1382,32038674276311596202786826),(1383,118211392749710),(1384,4464621032526035189812),(1385,103916399558813),(1386,1441218405373222944),(1388,213308745850927),(1389,123709890822301),(1390,222104838873135),(1391,102816485294234),(1393,96768768655505),(1394,1058449279075868826),(1395,119861331804371),(1396,109413152407694),(1397,1058470171944542378),(1398,8670987648019868377263),(1399,842272098110234792),(1400,7674741838959682371724),(1401,8265069165717538734161),(1402,1121529913046163637),(1403,1040428282691272873),(1404,66498447071048940483936400),(1405,1040448076048335047),(1406,1053944578527313966),(1407,13892706350),(1409,164380478373928),(1410,1878064824006098994),(1411,3468267135425726201894),(1412,11437499272096421175334),(1414,8855495625550381531290),(1415,1089973376687194255),(1416,15503999119),(1417,1693419988063158328),(1418,114363102257303),(1419,127008760971415),(1421,109413756493974),(1422,133055739773139),(1424,1657386792259280913),(1425,123155772080189),(1427,14630527069),(1428,12986944728738331623453),(1429,1085496717980573866),(1431,10469777441),(1432,1080993118353195178),(1433,1121530461661241528),(1434,9150639029324163661929),(1435,20065697802),(1436,2140029502325308669962),(1437,115462278168666),(1438,11812593834),(1439,102816149790893),(1440,16308322406),(1441,15503081578),(1442,134155586650226),(1443,100617260753049),(1444,1040445325658235025),(1445,1094503917571063974),(1446,102816753819818),(1447,101716571013289),(1448,121510666354899),(1449,7969898751338826875028),(1450,837765749569536142),(1451,842269349196808334),(1452,1080977169931051089),(1453,9150666047630171045977),(1454,224308023312483),(1455,4464639043075850993704),(1458,1089950282781990928),(1459,842274846889312426),(1460,127007485984943),(1461,127008761053359),(1462,96768768680081),(1463,842272098177376401),(1464,123709286916241),(1465,11812593815),(1466,13355924648408021327914),(1467,1085466478122492072),(1468,132503232192687),(1469,130304678682797),(1470,7626485627525553365355790273511464),(1471,13577348635934797389872),(1472,13577348635934797389871),(1473,9664077871),(1474,134155586912370),(1475,119853948723275),(1476,11437499272096421175318),(1477,136349643120727),(1478,990912328639144093),(1480,129205167063215),(1481,15906078861),(1482,968375087236792473),(1484,74962366987671961165291689),(1485,1013431426757615773),(1487,981888085410529436),(1488,13872496542763753201720),(1489,102816485367922),(1490,133056142106791),(1491,114363102191758),(1492,133605361385687),(1493,990912328102273181),(1494,1711429987989159965),(1495,134154512908402),(1496,1085463728873414798),(1497,6899906535768945041562),(1498,1058448728514674833),(1499,846779546565165170),(1500,109413756493990),(1501,842274297670369447),(1502,96768767647783),(1504,2039904),(1506,2039920),(1507,1878060425422651434),(1509,28454928443),(1511,8966176069101918019757),(1512,8966176086146227331247),(1513,11806425148020893278240),(1514,842274297670369430),(1515,93694038682141518159069203),(1516,747786514375139103323181146126),(1517,1080965627274182828),(1518,594274089419844137426158207116),(1519,1099011913835569335),(1520,27716730939),(1521,34156102430726847872761873),(1522,12987016787981838319633),(1523,96768768680078),(1524,222657614946376),(1525,299616854793530758437513265170),(1526,36272091640024608841080881),(1527,6126025544605040431963892701560870),(1528,98967926202513),(1529,224306882388040),(1530,12081004585),(1531,101167352037529),(1532,127005942538393),(1533,74962256293718159898493070),(1534,1842038771873669164),(1535,1414224295198384181),(1536,34457559077345613054541851),(1537,940945655496914586780666634288),(1539,50180425800181033961131493015947657256),(1540,108203325476538538166509615),(1541,127007553347729),(1542,1914089222441812010),(1543,4464621024276342235168),(1544,1053956124741853350),(1545,100617126535310),(1546,113811735838895),(1547,129207314809039),(1549,3579087224650907090984),(1550,15053088153034193207368),(1551,11437526291494759424041),(1552,108211921663782136115421222),(1553,100949475365900790123339790),(1554,1855517135364096048),(1555,91276187042908412123127846),(1556,129206173704365),(1557,936862535235256395),(1558,103916131229862),(1559,508958438899179552),(1561,1117012562409168989),(1562,113811266068646),(1563,11812552750),(1565,113260167282749),(1566,108202661326189092844003375),(1567,1058458625931436205),(1568,9150233632238566301712),(1569,842269349196734606),(1570,4169387533112218869792),(1571,12618469225971206258775),(1572,34156139337732942140399648),(1573,131951865233469),(1574,6491118844266153455190125421264910),(1576,96722920708921345050009632),(1577,1062978719843836077),(1578,436900295977967656),(1579,136349911810109),(1580,66498483964537087903039633),(1581,55617266144289887205113992),(1582,1094492919233421465),(1583,65288783476248604570755222),(1584,297140974715045566830726447156),(1585,8855504637700055998634),(1586,111225640025564664534827056),(1587,4243174508307478405146),(1588,26297014516404308202872842),(1589,128658095661223),(1590,126447528566823),(1591,13872496536165609562167),(1593,111829881506892948957519927),(1594,1053962166686457949),(1595,544750745893543643508466991252),(1596,936862535504150543),(1597,108203104088588605979025455),(1598,13651707570481151828023),(1599,11142887365099632590862),(1600,8855491099955487432747),(1602,1080947480969617441),(1603,10201341985),(1604,8855473044873370263623),(1605,83569393999959),(1606,114856808354500720858873916),(1607,56826155070416369027842188),(1608,1094477526070509711),(1609,1117026313419038930),(1610,34155733495850322625019936),(1611,299616854830509825973505589292),(1612,118211392749713),(1613,74962256302714915336290446),(1614,8966085994359584784537),(1615,1040450275608486038),(1616,36574175471425635465281592),(1618,120410953375858),(1619,74962256293718160435437736),(1620,13577312603838504894481),(1621,4280153590688689913918),(1622,1040455771018895529),(1623,8855401009271242760281),(1625,8855328947281171587153),(1626,7895909108658951888924),(1628,74962256293718160435380270),(1629,36574175471422334178689049),(1630,11142342361366476963878),(1631,16644964449),(1633,12618662867560842321990),(1634,53332421574688),(1635,544988887333396512),(1636,1085468127255675049),(1637,6899893027718841974926),(1638,1085484072322023622),(1639,12766200854575686836250),(1640,12766200861180407062554)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563740,get4 s2563740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb72375c5fd0959 0xee447289c309ba 0xa8c196861d0e46 0x1ecc3dd87770f7a) (w 0x35c10389f0865b 0x1dd46078c568def 0x1dca37fc0d71896 0x113206cc75b01b2)) (q (w 0x2f1c4c447018c76 0xa8c3c183210aa6 0x1e2459e81471876 0x1b9437f8c4b035e) (w 0x1b9606b863b0dee 0x134c37584b114be 0x101437246f7895a 0xcb425886f709d2))) (q (q (w 0x12b4240809f0dd6 0x135c25646e581b2 0x35c3928c8c89af 0x1e6c3928bac8def) (w 0x270237fc0d70f32 0x32ac4bb86e30b56 0x1e1438ac3211312 0x18ec37f87790f06)) (q (w 0x100412046ff81ae 0x112c37f81f70106 0x27c240832d0dca 0x2eb2196c6eb095a) (w 0x1ddc3de82dd11f6 0x1bfa372c7b30f76 0x25a426e86e517be 0x1bac19683eb07ee)))) (q (q (q (w 0x1e32196c09f0902 0xfac40446e5813e 0x1006200895e8dd7 0xfc49886510331) (w 0x30fc0a3844717ba 0xd741aa85fd0a96 0x22e446684d70f12 0x12c41ad834f0dca)) (q (w 0x35c19684ad0dd6 0xcb63c984ad09a6 0x1c52258c2b317a5 0x17ec19644d781ae) (w 0x7d4577432d895a 0x19460408a3a895b 0x1bae06b86190f29 0x11a425e80290c0d))) (q (q (w 0x1afc45e889706da 0x35c190838b099a 0x1bfe3cc87430c0f 0xa0a38ac7950f1e) (w 0x1c52256c285095a 0xcb42fe80ad0902 0x7dc36e4715813e 0x1c6e21a8c008e33)) (q (w 0x1ad43cf844d19a2 0x1ca60908ae28e4b 0x1c5638a872b83a2 0x17f438a872b0bad) (w 0x1c944c447158f26 0x1bac1c08385105a 0x16341ff878f01ae 0x1c542fe88cd0f2a))))) (q (q (q (q (w 0x2144af46eb8902 0x17e437547258246 0x209c19d8bea8dd7 0x1ac4cd8425103a) (w 0x1afc1dc84bd0972 0x262441289770d6a 0x1e643cf878b049a 0x1a1406b8c8707fe)) (q (w 0x1e3c2c684810f42 0x1e3439287150dd6 0x1bae2fc8793013e 0x1c0238ac13712ed) (w 0x12043c68701880a 0x25a44e183b9013e 0x266a375c6eb09d2 0x1af42ed445388a6))) (q (q (w 0x1af62fc86ea8bb7 0x2d7a375c6ff0f29 0x1c8c16e85ed0d8a 0x1adc44b88dd126e) (w 0xc8430e84690542 0x28b2362c0d70aa6 0x1cae25384a91736 0x1bcc39185c514fd)) (q (w 0x154c37488e5111e 0xb722e2c0d70712 0x1cac3db85c50cc2 0x1ef43df86c50772) (w 0x13bc24087b30f76 0xa0c35a89c88b8b 0x35c37b828b1312 0x11ac4088a488cc3)))) (q (q (q (w 0x209435a88b30cea 0x25dc3fc87f71312 0x167c56d82f90cc2 0x198606b83b90902) (w 0x1b16269892115b5 0x134c31d8a2d0cc2 0x134e25484a70e32 0x1cac39287a10cc1)) (q (w 0x17142ff86c509a6 0x134e04f832d0d7a 0x1bcc1da82bf1289 0xe2437488e5111e) (w 0xbc26a86f28b8b 0x19243478155128a 0x260429d84e30d9a 0xe24150829d0b8a))) (q (q (w 0x1edc19082990aa6 0x13bc3d987bb0f7a 0x149c3464155831e 0x21c405d815b0bbe) (w 0x167c141828105ee 0x149c11840bb8b36 0xa9c15481030242 0x17ec0aa899b0176)) (q (w 0x21c205dc4810b1a 0x2ee05d85dd05ee 0x141a0aac1150d61 0x2ec118c2f70242) (w 0xcb426986bd013e 0xe242e2865e8177 0x1edc3c482dd0376 0xa663d987bb0f7a)))))) (q (q (q (q (q (w 0x1d840738a2f0fad 0x35c3e087c70f52 0xb74370885e81cf 0xb763f387e90f56) (w 0x2dc02d85d70dfe 0xc8a26ac0ad0902 0xb7426586bf11ca 0x39c26a8c8f01aa)) (q (w 0x26d421180070f12 0x20141ae82f70e4a 0x266c21284510886 0x2ec26e82991502) (w 0x1af419684d30bf6 0xb7606b8481013e 0x1baa191c4550f31 0x120405b805b0bae))) (q (q (w 0x1c3c78283015a 0x132a05bca3b088e 0x115606b87e70926 0x14dc3098c870995) (w 0x24dc35f84550642 0x26c23586b7112e 0x51c191445581ae 0x11440738455050e)) (q (w 0x1c943c480b7084a 0x167c255835506ba 0xa6416e83b907d6 0x134c2fd80bb09ba) (w 0x120404f86bd065a 0xbdc08d8504816f 0xa9c15481030a4e 0x120426e8299016e)))) (q (q (q (w 0x134c2fd86bd013e 0xf8a05bc0bb065a 0x3124379875f08a2 0x6ec1c48553128a) (w 0x1ef43db87890642 0x141a08dc7b30f76 0x1e5214cc2f70dda 0x1e843c480e704e2)) (q (w 0x10942fd84810e4a 0x176c4b840e788a2 0x39c14c42dd83ee 0x17ec05d80b70236) (w 0x1af404f848109a6 0xae45bf40b78f26 0x25dc23486b711ba 0x1ee419085530c3a))) (q (q (w 0x1ecc3dd87bd0f7e 0x1c0205dc0d70902 0x270c1dc80bb0902 0x1af405b84e912d2) (w 0x17ec05dc793013e 0x1fa464284ca81cf 0x35c43084d7111e 0x1f9a08dc4250c76)) (q (w 0x1094228811b04e2 0x1e3c31d84530c76 0x120435e80bb01ce 0xb74042840081cf) (w 0x27c05d878d01ce 0x27e3c980b709d2 0x2bb205bc1af1679 0x584140899b0b3e))))) (q (q (q (q (w 0xa242cf899a8177 0x253c05d80bf161a 0x58419684a90bfa 0xd3c45c40bb813e) (w 0xfac26840bf86b6 0x2ec05f84ab01cf 0x19ea05dc6e5013e 0x36e27380db1736)) (q (w 0x27dc26e8c090f2d 0x1cdc369809f0666 0x12a43cd878b01ae 0x2ec2fe80db0f12) (w 0x1e843cf832d013e 0x9344ae40db8176 0x2e6c3358ada8237 0x175a06dc32d01b6))) (q (q (w 0xb0c16281af00be 0x90c2a0820684e3 0xa9c061810304e2 0x26c22382830516) (w 0x266c1dc859f08d6 0x19d44c486b50902 0x2c1a061c0d7104a 0x14242c581af18da)) (q (w 0x1e7c06b824d120a 0x51c06184250f16 0xd3c61f854b0a8a 0x12ac1aa835b06ba) (w 0x1e24372832d01ce 0x36c2fa80bb0f42 0x2ee06d85ff013e 0x257c23181171939)))) (q (q (q (w 0xd3c61f80850802 0x27c2d380e70956 0x2ee37280db0176 0x1ad40cc894108d5) (w 0x35c31a89890caa 0x36e2fd80ba8187 0x1f1c3e181bb160d 0x42c3d7427181ae)) (q (w 0x3545ee42998fe2 0x1e240618619007e 0x6ec3ca838901ae 0x167c22382710f36) (w 0x1e843c4899b0772 0x321c33640c3828e 0x120406184510f2a 0x30fc2a2854b0f42))) (q (q (w 0x2ec37280bf0bf2 0xd3c1ae835b06aa 0x27c2fa80e70956 0x21442a40bf81b6) (w 0xd3c3728c3f1356 0x36c05d80e70956 0x27e3c980bf013e 0x2ee3b980dd0e85)) (q (w 0x25d205bc0b70591 0x2e1c3cc40bf81ae 0x36e06b836b0187 0x103a06ec0d70e2d) (w 0x35c26740e781ae 0xae606b84ca84e3 0x11aa16ec0d708d9 0x35c23442f781ae))))))) (q (q (q (q (q (q (w 0xcb606b84cc8647 0x104a1aac0d70991 0x35c20a435b81ae 0xf8e06b841086bb) (w 0xdb2200c0d708dd 0x35c1b7436d81ae 0xdae06b836a86df 0x232a1b8c0d706e1)) (q (w 0x35c416440f81ae 0x104e06b88b68823 0x1a0220ac0d712e5 0x35c4cc445381ae) (w 0x118e06b882488ab 0x18d2234c0d7104d 0x35c39b446b81ae 0x11be06b898888db))) (q (q (w 0x17da249c0d710c1 0x35c19444ab81ae 0x9e606b82788653 0x2882264c0d71449) (w 0x35c52a44cb81ae 0x133e06b8be0899b 0x20ba268c0d71035 0x35c41444d381ae)) (q (w 0x5ce06b817289ab 0x7fa26bc0d71409 0x35c53641ff81ae 0x150606b89c48a4f) (w 0x18620dbc0d7036d 0x35c41e459b81ae 0x171606b87268b4f 0x20aa2edc0d710b1)))) (q (q (q (w 0x35c4f245f581ae 0x186606b8be28bef 0x24fa30ec0d71795 0x35c39e463581ae) (w 0x198606b8c2e8cbf 0x236a335c0d71191 0x35c30f466d81ae 0x19ee06b8b068c3f)) (q (w 0xe6a340c0d7115d 0x35c319439b81ae 0x10f606b843c8c67 0x3112346c0d7181d) (w 0x35c63346b181ae 0x1ade06b8ca08d6b 0x241235ec0d71651 0x35c4c646c581ae))) (q (q (w 0x1b9606b88888dc3 0x3252374c0d70e71 0x35c2bb46eb81ae 0x35e06b884a8aef) (w 0x1a5a11ac2351271 0x1ae42494697801a 0x1bfe356835a8def 0x2ee2189c3130f15)) (q (w 0x343484701802e 0x69e0d387888d23 0x1a2a364ca770d91 0x9c221bc4370876) (w 0x238221dc2c91122 0x12c41628243035e 0x2145654717858e 0xe04242832c8e33))))) (q (q (q (q (w 0x1c9e24087a48e4b 0x243a395c0a51765 0x4a40cb472d82f2 0x148c1308a32832f) (w 0x22fc19645238232 0x65e0cb8c068e5f 0x1cde33f86551899 0x3ec122828d0585)) (q (w 0x41c0a4814f0c1a 0x19fc32a819b0332 0x223c1aa42b18562 0x34a39cc42d0926) (w 0x18bc07d473d80a6 0x19fc3918a488c5f 0xabc149846b08c6 0x1d7e459846e8e8f))) (q (q (w 0x34a3b0c1370cbd 0x6262b7818b0312 0x1ac23bac4631849 0x54413c46b18566) (w 0x1e1615184b08eef 0xc3e187830912d9 0xdf23d0c11d118d 0xa2c39347a99092)) (q (w 0x1eae2d689588e4f 0x8ea3e1c3bf017d 0x137c3fc47d184ba 0x1f560e787888fa7) (w 0xd723ebc34f0665 0x2e4c02e46af8d5e 0x200601e8c2a8fbb 0x1e22402c00b06f5)))) (q (q (q (w 0xa43004809909e 0x20563718ac09023 0x1e6240bc4631481 0x1a043d3435f86be) (w 0xbda3d3cbd90f72 0xd344e34819877e 0x72c59f481b8a8a 0x20960b080b69043)) (q (w 0x21ba413c8dd0955 0x20a6255881711ba 0x19b204ec48b0139 0x1ab41ae466d8916) (w 0x20b6582846e9057 0x20be5da81f51749 0x1e22418c9ed08d5 0x18241ec8eb104a))) (q (q (w 0x12aa421c0450036 0x12a462c484992b6 0x8403f888a8953 0x212e24382b88043) (w 0x215607f810103ad 0x264a42cc9370955 0x2bea430c55308c6 0x21341bc837b0656)) (q (w 0x21be1c9832c90d3 0x9c2440c0650c15 0x12541f948838712 0x71465443f38ef6) (w 0x1b6e09786da8ef7 0x27fa444c69d0925 0xc84424488b94a6 0x225e3af85f29093)))))) (q (q (q (q (q (w 0x1a2a451c33d0649 0x166a453c4270856 0x1bfc24948a9892a 0xa4c44b46ff85c2) (w 0x17162d685c4912f 0x11ba2edc1370bb5 0x1ab424948ab826e 0x14f245bc0e7115f)) (q (w 0x17dc3cf485990b2 0x4dc40b48bb8f16 0xe94578837a917f 0x23161e08353008e) (w 0xba40c18adb0075 0x11c00d837b00b6 0x231426d834f074a 0xe944ce434f874a))) (q (q (w 0x72c3c4434f869e 0x23262d68594918b 0x2bda13cc1e904f1 0xf9c2dc48cb839e) (w 0x1c8c14988970bde 0xd3451145b988c6 0x233e0118094919b 0x213a46dc331100d)) (q (w 0x6a60b081a9026a 0x2522472ca7312c1 0x24e0478093062a 0x1cf218ac50b0da9) (w 0x6ec54c473d80ae 0x2ddc0d248ef835e 0x197a479c1f11992 0x247c16548f78712)))) (q (q (q (w 0x1f92165c79d1156 0x29fc3cd48d591aa 0x1e3a47cc7990f1e 0x10bc37584d3120e) (w 0x23ee09b875b0f36 0x23ea47ec1bb1289 0xf6c2fc8791190e 0x54042807f0466)) (q (w 0x24942bd42338f2a 0xd4c01d48fb8f36 0x1740be81648077 0x8ce2fd823286a7) (w 0x1fa247fc2b30925 0x19fc1634901995e 0x2c9c3ca4905826e 0x2d6457987e8920f))) (q (q (w 0x2476483859a9217 0xdda490c75f0f49 0x5842a3492386b2 0x24ce1f783d2925f) (w 0x294249cc1bb0afd 0x1e6a08cc2630232 0x146a49dc67f10be 0x1e41ad493f8606)) (q (w 0xdf41a6837a9283 0x250e00b89ba869b 0x39a4a4c233047d 0x134a4a9c2d90772) (w 0x161447440e581ca 0xbd44af8505001a 0x1594081495b8246 0x321c597898f04ba))))) (q (q (q (q (w 0x257a2b2ca850bae 0x21724aec017002a 0x150c364c2710d92 0x87c1bd837d06fe) (w 0x90c03f8085001a 0x1b224b0c95d150a 0xdfc3c88543085a 0x3c4a18acf06fa)) (q (w 0x1e7c2b289610482 0x13a4542824303ee 0x25742fc840512b6 0x4dc2fe878f0f2a) (w 0x25ec2ef85308acb 0x1752364c8670a0a 0x17fa4adca8509d2 0xa2405482a91356))) (q (q (w 0x24b42d4854310ba 0xdec1be86c912b6 0x7dc0098085001a 0x2a24b0c95d150a) (w 0x2d344b2c1030552 0x2a142a1885d0512 0x904007892d022e 0x256c2ea895d03ee)) (q (w 0x904007812306fa 0x257454281f712c2 0x90408b896492c3 0x24c43ba496583ee) (w 0xa2c4b286970f12 0x150c42e8289169a 0x90c4ae81f7125a 0x48c3644697950a)))) (q (q (q (w 0xdf4439869712b6 0x17544ae81f706f6 0x324234bca8512c2 0x1a5c3c746c9801e) (w 0x15962b281370d92 0x1cfc3a0842f02e5 0x117c46741738e9a 0x9f459e469784ca)) (q (w 0x1cfe21682b884fb 0x8e23a6c42d04e1 0x98411b48cf9292 0x233a4a4c07f022e) (w 0x24f24adc11704c6 0x13f42744961808e 0x320227ec87f079e 0x57c59549658376))) (q (q (w 0x148e0ea852292d3 0x12a2429c2b710a5 0xb441e244a981e2 0xd3e079834e878b) (w 0x24ba4b6c2b31979 0xabc44b492f96f6 0x8d613f8234912f 0x1132325c2b30c95)) (q (w 0xacc628444d826e 0x1cde159873692e7 0x1a5a15bc2b70bc5 0xc6c40145e380fe) (w 0x25d617482d68d2f 0x5124bec04b17cd 0x12c64d4989800e 0xbd44388b69027e)))))))) (q (q (q (q (q (q (q (w 0x1ce0598072931b 0x1e2a059c42d0f29 0x6c436d4993849a 0xa5e14b885a9333) (w 0x1d2c3ef8c230fb5 0x35c3cb47cb8f96 0x44608887888fb7 0x216e26988a91969)) (q (w 0x39a444c8891845 0x121c3b249ab94ea 0x26ce138832d085e 0x1e4c3ca83e50f3d) (w 0x31dc06643e58eb6 0x1e4c3d8878c9377 0x27060ae8b3c8f63 0x26ba4e1c95b0205))) (q (q (w 0x18ec48e49af826a 0x241c37b8cce923b 0x19aa31dc63b0f26 0x33c28149c5826e) (w 0x264c3cf49c981aa 0x1e5c5d0879e93af 0x27ae126849e93cb 0x1ec41eec3dd0f35)) (q (w 0x247648e87948f63 0xf924f6c1c50cd5 0xb8407343e5826e 0x11f458e847e93e3) (w 0x136c3eb854493e7 0x8bc333835c8faf 0x1f1e64487c693ef 0x1ef24fdc3b907c5)))) (q (q (q (w 0x1cc04b49ff8712 0x178c03f82650046 0xdac19f84cc8047 0x9c41c28bf280e7) (w 0x5ac32242b98572 0x5ae13a8273005e 0xcfe3ad825b0f3d 0x2ba1b5c243172a)) (q (w 0x59442e40af8602 0x6000807c8603 0x14122f1cbf116dd 0x16ac28485a512a6) (w 0x1eac4ac86c50f3a 0x124c35687910866 0x1e7c09b84630e26 0x254e5af853890bb))) (q (q (w 0x280e06c82a70bc5 0x1ada502c0ff0bc5 0x944116879b0116 0x474030878b0762) (w 0x4dc06a81050012 0x11b430a81ab008a 0x4dc02285fb0f3e 0x1e7a504c7970eb6)) (q (w 0x282433c4a0f8d6e 0x283c3cb4a098e52 0xc4c04582310bf6 0x1e2c276824b08a6) (w 0x4dc0ef81f103ea 0x19e40e8879b0eb6 0x1e5a045ca0917e2 0x15ec46985090a02))))) (q (q (q (q (w 0x12ac37188dd0a72 0x1e6409b84ed08de 0x16a442e84e8941f 0x1e3c1bf860290bb) (w 0x96c42e88490cbe 0x2943c985fb0f3e 0x67c4928a0f095a 0x19e40458281028e)) (q (w 0x28240d781d10f36 0x28143ad81370f32 0x19a4235408b9406 0x1e2c082824b0452) (w 0xa040ef81f1176a 0x22c4318b9117e2 0x1d6c1378137031e 0x2482045c0d91406))) (q (q (w 0xec02f485d826e 0xe940d980491886 0x17ec48d886080bf 0x4dc4ab81390f3a) (w 0x1e6c5b883ad0f32 0x122c49041398762 0x1e6c15181390f26 0x2e443cc81370762)) (q (w 0x140c02f87731086 0x11ba02fc0d50116 0x168c14084dd102a 0x16ac48d879d03ea) (w 0x4dc2fd875f0bde 0x4e61518799124a 0x247c2ca85fb1235 0x77c0fa879d08de)))) (q (q (q (w 0x218c598828109ba 0x9bc09b818f0272 0x4e65f881c903a2 0x17ec61689d70ee9) (w 0xa2c0d78137033e 0x13a409081ac833f 0x246c3ce85a3008a 0x4dc2fd875f0bde)) (q (w 0x874107828b033e 0x67e0e88bf1124a 0x2ed400d8013011d 0x4e410d8215033e) (w 0x1dcc281805f17e2 0x27d202fc0d50116 0x7445f88281105e 0x9bc0c788631722))) (q (q (w 0x1e9426287948273 0xb0415e845d0cbe 0x23c03a822b13ae 0x6c45986150c6e) (w 0x8343c5846f08da 0x4dc06a81df03e2 0x26e43cb419f80da 0x1b8c3c7853911a6)) (q (w 0x4dc276846f1092 0x6cc2ff41f58f32 0x14ec26e831b15ea 0x2124371878f0a72) (w 0x24943cc813708de 0x17c5028ad30272 0x2943c981f50f26 0x67c1408283028e)))))) (q (q (q (q (q (w 0x4e43cc879b124a 0x22c02f8a0515a6 0xe9c08e863a833f 0x11442181ab0762) (w 0x7d60e8809b014a 0x33401a8b730125 0x7440fa80c91212 0x22c06a806d033e)) (q (w 0x281402f8ad30272 0x208402285688117 0x40c0ad8033031a 0x4e406a808b17e2) (w 0x22e02f8a0515a6 0x19aa049c01b1505 0xe343cd40cd87ba 0x15543fc41398e86))) (q (q (w 0x15f4285850f0a1a 0x1bdc25e419f8afe 0x83e190836c83eb 0x87617084df1359) (w 0x85e04b82170121 0x2d02115c1510c65 0x332107c20f10d6 0x29d435240cd826e)) (q (w 0x15f222ec79b0f3e 0x16c0ec44bd8376 0x9945fc45558306 0x2b6461386088b47) (w 0xada31bc2450492 0x2f5a31dc14f0082 0xd1c29b46a580f6 0x4a4279433d867a)))) (q (q (q (w 0x111420f46f78266 0x2244425475f8796 0x19d41128876902b 0x54423186350cf6) (w 0x137c3dc482f8526 0x10b426948438f76 0x2a3c18782d690c7 0xdc634e8370861f)) (q (w 0x24c21e7c3cf1369 0x902435c3a50746 0x150c0c649f594e6 0x128406289db0a7e) (w 0xdd426d85071186 0x48c0488019009a 0x2fda026c8f500fe 0x21c43c4418d84ca))) (q (q (w 0x21c624387388a7f 0x39210dc21b019d 0x294c41f40e58716 0xb4c53083cd014e) (w 0x209e413857e814f 0x242405280bb102d 0x6ac0d78243108a 0x10ee12d843a9187)) (q (w 0x280e3b487f50fca 0x1fe43b5843b0fcd 0x175c1098a030c3e 0xdf41bf83a30636) (w 0x8dc03f8015162a 0x4dc07f81f103ba 0x6bc463815b028e 0x13b4554804b0356))))) (q (q (q (q (w 0x233c1b1856510a2 0x5411b4213823a 0x15944f9837d04fe 0x474463804b06c6) (w 0x2cd430f87968877 0x2f5458a837f0afe 0x73c3cd84630de6 0x51c09b82130206)) (q (w 0x6ac0d788c702b6 0x21442768aa90096 0x47446783630aca 0x230c21d831b0f3a) (w 0x1594025811d026e 0xc92109c79106c6 0xb961a0817705ca 0x137c0cb829f0f01))) (q (q (w 0xb409482e50a72 0x11ac32a81990cf6 0x81409b84ab126e 0x1d3c1a18050805b) (w 0x1bdc09888a3064a 0xf0c30789170d2a 0x54c14081df0b32 0x20e401681470a6a)) (q (w 0x814237891f0956 0x4dc335828b102e 0x2a9a016c0bb0f3a 0x51c48b82810786) (w 0x20e426f861f0dee 0x146237891f0956 0xa2c40b82050f2e 0xb43c8879d0cd6)))) (q (q (q (w 0x119405287910176 0x1443ce402d826e 0x5940b48791032e 0x8141458285028e) (w 0x1e2411188170cd6 0x2be2028c46b0caa 0x2ec250847b1266 0xcac02880d50bae)) (q (w 0x88c01689f30636 0x13b455488ff0c42 0x159409b82130f12 0x84c3c48b8306c6) (w 0x17644ef402d8f32 0x24b42c2800d07b6 0x48c17a8aab12f6 0x103a028c331133a))) (q (q (w 0x2ec3a187730372 0xb419889f3014a 0x159409b82130f12 0x9fc120402d86c6) (w 0x13ac00b80150a9e 0xcc4028892d13e6 0x14602383630aca 0x6c0a081f104d9)) (q (w 0x4a600c8241047e 0x4c63f48b5b09a5 0x10b404a82650f0d 0x216c1f9807f0036) (w 0x1c8c23c8bab07de 0x9c4212859b08c6 0x1792109c493111e 0x6c132809507f6))))))) (q (q (q (q (q (q (w 0xb3c27d429f80fe 0x1e4414f83ed1202 0xb3e212895b0a5a 0x12f4102816f033d) (w 0x217c4b681bb0d62 0x64082811d0f12 0x4c410f807f0036 0x11ac32a867f059e)) (q (w 0x12ac49b84630de6 0x124c447827107b2 0x1fd414f8768833f 0x281c216842f0a12) (w 0x67c3f787cf0fe2 0x1094109831b06e6 0x223c1d0804704e2 0x213423186f30926))) (q (q (w 0x2aa41bf83a7074a 0xd8c09b856509da 0x1e240a387a0833f 0x1f9c46a84bd0a72) (w 0x2aa430987eb0fd2 0xfa4048421389da 0x6c5c6806f059f 0x35433c850300fe)) (q (w 0x24dc109884d033e 0x4dc23186f30956 0x15941bf83a7074a 0x140c2cd419f86c6) (w 0x84c0cf848114a6 0x118c25586f3126e 0xdfc1d383a1074a 0xd8c2b28051026e)))) (q (q (q (w 0x284c4c0879a833f 0x12ac0f8831b126e 0x234c48889f300c2 0x29400d808b0f32) (w 0x3545978c870f2e 0x1f9c46a89808427 0x9dc23d42e58fd2 0xb9213bc4a109b6)) (q (w 0x51c49b872b03aa 0x6c30f80610956 0x9dc33c87e70fca 0x4dc05289f30636) (w 0x1442768aa9008e 0xd8c2b2879d01aa 0x299400d82b485cb 0x84c172850301b2))) (q (q (w 0x2aa4023813701aa 0xd8c2b2805109da 0x2012109c02d033e 0x27bc1a942e5808e) (w 0x11c58d8872864b 0x1e244b982430dea 0x4dc235867f008e 0x90c53982368683)) (q (w 0x2c540e681af102e 0xd0408e81ab1886 0x9da1a0c047026e 0x17f41a080a501e2) (w 0xb40cf83630aca 0xc9414242778426 0x20c40d7828b0356 0x5411f8243102e))))) (q (q (q (q (w 0x4dc1bd80170016 0x67c02880a5008e 0x162a192c213005a 0x14bc40b81af0fba) (w 0x3d411f898f0486 0xdec15a8017002a 0x4dc4b085f913aa 0xb942768aa9008e)) (q (w 0x1c0207ac3630aca 0x11c0cf837b0486 0x304c3c442b5805a 0x205c33f81af12e6) (w 0x9dc19280f508d6 0xad402381370426 0xb60168051033e 0x12ea028c5df119d))) (q (q (w 0x1f7c3fe80750866 0x1aa43b681df0ff6 0x50c4c78867104e 0x1614420893101fa) (w 0x48c028850906fe 0x20f45b285ce81eb 0x1c2c399867f0e26 0x1acc191419f9192)) (q (w 0x1fb461983bf11d6 0x67e0cf87e30eae 0x1fac475842d1029 0x67c3f087550ffe) (w 0x13405d419f8bae 0x764498881701aa 0x9b40cf85fd0782 0x50c5a681df14e6)))) (q (q (q (w 0xc6c2a182410486 0x2a8c002800d07b6 0x14407a88e9133a 0x13b442887890f22) (w 0x2aac554850909ba 0x159409b812305ea 0x29ca026c02d06c6 0x3437889db12d2)) (q (w 0x1614168893d05d2 0x13ac2ef852b0a5e 0xb40a183630aca 0x256c29640f5809a) (w 0xdec18885850a52 0x13407a83db0e02 0x154425e879a81eb 0xdfc2758a7318a6))) (q (q (w 0x118c379878906f6 0x26a41b18565026e 0xb41a6833710a2 0x1341ed870106fa) (w 0x45c4c48bd4833f 0x3d40ec819f01fa 0xb41a6833710a2 0x67e1ed870106fa)) (q (w 0x1c11c814514e5 0x16244b48bd51776 0xdec1be8337033e 0xb41ed8701069a) (w 0xd8c2b2804d09d6 0x7c44d840f581ea 0x47442888450f52 0x1ba462041458096)))))) (q (q (q (q (q (w 0x1ba43a5419f9322 0x1e242eb8795033e 0x4dc2fe85f9028a 0x246c4f2419f8486) (w 0x1c4c3ce81d98f36 0x175a0f8c13708c6 0x1d140f888170bf6 0x3d4121819f028a)) (q (w 0xd8c2b281370f22 0x1f32026c04d005a 0x1f9207ac49309a6 0x5163e787f50e9a) (w 0x29ca071c0e30e85 0x67e11f82410286 0x7c63f6883b0fd1 0x1d9a109c3630ac9))) (q (q (w 0x4c43f287ed1976 0xe9433c821f09a6 0x1e24026837f074e 0x96c0f84131826e) (w 0x325a0f8c7ed0ece 0x17443fd817107ce 0x174c65d8a15102e 0x1c4c235867f04b6)) (q (w 0x134c208834508c6 0x2912136c1370f3e 0x1ac45c085770722 0x1d943b8876d0906) (w 0x134c208834504da 0x4dc23186f303e2 0x7c610f8679005a 0x1f943b4825b0aed)))) (q (q (q (w 0x87c0f887f50fe2 0xe520f8c1370cf2 0x208c16f83470b5e 0x22540dd80d71702) (w 0x35c0bd8b8084db 0x1db421884290376 0x1e6a0bdc1370ec6 0x9de219825b0d6e)) (q (w 0x1d943b6817b04d9 0x1e743cb879f04ee 0x1c4c0f884c10f22 0x23fc23186ad0de6) (w 0x4dc3c4804d009e 0x5ee016821306c6 0x22bc44a82d906f5 0x82c39041f1826e))) (q (q (w 0x1b14242848302e2 0x1044418881708d2 0x4dc0f887f30fd6 0x16c441b41f184b6) (w 0xc0c1a28171036a 0x205c23486c507ce 0x1f6420884d31062 0x7c43c8420b8fc2)) (q (w 0x4dc33c821f0416 0x96c016804d008e 0x5ec2fe879f0eb6 0x4c610987890262) (w 0x1ab43ca842d1985 0xdec16c879f11fe 0x1e4c0268047074e 0x84c3c48791005a))))) (q (q (q (q (w 0xd3c030417b8bfa 0x25d20f8c3a501e6 0x9400c8aa507ea 0x15540eb81350042) (w 0x6c0f8807f00c2 0x1fc5ea41f1808e 0x19fc0d782c90486 0x7c406a813708d6)) (q (w 0x82e098804d02f6 0xa2c1058179173d 0x4dc01681af0cd6 0x5ec0f880ed01aa) (w 0x26720bcc131009a 0x5f4142403b8076 0x5e402e803b030e 0xb40f880ed0152))) (q (q (w 0x134023801b02f6 0x6ec3ed403b8262 0xdfc02ec79b0f3e 0x4dc3c4817b0076) (w 0x87c32680f48077 0xe9c1d288410cf2 0x2aac09b802d06fe 0x48c09480751692)) (q (w 0x13401d82f5008e 0x134023803b11d2 0x19e447288168077 0x1d740d581af1886) (w 0x134023803b023a 0x2c544fa40f5826e 0x310c08e875d074a 0xec02680f5008e)))) (q (q (q (w 0x29cc12e823681eb 0x3d403f8129921a 0x231c3ae81ab1886 0x134023803b023a) (w 0x213422f829e8077 0x3d60238943069a 0x3b446b82d31329 0x211a098c097012a)) (q (w 0x11c07a813108ae 0x13400d8b4912b6 0x1c0403f823b119e 0x1fa20bcc03b04ca) (w 0x1bcc2a889b3097a 0x23fc2318c53111e 0xdf433c837f066e 0x21cc2fc8943069a))) (q (q (w 0x1c042758bbb0f22 0x11c0168a85119e 0x1e240bc803b009a 0x17ec33c402d826e) (w 0x17e449d846a82f7 0x4dc3c4802d0486 0xb601d817902f6 0xb409180511555)) (q (w 0x97c5f8402d8076 0xb408e81ab119e 0xb602680470076 0x4740168b550205) (w 0x104c3ca403b8096 0x2402026c77d134a 0x5cc4d2804d13da 0x248c01c41738f22))))))))) (q (q (q (q (q (q (q (q (w 0x2ac0b98c8f158e 0x1c0407b892d0556 0xec09d81cf0eba 0xb40b38b55026e) (w 0x12c08e81ab035e 0x14c064403b8cf2 0x6ac0ee8b1500ae 0x8fc61680ff0096)) (q (w 0x47412f82390422 0x24b40558b550bf2 0x12c08e81670e02 0x14e016803b04be) (w 0x14c0268c8b0f29 0x6ac0d78791026e 0x97c380892d0cf2 0x47401681670076))) (q (q (w 0xee08e818d0096 0x12ca026c4d10f6d 0x25404b83f90182 0x24132807f08be) (w 0x63400b800f069a 0x1fc09880f480a7 0x5c08b812304ca 0x1ec402640578012)) (q (w 0x8c599859d08f6 0x15c47183b70e8a 0x17e44d4821103fa 0x254029894306fe) (w 0xb422f809701aa 0xec00b800f069a 0x99403f818d0012 0x136016878c8047)))) (q (q (q (w 0xa4c029c6b10f35 0xec3c4804d00af 0x136413879a8077 0x20ca04ac00d0de9) (w 0x109409b84d30bf2 0x17e42fd803b0e32 0x3260428ace8183 0x17ec01d80851931)) (q (w 0x17ec3ca80c10bf2 0x8c22887188077 0x8e2fd803b0cf2 0x219442688cd0bc1) (w 0x35400d804705e6 0x316a01dc07f116a 0xfc439e40c184ba 0x16c426806f0122))) (q (q (w 0x3d654180330302 0x6403782e908c1 0x40c08b8021004a 0xec28180c101ea) (w 0x3542eb80470036 0xb3a010c07f0046 0x30543c4402587de 0x3d604289508077)) (q (w 0x16a2010c0210cf1 0x72c0d240f783ee 0x1c0a08bc11d02b6 0x15d444b413183be) (w 0x140a0b9c4d10b36 0x116c57241798bf6 0x2dcc3c4417b8692 0x6bc0dd89a282fb))))) (q (q (q (q (w 0x72e0dd8816830f 0x134a0f8c0ff1299 0x7de0dd82b31052 0x2c440d585870a01) (w 0x324c4cd420b8242 0x84e0098b168423 0x87e588812117f5 0x9b628081431561)) (q (w 0x16d423483e10bd9 0x19d416189dd0d16 0x15ec28a84630e46 0x253a13bc4630de6) (w 0x4dc30b429f937e 0xb0c2b985ee856b 0x9642e5871e859f 0x224444142df84aa))) (q (q (w 0x1fc4e742e590be 0xd066318546864b 0x1e6a1a1c92f1661 0x7143a8434989ae) (w 0xd4e2fc879e869f 0x1f021b9c6b90645 0x16e20fac7e703ea 0x1a3c2c783958e1e)) (q (w 0x154c14a853909aa 0x11ac30d861d126e 0xfa6157829310c2 0xe56157868f0729) (w 0xfa42c78c610af5 0x237414a853909aa 0x11ac30d861d126e 0xabc149886107ce)))) (q (q (q (w 0xfa62a98897068a 0xd141f4830313d1 0x21dc32f857b0492 0x11ac33f861d11ba) (w 0xabc149886107ce 0xd0a157c553112e 0x10b435e434382c2 0x6f441a886e87d3)) (q (w 0x6d412b8816837b 0x1204397836c84af 0xfb623f847b0636 0x22a4418862d015d) (w 0x2be24a84930dc2 0xfc6009800d109d 0x25021f9c2510459 0x99c11043f58866))) (q (q (w 0x99411d422180da 0x2184104883087f3 0x20c2104c68f13ba 0x6aa1fdc9dd049a) (w 0xb9c1cf4413974e 0x4fc09a8504873f 0x253c1cb8aa2826b 0xa040c08b66827f)) (q (w 0xe5e08f81a50e0e 0x51c23e87270509 0x154c4c085390636 0x10ee09b85a68867) (w 0x169222dc5ad10c1 0x15fa1f5c3f707d6 0x266a1fbc5cf0582 0x2ef4139446187aa)))))) (q (q (q (q (q (w 0x7a4334861b1612 0x11f65a5879c88f3 0x7a4584819104e5 0x12162a888968907) (w 0x134a259c87f0f39 0x134c3ca44bb826e 0xee435744d3826e 0x13ee489827289af)) (q (w 0xee426e85910ce1 0x27c18589568a03 0x25dc2f385268617 0x4dc25589370a6e) (w 0x2ce442c45298642 0x6a466543218642 0x22fa0d4c16115be 0x14d64eb852b87ba))) (q (q (w 0xe1c2bf82c10d89 0x155623186f30a2a 0x95412c8a011805 0x29d445b45858586) (w 0x26fc197899d0772 0x1364212813701a2 0x140c22587910782 0x1a3c2c2458f81b2)) (q (w 0xb0447d45918d16 0x1c8c2c885150d8a 0x16d42db86750de6 0x163c3cc886108c6) (w 0x4dc21283c10676 0x5e43cf879b01b2 0xcee3b985030546 0x16441bf85150af1)))) (q (q (q (w 0x1e94240849909b6 0x16dc33a86f30e46 0x249443084630b6a 0x163e151879b0f32) (w 0x1e443c784310aa9 0x255c26d8ba9074a 0xfda2d2c0d505f2 0x136c2c8837f0b6e)) (q (w 0x29242408499092e 0x19d437987230b4a 0x35423684631026 0x3443cb850b0546) (w 0x35409b833b0b1e 0x5e43cf879b0176 0x275a068c7730a06 0x209c16183870aca))) (q (q (w 0x29243c485150376 0x1e3433a872300be 0x1e4c245809d08c6 0x1e6c3cf82a301a2) (w 0x2ec09b81790ee6 0x1e3202fc5030bfa 0x604505409d90ee 0x2cd43fb40d18306)) (q (w 0x7a4122816a82f3 0x16340fe4183825a 0x7ce0f9879c83fb 0x1e72161c5bd0f39) (w 0x1634276433b89ce 0xfde2cf879c870f 0xf520fdc58d03f5 0xf2c3ce43d58b1a))))) (q (q (q (q (w 0xf361e6879c8797 0xf5a1e9c58d07a5 0x16743ce43d78b1a 0x12662dd879c8917) (w 0x13aa273c58d1255 0x25c43ce44eb8b1a 0x163e4af879c89db 0x1e722cec8ad0f39)) (q (w 0x163452c459f950a 0x169e57a879c8b4b 0x1e722d7c58d161d 0x16345b245b990f2) (w 0x16f64cb879c8b77 0x1e722e5cba90f39 0x29443ce45d38df6 0x177e5cc879c8bb3))) (q (q (w 0x1e722f0ca810f39 0x2a243ce461797a2 0x18b65e7879c8c43 0x1e722eac5d50f39) (w 0x31743ce45a98b52 0x1a462c686908ce3 0x1e7225fc58d097d 0x163428f4405880a)) (q (w 0x27e04f879c8a3f 0x1e72354ca8d0f39 0x46c3ce44ad895a 0x1abe4b1879c8237) (w 0x23b2359c58d0df1 0x29f43ce46bd8b1a 0x15962b2879c8deb 0x1e7208cc1190f39)))) (q (q (q (w 0x163451e466d8cda 0x1bee2c68aac8df3 0xb2a27ec4fd0f39 0x1b243ce42cb8b1a) (w 0x1c064ae879c8d93 0x27ca387caa10f39 0x19343ce471f8b1a 0xc06180879c8c9b)) (q (w 0x273a107c20f0f39 0x163419247218b1a 0x1c9e4b3879c864b 0x1e72397c75f0f39) (w 0x3dc3ce42118422 0x29e053879c81ef 0x1e721e7c3cf0f39 0x163423043eb87d6))) (q (q (w 0xc2e185879c88c3 0x236202fc05f0f39 0xfdc140458d81da 0x1cf62c38ac28e67) (w 0xcd23a2c4df16e9 0x92c418474f994a 0x12ac26f8c0c8eab 0x1d7609b88488eaf)) (q (w 0x15f23afc1370925 0x1d8e3cd87951066 0x1d962be893f0af5 0x260a3b3c1370a4d) (w 0x7a43bb47698712 0x2ebc2d584688ee3 0x1e060c082aa8eef 0x2eaa10ac21504d5))))))) (q (q (q (q (q (q (w 0xcec1a14787865e 0x1e86243859a8f3b 0x104e02483a70825 0xcb23e0c24d0f3d) (w 0x8a23e6c67d111e 0xcc03147cf821a 0x10b435b41d383a6 0xc26184898a8fb7)) (q (w 0x149a3eec243093d 0xb12293c3bd07ce 0xefc41647df849a 0x1d5e2a987568fc3) (w 0x2e323f1c16f02b1 0x21425f47e58942 0x1fae18d8978897f 0x2e2a3d8c8330f61))) (q (q (w 0xf8a3f6c07f0046 0x4dc3f687f3915e 0x1fb63c883b900ea 0xcfa026c86b0099) (w 0x106438c47fb8bf6 0x32c05d44198fda 0x72c3de40cb81aa 0x25ec1e682d68fdb)) (q (w 0x24b404a834d070e 0x124a3ffc00d0a0e 0x3cc26d48059056 0xf7406b40f3874a) (w 0xdfc1d283a30f36 0x4dc3cf8797012a 0x17ec00a80130ffe 0xb4c2fc83b6902b)))) (q (q (q (w 0xd3440a809507a6 0x14b2414c015001a 0x99c422452d8b7e 0x14b629685e51822) (w 0x24440b2810103f5 0x140c4b941658df2 0x90c04682671376 0xa64523408d8bca)) (q (w 0x142449c87970fee 0x14b43c48165011a 0x11b433f86f30da6 0x20a41d3846b08c6) (w 0xf4c27382d307de 0x20544968013026e 0x11c423b809506fe 0xd34043845f06fa))) (q (q (w 0x23620c8015001a 0xa2c2f2848b0505 0x205c4f687bb0486 0x1d443fb834f09a2) (w 0x70462a859a82cb 0x1ebc3a987e90cd6 0xf74235867f0cbe 0x175c17c837f026e)) (q (w 0x249c18885d702ca 0x2341e682d7109a 0x24b4043813708be 0x11dc04a834d102a) (w 0x1064006801506fa 0x1e7c05987f2811b 0x1e441dc8075026e 0x4c3ff808d102a))))) (q (q (q (q (w 0x237c1a4408d802a 0x2ce3cc87430f36 0xd2c285850d087d 0x15f42bf83e30646) (w 0x124c37986ad0d72 0x1e6c3c983dd08c6 0xdfc26083b90f2e 0x2243c88137012a)) (q (w 0xcdc23e831b07b2 0x3403a808706fa 0xf5c00983d105aa 0x59620c8015011a) (w 0xb4c0b283b70129 0x59604683d105aa 0x1e4c09b87eb06f9 0x5942fe81c18f2a))) (q (q (w 0x23400680150772 0x541dc81c082cb 0x2d440798015801a 0x21c046816515ce) (w 0x3449640878832 0x56043841b002a 0x236043841b133d 0x7a40a386f90f19)) (q (w 0x1c1437185990a7a 0x1e5c236846f11a2 0x4c4d0878b0f32 0xe1c046831b08ee) (w 0x10641dc8137194a 0x1ea2046c015010e 0x21c046841b001a 0x264c4f24015802a)))) (q (q (q (w 0x4dc1a4408d8f3e 0x1ea4508837a81e7 0x24c406b879e82cb 0x5920e0c7970f36) (w 0x54043841b001a 0x6bc4d289c482cb 0x57401c8c350196 0xe744aa83a5035a)) (q (w 0x2ac42788a107de 0xd341be892d109e 0x4dc026403986f6 0x141428483a306fe) (w 0x1342fd81c0809b 0xe941d180390f12 0x594006837b06fe 0x21c20d81370026))) (q (q (w 0x275c0e54013802a 0x12bc5f240158f36 0x77c5a24039928a 0xe61c98038809b) (w 0x1e32043c3d5013d 0x1294043409f83d2 0x1e41f9408785aa 0x19ac1f38bec80f3)) (q (w 0x32e43089211062 0x175a0b2c3dd1119 0x2eec46741c18116 0x327a14cc10104be) (w 0x110c188c9cd0026 0x2da42c488e88693 0x2a3c66643938096 0xe76198831105e2)))))) (q (q (q (q (q (w 0x6aa1dbc16d1599 0xa644e141cf839e 0x45608a81ce8533 0x73e22c818103ad) (w 0x18c10381af0ee9 0x29434880050d92 0x3fc07e82ab17ba 0xacc0c7828b039e)) (q (w 0x17f40788449006a 0x282c42a845881fb 0x63c07885fd01fa 0x20c2078c03505aa) (w 0x4ec0a0805901c6 0x167c081824304c2 0x2f415382a90d92 0x4dc5db828b016a))) (q (q (w 0x2f60e481a2816b 0x136a07ec8f10501 0xd5c60b41418942 0xcb20d1c9f90662) (w 0x57c5dd41cf8702 0xace1d386028557 0x1e2216ac7b10f29 0xa7c2e541cd839a)) (q (w 0x104300429f994a 0x13c417e85cc86af 0x4dc23643d38a22 0xf5e4598a9e87ab) (w 0x2234162812d0401 0x80609b867f0c36 0x1d521ecc6df0a31 0x42c03c43f3826e)))) (q (q (q (w 0x4dc0cd4419826e 0x66609b81988337 0xb220cec1370339 0x4dc16342c9826e) (w 0x8b609b822c858f 0x8a2162c1370589 0x4dc1174229826e 0x103e09b840e845f)) (q (w 0x25e2208c1370821 0x4dc4bf441b826e 0x105609b8414887f 0x1152224c13708a5) (w 0x4dc2314453826e 0x118e09b846888ab 0x11aa234c1370e61 0x4dc255446b826e))) (q (q (w 0x11be09b873a88db 0x2aea238c13715a9 0x4dc0ff447d826e 0x122e09b859a83ff) (w 0x43a249c13717dd 0x4dc30c410f826e 0x12be09b861e8957 0x12d2273c1370cf5)) (q (w 0x4dc35b44b5826e 0x146609b8c0689e3 0x1b82296c1370d89 0x4dc3754589826e) (w 0x15de09b85768b37 0x2da06bc13701ad 0x4dc05f40b7826e 0x16fe09b87c2817f))))) (q (q (q (q (w 0x1c5a0cbc137032d 0x4dc39c4619826e 0x171609b85c48c3f 0x218232fc1370dfd) (w 0x4dc42c466b826e 0x1ade09b88248cf7 0x216a362c1371151 0x4dc41646e1826e)) (q (w 0x1bfe09b88888dd7 0x20c238bc13713d9 0x4dc4e84731826e 0x1cee09b89f68e73) (w 0x18da352c1370d49 0x4dc12b4637826e 0x17609b805c84af 0x7d20dec1370379))) (q (q (w 0x4dc0e541f5826e 0x5ce09b81728397 0x209a3a9c13710e1 0x4dc1674755826e) (w 0x9de09b8276859f 0x3923d8c137105d 0x4dc05740e5826e 0x7b609b81ec815f)) (q (w 0xc823e1c13711ed 0x4dc1044321826e 0x164609b85908413 0x218a2c2c1370b09) (w 0x4dc22d47e9826e 0x19de09b867688b7 0xfea2aac1370aa9 0x4dc00a43fb826e)))) (q (q (q (w 0x2ce09b80b2802b 0x1f6a3efc1370fbd 0x4dc3ab47db826e 0x1fae09b88048eaf) (w 0x1dda3d0c1370f41 0x4dc2054777826e 0x1dd609b87748817 0x149a3e7c1370f9d)) (q (w 0x4dc3f64527826e 0x1e609b80788fdb 0x1f82065c1370195 0x2d43574137826e) (w 0x34608080d0816b 0x8f23f0c1230b49 0x210407f814303fa 0x1e340dc84d08287))) (q (q (w 0x6e463f47f38e86 0x27123ffc7890e86 0x26940294805835e 0x205665f879480a7) (w 0x122a40bc7850ee5 0x142405948259066 0x1e5436287728167 0x209e652847a8d8b)) (q (w 0x1d7a414c01b1199 0x20e4236482b8d3a 0x83c3e5482d948e 0x1d7c34e87910272) (w 0x83e5c584f08273 0x16023e5c3dd0139 0xb441994581808a 0x67c2fd8c290a62)))))))) (q (q (q (q (q (q (q (w 0x13ac28285fd135e 0x2bb40b086c9034a 0x12c0068011023a 0xb463f08562833f) (w 0x1f86006819f0e41 0x38c3c780b10271 0x17f41ed82430a56 0xf40cf82d10fc2)) (q (w 0x12c022800d0022 0x67e121852a8273 0xdb434f867f0f95 0xcbc1e084db06fe) (w 0x5740d28c290636 0x2ec4c784a10206 0x67c06a80e30f1e 0xf6c120824303e6))) (q (q (w 0x3401e811d0bfa 0x57609c804b008a 0x5760ae800d0e41 0x332447980fd0205) (w 0x14aa07ec11d022e 0x90c5a7872b0176 0x114006813901fa 0x3f61ed815d02c2)) (q (w 0x4e60d5890f047d 0x2d5409c820d0481 0x3f4427823f023a 0xcfc04e4139823a) (w 0x6bc2fd84550cea 0x213c09c807f0356 0x9d207ec11d01fa 0xf1a09cc273005e)))) (q (q (q (w 0x1a7435689d7082a 0x57621687530ebe 0x186c5c482bd04e5 0x7a41ea846b0c2a) (w 0x67e2a9875c82c3 0x27120d2c4c30b7d 0x1d7a057c2a3015e 0xfd213ac2e106e2)) (q (w 0x2b0a168c76d0f8e 0x20c19f436d8bba 0x146e182851a86e3 0xb1c1648883040a) (w 0x5dc2eec6750d7e 0x66a390c57f0afa 0x6c10b47c7820a 0x18541ea47cb8102))) (q (q (w 0x14243e4836e8fc3 0x20be3af87550d3a 0x83610c820d175d 0x105210cc98d0f11) (w 0x1cd23dfc7bf04a2 0x25ac20f47358102 0x214c3cb4407880e 0x113c0408b529063)) (q (w 0x1841ac8058906b 0x38c0788afc80b3 0x172c225894f053e 0x2e344138947079e) (w 0x2072030cca500be 0x18433c85d71052 0xf3c2e580d50d52 0x294c227867880c3))))) (q (q (q (q (w 0x17c2e580611736 0x140c1e28a5280c3 0x204058429f8cf2 0x12844ab80d905da) (w 0x3c446c429f853e 0x11442a878900e2 0x11042fe805b00c6 0x364071894f006a)) (q (w 0x35414f84db0896 0xd410d84a886b3 0x1e2c13c87be8437 0x26c05280070b4a) (w 0x40c0d681470436 0x1422c80d103ae 0xd41ac801d0012 0x11044a780d901c6))) (q (q (w 0x136c212844b0eb6 0x18406a85fd0bf6 0x2dfc55b4359853e 0x11dc1b085510afa) (w 0x4400789b50a0a 0x1e9c0608102879f 0x13ac3cd894b03aa 0x3c0408505079e)) (q (w 0x61422a86f30022 0x19544da847706c2 0x1e7c023878f08d6 0x1e24052806108a2) (w 0x16c01e81af008a 0x207401a8063053e 0x19e400d80d50a06 0x2b0a0c2c3590bae)))) (q (q (q (w 0x11dc1b081850b06 0x18c228829f136a 0x140c40e803500b6 0x175c33c801b01aa) (w 0x116c3cc418586b2 0x140c3c383cf8f36 0x40c0ea87810516 0x1634067806d0302)) (q (w 0x1e7c01a8063030a 0x18406a8451103a 0x175c00d8503053e 0x33a030c3590cf2) (w 0x240a067c06314c6 0xcc16b810305da 0x111c02d4033806a 0x25c0378033030b))) (q (q (w 0x6c03087cb0122 0x19e428185d70102 0x612030c0d506b2 0x2b6a14fc0d50036) (w 0xa7c2eb84db078a 0x7c0c2429f81aa 0x19e407184db15b6 0xc2a0c2c0d5053e)) (q (w 0x7c18c865708c2 0x136c2538adb05da 0x18406a867901c6 0x2b6c0628834803f) (w 0x1bc01940c589b6 0x6c3e580970122 0x7c04080c50bae 0x101a00fc0d5030a)))))) (q (q (q (q (q (w 0x36405d80810036 0x46a00fc0d5003e 0x66c3278a13062e 0x6bc01e87970216) (w 0x1a442eb80450f12 0x1cd410a80d28067 0x754081806d0182 0x18c228808103a6)) (q (w 0x207401a80d50036 0x7c22585d70a06 0x8fc05580ce818b 0x1414019878b0d92) (w 0x11443cf80810e7a 0x1843488011001e 0x26d404380c510aa 0x16c0228063008e))) (q (q (w 0x207401a80d50036 0x7c22585d70a06 0x3c403884a88067 0x18c022878910aa) (w 0xd45cd844100b6 0x7c4a785fd01c6 0xcc06c80d50cf2 0xce42b4836080b7)) (q (w 0x40c10d80ab109e 0x1422c80d103ae 0x180c02d801d0012 0x253c5cd80350bfa) (w 0x19e406c80e30882 0x354030801f0066 0x38c05885d6803b 0x108200fc0070016)))) (q (q (q (w 0x6c33c8b710882 0x740058007003e 0x1d7c34e80da800f 0x108427582d9138e) (w 0x2e00e837f1476 0x84c22a871303b1 0x246c3b3401f870e 0x81c00f881b09ba)) (q (w 0xfbc0c4800b010a 0x266c1dc83c90796 0xec456d84410f1e 0xeb45b883a9074a) (w 0x35406c80e30bf6 0x1cb40d6400b803a 0x20ac1b7401f8356 0x5c00f8789007e))) (q (q (w 0xdfc058844705b2 0x22843c78217012e 0x204048806f16e2 0x7400380d50896) (w 0x20422584070016 0x2e00380d50016 0x159c3cc87610f35 0x6bc09d8bdb121a)) (q (w 0x233400b8059003e 0xf14223842105ae 0x25c048806f0756 0x741bf80d50f96) (w 0x2042eb8503000e 0x17fa003c00b0cf2 0x175c22283ab08a2 0x740058679000e))))) (q (q (q (q (w 0x2e2128310800f 0x1e7a00ec1bb0f61 0x19fc2354033879e 0x1662448584806b) (w 0x1243c4405b8582 0x116022878880c3 0x1e22031c2c116fd 0x12042ed406f83a2)) (q (w 0x21e16785ce80e3 0x17ca048c477066d 0x15ec07d84c502e2 0x293456286890af2) (w 0x179c2bc40ab8b6a 0x173405583910c3e 0x1bcc389824f048e 0x22ac22a852d1166))) (q (q (w 0xbd444940ab885a 0x89413940b19816 0xd5c30486370292 0x92412282bd0562) (w 0x9c2062c6550582 0x2fcc453835b05f6 0xc433d40cf8922 0x56c3c440d1805e)) (q (w 0x36608b878881a7 0x1e2206dcb570f11 0xa4c1f940f182aa 0x8bc0ef8500822f) (w 0x11f209dc10b187a 0xa3c0cb41498526 0x56e10f878882ab 0x104423185eb0e61)))) (q (q (q (w 0x2dc3c4417184b6 0x6160d48788816f 0x1e220c4c6b70f19 0xf3438741978f3a) (w 0x6ae35b87888353 0x1e5c3c7846f0f25 0x1a8c26441ad8f22 0x1a6c265848d070a)) (q (w 0x11b420884bb0d56 0x1aac1ea41d587aa 0x60e15d818283af 0x329a10ac26718bd) (w 0x15dc3cd421b8a3e 0x1f6a10fc79f13ae 0x14a2123c79f13ae 0x23443c98799077e))) (q (q (w 0x60c24f42678f22 0x226422a867509a2 0x9c633081839156 0x32a0c4c9eb0311) (w 0x7244e0429f8526 0xb3e28580aa8577 0xbb6483829310b9 0x1b1217dc90702e5)) (q (w 0xa4c20b430b8b42 0xce631e87ce862f 0x8a21abc9e109c9 0x25940cd435983be) (w 0x2c3c8435b833a 0x41401e840a8017 0x104a1c2c50706f6 0xc443c841d183a2))))))) (q (q (q (q (q (w 0x4fa1d2c425085a 0x15fa09fc31105e2 0x59a1d4c3890bba 0x1244196411f823e) (w 0x10dc15c41678702 0x59c1298611065b 0x86e10d878884a7 0xdfc55585090a81)) (q (w 0x2a521d6c5ad182e 0x50a1d8c9571136 0x20fc0098c170bfa 0xcc41d881231556) (w 0x294c17c87468287 0x305a17cc5030902 0xe841ba43b1874e 0x6c01242e785ce))) (q (q (w 0x149c0f28b7c804b 0x133c38985ad0b2a 0xae20f2c3d50e0a 0x59c4c3868b086a) (w 0x12602488688573 0x73a0fac1f50fb1 0x3ec3088689091e 0x26c53041cf8536)) (q (w 0xb8e31c82e28537 0x331421a843913f9 0x115439184870f42 0x5342ad8538878b) (w 0xf3e2e087888797 0x172a0f9c1f30fa1 0x305a1f7c883084a 0x3221f9c74d06fe)))) (q (q (q (w 0x10a416f404b8096 0x15e2203c43105bf 0x179c031440b868a 0x1552031c82309e2) (w 0x104e00387910862 0x21e12a85b7010d 0x1d1c24d83e100c5 0x1c4c37984130706)) (q (w 0x10ea031c50b08aa 0x70c16442df85be 0x10de3d087b48707 0xe0a21cc9ff0f65) (w 0x48c0d043838492 0x1bcc39089c48343 0xf2455f444188aa 0x14b220fc41f0842))) (q (q (w 0xdf2210c105153a 0xb3c3c8444595d2 0x29c16b42cf800e 0xeec05f40a791b6) (w 0x1a842438887063e 0x1ae422a86f30aa6 0x11c53040bf8ebe 0xeee240848a863f)) (q (w 0x2a225c0471259 0x1d7c44784110e7e 0x1d0c5f2879a8017 0xb84039444f8f26) (w 0x10ac2138389076a 0x10de21c843680e7 0x10e62d089070915 0x11661f780730f21))))) (q (q (q (q (w 0x30f431d86a506ad 0x11ac33485330216 0x19ea230c3d50da6 0xd9417086cb09c6) (w 0x10b439f81d517d2 0x1d7c44789870fd2 0x11be270859883ab 0x16641dc86bb0cf5)) (q (w 0x1de223ec3d50e0a 0x1d643a0877f01ca 0x39424a843c81cb 0x1064285876c81cb) (w 0x1e5c4688c7c887b 0x15442a6449b8f1a 0x129e0c7886c8943 0x1e2208ec11d0f11))) (q (q (w 0x44c3c441218242 0x58e0c781628227 0x1e220e4c1c90f11 0x23043c444a98dce) (w 0x136e45c87888997 0x1e22280c80d0f11 0x2de43c445079592 0x149e57687888a3f)) (q (w 0x1e22294cb470f11 0x1b743c445398bc6 0x6ce0d987888a83 0x1e222a6cbb10f11) (w 0x2d9c3c445558c2e 0x15a646387888acf 0x1e222bbccc90f11 0x19743c444ad895a)))) (q (q (w 0x8c611887888af3 0x1e222bdc7290f11 0x2b943c4457f90ae 0x8d611a87888b07) (w 0x1e222c6c18f13dd 0x9f43c445c19196 0x172e383878884fb 0x1e222eec8f30f11)) (q (w 0x22c3c445e392fa 0xc060c783008117 0x1e222f3cb6d0f11 0xc943c4460396d6) (w 0xd0e1a18788864b 0x1e220bdc17b0f11 0x30d43c4420b8416 0xc2f))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1252030384833749003),(1,26910801930),(3,1761313),(5,8523328073703642333216),(9,14161666199),(10,1117024661197414432),(14,508965585724825647),(15,833264898855452814),(16,123159195344929),(17,16711803063),(18,7859263322892843270289),(22,117661637238967),(25,1117024664687632444),(26,321),(28,34156102444244242884984849),(29,113811735838766),(31,113259361722383),(33,351290667613413386),(34,9731956782),(36,8523382166934332498065),(37,118211393020079),(38,134155586125875),(40,136904835522726),(41,131953877966880),(43,131945355141152),(44,63145794518835847095716611876079501360),(45,517290348698303259408110484488843275214881),(46,1117024664418910255),(47,10469916705),(48,113809185431598),(49,2454451367624112652545999222611996),(55,132503030603822),(56,121504155983932),(57,479173070185680136428511368532915827367968),(60,11437526309087280939033),(67,114861826256151609975734325),(69,102814068359201),(70,13873068562593222656113),(72,1053958324973297819),(73,53199119357155449502834830),(74,13960339607),(78,175934343151664),(79,102262299353139),(80,261224173362364426),(83,71032472508621034332733554),(85,36574175475930884292927521),(87,53328461668378),(88,8634116677870652891278),(89,1080992569067569296),(90,842273747042017394),(91,1441245343005392928),(93,10470162465),(94,788225053955506321),(95,279806791444636811839265783818),(96,55315034689386229911437448),(97,128657490829387),(98,8783060808604306422306838868664338),(100,118211393020046),(101,4427732050177400733728),(102,131951059501088),(103,1010265470147006238399377178646),(104,58830448975883),(105,102815948431406),(107,544997684231667760),(108,1085470326815825966),(109,842268248410013742),(110,36574286124867380446691360),(111,109411771653782901061181479),(113,10201727009),(114,7140022266452320197468498955083808),(115,1540279456911474758),(120,1121523314097201198),(121,131948576833616),(122,118211594543287),(123,8338910223695779127410),(124,2312459644814519774913872125100079),(125,222104838832168),(126,129207717257391),(132,13208413748962376736809),(135,747804643539490373091471999016),(136,100616656707630),(137,11342766126),(138,1085494515534733454),(139,32439284269081),(140,9187518983037898793074),(141,127243907139973097386860582),(142,12282290222),(143,8634116660276856479886),(144,15503515694),(148,3793263735438554786575352534868118),(152,1666430276538884178),(154,127006882013353),(155,522480784801194034),(156,1414163272303001611),(157,7261870192064704909931283600498710),(159,1058472921126330575),(160,8302021240248908120221),(161,5030619483347846497848255376187507),(162,871584749544235018415329902624),(164,4464630028177330602016),(170,50180425797706665224329715836525076522),(171,6369414462570566893675908771987500),(173,1117024664487215150),(174,5030488228453720653077696551190607),(176,4243016879570600337430),(177,102266125508655),(178,11806997150253546168352),(179,1585320400450592800),(181,6368939076971017257972522568499240),(184,544988887131619353),(185,508960090381312032),(188,9150666053128802877545),(189,8670811982342277775406),(190,11812397102),(191,1058466322915647630),(193,4243228550952982528032),(194,1058448727105191982),(195,93468018745393),(196,96722736327081436467617824),(197,16108069005),(198,136901479940249),(203,8855495628299160141870),(204,1360113478899417102),(205,1360113478899384334),(206,1360112928808026126),(207,508965587872505898),(208,127558852731063),(209,1080993118353580239),(210,34760196392147388622708762),(211,792727004046802990),(212,1121520566727778418),(213,11806974655894640771104),(214,8486484176286730051672),(217,1013423729169014830),(219,53330005327897),(222,279803768724034196522601160718),(224,123157853102113),(227,33851841631294956146851856),(228,97318390079534),(229,62126165450784),(230,97318121644078),(231,58487999416265658161285799028348682269),(232,132505044115601),(233,72845455256526777952116872),(234,2454453844713153936413725003431968),(235,343),(236,13873068568094002012216),(237,1843312),(242,2454456322407063994486083683835944),(246,13245307242607756640304),(248,131953543487632),(249,824258247879999602),(250,70730425570698803507068954),(251,4464621025927287398432),(252,534846318737317434148089176200),(253,100067639189619),(254,102266662445171),(255,517972787932479526),(256,1072090530620873365907048841248),(259,136351656902713),(260,15089945617879466836000),(261,132506655146030),(262,115461137539186),(263,74959009171303100767199288),(264,1117016966831947890),(265,15503999127),(266,75263602079690012673384598),(267,7969808679346279465096),(268,1117024664487059502),(269,614090803558139171936909811758),(270,886401642377635721902182555727),(271,9150666024532574928928),(272,75264635128894884081279129),(276,1396146674501828646),(277,481918149437284378),(278,1396146674501730326),(279,1396146124410372118),(280,127008761372718),(281,136901480046743),(282,6899906540715874902062),(291,9150404777821439008855),(297,871539107022875661303279779865),(299,25841274978329),(307,8634058128870299459663),(308,75263602025646816876478609),(310,9150666051479267647654),(312,4243260101989165883424),(313,1414163272303001642),(314,463918595677175822),(315,36574175493933735849885736),(316,517946396431958042),(318,851283145722650670),(330,1414162722278776874),(331,1711431637256331309),(332,136901748514988),(333,1058466322848006171),(335,4427732050177400725536),(341,8670811988941159620775),(343,36271944034517133012926512),(344,130868396936808676827742222),(345,132505581248657),(346,4169432579003828797472),(347,463901001343385614),(348,15054128497742792220704),(349,129204361732241),(353,136905640812658),(354,175925887434784),(355,175925887369248),(356,175925618933792),(357,1053968764427460658),(359,4464621029226963197985),(360,6937178365188563638535128731017271),(362,8855446081556366622752),(365,297137346941367964621597106216),(366,1558296054712582170),(367,7708226809830834997913302975709241),(369,25994783138088235269718056),(370,34155733468823775514845216),(371,1040445326933696657),(373,96768433111086),(374,1008926170882596923),(379,1558296054712647706),(380,67708000345654659836764193),(381,8265123191869562904608),(384,70729097265501268687601711),(387,1058448728715903022),(388,127008157278374),(389,8855446074957283205152),(390,127007083249801),(391,1058466323519627468),(392,127008090284239),(393,117659959230487),(394,299615645461810701747874029590),(395,136351656140832),(399,1058466322848104593),(400,2170460491344405912926766057537546),(401,1558296054712647754),(402,837770146273452078),(403,32039633624114613744893962),(404,827043686533867342118183862342),(406,123323420545412667009138713),(410,1053962723422486682),(412,6287799533827022899667315317899304),(413,129208120270962),(414,1630361895557537869),(415,16644243513),(416,1080993118353334442),(417,1080993118353317934),(420,1121523315238363340),(422,113813212414094),(423,1053921485226065969),(424,129207784546474),(425,1974392),(426,1585320401323098192),(427,513468638280433674),(428,1396214294534086694),(429,91282754872004453815599118),(430,1540278906820018198),(431,11142887295272188502030),(437,1117010917370249273),(438,131957033476273),(439,1504246261309030414),(440,1117010917370028089),(441,1932094823784398922),(449,1441214006856851488),(450,6125859696912937899834266526113839),(451,15705333875),(457,132506654990511),(458,36271980955053816499568689),(459,8523238035801391882410),(460,1085496716705767622),(461,255041945181199821217651351566),(462,8892389116448727556303),(463,1085494517682487497),(466,1040445321497026649),(468,68462706006797076615730139077420613664),(469,132505379938449),(470,39050758155080653172632211437426245664),(471,11437819058456290058278),(472,1085496717511090321),(473,1080987069898670224),(474,12987016787981905813536),(475,32038784983802034270830602),(477,121502545084448),(480,123709622419609),(482,36574286192429072042909728),(483,56831271426894235342291427456484769871),(485,1630361895557357613),(486,120410819158130),(487,1053956124741918766),(489,113652235457531251960594505),(490,420),(491,1032478264744939676290152759368),(492,15053047625036465766440),(493,12349530255),(494,16107307057),(497,1540279456911474710),(498,1117015867521171488),(500,12987052816778588848157),(501,121510330515570),(502,542281211494560396289652293646),(503,871575984278145038657843224608),(504,129205167054999),(505,871580820129416288927610495008),(506,12618117929805699014681),(507,124808731189362),(508,1121496924475826326),(509,1842038771739328544),(510,73752592536779443454320793),(512,1558295504352788506),(514,1117016964952678514),(515,940945655496928100330274218041),(516,1032514536947242088814227193882),(517,13577312604388730839117),(519,3221487645),(520,53332488683552),(521,544997682620997665),(522,66528171720760),(523,136351656149024),(524,93696215596118192817561625),(525,53332421525578),(527,8523382169133892862102),(528,8523287541306391724071),(537,940943845724080294948726726754),(539,72543592885137672176615456),(540,8855446081557708415008),(541,544999334170386520),(542,6288141234294520544311937390272559),(543,175925618802717),(544,297139765346468063436345835552),(545,136903762043084),(546,932356185285542030),(547,14497276047),(548,30790016974870),(549,1058466322848465041),(550,1053962173397303378),(551,12987588811658525155360),(553,544983387359035417),(554,413),(556,3925385808573524905810851008813596361555042336),(557,544998784414605372),(558,108208011521560239305146455),(559,136903761952921),(560,581866276650408881920485548079),(561,66528238829624),(564,508960090381549647),(565,432),(566,424),(567,111838699127129623132520498),(568,175929981050912),(570,128657693171867),(572,1072109273214080734491128037431),(574,66194370739048437453832234),(577,6369444173129812637842476311650351),(578,15905554491),(581,53332488618016),(583,1837521980522823709),(585,747805852612901954708832616486),(588,136905641074802),(589,111834788953382527723003959),(591,175925820325920),(592,1058470168655405131),(595,11142671148878353784846),(596,93469830922286),(597,508965587066945553),(598,6936818037214422122542),(599,517972787932512298),(600,1441214007192444960),(601,1017933926738837618),(602,63778184716348),(603,1585320400987529296),(604,12987052816778924777545),(605,53332220182560),(606,1657386792527724591),(607,981902930159788147),(612,846853145309220565352855535686),(613,1085494517078237230),(614,6774587278111916776881606179225670),(615,3383355),(616,3959816224),(617,123151208546336),(618,3959832618),(619,1364706691409035286),(621,1062978718233223214),(627,26391433527334),(629,15436898419),(630,1017928977057505394),(632,544997684231733304),(634,108202698242195238399959087),(637,777444480735476554943577784330),(638,70730241089731879131857010),(640,1058459725644046382),(641,15033663521),(643,8375664079362954739758),(652,6125540256393235927987932551790632),(653,36271648864110448331882540),(655,132503232192558),(656,117655865139289),(657,8892371075658583056529),(659,8670987648019868377134),(660,100617260572718),(661,131951059468320),(662,66527433523256),(666,1117024661198209056),(668,102816417980462),(671,127558852591662),(672,118209782366254),(678,1085460978416599086),(682,8670956121171933675566),(688,33853944816841031007174696),(689,15772475506),(690,102816619053134),(691,842274846687969326),(692,113810863341614),(699,1085468126920122414),(700,1121523315976249390),(701,127005405356078),(703,101167351906350),(704,132502896558225),(705,1058449279075696686),(706,7708226869975078991171395145662512),(708,53332219789341),(710,128654740119599),(711,842273746773524594),(712,63145794518835847095676071233095958580),(717,508960090113040416),(718,777500097263769101223275757627),(719,102816686727282),(720,131955220553809),(721,136904701304985),(722,837770147146154099),(723,1121520564580032626),(724,1017933376915914866),(727,837770146072354931),(732,1117016964818419826),(733,648584874647511056),(734,1117016964482875506),(735,517964540790104090),(736,1085494515199189038),(738,66528171884636),(741,1040432681274720302),(745,1099002566443196530),(746,1017916332539568242),(747,15033565217),(748,842274297670320242),(749,66528171753532),(750,72844680538322124657705006),(751,74962034734607802572284018),(752,1121511768487010418),(753,113811266019374),(755,96768365830190),(760,1855546824661360700),(762,32989308665882),(763,66524144861216),(768,26105495562),(769,127008761053230),(770,26373931018),(771,2170458015767001613509831021527057),(772,213308745809960),(773,34456525915544702910005266),(774,27179237386),(775,27447672842),(776,224853617901608),(777,1080992568462647392),(778,3449143),(779,113811265994798),(780,11806956639300933353504),(781,3547451),(782,3473467),(783,544988887400505424),(784,8338770595064497520754),(786,3318039),(787,102816619585650),(788,18991955978),(789,3318043),(790,8670816494190054449266),(791,158882920235048),(792,216057524879400),(793,32989308600346),(794,481918149437308975),(795,117276946601783268303298598),(801,3186987),(802,32038452888361113923944458),(804,3350827),(805,2213825487468602114080),(806,8523287577596651708530),(808,127008090284185),(809,75263159357832243644145800),(810,3547439),(812,34456378341592113233592338),(813,2029358041783033077782),(815,463919145969901590),(816,62126366777376),(817,15348200029416728420384),(819,2810167),(820,3547447),(821,63779258589244),(822,126037084249175721389563930),(823,2842939),(824,968374537346556018),(825,1824024375511933004),(827,1441214007192518703),(828,15033630753),(831,3547457),(832,463901001410535438),(833,4243142995755611521034),(834,1974368),(835,3318099),(837,224306009833544),(838,544997681010171936),(839,224857711607857),(840,119861197004915),(841,1013431426891849943),(843,12323339334091253866566),(845,3481935),(846,3514703),(850,11437373171306787553299),(851,931039717331005828323848421448),(853,3449175),(854,3514711),(855,842273747041992818),(856,62126433886240),(857,8634062632476034154611),(858,517946946456313882),(860,3514715),(862,6936818044912748806259),(866,123155771949088),(867,12618090910408166268950),(868,102816619290738),(871,1044962120432017454),(872,1117021357562339383),(873,3449191),(874,31435871654542306642878486),(877,33853797224871843798065196),(880,7895909108658951815200),(881,3416427),(882,36574249231379233027620896),(884,30789479956497),(885,63779392602162),(886,118761685827751),(887,33853944816845430664527916),(888,100617260548239),(890,846779546565034098),(891,1612345298024603689),(892,842273197286178931),(893,119861331779699),(894,101716906573991),(895,4169428079254035374094),(896,109413957820530),(897,1666398390298755122),(898,3449203),(902,36272091640008665385730100),(904,103915929870504),(906,481935743771099215),(907,62126433763345),(908,118761685901495),(909,2454453841690544221455374980022299),(911,986405979695562867),(914,12986944727088460570656),(915,986407080079573106),(917,8080516178031825715357),(919,968391028141899890),(920,4026990624),(921,8375772172352155369586),(923,130872972157180921396854798),(924,4169450593402606714912),(925,26297162157928486757777430),(927,12987052816778924843040),(930,109412029908202684592807978),(931,544997683493404731),(935,8634062633025789968498),(937,544988887333396560),(938,62129386946608),(939,517976086736068650),(942,486447589735653418),(943,428),(944,62129588273200),(945,13577884625315765780528),(946,7464223873909382567510261274902572),(947,63779392733266),(948,34155733468823776722993184),(951,265738769112760346),(952,4243233054552609906714),(954,4026990640),(955,7748434218219788238904),(957,1657386792460754961),(958,123159933321309),(962,1441214006319906845),(963,8670960626971792859293),(976,53332421509152),(977,1441184319505956881),(978,1711429987989159996),(980,1053962173465280654),(981,13872496542212252172313),(984,481917599413043247),(992,16643465271),(993,508965588275159088),(994,1080992567254687822),(995,1360178899908419598),(996,127558852329543),(998,1445708812874547232),(1001,9150638968851158327395),(1002,132503030800430),(1003,4787230566592869173743951543910560),(1006,175934276067360),(1007,1441218405239021600),(1008,311),(1009,10994750418568285085706),(1010,1013430326775996573),(1012,544988887064903712),(1013,47834259308566),(1014,8855274856800871374880),(1017,102264245444640),(1021,15100739641),(1023,11142887365099633377294),(1024,936862535234707471),(1025,12322934001327489499206),(1026,11878760480),(1027,113813011112078),(1028,1058448727910498350),(1029,1058459725644046478),(1031,136349643186265),(1032,213856823689231),(1033,3449209),(1034,16644964576),(1035,1441237650249211936),(1036,12765664863547799822362),(1038,119311441690777),(1039,3383599),(1040,132503701938349),(1041,13872496542763753201752),(1042,1080943081916432416),(1043,990912328974418034),(1046,517972787999858726),(1047,69821590910728050070388750),(1048,11142869278674655764522),(1049,131951059804241),(1052,3481959),(1057,8634112156672665083962),(1061,1585320401255989280),(1065,11142297321521979711530),(1070,62129588371516),(1071,1441214006924009504),(1081,1013423728900579470),(1082,1396182408629731366),(1083,175925820325936),(1085,1711434386102509621),(1086,13577348635934796931113),(1088,34456525915544702910005271),(1089,12987016787981637378080),(1090,93469629595694),(1091,13577312604388663763017),(1093,8670956116774760177821),(1095,3514721),(1099,7248511035),(1100,3416379),(1102,1040449725382910154),(1103,3481903),(1106,3383607),(1109,416),(1112,136345952133207),(1113,3416445),(1117,136351656050720),(1118,3383631),(1119,3758489632),(1122,132503030833198),(1124,1666398390298886194),(1126,7564079388915934544008),(1127,136901547188390),(1128,128650578813027),(1130,8634112177563386011744),(1134,3481969),(1136,1040432681274703918),(1139,129205167022126),(1140,127007553347726),(1143,91268995489841),(1146,136351858475181),(1148,13577884630817484636257),(1149,1657456619972001840),(1150,1657386792460615727),(1151,3506223),(1154,238048294338592),(1155,15034171485),(1156,102816753819802),(1157,1080987069696835665),(1162,234211372563578890),(1163,3947837444795876573202),(1164,13208332681418425950255),(1165,16643956851),(1166,1008926175512887328),(1167,3416435),(1170,16108044397),(1172,136355885252797),(1178,1630427866859126826),(1179,3481963),(1182,132505044328590),(1187,14430126247),(1188,100617260703897),(1193,7342531893376476957884493351698472),(1196,13872496542762007986201),(1206,1360149213027319846),(1207,12322934001327489499150),(1216,1630365194696540234),(1218,1022601344229814078840305811543),(1219,12987052816778052313120),(1223,12282306713),(1225,12214804537),(1228,33853797224871843798065199),(1229,14497276114),(1230,13960339658),(1233,96768432914478),(1235,13577312604388260962351),(1237,12618608887587232473170),(1238,13208413754460270772294),(1243,15571149026),(1244,127008761307311),(1246,129206576603341),(1250,4026925088),(1252,8265132240304329556001),(1253,100949475365906288218857546),(1257,20602568714),(1259,16644489273),(1260,124259109585010),(1262,27448025128),(1265,118209782145048),(1266,13873068562588793446456),(1267,118209849516198),(1269,1441218405171912736),(1272,12618036865563303231567),(1277,1540347076943732758),(1286,127005875298350),(1289,132503232192657),(1295,120410617364573),(1300,1630361895557636173),(1301,198465338834984),(1306,1040428282355720238),(1313,1441218408795824169),(1321,121510733349021),(1325,1085496717980852429),(1326,1121523315976560841),(1328,1058466322848104590),(1331,136901614207129),(1336,129758144053347),(1337,842273747646120104),(1338,126457662332999),(1340,130306826453197),(1341,1612398074918617126),(1345,53199119357155448965939336),(1347,34156102444244794721402912),(1352,986399382491603098),(1353,1666395090622799925),(1356,96768164479022),(1359,940870701837821535947617566792),(1364,127008761307319),(1369,986402131404865678),(1372,936862535235526801),(1378,4464639049123836264488),(1384,4464621032526035189812),(1385,103916399558813),(1388,213308745850927),(1390,222104838873135),(1391,102816485294234),(1397,1058470171944542378),(1407,13892706350),(1409,164380478373928),(1412,11437499272096421175334),(1414,8855495625550381531290),(1417,1693419988063158328),(1424,1657386792259280913),(1425,123155772080189),(1427,14630527069),(1432,1080993118353195178),(1435,20065697802),(1437,115462278168666),(1441,15503081578),(1442,134155586650226),(1446,102816753819818),(1453,9150666047630171045977),(1454,224308023312483),(1455,4464639043075850993704),(1466,13355924648408021327914),(1470,7626485627525553365355790273511464),(1472,13577348635934797389871),(1474,134155586912370),(1476,11437499272096421175318),(1477,136349643120727),(1478,990912328639144093),(1489,102816485367922),(1493,990912328102273181),(1495,134154512908402),(1499,846779546565165170),(1504,2039904),(1506,2039920),(1524,222657614946376),(1529,224306882388040),(1530,12081004585),(1532,127005942538393),(1534,1842038771873669164),(1535,1414224295198384181),(1537,940945655496914586780666634288),(1541,127007553347729),(1549,3579087224650907090984),(1550,15053088153034193207368),(1551,11437526291494759424041),(1552,108211921663782136115421222),(1556,129206173704365),(1563,11812552750),(1566,108202661326189092844003375),(1571,12618469225971206258775),(1572,34156139337732942140399648),(1578,436900295977967656),(1586,111225640025564664534827056),(1588,26297014516404308202872842),(1589,128658095661223),(1591,13872496536165609562167),(1593,111829881506892948957519927),(1594,1053962166686457949),(1596,936862535504150543),(1597,108203104088588605979025455),(1618,120410953375858),(1622,1040455771018895529),(1625,8855328947281171587153),(1628,74962256293718160435380270),(1634,53332421574688),(1635,544988887333396512),(1639,12766200854575686836250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e221f8c3f10f11 0x11e43c44397872e 0x18e64dc878888f3 0x1e2231dc8210f11) (w 0xe4c3c441c18382 0x45608a87888727 0x1ffa05ec0bd0f11 0x6243c4418f831e)) (q (w 0x7e00f87888313 0x1e222c0c5810f11 0x2ae43c440fd81fa 0x111622287888c7b) (w 0x1e2215dc2bb0f11 0x7443c4404b8096 0x126024878883a3 0x1e4208fc11f0f11))) (q (q (w 0x7a4464464f800e 0x13862778b4309c2 0xf2c14b891b09c5 0x13842a9887b01f6) (w 0x1c8c3828be90d96 0xf5449b85150a2e 0x11a430e80ab08aa 0x10b43cd84ef0f1e)) (q (w 0xcea055c64f0f3e 0x108214bc4dd18e6 0x202c053442185b2 0xa4c1678730814f) (w 0xc5c3c642cf8f1a 0x13841d885d689c3 0x14441a386ee8caf 0x14b444b81750b6a)))) (q (q (q (w 0xa4c3ba84b50ea6 0x241c18b864f085a 0x1e5429986570f26 0x1e344eb87970f3e) (w 0x12142c541758f36 0xf7c0ae837f098a 0x10b44f8850908c6 0x1ab432781af18de)) (q (w 0x1d7c39887750e26 0x1e6c0ba878f08aa 0x1e5c4eb8293059e 0x88c3c687950f3e) (w 0x10f433382d082eb 0xa4c39842cf8fe2 0xa840d8877485a3 0xd1e11184e0862f))) (q (q (w 0x21c562840b0b21 0x1c4c0e1874713ca 0x10c446e88b30cea 0x22ac22a87750852) (w 0x1e5c28584f10c3a 0x275c0ed83df8526 0x5d41a3864f0446 0x41444241758f1a)) (q (w 0x5d60ba879e8817 0x85610a82690205 0x1a04429802b076d 0x19459b42698f72) (w 0x8b4015816d02b2 0x1a044298b090452 0xede0dd86770216 0x1ac41c1824504d1))))) (q (q (q (q (w 0x19d43de87ed0376 0x9a6235865508aa 0x1e3421ec5330305 0x121402b8268890b) (w 0x51c25042698a66 0x241c26a841b112e 0x193c3c983bf0f2a 0x12044e4448583d2)) (q (w 0xd042a8818b112e 0x1ad40a3809b0a8e 0x1e340f4829309aa 0x11ba0c5c26909d6) (w 0x182430086cd0786 0x17ec0c542698c22 0x4e4300418b82ea 0x112a1a0c6370d4a))) (q (q (w 0x8943cb816514f6 0x127c096824502d6 0x68c26e829309a2 0x186c22a86750a66) (w 0x11be1ea86d308d6 0x11bc3cd82fb0f29 0x33c3c842fb8f1a 0x1e3c347817307de)) (q (w 0x5ac113879b0f2a 0x134424f812d048a 0x1afc33a85330526 0x1ab4235861b08aa) (w 0x10e43ca412d8ebe 0x62c17d812d02d7 0x5d42fd80530f1a 0x175c03080a6825b)))) (q (q (q (w 0x2ebc00d81f8814f 0x16ac15d82150026 0x117c1498795096a 0x19e43c980611016) (w 0x5d402f878d0bae 0x62c09680a701aa 0x157426640a78446 0xf1c261842b112e)) (q (w 0xb843cd85a1096e 0x14cc23287950c9e 0x1ab434e84550d7e 0x7e63c787970ebe) (w 0x10ac2a58bff0e19 0x12dc18d831d0aa2 0x12d44e5889708d2 0x193c3cd8b270b42))) (q (q (w 0x11ac30d84550d7e 0x1e54149875f0d3a 0x1e343c781f90f26 0x4b40c585c30f2e) (w 0x10a053c0a702ea 0x6ec4b68681029e 0x1a942eb804f0f36 0x1e34230864f0216)) (q (w 0x4b4327818b0f2e 0x29c23586690caa 0xc9a053c1750bf6 0x17e4053412d8856) (w 0x18a405140a782ea 0x11242fa813900f6 0xff20bac46b0c36 0x12641e6845707d6)))))) (q (q (q (q (q (w 0x1e54216821e8317 0x1e320fcc7910f3e 0x87e299879b04e2 0xa3c14681270671) (w 0x19a439888bf1612 0x4e2093c1e908d6 0x18fc3028631051e 0x145c2d883af021a)) (q (w 0x118c44c866900f6 0x22ac23584490a5a 0x100c381410d83d2 0x22ac224810d123e) (w 0x7a411189930c9e 0x13bc3cf879b0f1a 0x203a086c21f014e 0x264c0a484250ca2))) (q (q (w 0x89e3ca82230f3e 0x1e420a4c42d0291 0x1e7c4c98149044e 0x10520a4c7950446) (w 0x11e438e4227885a 0x1bc48d82930ba2 0x52432785d7085a 0x88c3cf89930f2a)) (q (w 0x434053878d0bfa 0x18340148278821b 0x307c15880fb032a 0x1ec147828d1612) (w 0x112432787750cd2 0x72c0dd81e908d6 0x1e7c4c9879b0f1a 0xcc438f41498446)))) (q (q (q (w 0x186c2418876832b 0x9c6149867f0cd2 0x1e7a086c1490219 0x526267867513d6) (w 0x193c12682270f29 0x11aa158c3470f3e 0x17f415842bb84e2 0x23d437e410d821a)) (q (w 0x158a10bc097042e 0x1352086c0a7021a 0x2cc40a3878d03d2 0x9ca158c10d0bf2) (w 0xee423f42fb8526 0x7a413c85990136 0x1e3413cc3d50e0a 0x13740a38543063b))) (q (q (w 0x179427c841c864f 0x166412185ab0772 0x13740f48b890b2a 0xf54382846b0cd2) (w 0x107c03a82b10f1a 0xce6053810d0886 0xcc42a581470639 0x51c2a18278863b)) (q (w 0x102c117427989ba 0x200c4b7840d007a 0x152c18d87950f36 0x7a42cc878f04f2) (w 0x1a7423586690f1a 0xc741ea87050ebe 0x58c2a5427989ba 0x31413841638662))))) (q (q (q (q (w 0x16641e180570f1e 0x186c26e878d03d2 0x58c1ea870508d6 0xce43c882b104f2) (w 0x15e08685f90ade 0xcbc15883270a95 0x27c2cc40c580ae 0x29e41dc83d50e0a)) (q (w 0x15c15884dd018a 0x121414b879280af 0xc8c3378272813f 0xefc0f489070526) (w 0x1c244838372818b 0x3140a38547052e 0xc6c3c68793077e 0x3163c880a700ae))) (q (q (w 0xa5c385861b05f5 0x51c3c681e90f26 0x1e4406285450a96 0x15c053810d0692) (w 0x10dc3db40c58ade 0x31402b8163887a 0x1c1404f864e818b 0x15c04fc0a707aa)) (q (w 0xb52062c0c50f1a 0x175c02b80c50a02 0x1e32062c0c50a02 0x3140b1809f813e) (w 0x27c02940c580ae 0x43202bc057018a 0xca202bc0570bf2 0x31634a868b05fa)))) (q (q (q (w 0x58e08685f9043d 0xbc12282490c89 0xa4c26a85f502ea 0x384232864f0a66) (w 0x92409c8268843f 0x186c38282bd048a 0x87c23583d50576 0x1e540f4864f0a66)) (q (w 0x15c0b484ef0f1a 0x58a02bc0a702c6 0x1f2202bc057013e 0x17ec02b409f820a) (w 0x15e0538563021a 0x16cc1e588871835 0x2344165892502e6 0x60c1c187970f2a))) (q (q (w 0x115437986750f36 0x1e340f488ab0dc6 0xc6c1bc40a780ae 0xabc1608174821b) (w 0x16b42d9879b0526 0x1c1426f859518e6 0x2b432781e907aa 0x1e643cb878d0a06)) (q (w 0x146a053c057014e 0xa4c0b24163837e 0x15c2fd849a82cb 0x29e1ea8705014e) (w 0xdfc01e83770f65 0xd6c16c831b06d2 0x42c48c898111fa 0x1ee442187bb0f7a))))))) (q (q (q (q (q (q (w 0x11ac32a84550de6 0x22ac37183d50da6 0x1fda0c1c0a700ae 0x60c05380570cc2) (w 0x7a40a884d4843f 0x42c1a0864e84d3 0x1fbc10f82710526 0x29c0c181e904d2)) (q (w 0x11ac32a86690c36 0x1f0409340a780ae 0xc145f9418389de 0x23e40b18882843f) (w 0x1e543cd878f09a2 0x1bcc35f80a709de 0x914126805708aa 0x1840a3818682c7))) (q (q (w 0x5943cd84d109aa 0x7a422a867502c6 0x29c3c684ef024e 0x29c3c681830bf6) (w 0xa4c02b8032814f 0x119417641278f1a 0x16cc15782c102ea 0x140c056864f0cd6)) (q (w 0x170c3cd81e90526 0x1e3402b8799024e 0x17ec09340a7814e 0x49e02980a7814e) (w 0xa3c03d81071229 0xa40b0896d051a 0xd7c0a887710c6a 0x11ac0f486550f32)))) (q (q (q (w 0x1e6c0dd864f00ae 0xa609380a70f1a 0x91415086f30ec9 0x6ec0e586b108aa) (w 0x2a7c20840a78d1a 0xe3c124872318aa 0x72c35884550722 0x154c34681bb0ec2)) (q (w 0x5861c78276824f 0x193c3ca82470f2d 0x58e1a382230f36 0xbe402483cd0b39) (w 0x186c17685d70526 0x10b42e885ab08d6 0x115438987990c9e 0xd1c0b1879f0f82))) (q (q (w 0x1e6c02b80290f1a 0x2ac3ca41658f2a 0xd1c3c6816302ca 0x15c3cc801d0157) (w 0x344306401d8f1a 0x8ac56e81e716be 0x13542e881b1036a 0x2d6c3d88293052a)) (q (w 0x544003801d0ffa 0x13bc3e0861b0e26 0xd1c3cc845502c6 0x2ac02b846b0f1a) (w 0x115c1e683fc803b 0x12602484990946 0x6fc14f864509f5 0xa4c268846b0c36))))) (q (q (q (q (w 0x19d424f8249048a 0x89461040ab88aa 0x4e42b986cd0fde 0x2ac1ca868f053e) (w 0xf54369846b0c36 0x127c122829309a2 0xa43cd84550cea 0x742e180570f1a)) (q (w 0x12406287c48157 0x1e0c3b587510976 0x121c248857518ea 0x1a3c14f8495091a) (w 0x170c0b98717072a 0xa4c3af869d09a2 0xa4c39882450f36 0x45c014801d0156))) (q (q (w 0x14c3ca80570f1a 0xe540f081748093 0x131424387610582 0xa4c070855310ba) (w 0x1e543cc879b0c9e 0xa43c6801d0b86 0xfd200ec04900ae 0x17ec1a340298842)) (q (w 0x14542964049803a 0x2d7c51486730d16 0x19ac34780fb07ce 0x21c3d284ef037e) (w 0xf7c04e8a430526 0x275c3cf879b0f32 0x22cc371878d0446 0x115438986751156)))) (q (q (q (w 0x17ec02b80490c9e 0x28ac28e401d803a 0x52c0d888528093 0x3ee2fc801c8157) (w 0x220208bc5fd0039 0x8a4116829d036a 0x115433a82c5117e 0x52209cc46b0cd2)) (q (w 0x52600e878d0bf2 0x5742ad84c5112d 0x118c2db85b5038e 0x10b443b878f025e) (w 0x275c0e8804f18de 0x175c3cb87950f3e 0x1c4c33a85710446 0x743cc864f08aa))) (q (q (w 0x5263c6814900ae 0x8ac0f3881115b1 0x1ec426a8295056e 0x11ac30d87970526) (w 0x1e643c6814902a2 0x3ee08b80fb00ae 0xf2c26a84dd0099 0x16ac2db81c7029a)) (q (w 0x10b409784150ba2 0x1c4c2b880e918de 0x193c45586e308aa 0x1e7c3cc809d0d0a) (w 0x19d4111878d13ae 0xd1c02b801d08aa 0x14b409784e6809b 0x1e208bc24f020e)))))) (q (q (q (q (q (w 0x11ac33482510052 0x1322014c75f0d5a 0x2b7436d868705fe 0x27741ec40798362) (w 0x138c06884fa8293 0x6d411586110d9a 0x1ec414982950362 0x9343c681510576)) (q (w 0x11ac30d80fb09de 0x1e7c02b8799009a 0x1e2a00ec01d0bf2 0x15e00e804d879e) (w 0x8c068c01d0f15 0x8020a6c5ff01f7 0x3f4068415d828e 0x23ea0a6c14d02c7))) (q (q (w 0x5963cd850b07ba 0x13600e814d0099 0x33143b7829b0f25 0x221421681af028e) (w 0x4743c8803b15fe 0x1e343cf80d10096 0x1342fc804d0d0a 0x17f4483403b80ae)) (q (w 0x5362fe802080af 0x7401d878b009a 0x8fa026c0530077 0xf0403f80970012) (w 0x26f404e8243067e 0x6ec01080d706fe 0x3543cd879f0f2e 0xec02684550cea)))) (q (q (q (w 0x142c47d404d81a2 0x1e6c3cf87970376 0xec02684550de6 0x1cfc1f98b26809b) (w 0x223c3cf80c90f22 0x1e5400e878b0ebe 0x1d0a0b9c04d0bfa 0x1e340b980470f46)) (q (w 0x5ce01d84550cea 0xdec00b87dd047d 0x1e443f4837f012a 0x1e5422a86750192) (w 0x1e2c3cf804d0bfa 0x63a04ac78d003a 0x5cc04a803d008e 0x25601d846b0caa))) (q (q (w 0x2543c5814d0099 0x19840ed404d803a 0x2c9a04ac03b0f1a 0xe9414986e5075a) (w 0x1342b180950f2a 0x743c5878d0f3e 0x19541468154812b 0x6ec23586b10396)) (q (w 0xdfc6058832829b 0x1e6a0aac79b03ee 0x1e640a884ef029a 0xe1418d8934829b) (w 0x5ce0a882f1113a 0x18ac06780010145 0x2b7403486110c4a 0x11c411581b1036a))))) (q (q (q (q (w 0x5c426a884b0b12 0x5cc3c8829309a2 0x19d432a86e306fe 0x2c25d86ad111e) (w 0x1d7c22a846b1156 0x1e3404a879902a2 0x1341d2801d0076 0x2540a686850f3e)) (q (w 0x1e3400e804d0076 0x743c580210003 0x176c2448b7c8017 0xa4c0438a430bde) (w 0x2c0a187931236 0x115433a87130e46 0x743c5878d0f3e 0x1342b180010c9e))) (q (q (w 0xa4c4c285f0812b 0xe943c98b271236 0x175c3ca83a70762 0x4327878d0f3e) (w 0x2543cd804d0ac6 0x604a879b0bfa 0x27414985c70cd5 0x1e7c3cd81bb11f6)) (q (w 0x115437986750f1a 0x601d80010f32 0x3ec00085fd0015 0x184432481568003) (w 0x12440e181bf018a 0x1e8434d889907c2 0x22ac25d848b09a2 0x1e5414983890c3a)))) (q (q (q (w 0x43c6878f0f36 0x1afc22c400b8a66 0x187422a859b0d36 0x1e3c3c684650a66) (w 0x158c3cb879b0002 0x2c00087950872 0x66c04f836e8017 0x2e029800a8077)) (q (w 0x166c0798209043d 0x1ce43cd81c30712 0x1e344928293150e 0x1e543c783890f32) (w 0x2e000800b0f36 0xe240dd81f70881 0x34407e800a809b 0x20b408285a4812b))) (q (q (w 0x1e7c28580950f32 0x27e068879b0f2e 0x1e444f1825b03b1 0x1e7c04a8799043a) (w 0x133c389879b0f1e 0x11b441c878d0f2e 0x25604f800101a2 0x25604a85fb0015)) (q (w 0x13440df815d030d 0x1e3400e80450526 0xcfc107409f88d6 0x27c3a140a38f3e) (w 0x11b428588dd1642 0x43cf878f0f36 0x1e5c00585fb012a 0xa4c30c400b80a6)))))))) (q (q (q (q (q (q (q (w 0x1e6c3c684cf0cea 0x2e005801d0f16 0x16a029c1631029 0x1d1c46e88b30cea) (w 0x115420983df0526 0x2b4031846d1156 0x1e343cf864f00be 0x13043cb80010f1e)) (q (w 0x1e642368839043a 0x2c3cf864f00a6 0x20543cb80010f1e 0x246c16f81d880a7) (w 0x104c37987130e46 0x2c3cf864f099e 0x1e5c000878f0f1a 0x22cc33a805880b7))) (q (q (w 0x18c149874711ba 0x11b445584550826 0x1e7c02d805f015a 0x43c7878d0016) (w 0x6ec40a84c10f2e 0xc943c5405380a6 0x2c33c8059803a 0x13740f2405b8ac6)) (q (w 0x1a0c07382d909fe 0x142428b803b0082 0x6ec4d387550696 0x227c34d86ad00b6) (w 0x1d7c209861f0de6 0x1e342b184cf08da 0x10b400085a10f1e 0x16e005864f0f2a)))) (q (q (q (w 0x743c58045023d 0x954146877480c7 0x1d542ab85170a32 0x18c0dd89a702a2) (w 0x1e6423688dd113e 0x743ca85a100b6 0x43c7878d0f3e 0x256202dc05309de)) (q (w 0xb0402c875b1236 0x161202cc79f0c9e 0x246c2c98293077a 0x193c10d84dd00b2) (w 0x1e7c209801d0f16 0x1c4c37986750f1e 0x1c143c684cf0e46 0x4029856307aa))) (q (q (w 0x157c31740598016 0x96c601849701d6 0x1d1c52180870b0a 0x1640dd809d0526) (w 0x19d437987130e46 0x2c3cf84cf0826 0x13c000878f0f1a 0x300a02dc05b0982)) (q (w 0x6ec04e89250526 0x2374459867500c6 0x16c23688ab08aa 0x16e029878d0f3e) (w 0x11b4417889f0f8d 0xf740298059007e 0x1e3c02d8743071a 0x12ac3cc403f8002))))) (q (q (q (q (w 0x16c1ee8743007e 0xfe3cd80010f1e 0x994029c07f0afd 0x743c5867900b3) (w 0x1e5202dc03f0016 0x119c59d40639396 0xee414985f50136 0x8e403a81df0fd6)) (q (w 0xb8433c8265047e 0x269a043c31b0c9e 0x1e543cc85490aa2 0x13dc0a3815109ba) (w 0x1e3c170878d12da 0x21a04ac64f0002 0x18c18d8095020a 0x227c34d883900b6))) (q (q (w 0x1e343cb846d11ba 0x2c3c5864f0f1e 0x17ec000803f003a 0x3040fe405b807e) (w 0x48c03f801b047a 0x18e00e878b01aa 0x16c043c5a30cf1 0x74005878b0f36)) (q (w 0x2e01f85fb007e 0x2a0a01fc11d0b01 0x284c4a481030b5e 0x1fc06081fd0016) (w 0x16e00e878b0036 0xeac3f4872f0f21 0x40a04ac00b06fe 0x16c04a81d3131e)))) (q (q (q (w 0x1e5400d807f0182 0x1e2c3cf800b0bfa 0xcfc168405b803a 0x16e3c6805b012b) (w 0x1e3402d80ed0129 0x19c4223801e80b7 0x10943c88053064a 0x1e5408e84d30fd2)) (q (w 0xe2c3cf801d0f16 0x2c2fe80958f2a 0x16c3a180010f1e 0x27419f849e813b) (w 0x1fcc3c684550cea 0x2543c7405b80b6 0x1e2c01f87430002 0xcfc2fe800b003a))) (q (q (w 0x2c3c682910e62 0x307204ac05b0ee6 0x123c24584110702 0x18442fe8795130e) (w 0x223c12a82590362 0x2c47f8731138a 0x1e3c3c682910f3e 0x25402d87730002)) (q (w 0xfc2fe85d680b7 0x16c00e878b0016 0x2562fe8678807f 0x9d415f80310c65) (w 0xc0a780410332 0x27c4033807d0c46 0x11ac32f86ad0caa 0x10b4327801d11fe)))))) (q (q (q (q (q (w 0x1e3c3c6879f0f2a 0xfc02d864f0002 0x2c2fe80890f2e 0xe02d800b012a) (w 0x1e7c216891b08c5 0x19c121806280cf 0x175c3ca85030c9e 0x6c40da865880c7)) (q (w 0x8ac07c820300d2 0x4ac27340678c6a 0xa3c14682bf0a32 0x1954231852d00ce) (w 0x1832033c15108d6 0x8ac020864100d2 0x964253810f0c6a 0x54403382c1057a))) (q (q (w 0x1e5421680631686 0x193c3c6879f003a 0x1e3c235865509de 0x16c00585fd0002) (w 0x16c04a8003007e 0x59c19640018016 0x2c2fc80008007 0x1112005c26f0003)) (q (w 0x4473833115fe 0x42758342803b 0x16e00e878e807f 0xfdc48583ed0f29) (w 0x614183803d008a 0x73a031c001003a 0xb1c37b857d02ee 0x1b4c35f86f30356)))) (q (q (q (w 0x22f4213842b0cfe 0x200c3b4869f0d32 0x19e00082e10712 0x1ce453c828b0e65) (w 0x136c61485510ade 0x40d7834311ce 0xc6c033879680d3 0xd0c26e838900d2)) (q (w 0x1e543cd8001035e 0x2943b985550f22 0x239c02d8063186e 0x16e000803f0686) (w 0x175c05280450309 0x401f805b00be 0x16e3ab87f4807f 0x1fe40bc86d11625))) (q (q (w 0x18e22a87130f5a 0x202dc05b0ff9 0x1d5c3cb40678df2 0x1f63cc80698f36) (w 0x2044cba30001 0x57c0004095854e 0x27e4738000813b 0x2052c0a50001)) (q (w 0xa0400040c184fe 0x33e1428000818b 0x2068c2870001 0xa2400040e78506) (w 0x3b6005815881d7 0x2079c00b03dd 0x34c00040f98c4e 0x3ee13d800081a7))))) (q (q (q (q (w 0x2087c2a90001 0x163c000411f89da 0x50e2cf80008257 0x20a6c5070001) (w 0x169c000414f961a 0x55e293800082a3 0x20acc8090001 0x2e3400040db81b6)) (q (w 0x57e484800082bb 0x20b1c5390001 0x29cc0004173969a 0x5de2e9800082eb) (w 0x20bccbb70001 0x177c00041838bb2 0x6ae0058492831f 0x20dfc5e10001))) (q (q (w 0x18b400041c38c42 0x73e2ea8000838f 0x2820e9c5670001 0x2b4c00040a18016) (w 0x786202800083b7 0x181a0f2c4ad0001 0x2eac00041e78016 0x7be357800083d3)) (q (w 0x20fbc6bd0001 0xc1c00041fd8b06 0x80e39580008403 0x2104c88b0001) (w 0x8d4000420f8dea 0x87e2b280008437 0x208cc1190001 0x1774000422384fa)))) (q (q (q (w 0x8d6005860a8457 0x211cc6c90001 0x22c000423d8e02 0x91e32680008117) (w 0x2127c3010001 0x4a400042518686 0x5ee0bd80008253 0x207bc0f70001)) (q (w 0x364000402d805a 0x9561f8800081b3 0x2134c4330001 0x2b7c000426f872e) (w 0x9ce005832084e3 0x213ac00b0fc5 0x1f9400042798c76 0x9f63c3800084f7))) (q (q (w 0x20e0c1c10001 0xa640004197832e 0x2d605a800084ff 0x2140c2ab0001) (w 0x2c09c4001830a 0x1a401f87988017 0x12a40814069828e 0x33603080cc8273)) (q (w 0x111206dc0db0271 0x1d0c4c080610636 0x1e543cc877b09be 0x1154379879b0f2e) (w 0xfc034846d126e 0x29418587948273 0x1a409c8067030b 0x29426f826880d3))))))) (q (q (q (q (q (q (w 0x1e6c3cc85030f2e 0x11b4391893700d2 0x122a034c03f08aa 0x646598013143e) (w 0x2acc19582d705d2 0x1f9c309853a8273 0x24dc55981390636 0x20cc362413988da)) (q (w 0x51c09c80a50f2a 0x44c09e81cd0352 0x5440818aff0bc6 0x1a401f84e90bfe) (w 0x3043a7413981a6 0x7342f3413d8966 0x4e409e81f88353 0xa0e01f84e900d2))) (q (q (w 0x32c1da850d18a9 0x1e3c3cb879911f2 0x115437986bf0f36 0x40c09285c30f2a) (w 0xa0c27480d302a2 0x496034803f0272 0x13a40fc8ca50421 0x1d8a09cc069007e)) (q (w 0x2bfc0b18925030e 0x54422a86f30f36 0x1a401f84e90272 0xa2c3ef4139824a) (w 0x115433a879f019e 0x1e620a8c78b030a 0xa2c065c79b0196 0x6162e180cf02c7)))) (q (q (q (w 0x1e540c280a50615 0xfc092813902a2 0xb201fc1c100d2 0x114295404b8096) (w 0x69c0d782c880d3 0x1a622a867500d2 0x4461318111119d 0x2054092c0d304fd)) (q (w 0x242c3704139807e 0x4742a08529017a 0x8c088820304fe 0x8e01f88150272) (w 0x15fc08e824300d1 0x205401182330272 0x17fa011c795007e 0xfc011867900b2))) (q (q (w 0x11ec1bf83ba8047 0xfe17983c906f6 0x105a02cc7d50bc5 0x2f607380698516) (w 0x4463c888b11355 0x1e54057c0af0ee5 0x6bc4eb82c88273 0x26c052813882a3)) (q (w 0xb5a0c2c0bd0273 0xfe559832b007e 0x1fa40a284af0ff1 0xdfc0a8858a828b) (w 0x115433a86bf028a 0xfc3c8809f028e 0x15b418d80ff0a5e 0xcac04f81fb127a))))) (q (q (q (q (w 0x6140608aff1566 0x11f201fc02304f2 0x1fd20a2c7e711aa 0x61e2d681518fa6) (w 0xf5437587050b32 0x51401f83350772 0x3040ef809f028e 0x4443ca403f830a)) (q (w 0xcd409e83b903ae 0x3ec01f81e500b2 0x27c27481850182 0x2014111403f8046) (w 0x16606280eb0516 0x44601f813900cd 0x147c081811305d5 0xfc08880590112))) (q (q (w 0xfe0e0802304f2 0xfe01f85f90045 0x11ac48280af1645 0x95408e82368223) (w 0x5d406282ad02e6 0x15dc1018c37118a 0x12c01f4113813e 0x3e40e185bc827b)) (q (w 0x16b43b341458bf2 0x1e5c26f83350772 0x4f40a2879f0f32 0x8c08984e90bf2) (w 0x5f41204113807e 0x44c61b80c1023a 0x1fc094413d807e 0x39622a86bf01ca)))) (q (q (q (w 0x394094c28b0189 0x1f540ba8795100a 0x140c09e88c500de 0x44c08e804b014a) (w 0x8e01f80230bf2 0x2bfc30b80170f51 0x1be0d788ba807f 0x5c37686fb128d)) (q (w 0x1eba072c6911532 0x39a089c45b0fbe 0x2bfc06d411d83be 0x17dc3c5413d84e2) (w 0x14dc030810c828b 0x249422788d106fe 0x1afc3cb891d0f32 0x944236893708aa))) (q (q (w 0x562086c02309d6 0xdfc030863d002e 0x8c483891d104a 0xe3c1c883d680c3) (w 0x247449288ab0822 0x434030879b120e 0x1862ff85c30046 0x2472039c0731105)) (q (w 0x70401180610b42 0xd40c440618f2a 0xd63c5879f13ae 0x1532086c0610bf2) (w 0x27c08685d7008a 0xfec345410d80c2 0x156408483d3086a 0x246c468884b0bda)))))) (q (q (q (q (q (w 0x1e7c3cc8793164e 0x1c4c39188390f2e 0x43422a846d0d7e 0xfa0b9c78b0046) (w 0x4343cf85f7035e 0x1842fc878b0046 0x61603081d10bae 0x1cfc25c87250e35)) (q (w 0x1e3c2268ccf0822 0x5cc3cf8793164e 0x11543af86bf0d72 0x1e5408681850046) (w 0x1860e080610bf2 0x8c275804b02ad 0x2d4054410d80c2 0x8c04f810d03de))) (q (q (w 0x12c030410d80c2 0x1e3c10e879e82e7 0x10e432787990f2e 0x61623688390f36) (w 0x150407287d502e9 0x14840d640d981b2 0x8c0c2879f01b2 0x1e540b9810d00c2)) (q (w 0x3e42a080f681b3 0x8c08684e901b2 0x17e412840d980c2 0x1ac017827281cb) (w 0x14dc667871502de 0x23440618b270e8a 0x1e5c3cc87930f1e 0x11b449b875f0d72)))) (q (q (q (w 0x36401184eb01ca 0x1e4a017c79502e6 0x1df41da86c10cda 0x2d43b9809b0516) (w 0x87c04f820102f2 0x1ae2fc879b01f2 0xa2c3be84090cc5 0x7bc0bc80b50136)) (q (w 0x13a408f83b9024a 0x1e6c10f802300d6 0x18406c802f0bf2 0x14a433c40238f2a) (w 0x18401780f90046 0xbe4c981d88047 0x18c02d84550e26 0x7401181470bfa))) (q (q (w 0x4c4073401d80ce 0x18c02d81130516 0xf5438284550cea 0x27c19a83b90bfa) (w 0x8c00e8067028e 0x12741e6847a803b 0x209c349899a80b7 0x9ea030c023194a)) (q (w 0x147c0bd825107ee 0x9c400782eb0302 0x27c000820103fa 0x9c406d40638046) (w 0x3664948b4480d7 0x18c274805b01ce 0x14d202dc01d0046 0x40c0d480db8bfa))))) (q (q (q (q (w 0x74069805b0112 0x11406d401d8046 0x76011801d00d6 0x16e27585fd04a1) (w 0x8c02d814700f9 0x74037803e80fb 0x3ec06c403f813e 0x1e4c492875c80df)) (q (w 0xfc06dc7990f1e 0x17f404f8147003a 0x1a4067401d8046 0xbc3cf401d803a) (w 0x8a017c4550e26 0x17f4017403f80b6 0x6cc29a405b8046 0x1e64492853b0636))) (q (q (w 0x51c011846d126e 0x1a601185fd006a 0x2bfc00b88730a69 0x17f403480230ad2) (w 0x142c0f640698046 0x1e5c3cf845d1326 0x14004815881cb 0x264c21f87728013)) (q (w 0xa8c39840f78f3e 0x2943cf89930ee6 0x312089c01d021b 0x16ac04640d981b2) (w 0x30c20083b9170a 0x17f43cd878f0f26 0x1ae4274805b0046 0x44c22a87130ebe)))) (q (q (q (w 0x1a401a801d0136 0xd6052805e803b 0x16e00e803f00c6 0x22c3a186ff0f35) (w 0xf42fe87970f1e 0x193c0118001027a 0x38a000c09f003a 0xdec43984d9042e)) (q (w 0x2bfc2b48009002e 0x7406a802304aa 0x7340714017813e 0x43c0e98103011e) (w 0x18e06a80950172 0x137432780e50f35 0x314044851f02ae 0x2461b81af00c6))) (q (q (w 0x400b805f04aa 0x7404f805b007e 0x29404580ba8003 0x1e7c04581648013) (w 0x115437980178f2e 0x400e80230bfa 0x1e5c133878e8003 0xfe2fd8022803b)) (q (w 0x601185fb0001 0x16e00080fd0045 0x1baa025c04b0001 0xee40ef8599030e) (w 0xf5438283350a82 0x1d6a030c00100c2 0x1cc4121825b00a6 0x782029c0cf0516))))))))) (q (q (q (q (q (q (q (q (w 0x18427480010d66 0x1ba030c05b0096 0x1f407c820f13b2 0x18e02d84e90002) (w 0x14e3cf800700a5 0x1a60e681c902e9 0x18c0f780530039 0x402d804b00c2)) (q (w 0x8c2fe80230bf6 0x403e81e08097 0x8c2fe805b09d2 0x12c004805900a7) (w 0x6bc06689a28013 0x5c0298129138a 0x12e02d84550de6 0x19fc162836b0039))) (q (q (w 0x12c029812908d6 0x5c000805b0012 0x2602d84550de6 0x240ef891b0595) (w 0x276406c400980b6 0x13a4000800901f2 0x8c2fe805300b6 0xa2c0194001807e)) (q (w 0x2004c20101ce 0x67c3a540178432 0x1d44134834f0e92 0x9343ba81c50116) (w 0x1e2c14581470f3e 0x11b449b84550e46 0x2542de84dd0402 0x2f43cd80e700be)))) (q (q (q (w 0x2607580170012 0x27c1c386390001 0x8c435980da803b 0xce19a80da8047) (w 0x27c00e83870045 0xca00ec001028e 0x7410c815b07ee 0x240008147013e)) (q (w 0x30da019c0670047 0xfe01180cf0302 0x40c51a81cd0a69 0xcc0048089007e) (w 0x4d201fc0230002 0x43c0818a350022 0x33c035803f00be 0x2401180330112))) (q (q (w 0x79c3a140098002 0xce1c3820a8047 0x19c04f80010012 0x45400884ca807f) (w 0x12e00080fb03ca 0x17f402581c10179 0x105a025c009007e 0xa2c081810f00be)) (q (w 0x12c2e080cf04e2 0x260008009007e 0x27c1c3815b0001 0x12e0a380da807f) (w 0x401f809f0065 0x41c980168067 0x36c0868008807f 0x14e01f809f028e))))) (q (q (q (q (w 0x14c2fe81390011 0x241c011879480b3 0x16045a187930f1e 0x17f401f80ad0242) (w 0x164000803300a6 0x1df405781f48047 0x14c2fe80590046 0x27c004809b007e)) (q (w 0x2dd426e85a88047 0x1c3cc87930f1e 0x51c00b846d126e 0x8c00480350182) (w 0x175a004c09f0066 0x48400485fd0b02 0x2da004c0010046 0x11ac33f800913ae))) (q (q (w 0x8e2c3853e802f 0x25a01fc8850022 0x4d4282826b06da 0x4400280e303e2) (w 0x4844428045001a 0x400b80d5186e 0xfc61b40058012 0x2400280010242)) (q (w 0x9b465688e0800b 0xf6a004ca0d1972 0xbac067818103a6 0x241c38159013e) (w 0x360008005141a 0x242c28285090569 0x3f400882430bae 0x15a4006821b047e)))) (q (q (q (w 0xbac13781af00d2 0x28341c3809f02b2 0x400280090f36 0x57c11c801e8013) (w 0x22fa006ca0d0306 0x14c416983d1006a 0x23bc1238505041a 0x3411c823d003e)) (q (w 0x3e40c182430a82 0x14506879b0012 0x74c2e540098002 0xcc175822b118a) (w 0x40028009141a 0x8f4011817c801b 0x2834004800d0256 0x12a002c001000a))) (q (q (w 0x6bc0884009813e 0x27c1c380a50c06 0x400e85fb0136 0x18e4004400d800a) (w 0x4006809f070e 0x1b4109808e8013 0x19e42eb8a670036 0x17ec00480d50a06)) (q (w 0x34c1c385790206 0x260028001013e 0x1e643c980390e85 0x363cd83dd0f2a) (w 0x7740f8818103ed 0xbac022801101e2 0x140048121110a 0x170c06540098002)))))) (q (q (q (q (q (w 0xfdc0b180e6802f 0x6a400683350b86 0x40c2bc80f105ea 0x65c00285fb01a6) (w 0x1c4200ec0010012 0x48400882eb01e2 0x1400e80cf00d6 0x294088401d8002)) (q (w 0x6a40a681af001a 0x40c2bc80f10022 0x65c00285fb01a6 0x7404d80010012) (w 0x114059853e801b 0x3409088850022 0x240cb80050bf6 0x142fd81c10002))) (q (q (w 0xa2c0cb8016801b 0x1400680ff03ca 0x7c200bc0010012 0x23a4009801900aa) (w 0x48417a8aff0c2e 0x29402580c48033 0x5c00c8089012a 0x1400681bf032e)) (q (w 0xc6200ec0090002 0x1494177830d0612 0xecc01b836105ae 0x11cc08881af0af6) (w 0x7405483cd08ee 0x5c04d81210032 0x4042b581bf0bf6 0x240cb8005001a)))) (q (q (q (w 0x25411040178002 0xb0c00b805f0cf2 0x242fd800d0112 0x2600285f9000a) (w 0x7c00880510d9d 0x283400288cf04be 0x20c2000c0010012 0x77c06840058376)) (q (w 0x5b458181aa8013 0x5bc5818274801b 0xac32180ec8023 0x66c150829d0c12) (w 0x6ec358838312da 0x227c3cb878b0216 0x14cc22a846d0cea 0x6663c878e802f))) (q (q (w 0xdfc1b2819b0636 0x23f40dd898105b2 0x1e6408588d103fe 0x1bcc44f87970f16) (w 0x22ac22a846d0dc6 0x9141144017802e 0x5c3cd401d83c6 0x13145e040178002)) (q (w 0xac00884bd0be6 0x25b40cd82bd0492 0x42c1db81bb003a 0x1e6c3c585330f2e) (w 0x1bcc33a88ab1166 0x1854236889f08aa 0x200200fc00107aa 0x66c16c8a7506fe))))) (q (q (q (q (w 0x7fc47e81bb1302 0x1e5c3cc88d10216 0x1b8c379889f003e 0x4455845508da) (w 0x5c3cd878b0c9e 0x51c0044017805e 0x174418281488013 0x19d438987df0b9e)) (q (w 0x47443a401f849a 0x1cc41ea828b0c2a 0x1e5c3cf89930216 0x122011c78b0002) (w 0x1a0415b812f0296 0x5c2fc8022805f 0x264c11386848047 0x8c2fc864f0f3e))) (q (q (w 0x344b64017802e 0x6ec358885f0492 0x8e08584e6801b 0xce236889f0331) (w 0xb7201ac5ad003d 0xde18d879300ae 0x5c04d854f15d6 0xdc1bc403989d6)) (q (w 0xf43a183a702fe 0x51c01182b70372 0x5c04d80010072 0x17e407b40378f2e) (w 0xd442a78333014a 0x13ac00b82b7028e 0x1ae401b84550cea 0xe6000879711fe)))) (q (q (q (w 0x183201fc13b06b9 0x275c56e822903d6 0xe402085f91176 0x185400e80370f1e) (w 0x42c47f83d50d72 0xde3c580010f2e 0x1e6c085801d0019 0x115433a85330f2e)) (q (w 0xf5430a846d113e 0x763c58001006e 0xde34e888f00e5 0x4242ca81eb122d) (w 0x2a4c15b802f0b5a 0x7fc17f83d50e0a 0x11b441c8c7b0216 0xcdc0ae86c4805f))) (q (q (w 0xdfc1d184750122 0xe61be834d06f6 0x14f40c985f91175 0xf401c878f06d2) (w 0x234449b8571005e 0x1e640ff82d908da 0x62017c7970216 0x1a0418d836906fe)) (q (w 0x1e6c0dd898111fa 0x42c0ff82d9005e 0x5c3cb879911a2 0x11b449b84550de6) (w 0x663c58001003a 0x8940a38a710b29 0x15442f480330336 0x29c0dd81cb0d62))))))) (q (q (q (q (q (q (w 0xf54382846b0caa 0x22ec0da8034803b 0x1e52017c79f08aa 0x6ec2fd82a10752) (w 0x1e3c27785c30962 0x1e6c00a86f30002 0x422a846b0cfe 0xbc2fc80158032)) (q (w 0x13bc00080150ae2 0x249405340158032 0xce00c84ef0f36 0xbe2b885f9005d) (w 0x12ec3c9844b1065 0xc443ca8425198a 0x201a01ac13f05e2 0x205c00e8209007a))) (q (q (w 0x4235867f09de 0x1e6c00a83310032 0x341128136803b 0x12c40e5829d0bd2) (w 0x11ac32a867f014e 0xd43c8801d0f26 0x5427780010f36 0x1a9a00ec5330032)) (q (w 0x2ff42b086df059a 0x173410282a50266 0x204c37280dd0bda 0x1b0436184951166) (w 0x82421683f30ee6 0x1e443ca891b0f3e 0xe742fe85f9073e 0x6400a84ef0662)))) (q (q (q (w 0xd600e85710a66 0x246c3cf89d701b9 0x17e43ca8907084a 0x5400c813f0622) (w 0xd4a00ac035003a 0x1e4400e8795198e 0x17f401a8793002a 0xbc0008033003a)) (q (w 0x1e2c00c84ef0002 0x48c02881a0802b 0x13bc02687948033 0xcfa00ec79b0f1e) (w 0x17ec0e5824317f2 0x400a879b003a 0xbe4ee832c803b 0x122c287830518a9))) (q (q (w 0x1684358859b0eaa 0x6ec00e87970f1e 0x1f5a019c0010f36 0xdfc2a884250282) (w 0x35c5c0882301de 0x17ec3cf891b067e 0x72c3b986f30e26 0xcc3ca840f08aa)) (q (w 0x13ac3cb879b0376 0x2f02019c001003a 0xd600081bb0f86 0x1e441b380830e6d) (w 0xcfc22e89ad01ae 0x72c36980350f3e 0x1e5c26f846b07aa 0x1e6c3cc81bb003a))))) (q (q (q (q (w 0x5400080330f1e 0x94c0178730803b 0xbe3af888f02ce 0x6d412989dd0589) (w 0x19d435f80030362 0xd62fc801c8067 0xe630882b90d09 0xe2022c1b1036a)) (q (w 0x271445f82a104b2 0x223c33f8471008a 0x1e3c00e875f08d6 0x7601a879f0002) (w 0x12fa00cc0190029 0x54201ac719061e 0x16642cb86e90b76 0x1bc41ed81df0486))) (q (q (w 0x3d404280c90772 0x5543ca40398566 0x7400c813f0f3e 0x5400e802d0002) (w 0x207419f80dc8033 0xe741cc8425120e 0x1e543cf82f10622 0x17e42fe891b005a)) (q (w 0x6600e80150032 0xb4064800f13cd 0x3e00081cb0486 0x1e6c52d80350059) (w 0x7400c84eb001e 0x2aa400e400f802a 0x660078387002a 0x25b4286814b05c5)))) (q (q (q (w 0x8fa01ac4f309ee 0xd408288cf06e2 0xb437b824307fe 0x1e6c0e586b1040a) (w 0x11ac32a88d106c6 0x643cb83d50da6 0x74000800f0f32 0x17e401c4035802a)) (q (w 0xd401683d50e0a 0x5400e800f0032 0x274359400f8002 0x76c10180e702ea) (w 0x140c33c80a50a46 0x2a4200ac0070bfa 0x9200cc0a505ce 0x294c16b815d0026))) (q (q (w 0x19e428185d701aa 0x3c00381948027 0x43c068401d814a 0x11c0584025813a) (w 0xb6c0128bf4805b 0x2334329880303f6 0xf438f801b0636 0x1c06a85c30076)) (q (w 0x294000800f0c9e 0x275c113401b8a12 0x269c2ae801b0f3e 0x223c32a86f3096e) (w 0x11543aa87990d3a 0x193c3e1875f08d6 0x19e428185d70f2a 0x6e00081bb001e)))))) (q (q (q (q (q (w 0x7ac05089070b7d 0xefc4db84dd0b32 0x193c1ea87050f26 0x1043c580e1001e) (w 0x1a7423586550076 0x6c3aa85090ebe 0x6ec3ca85a1001e 0x6e000878f0f36)) (q (w 0x3c00d80870bfd 0x1e4c0d281ac8037 0x193c003809b014a 0x1e64140814e806b) (w 0x9940c6810503fe 0xe600b879709d6 0xcac1c38a5d0025 0x140c2eb8019003a))) (q (q (w 0x15740964013801e 0x662be84b706aa 0xdfc2638c4706e9 0xbdc18d80310032) (w 0x1e5429989070836 0x223c35c86ad0376 0x422a86f30ebe 0x4c3c983bf06c6)) (q (w 0x175c016800f0c9e 0x1052009c00f0026 0x4c2ff401993ae 0x172009c79b0036) (w 0x168453a80350072 0x19e428187950c9e 0x6e0098001001e 0x10c261807b0d8d)))) (q (q (q (w 0x29401587931032 0x5c34080230136 0x1e5407485030f16 0x1d7c35c86ad0376) (w 0x3c32780010f36 0x6c1b180130f2e 0x4e007801b0042 0x543c9891b0969)) (q (w 0x10b420a8993057a 0x5632785f90f3e 0x1e5400a83a71815 0x56009800f0bae) (w 0xaf41dc807102b9 0x10b420a81ad13e2 0x1c3c785f90f3e 0x1ab400985030f2a))) (q (q (w 0x193c00a87970ebe 0x17e40094015801e 0x10b401080188027 0x1e5400a80130f3e) (w 0x1eaa009c00f0c9e 0x563cf875b067e 0x1a2c63283450b89 0x10a428b8ad10c22)) (q (w 0x173c14e82a10862 0x5e0dd8677082a 0x5c1218bf91325 0x17ec48d879f002a) (w 0x1bcc235867f0026 0x43cd84550e26 0x10ea00ac00f0c9e 0x246c0ec879f080e))))) (q (q (q (q (w 0x1c8c00a87970bf6 0x1e6c22a86f30e26 0x17f4009800f0c9e 0xb8401f400f8026) (w 0x5600785628027 0x5e3ad824b0f15 0x196c11688a50065 0x6c40da802e8033)) (q (w 0x104307401b8002 0x207c447819b0006 0x6c16486750cfa 0x1e5c085801900ee) (w 0x1d6c3c787950f16 0x5433c80170002 0x660d8800a8007 0x1e5c085801b917e))) (q (q (w 0x54000800f0f16 0x17f41674017802e 0x1e5c17086d5062a 0xc4c2fd82070f3e) (w 0x1c327878b0f1e 0x400a8003002e 0xcec0e781428007 0x8f42114017801e)) (q (w 0x860a380b4803b 0x72011c1cb0001 0x17e41f28ca5010a 0x7600780230f36) (w 0xb940b883530f35 0x4007821f085e 0xbc00e8790805f 0x50a00ec7950eb6)))) (q (q (q (w 0x7600e802f8486 0xc6001800f0cf2 0x8e2fe80230f35 0x1e6a01ac0310ff6) (w 0x193c2fd87970146 0x5c01885fd006a 0xcc0db40038006 0x1e3c33c800108aa)) (q (w 0x5e3ad878b0f2a 0x1e2c3ad824b0045 0x1ab44fd87768047 0x2e2c229875f03be) (w 0x193c18985fb0f3e 0x1e2c1258023000e 0x5e00780170eb6 0x19e400b800f0039))) (q (q (w 0x17ec1b581ca803b 0x400385fd0f36 0x7400b800f01f2 0x762fd801c800f) (w 0x1d4011cc6b0255 0x2ebc0bb83b907c6 0x118c3af85ab0d5a 0x743cf833f1716)) (q (w 0x5c07c80070f22 0x1dd2001c00f0006 0xcec0d140078292 0x1e6c12581ca802f) (w 0x87c000875b0f16 0x17e4007800306c6 0x17a45af80de803b 0x6c400f86e30016)))))))) (q (q (q (q (q (w 0x95c22a868d1156 0x2d0c3cf88bb082e 0x4277875b0f16 0xd8c10f801d040e) (w 0x512005c00f0006 0x1e2c00780010032 0x1e5c3cf810b0033 0x81c005878b0063)) (q (w 0xd8c10f8001003a 0x1062005c00f0006 0x2e2c01487970fc2 0x1e2c2fd879f0eb6) (w 0x4005864f0cf2 0x3c0018363043e 0x2e00980008007 0xc22880810e4d))) (q (q (w 0xdc36b4013801e 0xa6252827c803b 0x227c33a82450019 0x312413a864a801b) (w 0x1045f4864913ba 0x143428786cb0d9a 0x6ec27a84e50736 0x1684085801d187a)) (q (w 0x1e543cb879b0f1e 0x4c3c880150f16 0x42328533001e 0x1f343c240138bfe) (w 0x6f43a1401d892a 0x29841d08481007a 0x1dcc052820903d2 0x1e5c3cd810b003a)))) (q (q (q (w 0x26741bf878b0f2a 0x4c1988001002e 0x275c0184013801e 0x17e400080150f16) (w 0xa2c39840138026 0x90c12e8103038e 0x3c0098143131e 0x42c00640138006)) (q (w 0x1e6c22a846d0396 0x400a878b0f2e 0xd8c0b5400d8a66 0x4c007800d043e) (w 0xc200ac5f9001b 0x543c589d70ac6 0xb2200ac00f0002 0x1afc2db85c9008a))) (q (q (w 0x11541e284110cea 0x1e54593879f0f26 0x15c400a821f0bf2 0x3c0008013001a) (w 0x17ec4eb400d8a66 0x158c3cb810b0036 0x3400780010f16 0x6ec01788be8027)) (q (w 0x4c2fe879b002b 0x360078001001a 0x3c02f80a5063d 0x12009c00d0bae) (w 0x31c0a3815d09ae 0x9c04c80e701d6 0x294000818b05ae 0x29d4001802908be))))) (q (q (q (q (w 0x11fa002c00f0ac6 0x19941dc869b0d2e 0x1200bc22f0e76 0x5c0ef802514ce) (w 0x43cb810b0006 0x3c2b18a75014a 0x1b6432a81aa800b 0x18340b48c3d0c8e)) (q (w 0x1d403d821506ae 0x6ec1cd8041000a 0x354299879b0b42 0x158c3cb810b0c9e) (w 0xa422f80010f16 0xc007800d00be 0x175c009878f0bf2 0xd5a002c795001a))) (q (q (w 0x40058c3d00f6 0x442f9400b801e 0x461248245057a 0x2c0088c690459) (w 0x6ec4b686810056 0x2f14000810b0c9e 0x185435586d3113e 0x22ac1ea846d1166)) (q (w 0x13c2998005120e 0x1e5c006878b0bae 0x8d2002c00f0ac6 0x21d41168065062e) (w 0x118c30a85130b6e 0x275c21683d50a5a 0x1e5c08580050f3e 0x43c585630f2a)))) (w 0x16006864f001e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,152),(2,15772418230),(3,33853797224871844066492456),(4,103364428193835),(6,1925152),(7,115),(10,824221411555270688),(12,819721656393318432),(15,1020099166657345773387079024672),(16,100615850967083),(17,1053967119656599666),(22,1053969321029132433),(47,10469916705),(60,3813582616319374351706124861669393568429908015),(73,53199119357155449502834830),(78,15772000427),(82,14698127515),(85,11142315362309238022189),(90,100616723734642),(95,279806791444636811839265783818),(104,103366039781530),(109,1080992568060788778),(121,1378164161628233746),(124,12282388594),(139,4464508412844644319273),(140,1121523313090568306),(141,127243907139973097386860582),(147,34458555305116079971754016),(149,100616455241842),(161,12349530226),(162,100063678693408),(164,4132543606551738818600),(176,299615645646399753418871013416),(199,9150639004040094359666),(206,1360112928808026126),(229,62126165450784),(234,2454453844713153936413725003431968),(237,12684951709),(249,824258247879999602),(263,103366375194738),(271,12281856078),(278,1396146674501730326),(282,4206091864026900660242),(295,8633923003842873409583),(315,36574175493933735849885736),(414,1630361895557537869),(428,1396214294534086694),(490,420),(500,12987052816778588848157),(508,1121496924475826326),(523,136351656149024),(554,413),(561,66528238829624),(566,424),(638,70730241089731879131857010),(662,66527433523256),(689,15772475506),(710,128654740119599),(720,131955220553809),(732,1117016964818419826),(734,1117016964482875506),(747,15033565217),(778,3449143),(783,544988887400505424),(807,704545),(824,968374537346556018),(853,3449175),(881,3416427),(894,101716906573991),(937,544988887333396560),(944,62129588273200),(954,4026990640),(1070,62129588371516),(1082,1396182408629731366),(1086,13577348635934796931113),(1103,3481903),(1109,416),(1149,1657456619972001840),(1150,1657386792460615727),(1170,16108044397),(1193,7342531893376476957884493351698472),(1206,1360149213027319846),(1223,12282306713),(1228,33853797224871843798065199),(1257,20602568714),(1259,16644489273),(1262,27448025128),(1454,224308023312483),(1506,2039920),(1541,127007553347729),(1551,11437526291494759424041),(1634,53332421574688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563740 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x1bf2005c07f0005 0x2c095823b03e6 0x3c07c80b5013a 0x17ec00240118006) (w 0x3c006805f0022 0x142c08d83d48027 0x1e5c3cd879f0216 0x142fe80130ac6)) (q (w 0x3402f80110f16 0x1e6a002c00f0002 0x1e2c0078001024e 0x17e400287990f2a) (w 0x7c2f48952801b 0x42c0c881b10dc6 0x22ac22a81cb020e 0x400c8145082e))) (q (q (w 0x1e643cf89d70f16 0x4aa006c00d000a 0x3e4001808309fa 0x8c2de4011801e) (w 0x3e400186710106 0x1fc1fc4013801e 0x5e00780f90006 0xfa40ea80210ee5)) (q (w 0x443c884550d7e 0x1e64007821f08ca 0x4c3c840118f3e 0x1e4c3cf8cc5085a) (w 0x343ca80170022 0x302c2d0400d800a 0x17e43cd88fd06fe 0x115437987950bae)))) (q (q (q (w 0x400680050f32 0xaf41ac80d08023 0x13140a3885d0516 0x115437988fd12da) (w 0x42c5e280138002 0x17c05280110f2e 0x18543ca8799001e 0x1e2c236889f07aa)) (q (w 0x460028001001a 0x1e6c47e802d0b41 0x115437985d70bf2 0x4400280010f32) (w 0x2fa00bc795001a 0x4c4b6809b02a6 0x227c1ea86150f32 0x14006864f08da))) (q (q (w 0x1e5c5e280010216 0x1e540088793002e 0x2d7419e40118f16 0x582009c27713ba) (w 0x24940dd88fd0a2e 0x1e54216852d0f36 0x1e6422a86f30c9e 0x307c0048116802f)) (q (w 0x17ac30f83030292 0x29403c87750516 0x14b4007800108ca 0x16d41ea86ab0c2a) (w 0x2621684630b6e 0x194079815313a5 0x41c60f8117045a 0xf5430a800f0002))))) (q (q (q (q (w 0xc0c4cc80068033 0x17c00487930ea6 0x5c2b8852d001e 0x10b423185b70032) (w 0x443cf89d70f2a 0x143cc80010f16 0x8d2003c00d0c9e 0x2ac43a822d00ca)) (q (w 0x16dc00c80070216 0x11b42318615113e 0x1e544eb842d07aa 0x3c3c580110f3e) (w 0x400687990c9e 0x2c0954007800a 0x3c000819d020a 0x26236889f028e))) (q (q (w 0x3c08c8261031d 0x1634049400b8006 0x2d40018001049e 0x263c0014011801e) (w 0x76c0084003800e 0x2d40018009007a 0x35402f85d7000e 0xe002800f001a)) (q (w 0x142c43e80130ee9 0x23ec2fd879f13ae 0x11543b086e30de6 0x1e6c49281bb1156) (w 0x3c00085fd0f32 0x83a003c003000a 0x2004c0a503b6 0x36a000c00f002a)))) (q (w 0x2d400581470012 0x17f43cd800100be 0x1c007821f06c6 0x50a000c0050006) (w 0x17ec00084e90b72 0x14001800701f2 0x1e 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h55 h59 h61 h67 h69 h79 h96 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have good : Claims4 f s2563740 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u18 Z1290 18),Z2171,Z3317⟩,⟨(R u67 Z547 67),(R (R Z1495 u95 95) u125 125),Z2329,Z3620⟩,⟨(R u82 Z910 82),(R u34 Z1810 34),(R (R Z2642 u119 119) u123 123),Z3833⟩,⟨(R u82 Z1113 82),Z2013,(R u128 Z2896 128),Z3955⟩⟩,⟨⟨(R u67 Z175 67),Z1337,(R (R Z2221 u111 111) u123 123),Z3397⟩,⟨(R Z639 u15 15),(R u62 (R u32 Z1515 32) 62),Z2359,Z3691⟩,⟨(R u67 Z962 67),Z1866,Z2679,Z3868⟩,⟨Z1167,Z2044,(R (R Z2959 u123 123) u125 125),Z4017⟩⟩,⟨⟨Z316,(R (R Z1393 u95 95) u123 123),Z2250,Z3505⟩,⟨Z710,(R u32 Z1623 32),Z2435,Z3759⟩,⟨(R u82 Z1010 82),(R u34 Z1911 34),Z2736,Z3896⟩,⟨(R u32 Z1199 32),Z2077,(R (R Z3017 u114 114) u126 126),Z4105⟩⟩,⟨⟨Z404,Z1428,Z2270,Z3574⟩,⟨(R u32 Z793 32),Z1763,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3801⟩,⟨Z1064,Z1955,(R Z2776 u50 50),Z3928⟩,⟨Z1236,(R u34 Z2128 34),(R u128 Z3116 128),Z4130⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u18 Z1303 18),Z2181,Z3323⟩,⟨Z565,(R (R Z1499 u95 95) u125 125),(R u62 Z2335 62),Z3639⟩,⟨Z926,(R u98 Z1827 98),Z2647,Z3840⟩,⟨(R u82 Z1120 82),Z2019,(R u128 Z2905 128),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1363 u59 59),Z2226,Z3446⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),Z1534,Z2370,Z3716⟩,⟨(R u18 Z972 18),(R Z1877 u33 33),(R Z2694 u114 114),Z3876⟩,⟨(R (R Z1179 u95 95) u119 119),Z2052,(R (R Z2964 u123 123) u125 125),Z4038⟩⟩,⟨⟨Z336,(R u32 Z1399 32),Z2255,Z3525⟩,⟨Z718,(R (R u32 Z1631 32) u64 64),(R Z2456 u64 64),Z3764⟩,⟨Z1025,(R u34 Z1918 34),(R Z2749 u119 119),Z3906⟩,⟨Z1211,Z2091,Z3087,Z4112⟩⟩,⟨⟨(R u1 Z423 1),Z1440,(R Z2297 u61 61),Z3579⟩,⟨(R u32 Z797 32),(R u67 Z1779 67),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3808⟩,⟨Z1076,Z1971,(R (R Z2800 u114 114) u126 126),Z3934⟩,⟨Z1248,(R u98 Z2145 98),(R u62 Z3195 62),Z4137⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u82 Z1322 82),(R Z2193 u59 59),Z3328⟩,⟨Z613,(R u32 Z1503 32),(R u62 Z2343 62),Z3661⟩,⟨Z948,(R u98 Z1837 98),Z2655,Z3854⟩,⟨Z1130,Z2028,Z2932,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z212 1),Z1369,Z2231,Z3488⟩,⟨Z695,(R u63 (R u32 Z1560 32) 63),(R Z2380 u126 126),Z3726⟩,⟨(R u18 Z984 18),Z1892,(R Z2699 u114 114),Z3880⟩,⟨(R u32 Z1184 32),Z2057,Z2969,Z4048⟩⟩,⟨⟨Z379,Z1404,Z2259,Z3540⟩,⟨Z722,(R u98 Z1735 98),(R Z2461 u64 64),Z3786⟩,⟨Z1038,(R u98 Z1937 98),Z2753,Z3913⟩,⟨Z1218,(R (R Z2112 u73 73) u97 97),(R (R Z3094 u59 59) u64 64),Z4119⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1455,Z2307,Z3596⟩,⟨Z818,Z1789,(R (R Z2615 u55 55) u59 59),Z3823⟩,⟨(R u18 Z1087 18),(R Z1984 u55 55),Z2859,Z3938⟩,⟨Z1262,(R u98 Z2154 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4154⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u82 Z1329 82),Z2200,Z3337⟩,⟨Z617,(R u62 Z1510 62),(R u62 Z2349 62),Z3683⟩,⟨Z952,Z1850,(R Z2670 u50 50),Z3861⟩,⟨(R Z1153 u55 55),Z2040,(R (R Z2938 u59 59) u61 61),(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1389 u95 95) u123 123),Z2240,Z3495⟩,⟨Z703,(R u32 Z1608 32),(R u63 Z2390 63),Z3739⟩,⟨(R u82 Z1000 82),(R (R Z1904 u69 69) u97 97),(R (R Z2722 u55 55) u61 61),Z3884⟩,⟨(R u32 Z1190 32),Z2064,(R Z2989 u50 50),Z4059⟩⟩,⟨⟨Z400,(R u32 Z1412 32),Z2266,Z3553⟩,⟨(R u32 Z789 32),Z1746,(R u128 Z2478 128),Z3792⟩,⟨(R Z1048 u17 17),(R u98 Z1944 98),(R u62 Z2761 62),Z3918⟩,⟨(R Z1232 u96 96),Z2117,Z3112,Z4124⟩⟩,⟨⟨Z522,(R Z1473 u61 61),(R (R Z2323 u111 111) u125 125),Z3616⟩,⟨(R u18 Z891 18),Z1799,Z2623,Z3829⟩,⟨(R u82 Z1103 82),(R (R Z2008 u111 111) u119 119),(R (R Z2880 u55 55) u64 64),Z3949⟩,⟨(R (R Z1282 u73 73) u81 81),(R u98 Z2161 98),(R u128 (R u127 Z3295 127) 128),Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R u18 Z1297 18),Z2174,Z3318⟩,⟨Z548,(R (R Z1496 u95 95) u125 125),Z2330,Z3632⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1811 34),(R Z2644 u123 123),Z3835⟩,⟨(R u82 Z1114 82),Z2014,Z2898,Z3956⟩⟩,⟨⟨(R u67 Z176 67),Z1341,(R (R Z2222 u111 111) u123 123),Z3427⟩,⟨(R Z640 u15 15),(R u62 (R u32 Z1516 32) 62),Z2362,Z3697⟩,⟨(R u67 Z963 67),Z1867,Z2680,Z3873⟩,⟨(R Z1176 u95 95),Z2045,(R (R Z2960 u123 123) u125 125),Z4018⟩⟩,⟨⟨(R (R Z322 u3 3) u15 15),Z1394,Z2252,Z3517⟩,⟨Z713,(R (R u32 Z1628 32) u64 64),Z2448,Z3760⟩,⟨(R u82 Z1011 82),(R u34 Z1912 34),Z2745,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u32 Z1200 32),Z2080,Z3071,Z4108⟩⟩,⟨⟨Z405,Z1429,Z2275,Z3575⟩,⟨(R u32 Z794 32),(R (R Z1768 u3 3) u33 33),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3803⟩,⟨(R (R Z1070 u69 69) u81 81),Z1958,Z2782,Z3929⟩,⟨Z1239,(R u34 Z2131 34),Z3117,Z4131⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u18 Z1306 18),Z2183,Z3324⟩,⟨Z572,Z1500,(R u62 Z2339 62),Z3641⟩,⟨Z935,(R u98 Z1828 98),Z2652,Z3841⟩,⟨(R u82 Z1121 82),Z2020,(R Z2908 u119 119),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1364 u59 59),Z2228,Z3447⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R (R Z1548 u96 96) u126 126),(R Z2376 u126 126),Z3719⟩,⟨(R u18 Z974 18),Z1880,(R Z2695 u114 114),Z3877⟩,⟨(R (R Z1180 u95 95) u119 119),Z2053,Z2965,Z4041⟩⟩,⟨⟨(R u67 Z345 67),(R u32 Z1400 32),Z2256,Z3536⟩,⟨Z719,(R (R u32 Z1632 32) u64 64),(R Z2458 u64 64),Z3773⟩,⟨Z1027,(R u34 Z1922 34),(R (R Z2750 u119 119) u125 125),Z3908⟩,⟨Z1212,Z2093,Z3091,Z4114⟩⟩,⟨⟨(R u1 Z424 1),(R Z1442 u96 96),(R Z2299 u61 61),Z3589⟩,⟨(R Z799 u15 15),Z1780,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3809⟩,⟨(R u18 Z1077 18),(R Z1979 u55 55),(R (R Z2801 u114 114) u126 126),Z3935⟩,⟨Z1251,(R u98 Z2148 98),(R u62 Z3196 62),Z4138⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u82 Z1323 82),(R Z2195 u59 59),Z3331⟩,⟨Z614,(R u62 (R u32 Z1504 32) 62),Z2344,Z3665⟩,⟨(R u67 Z949 67),(R u98 Z1839 98),Z2656,Z3858⟩,⟨Z1132,Z2031,(R (R Z2933 u59 59) u61 61),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨Z287,Z1370,Z2233,Z3489⟩,⟨Z698,(R u63 (R u32 Z1562 32) 63),(R Z2381 u126 126),Z3733⟩,⟨(R u18 Z985 18),(R (R Z1900 u69 69) u97 97),Z2700,Z3881⟩,⟨Z1186,Z2061,(R u62 Z2972 62),Z4053⟩⟩,⟨⟨Z395,(R u32 Z1406 32),Z2261,Z3542⟩,⟨Z723,(R u98 Z1736 98),(R u128 Z2473 128),Z3787⟩,⟨Z1039,(R u98 Z1938 98),(R u62 Z2755 62),Z3914⟩,⟨Z1224,(R (R Z2114 u73 73) u97 97),(R (R Z3096 u59 59) u64 64),Z4120⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z1469 u61 61),Z2309,Z3613⟩,⟨Z821,(R u67 Z1790 67),(R (R Z2616 u55 55) u59 59),Z3826⟩,⟨(R u18 Z1088 18),Z1985,Z2872,(R (R Z3940 u15 15) u79 79)⟩,⟨Z1265,(R u98 Z2157 98),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4155⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u82 Z1331 82),Z2211,Z3339⟩,⟨Z618,(R u32 Z1512 32),Z2351,Z3684⟩,⟨(R u67 Z953 67),Z1852,(R Z2671 u50 50),Z3862⟩,⟨(R Z1154 u55 55),Z2041,Z2946,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1390 u95 95) u123 123),Z2241,Z3496⟩,⟨Z704,(R u32 Z1617 32),(R u63 Z2394 63),Z3745⟩,⟨(R u82 Z1007 82),Z1905,(R (R Z2724 u55 55) u61 61),Z3885⟩,⟨(R u32 Z1191 32),Z2065,Z2994,Z4060⟩⟩,⟨⟨Z401,(R u32 Z1413 32),Z2267,Z3559⟩,⟨Z790,Z1751,(R Z2483 u111 111),Z3794⟩,⟨Z1051,(R u98 Z1948 98),(R u62 Z2762 62),(R (R Z3919 u15 15) u79 79)⟩,⟨(R Z1233 u96 96),(R u34 Z2119 34),Z3113,Z4127⟩⟩,⟨⟨Z528,Z1478,(R (R Z2325 u111 111) u125 125),Z3617⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1800 34),Z2630,Z3830⟩,⟨(R u82 Z1107 82),(R (R Z2009 u111 111) u119 119),(R (R Z2881 u55 55) u64 64),Z3950⟩,⟨(R (R Z1285 u73 73) u81 81),(R u98 Z2163 98),(R u128 (R u127 Z3296 127) 128),Z4162⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u18 Z1299 18),Z2175,Z3319⟩,⟨(R u67 Z558 67),(R (R Z1497 u95 95) u125 125),Z2331,Z3633⟩,⟨Z917,(R u34 Z1813 34),(R (R Z2645 u119 119) u123 123),Z3837⟩,⟨(R u82 Z1115 82),Z2016,(R u128 Z2902 128),Z3957⟩⟩,⟨⟨Z184,Z1343,Z2223,Z3428⟩,⟨Z654,(R u62 Z1520 62),Z2364,Z3704⟩,⟨Z970,(R Z1874 u33 33),Z2681,Z3874⟩,⟨(R (R Z1177 u95 95) u119 119),Z2046,(R (R Z2961 u123 123) u125 125),Z4030⟩⟩,⟨⟨(R u67 Z332 67),(R u32 Z1395 32),Z2253,Z3521⟩,⟨Z715,(R (R u32 Z1629 32) u64 64),Z2450,Z3762⟩,⟨Z1021,(R u34 Z1916 34),(R (R Z2747 u119 119) u125 125),Z3900⟩,⟨(R u32 Z1202 32),(R Z2088 u33 33),Z3085,Z4109⟩⟩,⟨⟨(R u1 Z420 1),Z1430,Z2276,Z3577⟩,⟨Z795,Z1777,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3805⟩,⟨(R (R Z1072 u69 69) u81 81),Z1959,Z2783,Z3930⟩,⟨Z1242,(R u34 Z2132 34),(R Z3121 u123 123),Z4135⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u82 Z1316 82),Z2185,Z3325⟩,⟨Z597,(R u32 Z1501 32),(R u62 Z2341 62),Z3642⟩,⟨(R (R Z940 u3 3) u17 17),(R u98 Z1829 98),Z2653,Z3848⟩,⟨Z1126,Z2021,Z2912,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1366 u59 59),Z2229,Z3456⟩,⟨Z671,(R (R Z1552 u96 96) u126 126),(R Z2378 u126 126),Z3722⟩,⟨(R u18 Z981 18),Z1881,(R Z2696 u114 114),Z3878⟩,⟨(R (R Z1181 u95 95) u119 119),Z2055,(R u62 Z2966 62),Z4045⟩⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R u32 Z1401 32),Z2257,Z3538⟩,⟨Z720,(R u34 Z1719 34),(R Z2459 u64 64),Z3774⟩,⟨Z1032,(R u98 Z1932 98),(R Z2751 u125 125),Z3909⟩,⟨Z1214,Z2096,(R (R Z3092 u59 59) u64 64),Z4115⟩⟩,⟨⟨Z497,(R Z1446 u96 96),(R Z2300 u61 61),Z3591⟩,⟨Z814,(R u67 Z1781 67),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3813⟩,⟨(R u18 Z1081 18),(R Z1982 u55 55),(R (R Z2804 u114 114) u126 126),Z3936⟩,⟨(R Z1259 u17 17),(R u98 Z2151 98),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4139⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u82 Z1325 82),(R Z2196 u59 59),Z3333⟩,⟨Z615,(R u62 Z1507 62),(R u62 Z2345 62),Z3670⟩,⟨Z950,(R u98 Z1840 98),Z2664,Z3859⟩,⟨Z1141,Z2033,(R (R Z2934 u59 59) u61 61),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨Z288,Z1381,Z2235,Z3491⟩,⟨Z700,(R u63 Z1566 63),(R u63 Z2385 63),Z3735⟩,⟨(R u82 Z997 82),(R (R Z1901 u69 69) u97 97),Z2719,Z3882⟩,⟨(R u32 Z1187 32),Z2062,(R u62 Z2977 62),Z4055⟩⟩,⟨⟨Z398,(R u32 Z1407 32),Z2262,Z3543⟩,⟨Z777,(R u98 Z1739 98),(R u128 Z2475 128),Z3789⟩,⟨(R Z1044 u17 17),(R u98 Z1942 98),Z2756,Z3915⟩,⟨Z1227,(R (R Z2115 u73 73) u97 97),(R u128 Z3110 128),Z4121⟩⟩,⟨⟨Z512,(R Z1470 u61 61),Z2311,Z3614⟩,⟨(R (R Z826 u79 79) u96 96),(R u67 Z1791 67),(R (R Z2619 u55 55) u59 59),Z3827⟩,⟨(R u18 Z1089 18),(R (R Z2005 u111 111) u119 119),Z2875,Z3944⟩,⟨Z1268,(R u98 Z2158 98),(R u63 Z3246 63),Z4156⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),(R u82 Z1332 82),(R (R Z2217 u111 111) u123 123),Z3341⟩,⟨Z628,(R u62 (R u32 Z1513 32) 62),Z2356,Z3686⟩,⟨(R u67 Z960 67),Z1854,(R Z2673 u50 50),Z3864⟩,⟨(R Z1155 u55 55),Z2042,Z2948,(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z300,(R Z1391 u123 123),Z2242,Z3498⟩,⟨Z705,(R u32 Z1618 32),(R u63 Z2396 63),Z3756⟩,⟨(R u82 Z1008 82),(R u34 Z1906 34),(R (R Z2726 u55 55) u61 61),Z3886⟩,⟨Z1192,Z2067,Z2995,Z4061⟩⟩,⟨⟨Z402,Z1423,Z2268,Z3560⟩,⟨(R u32 Z791 32),Z1752,Z2488,Z3799⟩,⟨Z1053,(R u98 Z1949 98),(R u62 Z2767 62),Z3923⟩,⟨(R Z1234 u96 96),(R u34 Z2122 34),(R u128 Z3114 128),Z4128⟩⟩,⟨⟨(R (R Z533 u3 3) u15 15),Z1481,(R (R Z2326 u111 111) u125 125),Z3618⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),Z2636,Z3831⟩,⟨(R u82 Z1108 82),(R (R Z2010 u111 111) u119 119),(R (R Z2883 u55 55) u64 64),Z3951⟩,⟨(R (R Z1286 u73 73) u81 81),Z2166,(R u128 (R u127 Z3298 127) 128),Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u18 Z1302 18),Z2177,Z3321⟩,⟨(R (R Z561 u73 73) u79 79),(R Z1498 u125 125),(R u62 Z2332 62),Z3635⟩,⟨Z922,(R u98 Z1826 98),(R (R Z2646 u119 119) u123 123),Z3839⟩,⟨(R u82 Z1119 82),Z2017,(R u128 Z2903 128),Z3959⟩⟩,⟨⟨Z185,Z1344,Z2224,Z3445⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z1532,Z2368,Z3706⟩,⟨(R u18 Z971 18),(R Z1875 u33 33),Z2682,Z3875⟩,⟨(R Z1178 u119 119),Z2047,(R Z2962 u123 123),Z4034⟩⟩,⟨⟨(R u67 Z333 67),Z1398,Z2254,Z3524⟩,⟨Z716,(R (R u32 Z1630 32) u64 64),Z2453,Z3763⟩,⟨Z1023,(R u34 Z1917 34),(R (R Z2748 u119 119) u125 125),Z3902⟩,⟨Z1205,(R Z2089 u33 33),Z3086,Z4110⟩⟩,⟨⟨(R u1 Z421 1),Z1436,Z2294,Z3578⟩,⟨(R u32 Z796 32),Z1778,Z2525,Z3806⟩,⟨(R (R Z1074 u69 69) u81 81),Z1965,Z2789,Z3931⟩,⟨Z1247,(R u34 Z2134 34),(R u62 Z3194 62),Z4136⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u82 Z1319 82),(R Z2191 u59 59),Z3327⟩,⟨Z612,(R u32 Z1502 32),Z2342,Z3644⟩,⟨(R (R Z941 u3 3) u17 17),(R u98 Z1836 98),Z2654,Z3849⟩,⟨Z1129,Z2025,Z2921,(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1367 u59 59),Z2230,Z3473⟩,⟨Z694,(R u63 (R u32 Z1557 32) 63),(R Z2379 u126 126),Z3724⟩,⟨(R u18 Z983 18),Z1886,(R Z2697 u114 114),Z3879⟩,⟨Z1182,Z2056,Z2968,Z4046⟩⟩,⟨⟨Z353,Z1403,Z2258,Z3539⟩,⟨Z721,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2460 u64 64),Z3784⟩,⟨Z1037,(R u98 Z1936 98),(R (R Z2752 u119 119) u125 125),Z3912⟩,⟨Z1215,Z2102,(R (R Z3093 u59 59) u64 64),Z4118⟩⟩,⟨⟨Z498,Z1447,(R Z2302 u61 61),Z3595⟩,⟨Z816,(R u67 Z1782 67),Z2594,Z3816⟩,⟨(R u18 Z1083 18),(R Z1983 u55 55),(R (R Z2805 u114 114) u126 126),Z3937⟩,⟨(R Z1260 u17 17),(R u98 Z2152 98),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4153⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u82 Z1328 82),Z2198,Z3335⟩,⟨Z616,(R u62 Z1509 62),(R u62 Z2348 62),Z3680⟩,⟨(R u67 Z951 67),(R u98 Z1841 98),Z2665,Z3860⟩,⟨(R Z1151 u55 55),Z2039,(R (R Z2935 u59 59) u61 61),(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R Z1388 u95 95),Z2236,Z3493⟩,⟨Z701,(R u63 Z1571 63),(R u63 Z2388 63),Z3738⟩,⟨(R u82 Z998 82),(R (R Z1903 u69 69) u97 97),(R (R Z2721 u55 55) u61 61),Z3883⟩,⟨Z1189,Z2063,(R u62 Z2978 62),Z4056⟩⟩,⟨⟨Z399,(R u32 Z1411 32),Z2265,Z3546⟩,⟨Z788,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u128 Z2477 128),Z3791⟩,⟨(R Z1046 u17 17),(R u98 Z1943 98),Z2757,Z3916⟩,⟨(R Z1230 u96 96),(R (R Z2116 u73 73) u97 97),Z3111,Z4122⟩⟩,⟨⟨Z515,(R Z1471 u61 61),Z2320,Z3615⟩,⟨(R (R Z828 u79 79) u96 96),(R u67 Z1792 67),(R (R Z2620 u55 55) u59 59),Z3828⟩,⟨(R u18 Z1094 18),(R Z2006 u111 111),Z2878,Z3945⟩,⟨Z1274,(R u98 Z2160 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4158⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),(R u82 Z1334 82),(R (R Z2219 u111 111) u123 123),Z3385⟩,⟨Z637,(R u32 Z1514 32),Z2357,Z3688⟩,⟨Z961,Z1860,Z2678,Z3866⟩,⟨Z1156,Z2043,Z2958,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z310,(R (R Z1392 u95 95) u123 123),Z2249,Z3500⟩,⟨Z707,(R u32 Z1620 32),(R u63 Z2399 63),Z3758⟩,⟨(R u82 Z1009 82),(R u34 Z1910 34),Z2732,Z3895⟩,⟨(R u32 Z1197 32),Z2076,Z3001,Z4063⟩⟩,⟨⟨Z403,Z1424,Z2269,Z3572⟩,⟨Z792,Z1754,Z2499,Z3800⟩,⟨Z1058,(R u98 Z1950 98),(R u62 Z2768 62),Z3924⟩,⟨Z1235,(R u34 Z2125 34),(R u128 Z3115 128),Z4129⟩⟩,⟨⟨(R u67 Z546 67),Z1490,(R (R Z2328 u111 111) u125 125),Z3619⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),(R (R Z2641 u119 119) u123 123),Z3832⟩,⟨(R u82 Z1109 82),Z2011,(R (R Z2884 u55 55) u64 64),Z3952⟩,⟨Z1288,Z2170,(R u128 (R (R Z3316 u96 96) u126 126) 128),Z4165⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
