import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2518082 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 14564335817) (lf 3260709) (lf 141838208024582)) (node (lf 12550627475) (lf 5704933395) (lf 3441023) (lf 12550627475)) (node (lf 15906349229) (lf 9298167940976811278492) (lf 138554572243056) (lf 15906349229)) (node (lf 466985) (lf 13577380161132188794928) (lf 466985) (lf 466985))) (node (node (lf 5033287691) (lf 1053962173263995018) (lf 3277117) (lf 5033287691)) (node (lf 35736342732817) (lf 1777863) (lf 1523770) (lf 35736342732817)) (node (lf 35737416622121) (lf 15101264080) (lf 35737416622121) (lf 35737416622121)) (node (lf 35738222026781) (lf 958517) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 113809185431691) (lf 12322848423038629232654) (lf 3490145) (lf 113809185431691)) (node (lf 7046832169) (lf 121510733373595) (lf 105564793733166) (lf 7046832169)) (node (lf 106114751766673) (lf 59930564976683) (lf 106114751766673) (lf 106114751766673)) (node (lf 139100905906333) (lf 139104597410012) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 10403111059) (lf 123709085573325) (lf 3506545) (lf 10403111059)) (node (lf 129205167055019) (lf 123709890978005) (lf 131954281152576) (lf 129205167055019)) (node (lf 12416622771) (lf 139104396091627) (lf 12416622771) (lf 12416622771)) (node (lf 12953518256) (lf 8657969217) (lf 12953518256) (lf 12953518256)))) (node (node (node (lf 9799024774) (lf 1663051) (lf 3359023) (lf 9799024774)) (node (lf 14698373275) (lf 6241820755) (lf 1179664) (lf 14698373275)) (node (lf 11142112670088899674150) (lf 6376087631) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 11584834534455804051498) (lf 132506990739632) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 10403045515) (lf 7315497035) (lf 3547567) (lf 10403045515)) (node (lf 160532187676712) (lf 1728663) (lf 1835104) (lf 160532187676712)) (node (lf 62126769446957) (lf 196819561496646) (lf 62126769446957) (lf 62126769446957)) (node (lf 68723839311901) (lf 7852597337) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 113811198713999) (lf 936862535504150670) (lf 3359083) (lf 113811198713999)) (node (lf 15637815465) (lf 120960977551514) (lf 131953073193006) (lf 15637815465)) (node (lf 132504104607889) (lf 130307900137643) (lf 132504104607889) (lf 132504104607889)) (node (lf 4362592303) (lf 1056863) (lf 4362592303) (lf 4362592303))) (node (node (lf 14161240211) (lf 132505178595529) (lf 3252619) (lf 14161240211)) (node (lf 1053937981860438154) (lf 139103053766869) (lf 128656685744206) (lf 1053937981860438154)) (node (lf 12416622741) (lf 139104127639725) (lf 12416622741) (lf 12416622741)) (node (lf 1745101) (lf 3285391) (lf 1745101) (lf 1745101)))) (node (node (node (lf 10134610055) (lf 129206509478091) (lf 3211569) (lf 10134610055)) (node (lf 846763051944411276) (lf 16443416787) (lf 105562780467216) (lf 846763051944411276)) (node (lf 97318524510351) (lf 106390194929471084095537232) (lf 97318524510351) (lf 97318524510351)) (node (lf 103916399583387) (lf 7852417075) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 13624369291) (lf 14832738507) (lf 3342661) (lf 13624369291)) (node (lf 12081004712) (lf 6510288981) (lf 102265050841116) (lf 12081004712)) (node (lf 91882494582086001678942224) (lf 1908841) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 106115557187741) (lf 1693423836420833336) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 11745222791) (lf 1712209) (lf 3244397) (lf 11745222791)) (node (lf 58827831877675) (lf 53332555817045) (lf 123157785346106) (lf 58827831877675)) (node (lf 434227) (lf 15772237994) (lf 434227) (lf 434227)) (node (lf 35738222010417) (lf 1056893) (lf 35738222010417) (lf 35738222010417))) (node (node (lf 1237139) (lf 132505178595473) (lf 3187075) (lf 1237139)) (node (lf 4094042157) (lf 123709890928797) (lf 128657491050586) (lf 4094042157)) (node (lf 1396149973103820838) (lf 1135037413930401964) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 13893181639) (lf 3449251) (lf 13893181639) (lf 13893181639)))) (node (node (node (lf 13355901063) (lf 129206509461643) (lf 3391803) (lf 13355901063)) (node (lf 1261718) (lf 16443482325) (lf 131951059927056) (lf 1261718)) (node (lf 96768768655502) (lf 123709890961617) (lf 96768768655502) (lf 96768768655502)) (node (lf 103366643761306) (lf 203416228479026) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 43433863553039) (lf 15906611405) (lf 3391835) (lf 43433863553039)) (node (lf 319495) (lf 12765570287955625000986) (lf 123155772080156) (lf 319495)) (node (lf 106114751783081) (lf 7584161865) (lf 106114751783081) (lf 106114751783081)) (node (lf 106115557138589) (lf 14020102025498824900668) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 1187857) (lf 62127843434513) (lf 3408241) (lf 1187857)) (node (lf 10994736874783114616842) (lf 68725718605853) (lf 113262583201856) (lf 10994736874783114616842)) (node (lf 102816485367955) (lf 68727060930605) (lf 102816485367955) (lf 102816485367955)) (node (lf 96718788228421268019740704) (lf 1056881) (lf 96718788228421268019740704) (lf 96718788228421268019740704))) (node (node (lf 10537361555) (lf 123709085524113) (lf 3416479) (lf 10537361555)) (node (lf 12684992683) (lf 139103053717661) (lf 131956428636256) (lf 12684992683)) (node (lf 1515577) (lf 62129722695729) (lf 1515577) (lf 1515577)) (node (lf 7047028807) (lf 3383707) (lf 7047028807) (lf 7047028807))))) (node (node (node (node (lf 1138823) (lf 15638077641) (lf 3309861) (lf 1138823)) (node (lf 14698111123) (lf 14698586323) (lf 3473791) (lf 14698111123)) (node (lf 1433647) (lf 9298167940976408625308) (lf 1433647) (lf 1433647)) (node (lf 12416614568) (lf 13577380161131920359472) (lf 12416614568) (lf 12416614568))) (node (node (lf 2885902347) (lf 1679437) (lf 3375425) (lf 2885902347)) (node (lf 53328528777233) (lf 14564253847) (lf 1572928) (lf 53328528777233)) (node (lf 35737416622097) (lf 876643) (lf 35737416622097) (lf 35737416622097)) (node (lf 68723839311931) (lf 8389566517) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 9731956871) (lf 114912858300559) (lf 3514795) (lf 9731956871)) (node (lf 11879653543) (lf 120410684874907) (lf 113261375242286) (lf 11879653543)) (node (lf 132504104607917) (lf 1630362445917470794) (lf 132504104607917) (lf 132504104607917)) (node (lf 9298010295745849426076) (lf 139104597409980) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 12013723795) (lf 132505178595533) (lf 3359091) (lf 12013723795)) (node (lf 129204361715851) (lf 123709890977997) (lf 138551351017536) (lf 129204361715851)) (node (lf 12685058227) (lf 132507057873101) (lf 12685058227) (lf 12685058227)) (node (lf 178126521466952) (lf 8657838145) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 4764852231) (lf 58829979639883) (lf 3408175) (lf 4764852231)) (node (lf 120409073868947) (lf 7852433491) (lf 85771570872336) (lf 120409073868947)) (node (lf 11142112670088899674126) (lf 1843297) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 11584834534455804051482) (lf 132506990543024) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 11476787339) (lf 7315529805) (lf 3195205) (lf 11476787339)) (node (lf 1417385) (lf 1630359) (lf 1917034) (lf 1417385)) (node (lf 35737416572945) (lf 196819561496614) (lf 35737416572945) (lf 35737416572945)) (node (lf 95509714816837451367415836) (lf 7852466233) (lf 95509714816837451367415836) (lf 95509714816837451367415836))) (node (node (lf 11745222795) (lf 114363102478478) (lf 3391851) (lf 11745222795)) (node (lf 15637881001) (lf 990912328639266970) (lf 105565599039546) (lf 15637881001)) (node (lf 8855234388183685070992) (lf 15839617226) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 516155) (lf 1056831) (lf 516155) (lf 516155))) (node (node (lf 14161436819) (lf 114912858284177) (lf 3375481) (lf 14161436819)) (node (lf 1053944578930204810) (lf 139103053766861) (lf 131955220676686) (lf 1053944578930204810)) (node (lf 16443187381) (lf 139104396091597) (lf 16443187381) (lf 16443187381)) (node (lf 14228750536) (lf 3293443) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 11208351879) (lf 129207314784459) (lf 3424567) (lf 11208351879)) (node (lf 990895282651873420) (lf 14832836821) (lf 113259361976336) (lf 990895282651873420)) (node (lf 792729753094504590) (lf 106390194929471084095537184) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 846779546229620890) (lf 203417436569682) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 13624500363) (lf 15906480331) (lf 3211591) (lf 13624500363)) (node (lf 1368103) (lf 6510288969) (lf 105563585773596) (lf 1368103)) (node (lf 106114751783085) (lf 925801) (lf 106114751783085) (lf 106114751783085)) (node (lf 139101174472891) (lf 1693423835615526968) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 13892706439) (lf 53331750412361) (lf 3309933) (lf 13892706439)) (node (lf 58827831894059) (lf 53332555817037) (lf 128655343566906) (lf 58827831894059)) (node (lf 3557187603) (lf 1941613) (lf 3557187603) (lf 3557187603)) (node (lf 35738221944865) (lf 8658067569) (lf 35738221944865) (lf 35738221944865))) (node (node (lf 1237127) (lf 132506252353741) (lf 3219847) (lf 1237127)) (node (lf 7315267629) (lf 139103322218701) (lf 131956025983066) (lf 7315267629)) (node (lf 1396149973103820822) (lf 1135039063399170220) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 13490512007) (lf 3482023) (lf 13490512007) (lf 13490512007)))) (node (node (node (lf 13356032135) (lf 129207314768011) (lf 3440955) (lf 13356032135)) (node (lf 1261710) (lf 14832803989) (lf 138548129792016) (lf 1261710)) (node (lf 96218677297294) (lf 123709823844560) (lf 96218677297294) (lf 96218677297294)) (node (lf 102816283967642) (lf 2007157) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 43433863536651) (lf 1695823) (lf 3490139) (lf 43433863536651)) (node (lf 11678318759) (lf 12765570287955624935450) (lf 131951865233436) (lf 11678318759)) (node (lf 132503030849705) (lf 7584161833) (lf 132503030849705) (lf 132503030849705)) (node (lf 139101174472885) (lf 14020102025498824769596) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 44533509398543) (lf 62128917192781) (lf 3441009) (lf 44533509398543)) (node (lf 96218878664843) (lf 53332555767837) (lf 119859653066816) (lf 96218878664843)) (node (lf 12081062034) (lf 13429734148749316948012) (lf 12081062034) (lf 12081062034)) (node (lf 106115490054320) (lf 1056865) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 10537361547) (lf 132506252353681) (lf 3359103) (lf 10537361547)) (node (lf 15906218155) (lf 139103053652125) (lf 138553498501216) (lf 15906218155)) (node (lf 4362543157) (lf 62129722499121) (lf 4362543157) (lf 4362543157)) (node (lf 5973352521) (lf 3178789) (lf 5973352521) (lf 5973352521))))) (node (node (node (node (lf 1204359) (lf 14027399305) (lf 3326245) (lf 1204359)) (node (lf 12550627467) (lf 120410819158163) (lf 3506559) (lf 12550627467)) (node (lf 26941189349415) (lf 6510338139) (lf 26941189349415) (lf 26941189349415)) (node (lf 33539064487979) (lf 132507057660081) (lf 33539064487979) (lf 33539064487979))) (node (node (lf 9597722763) (lf 5436448843) (lf 3473729) (lf 9597722763)) (node (lf 53330676293661) (lf 1728711) (lf 1687630) (lf 53330676293661)) (node (lf 62126769446959) (lf 7047241767) (lf 62126769446959) (lf 62126769446959)) (node (lf 68723570860085) (lf 16913440948) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 11745239183) (lf 113813078204559) (lf 3424615) (lf 11745239183)) (node (lf 12416524455) (lf 120960977617098) (lf 119858445107246) (lf 12416524455)) (node (lf 106114751733905) (lf 1630362445917470762) (lf 106114751733905) (lf 106114751733905)) (node (lf 4362592315) (lf 139104597278908) (lf 4362592315) (lf 4362592315))) (node (node (lf 14161207443) (lf 114912858316945) (lf 3391859) (lf 14161207443)) (node (lf 129205167022219) (lf 139103322218715) (lf 119860592590926) (lf 129205167022219)) (node (lf 16443154611) (lf 132507057873069) (lf 16443154611) (lf 16443154611)) (node (lf 1679561) (lf 3162371) (lf 1679561) (lf 1679561)))) (node (node (node (lf 4764917767) (lf 58829174300683) (lf 3457327) (lf 4764917767)) (node (lf 8043618171440365453450) (lf 14564368595) (lf 95667175669776) (lf 8043618171440365453450)) (node (lf 11142112670088899641358) (lf 53332555800609) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 11584834534455803985946) (lf 132506722107568) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 13624270987) (lf 7315628109) (lf 3227973) (lf 13624270987)) (node (lf 1482921) (lf 118761350283414) (lf 1966192) (lf 1482921)) (node (lf 62126769446953) (lf 196819561267238) (lf 62126769446953) (lf 62126769446953)) (node (lf 106115557187765) (lf 1693423836420964440) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 13892706443) (lf 114363102445710) (lf 3457387) (lf 13892706443)) (node (lf 1400875) (lf 120410617757850) (lf 113262180548666) (lf 1400875)) (node (lf 8855301943827363070096) (lf 15839617194) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 516143) (lf 778303) (lf 516143) (lf 516143))) (node (node (lf 116560313360530) (lf 132506252353743) (lf 3424633) (lf 116560313360530)) (node (lf 3288703019) (lf 139103053766813) (lf 138552290541646) (lf 3288703019)) (node (lf 12685058197) (lf 139104396091565) (lf 12685058197) (lf 12685058197)) (node (lf 1630279) (lf 3350935) (lf 1630279) (lf 1630279)))) (node (node (node (lf 13355835527) (lf 129207314800843) (lf 3522871) (lf 13355835527)) (node (lf 8117414155484147122316) (lf 16443449557) (lf 119856431841296) (lf 8117414155484147122316)) (node (lf 96768768688294) (lf 106390194929471084095471648) (lf 96768768688294) (lf 96768768688294)) (node (lf 103366643826858) (lf 203417436569650) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 918828891648401546) (lf 14832771277) (lf 3457359) (lf 918828891648401546)) (node (lf 335911) (lf 15101272277) (lf 113260167282716) (lf 335911)) (node (lf 97318524526737) (lf 860233) (lf 97318524526737) (lf 97318524526737)) (node (lf 139100906021045) (lf 2072701) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 113811198697607) (lf 62128917192783) (lf 3342701) (lf 113811198697607)) (node (lf 58827026554891) (lf 68725987057755) (lf 131953878499386) (lf 58827026554891)) (node (lf 483379) (lf 68727060930667) (lf 483379) (lf 483379)) (node (lf 96718788228421268288241696) (lf 8658067553) (lf 96718788228421268288241696) (lf 96718788228421268288241696))) (node (node (lf 1269787) (lf 123709085556881) (lf 3375485) (lf 1269787)) (node (lf 7315365933) (lf 123709890863261) (lf 138553095848026) (lf 7315365933)) (node (lf 1396149973103722518) (lf 1974385) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 13893165191) (lf 3514795) (lf 13893165191) (lf 13893165191)))) (node (node (node (lf 7305658333200028598407) (lf 981897982156300426) (lf 3473723) (lf 7305658333200028598407)) (node (lf 1228942) (lf 9003002018649834406036) (lf 1277980) (lf 1228942)) (node (lf 1450033) (lf 15101296856) (lf 1450033) (lf 1450033)) (node (lf 1548349) (lf 1024117) (lf 1548349) (lf 1548349))) (node (node (lf 43433863536647) (lf 12322848423588720623630) (lf 3318163) (lf 43433863536647)) (node (lf 11275657350) (lf 121510733439179) (lf 138548935098396) (lf 11275657350)) (node (lf 106114751783057) (lf 15638003880) (lf 106114751783057) (lf 106114751783057)) (node (lf 139101174472877) (lf 14020102025498287898684) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 3422740499) (lf 62128917192777) (lf 3457393) (lf 3422740499)) (node (lf 129204361732267) (lf 53332555702301) (lf 123158187999296) (lf 129204361732267)) (node (lf 4094074931) (lf 13429788191944845393964) (lf 4094074931) (lf 4094074931)) (node (lf 12953551032) (lf 1056833) (lf 12953551032) (lf 12953551032))) (node (node (lf 12550643867) (lf 8855446076609772716176) (lf 3383707) (lf 12550643867)) (node (lf 12685025453) (lf 8265136760400524181660) (lf 131957099724906) (lf 12685025453)) (node (lf 4362543145) (lf 62129454063665) (lf 4362543145) (lf 4362543145)) (node (lf 14027399367) (lf 3195173) (lf 14027399367) (lf 14027399367))))) (node (node (node (node (lf 1204363) (lf 15638143177) (lf 3244331) (lf 1204363)) (node (lf 14698111115) (lf 14698569875) (lf 3539327) (lf 14698111115)) (node (lf 26941189349391) (lf 6510338127) (lf 26941189349391) (lf 26941189349391)) (node (lf 32439015923739) (lf 132506990739664) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 11476770955) (lf 6241755211) (lf 3522881) (lf 11476770955)) (node (lf 53330676293649) (lf 14161600663) (lf 1785946) (lf 53330676293649)) (node (lf 62125695688721) (lf 7047012391) (lf 62125695688721) (lf 62125695688721)) (node (lf 68723570860061) (lf 16443408564) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 13892722831) (lf 114363102478534) (lf 3457383) (lf 13892722831)) (node (lf 12416589993) (lf 120960977617050) (lf 123156980039726) (lf 12416589993)) (node (lf 132504104607913) (lf 1630361895557480490) (lf 132504104607913) (lf 132504104607913)) (node (lf 532543) (lf 139104060407996) (lf 532543) (lf 532543))) (node (node (lf 12013756563) (lf 123709085573321) (lf 3424627) (lf 12013756563)) (node (lf 837765199746654346) (lf 123709890977949) (lf 123159127523406) (lf 837765199746654346)) (node (lf 12685090997) (lf 139104127639757) (lf 12685090997) (lf 12685090997)) (node (lf 1745097) (lf 3187075) (lf 1745097) (lf 1745097)))) (node (node (node (lf 4765048839) (lf 120410416455883) (lf 3522863) (lf 4765048839)) (node (lf 1286173) (lf 14832804051) (lf 102264245534736) (lf 1286173)) (node (lf 11142112669538808283150) (lf 53332287299617) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 11584834533905444192282) (lf 1085497268139327664) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 11476885643) (lf 14027432139) (lf 3293509) (lf 11476885643)) (node (lf 1482925) (lf 1777753) (lf 2064508) (lf 1482925)) (node (lf 62126769446929) (lf 196819158614054) (lf 62126769446929) (lf 62126769446929)) (node (lf 106115557187757) (lf 1693423836420964408) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 113811198697611) (lf 113813011087502) (lf 3178861) (lf 113811198697611)) (node (lf 58827026571307) (lf 1810525) (lf 119859250413626) (lf 58827026571307)) (node (lf 1466419) (lf 129758144315562) (lf 1466419) (lf 1466419)) (node (lf 1581121) (lf 210015311609918) (lf 1581121) (lf 1581121))) (node (node (lf 1237015) (lf 123709085573265) (lf 3449251) (lf 1237015)) (node (lf 4094009387) (lf 139103322218709) (lf 123159932829786) (lf 4094009387)) (node (lf 16443220149) (lf 1080994218401956012) (lf 16443220149) (lf 16443220149)) (node (lf 1468216364308684806) (lf 3416479) (lf 1468216364308684806) (lf 1468216364308684806)))) (node (node (node (lf 11208417415) (lf 120410416439435) (lf 3359035) (lf 11208417415)) (node (lf 990895282651824268) (lf 14564368533) (lf 123154966773776) (lf 990895282651824268)) (node (lf 96768768688270) (lf 106390194929471083827036192) (lf 96768768688270) (lf 96768768688270)) (node (lf 103366643826842) (lf 203417436438578) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 1171471) (lf 15906513101) (lf 3490127) (lf 1171471)) (node (lf 385063) (lf 15101272265) (lf 119857237147676) (lf 385063)) (node (lf 132503030849709) (lf 860201) (lf 132503030849709) (lf 132503030849709)) (node (lf 139100906021037) (lf 14020102025498824900700) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 13892968591) (lf 53331750412305) (lf 3375473) (lf 13892968591)) (node (lf 58827831861259) (lf 53332555816989) (lf 138550948364346) (lf 58827831861259)) (node (lf 417811) (lf 68727060930637) (lf 417811) (lf 417811)) (node (lf 96718788228421268288176160) (lf 8658067521) (lf 96718788228421268288176160) (lf 96718788228421268288176160))) (node (node (lf 50031738724379) (lf 132506252353737) (lf 3391869) (lf 50031738724379)) (node (lf 11879686315) (lf 139103322218653) (lf 128657893703776) (lf 11879686315)) (node (lf 1396149972701069334) (lf 62129722695761) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 5436416071) (lf 3547567) (lf 5436416071) (lf 5436416071)))) (node (node (node (lf 109962438246537) (lf 1053955576194228362) (lf 3522875) (lf 109962438246537)) (node (lf 10335993998) (lf 1777875) (lf 1425454) (lf 10335993998)) (node (lf 35737416622125) (lf 15101296848) (lf 35737416622125) (lf 35737416622125)) (node (lf 35738222026805) (lf 958549) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 9731956875) (lf 12322848423588720590862) (lf 3375457) (lf 9731956875)) (node (lf 3825606697) (lf 121510733439131) (lf 102266258800686) (lf 3825606697)) (node (lf 132504104607919) (lf 1925227) (lf 132504104607919) (lf 132504104607919)) (node (lf 139101174472861) (lf 139104127525053) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 5570224147) (lf 62128917192721) (lf 3482023) (lf 5570224147)) (node (lf 102816082649227) (lf 68725987057693) (lf 128655746220096) (lf 102816082649227)) (node (lf 4094107701) (lf 13429788193594314162220) (lf 4094107701) (lf 4094107701)) (node (lf 12953551024) (lf 8657969249) (lf 12953551024) (lf 12953551024))) (node (node (lf 14698127515) (lf 1728595) (lf 3408255) (lf 14698127515)) (node (lf 15906250925) (lf 9298167940976811344028) (lf 138554169589866) (lf 15906250925)) (node (lf 532537) (lf 13577380161132188991568) (lf 532537) (lf 532537)) (node (lf 15638012103) (lf 3227941) (lf 15638012103) (lf 15638012103))))))
set_option maxRecDepth 65536 in
private def p2518082 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140e24b8127098d 0x1306093812f0981 0x130424681250921 0x124610081ea891b) (w 0x130612781fd0495 0x108a282c1ed0651 0xfdc213450788fa 0x11b6237846c884f)) (q (w 0xeb2204c47d0811 0x4400445098666 0x11ec1e7450b80c6 0x11f421f450d87f2) (w 0x144623e847a8a1f 0xc5c289c3cf087e 0x145e23e84168a2b 0xcbc223c3f3088d))) (q (q (w 0x1446288846a8a33 0xb12284c509079e 0x8bc248451b842a 0x11ec23e84568a3b) (w 0x99413581ea8a3f 0x10b4234845084cb 0x422135c1e306ba 0x12141e7435d816e)) (q (w 0x14860d084ba890b 0x45c08d80c30179 0x14960bf81708a47 0x149e07c80fb0785) (w 0xfa61f484010151 0xd2a200c1bf0125 0x9b4190452986c2 0x14b602b809a8a57)))) (q (q (q (w 0x75a297c3f908e9 0x110c2204531838a 0x10d622f84348a67 0x10da29ac2770641) (w 0xfc420944378886 0x14de23c84188827 0x14e603c807b0011 0x10140f183ed0861)) (q (w 0x14f613381ea8a77 0xc7419082f305de 0x14f6171853c8a7f 0xf3a2a0c2870011) (w 0xbbc0f544818902 0x15c27242f385e6 0x13427244c5898a 0xfcc20645438012))) (q (q (w 0x2402684e68a8b 0x152602680088a8f 0x131a204c40908e9 0xb322a5c4e700ae) (w 0x9840f545418a82 0x153e04380088a9b 0xc1427a45518106 0x117c241455389f6)) (q (w 0x434206c3cf081a 0x103e1fb840e8aab 0x155e0de813303bd 0x11da2acc2eb03d5) (w 0x5fc26e455b88f2 0xfd422083148abb 0x110609c80b087eb 0x2c22afc04d0135))))) (q (q (q (q (w 0xfb420245618266 0x85c16443ed8152 0x158e025809a880b 0x6522b0c1390ac1) (w 0x15960d781db01ee 0x130a1fec3fd0151 0x222b3c04d0096 0x27a2b4c0850102)) (q (w 0x4fc256456b80ae 0x15be18384a48adb 0x222b8c0830131 0x11e421c45738106) (w 0x6f40a181de8873 0x68c0d084bc8aeb 0x75c283847a8aef 0xc8c27b4507879e))) (q (q (w 0xe24101833c8af3 0x81c1c6457b8716 0xb6427742018402 0x9f2103c4b909f6) (w 0x11222bec1e703d2 0x2bc0c1444988fa 0x48c0ec447d8156 0x664033815a8aff)) (q (w 0x11bc2334581832a 0x93c11782208b07 0xdc22c3c24d0b0b 0x16261c68389046e) (w 0xb1c1668231043d 0x40c26280570b17 0x760fa801c8b1b 0x118a224c44908e9)))) (q (q (q (w 0x69c1ca83bb0a5e 0x93a231c3c902aa 0xb7c231452f83ea 0x164623583b28b1f) (w 0x1cc2c9c0710011 0xb3404f82170b2b 0x184039854e8b2f 0x15a22a7c09d0136)) (q (w 0x27404d859980e6 0x15c603885708b37 0x134029859d8012 0x27c15485968b3f) (w 0x168607b80b08b2f 0x66c2d1c0f901d1 0xac2d145a5832e 0x13ba2d1c1970336))) (q (q (w 0xf922d3c4e70612 0x2a400083fb08e2 0x33e06780d508e3 0xc14266859f099d) (w 0x167c27845a9860e 0x11e423244f189d2 0x162e143858a88cb 0x14427780090106)) (q (w 0x131c11d83090096 0xa1c2c644c78a96 0x130c02880090106 0x127a2a5c567098a) (w 0x152e2a5856780ae 0x15ca2c6c0710131 0x163c25a45738052 0x22403f80530b52)))))) (q (q (q (q (q (w 0x129c2548573060e 0x12922b9c4a9060a 0x163e2c68009009a 0x15cc2c780530949) (w 0x15ce19184a9060e 0x167e2a9859f09d9 0x15ce25483070ae6 0x15cc2cfc39d0b3d)) (q (w 0x12a4182830709e2 0xf9c1f2800089e3 0xf9e03f809a87cb 0x102a07bc0f701d5) (w 0x4622b9c41908f2 0x153a07bc11b01ee 0x81400f44f189e2 0x13ea00ec0bb003a))) (q (q (w 0xb3200fc4ed060e 0x15bc25440bb8066 0xc1418384e4840b 0xc1425345a78b4e) (w 0x58e0b1815a8b53 0x13c42d5c5a90951 0x1126224834689e3 0x63a134c26903d5)) (q (w 0x43a2d6c3cd02aa 0xfdc20f45af816e 0x107e1ce83ba87ef 0x7c25a82df034e) (w 0x20c03f80090a5e 0x12da2d8c3070792 0x241dc8079034e 0xd2c0fa839d06a6)))) (q (q (q (w 0x16c42a985a7049e 0x154e18284f10792 0xf2416f81a70775 0x7c25a85b1873a) (w 0x154c2d4821500fe 0x11d418384f1005e 0x12d200fc41707f2 0x165c27645538b2e)) (q (w 0xc1c1f385530b62 0x11d4182801f094e 0x131200fc41707f2 0xfe601b83cd0b5e) (w 0x85426180510b1d 0x167c1cb827f059a 0x15021cbc30709e2 0xe5a20bc21500a6))) (q (q (w 0x106c1f8846702aa 0xfbc205801f07f2 0xc1418380cd0832 0x14402984c2872f) (w 0xac1cb80830012 0xfbc205801f07f2 0xc1418380cd0832 0x102c06683cd0b5e)) (q (w 0x7c01b841907de 0xe5e20b84a4803f 0xac04c80110b25 0xaa405d800887e3) (w 0x27c03980710177 0x14c2c943f187e2 0x169c04d80990056 0x7c2d6807507e2))))) (q (q (q (q (w 0xac1cb401f819a 0xe5e18384f1013e 0x16341cb80730175 0x854029852e8177) (w 0x20c26683978012 0x13c405d8089005e 0xc14253801f060e 0x2ee05b832e803f)) (q (w 0xd44197c2150add 0x11d200fc4f1003e 0x14c04e43f18a2e 0xc1400f84a687f3) (w 0xc41a8401f8952 0xd4c1a64417805e 0x119e1a983b88837 0xd42261c215049d))) (q (q (w 0xe0a262c02b005a 0xd32278c25f024e 0xcbc254451786c2 0x10961f98424865f) (w 0x1172197c32f0b55 0x6741e24425884a 0xd841e0445d8736 0x154e0fa80088a83)) (q (w 0x39c2c7c0510011 0x165404c80890106 0xd2c1b4854f0056 0xcbe00f832f06a2) (w 0x39c017802b0135 0xcbe19785aa8a9f 0xb322acc2e90ab1 0x7ce15281f30aa2)))) (q (q (q (w 0x167e04582870599 0x222d7c3cd0b5d 0xe9c29345b18032 0x6d40ad45b3815e) (w 0xb1a0dac5a30332 0x7c42ac408b8116 0x11322d1c24f058a 0xd1c20e845f88be)) (q (w 0x45a2dac0d30b5a 0x2f207ec0f901fa 0x45c08d80c3002e 0x168e15285a28187) (w 0xbc08d45b7849e 0x168c2d545b981ee 0x7cc0f545a3803e 0x169c16282e905d6))) (q (q (w 0x7ce152801f0b46 0xf1c1e0816f074d 0x7a4174c233054b 0x7c2d3821f0582) (w 0xba22d1c031065e 0x7c11081e90462 0x154c2d142e9865e 0x7cc01882e90106)) (q (w 0x62a0f9c2ab013e 0xfcc25f841d02aa 0x3ac1c2844d022e 0xd4c080836f0686) (w 0xa541e283c1033a 0xf3403982ad0a3a 0x7c0448075065e 0xb0c2d1824d041e))))))) (q (q (q (q (q (q (w 0x82401882e90582 0xba4041800903e6 0x16d4250420f8062 0xba40448075041e) (w 0xcbc25582090062 0x83e19784ab0646 0xc1c2d485970949 0x112a107c4a9041e)) (q (w 0xaa416642e988f2 0x93c2b743f3813e 0x7ce25481f3041e 0x133a107c3f70311) (w 0xc142c680830ad2 0x134220ec4a9000a 0x1340da84cd060e 0xcbc00f80090052))) (q (q (w 0xc142a1444b83e6 0x169c11d80530a8e 0xc1c02984cc8477 0x112e0f984d10896) (w 0x8ec22580890369 0x6d60f9832f003e 0x6d211dc1030b1a 0x13420dac103083a)) (q (w 0x20c04084cf060a 0x33406981b4883b 0x16b20dac32f0956 0x16bc20583ef0832) (w 0x7cc01b858d00ea 0x107411d41b5836a 0xa641e341b5836a 0x149c07d85b30477)))) (q (q (q (w 0x1c0da80e901f2 0x7e081832f003e 0x7cc00480530409 0x7cc0268204836b) (w 0x152a00fc01f036a 0x7c2638305060e 0x14f200fc1f3065e 0x9b418d41b585c2)) (q (w 0x1324091849883e7 0xd541de4123891a 0xcbe1aa8380840b 0x7aa1f7c46f0889) (w 0x69c259440b85c6 0x107614981ea8833 0x532222c0570495 0x32419e414d815e))) (q (q (w 0x7aa19ec3870716 0xab4225c2b5056e 0xaf611882bd089b 0x137a205c2e10815) (w 0x4041b7446f8646 0x1532246c3c1078a 0x10241de44bf84ce 0xf2406983550216)) (q (w 0xc242534409879a 0x7840b381de898f 0x131e26384a48993 0x77c0ee80c70305) (w 0x9de13b81ea8a3b 0x272293c03f0135 0x150e04d853d80c2 0x2a22a3c27903d5))))) (q (q (q (q (w 0xa541e0453b8a76 0x152e05b849e852b 0xbfe17f81e90601 0x22180c0c50161) (w 0x91a2a6c0290026 0x8c41634553842a 0x9d418f456f859a 0xf3c28883b08b2f)) (q (w 0xc4a288c39d0763 0xc410f43138a26 0x75210fc2c7058a 0xa72289c3d70352) (w 0xe2214ec2a70546 0xd541a14147828e 0x9ce13982768547 0xc5a06dc0db0161))) (q (q (w 0x6fc0ee425384a6 0xa9e23f83ce84ef 0xc4a2d1c0fb01cd 0x11e423f45a785aa) (w 0xedc23bc3cf08ee 0x10c621881e288f3 0x11ee23d850f0621 0x63c23fc3f7090d)) (q (w 0x10a420a418f879e 0xf3c0b98487082b 0x143e016809a8853 0x16a61258015048d) (w 0xf3a2d5c1a70315 0xccc194451f8a3e 0x10b621681e28b5b 0x84e10982e30589)))) (q (q (q (w 0x9aa217c42f03c5 0x11ec1e7426b81e6 0x10ee221843a88f7 0x872221c47f079d) (w 0x11fe1a6834b0066 0x22221c4430315 0xa404e406380c6 0x73c09140298132)) (q (w 0x14960e385248247 0x169a2d7c2f10639 0xfac0004305860a 0xfae1fd80a88003) (w 0x2a21fdc3ff0151 0x10ac0f140a98806 0xffe24383ce83c7 0xff21e7c483079d))) (q (q (w 0x11cc0f143fd88e6 0xfee23483fa83c7 0x2201c4690859 0x10f42174001887a) (w 0xc161ea83048857 0x16aa216c1ed048d 0x6840ea442f80ee 0xcd419b853a887b)) (q (w 0x3a601780e888d3 0x11ce00380690b49 0xcf2241c50d0845 0xb4110448786d6) (w 0xdc2016c24d048e 0xdc61c3838d01fe 0x7621c6c439054d 0x8bc16244398906)))))) (q (q (q (q (q (w 0x4740ce81de8b4f 0x16ce0bc81dc8b57 0xae2230c43b08c1 0xae61dd842f0722) (w 0x221c8c0fb06e5 0x11fa2dac043007e 0x10ac22945bb86c2 0x3d607a835b0857)) (q (w 0x14ea1adc0430139 0xae21abc35906ae 0xe0a15cc2d900ee 0xf1a1acc1d7084a) (w 0x8c41a5442582de 0x11ee12a847a88a7 0xbe617c82fb03d5 0xa5217dc3ed08a9))) (q (q (w 0x77a14ac2a50526 0x7f41c344558292 0x80c1c445bd83fe 0x8b413542038716) (w 0x9ae199837f0706 0x89e11682270685 0x662116c21b0591 0x7621bfc19b02c6)) (q (w 0x9cc18f45bf8846 0x68c24185308b83 0x1ae03584728a63 0x11ce2e082b50639) (w 0x11761d8845d03a9 0xe422e1c14903c1 0xe461a583510472 0x3b41fd840701b1)))) (q (q (q (w 0x3b61fa848481b3 0xfd614982350921 0xe4a1fdc1a303a9 0xb121c9c4810b06) (w 0x7aa162c2390466 0xdb41e14407846a 0x6be0d781da8923 0x26a15cc1a70571)) (q (w 0xa3428d45c5808e 0x4c41fe84108a37 0xff61b483c28263 0xe8e1d181510729) (w 0xd9e0f583670549 0x7ba208c2930a35 0xcac0f1800f0866 0x4a409683ec801f))) (q (q (w 0xcdc05a832a83c7 0x7be118841c816b 0xe1a20ec2190495 0x98c13444338466) (w 0x93c018809a84d3 0xdc621983708063 0xd1a142c285058d 0xdac15240d781ae)) (q (w 0x7a41b742a583d2 0xecc1be81d886d7 0x14cc2368423062e 0xece24284810a1a) (w 0x2721b3c2f306cd 0x5c0044433808e 0xcec1ab451b805e 0x3400043398672))))) (q (q (q (q (w 0x47c09083ea8003 0xbd417881ea8677 0x171e115835e87d7 0x2a608f81210151) (w 0x15602780550011 0xa36149828d058d 0x16142e4c0570499 0xd34119821c8b0b)) (q (w 0x6e40ee45cb86a2 0xea61d483b68373 0x17360cc80670329 0x15ea2e7c559058d) (w 0x13ea09bc0ab026e 0xa3c203457b8546 0x148a164c2cd0592 0xc2203c24b0066))) (q (q (w 0x15cc0c64031809a 0x66c0d6815a8ae7 0x31c0ee45d18332 0x168c1a5414b8296) (w 0x7f416445a386a2 0x26a164c24f0496 0x49c24745d3810e 0x9f611a827c8bab)) (q (w 0x5c2084c40f0211 0x50c0d745d782aa 0x6be08083728287 0x17661a6823306a1) (w 0x1552206c40d021d 0x6a425c4555816e 0x177616a84ae8bb7 0x6bc0cc45df894e)))) (q (q (q (w 0xffa0d7c5d9069a 0x14404e420f841e 0x45c2a681148bc3 0x163a2a6c1990b9a) (w 0x59c0ca458f8096 0x31c06281148bc7 0x8ee11d83a68bcb 0xe922f1c1610bc5)) (q (w 0x97c275423b8476 0xb5c25e43a584ae 0xb5c25844bd85aa 0xd841c445e789a2) (w 0x1e603c858c8bd3 0x166a2c6c0810b19 0x128a2c7c58d0b1e 0x73424f459b8392))) (q (q (w 0x12dc16f84f48bd7 0xac0cc44b7897a 0x65a27ac0850136 0x13d627a809b0a16) (w 0x44e0ef81910225 0x96415d84610701 0x12ac252820b06aa 0x122408d80e10b0a)) (q (w 0x44c08e813d0ada 0x12bc00c801705b2 0x22425384a3093a 0xf2c04d809d00ea) (w 0x17ac0288003079a 0x8e41b743cb838e 0xf141e180e106df 0x1584230c16b0bc6)))))))) (q (q (q (q (q (q (q (w 0x44c0ee813f0266 0x27425180170366 0x71c1e580510136 0x21404d41138bd6) (w 0x6b40ac81928797 0x44409981390162 0x12c2c680088273 0x26a0acc1130bd6)) (q (w 0xf2c00441938102 0x5640c981590226 0x2409c81de8227 0x6c404d80510096) (w 0x17ac0e384a300fa 0x1c2c541138226 0x4e625b8206800f 0x5661e1836f0789))) (q (q (w 0x11840ee419382d6 0x9d42a34207835a 0x4400b811884eb 0xbcc2ac82fc86df) (w 0xbe614c82f9046a 0x3aa17ec2550629 0x17941e5c1190056 0x31e06380c50156)) (q (w 0x10961b084250a81 0xbe61e182f9078d 0xaea230c2730635 0x34c1a2450b8416) (w 0xc8c28c83ce8a8f 0x4cc0de81da8a33 0x13e02784068adb 0x107a197c3d3065d)))) (q (q (q (w 0xf4c102440787a2 0xbf61ef82fc840b 0x81a027c003009d 0x20c0034207815e) (w 0x107e1ec8508800f 0x11ea284c3d10a21 0x714298447b87be 0xbf618382fc838b)) (q (w 0x71223dc30708f5 0xf6413541c587ae 0x5e00b809c84d7 0x76a288c3230655) (w 0x95c24d453188fa 0x95c25a458589da 0x1ec04d458b8916 0xd2c01980e68bc7))) (q (q (w 0x11404e40e7869a 0x125c12c84e68bcb 0x17ae0d3840684b3 0xdce1a685d906e5) (w 0x91a2f6c20b068d 0x8ec24842a18542 0xfa4210449186da 0x108619983ae87d3)) (q (w 0x10c22f7c0e10a99 0x2bc0c941e383c6 0x17c611d83c28327 0x5642f8836b074d) (w 0xdcc07f834c86d7 0xf4423b840681ff 0x5ce0aa8172874f 0x11de0e581130941))))) (q (q (q (q (w 0xd3c06685730215 0x69c03b84090956 0x12242c681270942 0x13402384ad0012) (w 0x16a4125833d006e 0x1274222849f079a 0x112c0f7823905ea 0xb3c25384c7056e)) (q (w 0xc8400f41ef8632 0x334224840685eb 0x12840cb819b033a 0x44031839d08c6) (w 0x82415e82c1042e 0x12741678247049a 0xc8c17284af05ce 0x7ac0f885530956))) (q (q (w 0x66e00f82e305c2 0x66c00f81ef05e9 0xbcc15b853e8337 0x66e00f819b095e) (w 0x2840d4812f06b1 0xeba0f7c3cd0792 0x6740ee8179073a 0x116c2ad846d080e)) (q (w 0x7c61e4838308b2 0x27404d85430a35 0x127c02b81170232 0x128c0f8811d024e) (w 0x12bc24e833303de 0xbcc25682f10912 0x99c13684bf04de 0x7c167819b04a2)))) (q (q (q (w 0x21c28782cc8337 0x7be22680730b26 0x7bc15f82a90131 0xb8c17081eb03fa) (w 0xbd40cd84c7003e 0x66c26382e30896 0x82c277419b803e 0x6cc0ca41ef89ce)) (q (w 0x7f6066811483e3 0xf6c076426f8166 0x28e05184888553 0x45a15ec1cb0bad) (w 0x4241ff42bf81d6 0xb8e0e584428213 0x75a008c0110131 0x5fc21c41d7824a))) (q (q (w 0xbd609e81de85cf 0xd421a7c4f50131 0xacc129421b8436 0xd661d4831084a7) (w 0xd121d4c0450135 0x1ec29343c988be 0xc741788274879b 0x7fc1c344078642)) (q (w 0xd0415d41ff867a 0x96c0f14341877a 0x96e101855883c7 0x25a204c1cb0a19) (w 0x9f41254097852e 0x17a4063427d8982 0x8e40f540cb8196 0xeea14bc38b0402)))))) (q (q (q (q (q (w 0x34c107443985aa 0xd841c5420f8396 0x111613d831e8887 0xc72149c293052d) (w 0xbc164429785e6 0x622224c351098a 0x36c08b444d81a6 0x32e09d80ca81b7)) (q (w 0xd7a09dc0390479 0x46424f42fb85f6 0x6ae1f481aa88b3 0xe9424982550931) (w 0x4d609a8116874b 0xe0a1f4c17f0945 0xb5424a445b8a3e 0xb6c21844638936))) (q (q (w 0x8ac07a42db85ba 0xb9a07ac3b70776 0xb8a16ec3dd024a 0x4042c442e382aa) (w 0x9fc16543898712 0x10c616b84b28597 0x1442064c0c90b41 0x108426a446d816e)) (q (w 0x2bc0dd81588843 0x13062ea84d482b3 0xc5425282570911 0x28e051849c84af) (w 0x13d625782df0939 0x12b2287c5dd04ad 0xc5428dc4a504aa 0x129423d84ac8a3f)))) (q (q (q (w 0x24c14d806c88f7 0xd8407340938122 0xa6e12a851481cf 0x1642287c50f094d) (w 0x6f41fe453f8a1a 0x150e199853e87fb 0x6f41b4823b07f9 0xda62f384ce8477)) (q (w 0x168a1fec33309e1 0xccc22d44f1842a 0xcbe12f832e88b7 0x162a2a9c35508f1) (w 0x157a2acc58505be 0xfc2e9455f80f6 0x62e0e5818a8ae7 0x6220c6c1cb0319))) (q (q (w 0x72c21741898396 0x64e0b38192885f 0x94a11dc0af0475 0x7242bf4253860e) (w 0xff61ec83fc860f 0x1552248c0af0921 0x73416e4555839a 0x63e0e5818e85bb)) (q (w 0xae2173c1c705cd 0xf6c1ac42b98396 0x5ce0e5817286b3 0x10e2129c3db04a5) (w 0xc24285443987aa 0x11360e5844c8613 0xd3a173c3dd05cd 0x13ca0d8c07d0362))))) (q (q (q (q (w 0x13da24ac49507fa 0xb84139435586aa 0xbc404b831c85c3 0x13ec09c83a6812f) (w 0x406080837285e3 0x17aa1b9c50309f1 0xf2c08a450385b2 0x36e2b080da8797)) (q (w 0x10721abc15f06ad 0x38c10d40418082 0x107621884da8437 0xc1e0e48483060d) (w 0x7fa218c48703d5 0x3e424841ff86c2 0xcf2073c0e70a2e 0xb412381e50466))) (q (q (w 0x7a41318430805b 0x4de1b281368467 0x91e286842308b9 0x122212dc3bf04b5) (w 0xc8c2f640a7814e 0xd960d0849c84c7 0x1012142c0830509 0xadc21843bf810e)) (q (w 0xa1c0454405856a 0x112c11b82948117 0x87e2d3821e846f 0xa1e037817902e5) (w 0x84e225829f0425 0x7c15a84bf003d 0x10c608e8458852b 0x112a108c2110895)))) (q (q (q (w 0x7cc15b833d06c6 0x6d60da801e83e7 0xd6a22ec0a10911 0x544292435b80e6) (w 0x142e0cd831e8907 0xab222ec45d0939 0xa822b0c1f500e6 0x21c11642118422)) (q (w 0xa862e4849e845b 0x1282285c50b003d 0xa5428545778aee 0x15fe18e801e852b) (w 0x131c14a819b0639 0x37c291458b803e 0xc7414f821e81bf 0x162c285801f0336))) (q (q (w 0x6d60da850a843f 0xefc14a85610011 0x9840f582850506 0x6d4285801f04ce) (w 0x15fa0dac58b043e 0x131c0da801f0426 0x214293419b8336 0x87e262809a8427)) (q (w 0x99e0398053013d 0x90c10c85930139 0x12fc14783910ac2 0x7c13681b5063a) (w 0x142c130844b0a16 0xfe210cc19b003e 0x104418e424380e6 0x66c2c582e5097e))))))) (q (q (q (q (q (q (w 0x7c28581b50432 0x66e0e583fa803f 0xe320dac01f0389 0x29c25441c5803e) (w 0x161409d849a814f 0x103209dc01f09da 0xcf210cc01f016e 0xc8211ac2350472)) (q (w 0x7c204423984f2 0x9e61aa84f884c3 0xa0e272825509e5 0x147a142c16103b9) (w 0xd84101428f803e 0xa5615b82f28407 0x122214fc52109c1 0x127405080090426))) (q (q (w 0x274021845c8427 0x10e2c6821300e6 0x13f20e4c1c903ad 0x90411f820b04aa) (w 0x9e427d41d7803e 0x84e00f84808417 0x1432120c1c70945 0xfc42174279803e)) (q (w 0x7c18b42e58a06 0xaee00f82ba862f 0xc4218ac01f0629 0x7c11e4311803e) (w 0x8fe00f823e847b 0x1422189c01f0625 0x7c2144355803e 0xe4600f83b0871b)))) (q (q (q (w 0xa9a1d8c01f07fd 0x7c24242a7803e 0xf3e00f83ce877f 0xae20c7c01f031d) (w 0x7c28a42b9803e 0xfe600f851887e3 0x3b21c9c01f0725 0x7c20f40ed803e)) (q (w 0xffe00f847887f7 0xb9a1d3c01f074d 0x7c15442e7803e 0xd0600f83408553) (w 0x141a107c01f041d 0x7c1ac4409803e 0x42600f810886b3 0x95a206c01f0aa9))) (q (q (w 0x7c16e4257803e 0xb8e00f82e285bb 0x154a208c01f0a85 0x7c178441f803e) (w 0x10a600f850e85e3 0xc1a217c01f0a7d 0x7c14d4307803e 0xece00f83b28537)) (q (w 0x91a22dc01f08b5 0x4c05e401f803e 0x7b411f4013822e 0x91e2ad82a6822f) (w 0xab222ec0d3031d 0x59c1e24117822e 0x876118821c878b 0x128a027c04f093d))))) (q (q (q (q (w 0x45424f447987ba 0x4e00981148903 0xa5a242c2f70639 0x14d414b44c58472) (w 0x131e13c85be852f 0x1374268843d0971 0x9e421144ed88f2 0xd8417c450383aa)) (q (w 0xd2c117847e85f3 0x11fe0bf84d88697 0x131a09ac0dd0269 0x8541664507824a) (w 0x142622f83ce859b 0xaea18bc255062d 0x4bc197450b85ae 0x1436023824c865f))) (q (q (w 0x3a60cb80e90329 0x3b20cbc2470779 0x148a123c3d505be 0x1dc28542df80ae) (w 0x68423c8408877b 0x65a050c1cf0142 0xe741ff41978346 0xd1e28483468813)) (q (w 0x63a284c17f0995 0x854224418f82aa 0x9d40a581de8893 0xfd4149414b85de) (w 0xbbe2ed84dc8527 0x9661d2825909f1 0x7821d2c0e10699 0x14f429643f5827a)))) (q (q (q (w 0x8bc126450b80ae 0xf64256422f849e 0x14561e884ae8a1f 0x8060f5820108c1) (w 0x66a152c2eb0549 0xf840e4419b87ae 0xbae0e6835c8393 0x10f218bc3df062d)) (q (w 0x9b40f9435d8396 0x8d60f2823483e7 0x65a050c1cb0141 0xf4c20f41978396) (w 0xf861ec845a87a7 0x7a1d9c3e30765 0xf64208401f87ba 0x7360e6821887bb))) (q (q (w 0x65a10cc3d10811 0xf7c14d419787ae 0x8de18c82368537 0x77a18cc47d0ac9) (w 0x24a07ec13301fa 0x15641894093804a 0x3241c343d787e2 0x17641b1834b0716)) (q (w 0x4e06e80128193 0x16ea06ec17f09c1 0x7d42c340c98192 0xacc1ab8438870f) (w 0x7b419643578562 0x2dc01b837d0492 0x92612881cd05d6 0xcb619e82b70635)))))) (q (q (q (q (q (w 0xf8e270825509b1 0x362204c25509a9 0x8e0c581890046 0x161a06cc15505c9) (w 0xccc1c1418b8006 0x7160e2830885cb 0x104605781bd0a39 0x37220fc1bf0a39)) (q (w 0x72623c81d50392 0xf12007c00f0651 0x8ac1a1416b82d6 0x2942514225844a) (w 0x134a052c49d0952 0x6c0c5422b8646 0x6e02b811b0a46 0x127a069c0d305d5))) (q (q (w 0x114c2dd411b8222 0x441f3418b86c2 0xcc4282401180fe 0x13dc2bc857a8653) (w 0x184166434389f2 0xdec0cb406580ca 0xaea0cbc1b501da 0x2b40a642bb8876)) (q (w 0xc441bb8218829b 0xd32166c279087e 0x1cc04e41018202 0x13dc0e284e68623) (w 0xf5416a80ec838b 0xac422b826a86ef 0x1e4004437b8566 0x17ba1e2c35b079a)))) (q (q (q (w 0x3fe070810101fe 0x16ca048c1690121 0x11242784101833a 0x96e12d854082d3) (w 0x161a17cc20305f1 0x110a1e6c24f0066 0x14d41f542f985f2 0x121a149c2930873)) (q (w 0x24c04d443d83ca 0x54c14083988127 0x113c22883e50806 0x3041bc835f05f6) (w 0x7e4010800b01e6 0x103c288810f0212 0x11941e784470762 0xc8c1a38229054e))) (q (q (w 0x8610884a48017 0xf3c223842d0b59 0x129425f847707b2 0x3bc23440c1856a) (w 0xeb41dc834502be 0xa24235847508be 0x8641c98279079e 0xd4c1ce83d106aa)) (q (w 0x88c119833d095e 0x41424040ef8646 0x2cc0fb82e5023a 0xd1c19585ad019a) (w 0x82422b8447001e 0x30413c83cf073e 0x12b41ec833307f6 0xadc157832301de))))) (q (q (q (q (w 0x12fc23b844b0446 0x8425582b5094a 0x8615a84a5097e 0x12bc1ce847707f5) (w 0xad415b82af06ce 0x8d41b1832c8183 0x112c06084ad04e6 0x3dc24f40c1856a)) (q (w 0xbcc11b831e81df 0x11dc1fd839d095e 0x54e25682b7055e 0x84c2c181550729) (w 0x10f425783d1073a 0x9cc25081cb0646 0x3042558153056a 0x9cc20240c18896))) (q (q (w 0xe420afc2b502a6 0xf4425183e9038e 0xe420641f7895e 0x7e608e813f093e) (w 0x76c1c7819d08cd 0x170c198848903f2 0x11ac23a8179075a 0x7dc08982790722)) (q (w 0x54c1398021055e 0x12bc1e880c1056a 0x57c257839d02be 0x12240fc81e08043) (w 0x14ac25240c18b86 0x12bc1e880210182 0x14c42c440c182f2 0x51a089c13f0712)))) (q (q (q (w 0x6b41dc80b106a6 0x53c18c80e9033a 0x44c24f80b702e2 0x11d406083af0662) (w 0xec413c841508d6 0x12bc1ce83d108ee 0x44e21c849c8183 0x8416783bb0352)) (q (w 0x11d418e84af07a2 0x304251802104f2 0x11dc25783d1073a 0xc6c1c2854c8183) (w 0xffc1dc82cf033a 0xe7413c835308ea 0xf4401080e1074a 0xd42070c477095e))) (q (q (w 0x73411e80cd0412 0x94413d84890072 0x840f9831b094a 0x51e23b83cf086a) (w 0xe2c170826d0695 0xd3406682eb023a 0x51c16783b706a6 0xec413c840f08ea)) (q (w 0x127c23b84af07a2 0x304257839d01c2 0xeec0d381128183 0x11d418e8021059e) (w 0x12bc1e8802104f2 0xe7406084a10396 0x3060108297095e 0x3862f285990751))))))))) (q (q (q (q (q (q (q (q (w 0x37e001804b01bd 0x44e23c83e9098d 0x37c0a3c5950131 0x1f4021811281bf) (w 0x384244812f01be 0x128c23b80c1095a 0x49423b811281bf 0x44e25680e18946)) (q (w 0x10c06f849f0182 0x1032021c4a300fa 0x128c24f812508f2 0x27c01b80c1095a) (w 0x10e06f85950086 0x11e404d80370819 0x128c06f849f024a 0x10c04280c1095a))) (q (q (w 0x12740d082e28087 0x11e404d807500f6 0x37e02184a10946 0x12c24f81230819) (w 0x30406f8037007e 0x37e0a384a308f2 0x12bc0d1807505c5 0x128c23c8021098a)) (q (w 0x48e06f80430942 0x12ba092c5950139 0x127417b81478346 0x4bc050831d05c6) (w 0x37c03a81230912 0x12b401080430942 0x10e25184790182 0xe9c2d583d905c9)))) (q (q (q (w 0x944257827908ae 0xc7419082cf05e6 0xf6423b80210472 0x28602180c1095a) (w 0x3fc24f812707c1 0x12b41ce83d30956 0xb3c23b80c1095e 0x12241908251063a)) (q (w 0x52a050c0210142 0x6cc208851d040e 0x8418e83210142 0x12ba050c0430182) (w 0x102c17984a701b2 0x79c2d7849d063a 0x36605084a10042 0x62406281fd093d))) (q (q (w 0x12240ce8183024e 0x9d40ef81e10992 0xec41fb815501b2 0xe0c08e804308ee) (w 0x284250826108ae 0x12b41ec82510666 0x8601083210182 0x28615e826f0311)) (q (w 0x73c05383c50149 0x29e1768400814b 0xc34158833906b1 0xe741aa83af061e) (w 0x9e423a846b087e 0x31c05840c187aa 0x5da062c1e10992 0xec40aa8415016e))))) (q (q (q (q (w 0x12bc2e883d50942 0x94037849f014e 0x2401580990ac6 0x442b883e700fe) (w 0x29425184770952 0x15cc1ad859c814f 0x29e25480a70146 0x12ac24f83db08b9)) (q (w 0x12a40aa84170186 0x12840178075013a 0x2401f809b010a 0x674171403f86b6) (w 0x45a061c07708aa 0xefc23d8437055e 0x129406184ad04aa 0x26401b804700d2))) (q (q (w 0x163403884a1013a 0x11dc24e82d7007e 0x12a405284a307b6 0x3b201fc0a7094e) (w 0x1a628d84ad07be 0x11ca061c3db0951 0x3a206cc297052a 0x15d407440df8366)) (q (w 0x145406c80c281d3 0x21c2b140c38a1e 0x29605284a281db 0x8a07fc0c3077d) (w 0x8e05f815502f6 0xeb205fc0c303b1 0x30c1d741178186 0x52e06183808247)))) (q (q (q (w 0xc520a9c0c30771 0x30c0ea415f8186 0x60e061838282f7 0xe320d0c0c30625) (w 0x30c13c41a98186 0x72e06183b0835b 0xa9a0eac0c30425 0x30c1e741d98186)) (q (w 0x7ce06182b883cf 0xfc20fbc0c304c1 0x30c1fc41f98186 0x81e061834083fb) (w 0x422107c0c3041d 0x30c20641098186 0x3d606180f48423 0xa3a109c0c304ad))) (q (q (w 0x30c21042238186 0x8ce06182e28453 0x10ba11ac0c30851 0x30c18342378186) (w 0x73606181cc8473 0x63a11ec0c3098d 0x30c1ae418f8186 0x98606183d684af)) (q (w 0x140a124c0c30491 0x30c22e426f8186 0x71606181c484e7 0xb3213ac0c30a0d) (w 0x30c0cb42798186 0x2e061800a832f 0xc42061c29f09a9 0x1074184405180a2)))))) (q (q (q (q (q (w 0xa0623b82f084f7 0x220f7c1ef0685 0x71c137428980a2 0x69c103818c838f) (w 0x148a03bc07705b2 0x12e001804b01c6 0x38e0f383230791 0x134a0c6c1fd09a5)) (q (w 0x9740f141a788da 0x81e23684de83c7 0x54a139c15504e5 0x45a0a9c19d06a6) (w 0x1d4119411784f2 0x2bc0db85f084f3 0xa3e01b8210836f 0x124406c81bd0149))) (q (q (w 0x6f60e0849081b3 0x14240ce826f0995 0x3641b68491036e 0x95a0dbc5750482) (w 0x72c21380d902fe 0x128c2ba81b70482 0x5fc13741b78aea 0x6dc2598491033a)) (q (w 0x15d412081bd01b2 0x6de2ae84ec81b3 0x64a0dec211093d 0x4fc02a81110b96) (w 0x147408e8037037a 0x446188800880ab 0x77c08881bf00a9 0x9dc1768079037e)))) (q (q (q (w 0x94048809280ab 0x9dc02a807b0bc6 0xbdc05281bf00f2 0x94010803e804b) (w 0x15405184a880ab 0x1102012c0250042 0x1560ee81e10376 0x5ea03dc1550141)) (q (w 0x5840ed409182fe 0x15dc20c84e28127 0x4460f182a88143 0x1ee0bc819d00f5) (w 0x28605085770995 0x17020b0c2170591 0x5ee0f481e507d6 0x24202ac56d00a9))) (q (q (w 0x67417c41938346 0x5fc05f8091023a 0x70610a85b6837f 0x3040c08357022d) (w 0xe741d38219034a 0x128425384af095a 0x3060d6846b08ea 0x127a009c0ab0025)) (q (w 0x74c08841178796 0x4a409681ab05ae 0x6062cb844a8223 0x1404270819309a9) (w 0x6b421181c88327 0x11fc13a41a58b36 0xfa413a41c989d6 0xec1f241d3839e))))) (q (q (q (q (w 0x65426a403b807a 0xec08780cd030a 0x53c02e815d0676 0x3740ba817105ce) (w 0x104c0e481d3016e 0x6740f3854503aa 0x109201dc1cf034a 0x163c24f403d8316)) (q (w 0x396072851681bb 0x72a07fc47701fd 0xf4064414f88ee 0x1061328040807b) (w 0x11dc27080c304dd 0x32623b810c8187 0x43a085c4770215 0x11dc05f410d88ee))) (q (q (w 0x43e23b8174817f 0x6820aec47702ed 0x11dc289417188ee 0x5de23b830482eb) (w 0x6b20c2c4770351 0x11dc0ea418b88ee 0x68623b81d8832b 0x7e20d2c47703cd)) (q (w 0x11dc0fe41a988ee 0x72623b82a8835b 0x4220e5c477074d 0x11dc1ee410988ee) (w 0x74e23b8236839f 0xeca0eac4770535 0x11dc00f41d988ee 0x76e23b823c803f)))) (q (q (q (w 0x91a0f1c47709d9 0x11dc13041e588ee 0x1a623b806883cf 0x65a0e2c4770389) (w 0x11dc005419788ee 0x24623b80908017 0x38a0f4c47706ed 0x11dc0c640e388ee)) (q (w 0x6fe23b81be831b 0x6da060c4770181 0x11dc08841b788ee 0x64e23b81928223) (w 0x3a201dc4770075 0x2ac05e40e98366 0x21c02681608157 0x2f611c8488809b))) (q (q (w 0x2206bc20d01ad 0x2c0714017802e 0x3ac05580f68017 0x3ae19283948157) (w 0x5860eb8283047d 0x9413b816b083d 0x5ae1fa849e804b 0x55411981010309)) (q (w 0x2742f185948203 0x7e620a815c83af 0xfe185803f0145 0x28e1ba81b10181) (w 0x77c08e813f0379 0x72c0ce80a3095a 0x29c01284af0bbe 0xfc0eb80370616))))))) (q (q (q (q (q (q (w 0xfe01084a8804b 0x28e26282950301 0x29e05b81f9029d 0x572012c025007d) (w 0x84052403f8166 0x2841194025804a 0x606213814e8183 0x4a0dec075031d)) (q (w 0x74401140138266 0x4ce0ce82788047 0x66a0d4c25d0351 0x62c21181b50046) (w 0x1342011c1a10a6e 0x173a0dac50903b2 0x80c0f5825b0522 0x5720e5c2a505f2))) (q (q (w 0x7142774187830e 0x6060c081be838b 0x8a415883a10221 0x14240da82e70122) (w 0x94c158826a8223 0x6d612a81d505fa 0x108c26a8111099d 0x3d2088c18b08d6)) (q (w 0x7a40bb82530562 0x133c266839d05aa 0x62c23a843f09ae 0xac415980f483af) (w 0x11d416a81e902ee 0x3cc1a240f58316 0xabc20340d181a2 0xcdc09581d30936)))) (q (q (q (w 0x171c158842a81e7 0x7240b8822503f6 0x7e157801e8257 0x7220b8c2af039d) (w 0x5de0c581d506f6 0x135a05fc12d017d 0x1332096c4cf03d2 0x5f405f41d38812)) (q (w 0x8e01184fe817f 0x9fc24682c50781 0x5f61ca83990736 0x1a20eac20509ad) (w 0xacc0d441d9859e 0x2dc0c381cc8353 0x7e603a85c4830f 0x12409e80fd057d))) (q (q (w 0x1942d884c281fb 0x7ee0268433008e 0x4d40b584c90601 0x40c024813d0232) (w 0xc414e80408233 0x5b40b7808d05fe 0x50405881b90376 0x5e40f081dd028a)) (q (w 0x18403780b7021e 0x46424f85c50866 0xc60fd814f082a 0x127c25582730941) (w 0xc40fc804d01fa 0x31c0b380da8083 0x5ac02480fd05ea 0x179c0ea4049893e))))) (q (q (q (q (w 0x135405881b90376 0x5240a28141033a 0x43a030c1e103ba 0x133c0308179016e) (w 0x62c23a814f082a 0x10cc03780490956 0x7e4020804904e6 0x262018c0310956)) (q (w 0xe5c020c08300ca 0x5c2dc4049809a 0x5e29680570a16 0x67404c828703b9) (w 0x554139844d00ea 0xfdc20a84a100c3 0x19624f84ab029e 0x1260268049002e))) (q (q (w 0x20e02582430011 0x5c001802f05bd 0xe296850b0106 0x97c066841b0295) (w 0x39c26084d505d6 0x53c207848f093e 0x122a00bc18b08ae 0x5e413b84bb07fa)) (q (w 0x12541de80b7057a 0x8ec2a783510412 0x3fc21d80e7093e 0x62c22b814f082a) (w 0x27200bc003002e 0x39c0378373051e 0x13440aa849f014e 0x3d200bc003002e)))) (q (q (q (w 0x135c12f802f873a 0xcfc267848f025a 0x77409980988107 0xaf40ae817900de) (w 0x29e05b808d82aa 0x127c0a784150106 0xc402480170006 0x5c05384d0802f)) (q (w 0xc24f814f082a 0x5c0018064802f 0x132406580b08007 0x5e073813f03c2) (w 0x133426a81d302ed 0x15c41444031876a 0x2342a580498436 0xcfc0a784150062))) (q (q (w 0x17842a840318006 0x5e40c2806f0132 0x23405b849f00aa 0x13440aa814f082a) (w 0x79409d40318062 0x441ad849d04b2 0x10dc2d180090412 0xc42b8849f01fe)) (q (w 0x8b2018c0030092 0x12a4001803103b2 0x5e06c80168063 0x77c0e180110011) (w 0x86c009813f0992 0xb0c00a82ac8027 0x79c04c809d055e 0x24008807306b6)))))) (q (q (q (q (q (w 0x5c2b880130b46 0x44043821e8023 0x105405384a08023 0x4a00ac49f029e) (w 0x23405b849f0ae2 0x44268814f082a 0x460018031002e 0xda4009c1bd0131)) (q (w 0x24034807900e2 0x12c02885cb019a 0x560018011002a 0x172c04c80cd0379) (w 0x2dc24f804b0b2a 0x5e0a78415011a 0x1342018c04b0511 0x440018015002e))) (q (q (w 0x77c03d81d6802b 0xdd419f813f03c2 0x53c1fb8415007a 0x105405381d6802f) (w 0xcfc00b849f029e 0x127a00bc03d06ea 0x12e405b80790062 0x10541fb81f3011a)) (q (w 0x3fc0a784750876 0x134427784fb03ee 0x4400a803d002e 0xf1425e40118006) (w 0x5611a84a70446 0x18424f80ed0511 0x53c1fb84150942 0x4400380110956)))) (q (q (q (w 0x6a400740078006 0xc8c19982d305a2 0x6541f784e509d6 0x5841938182801f) (w 0x3dc1e58037023a 0x3fc21b82550166 0x5e256818b08ae 0x158c03780750201)) (q (w 0x1a400780170052 0x184046849f0aae 0x53c1fb84150942 0x4400180070956) (w 0xa24030849e800f 0x5e0a783f7082a 0x127c01b818704e5 0xa4076809b00de))) (q (q (w 0x15c42508017010e 0x54255814f082a 0xc07f8533000e 0x312001c4a90022) (w 0x3e408a4007827e 0x2cc09f800703be 0x1284030808d093e 0x12ac0a7841507ee)) (q (w 0x962001c0030022 0x12ea003c1e9078a 0x74c141850100ee 0x10ec25b81c905fa) (w 0x53c1fb80ff0a66 0x702008c18b08ea 0x32200ac16900ae 0x122c01c8127016e))))) (q (q (q (q (w 0x84a00bc4b50976 0x3ac091402989ea 0xc60aa839d057a 0x72022c045093d) (w 0x40c035401d8206 0x1462b5849e8093 0x127a02ac36f093d 0x40c07340578bca)) (q (w 0x19609b849e80c3 0x127a035c1030b49 0x6c24f40778752 0x1ee08180e88037) (w 0x127a041c10301bd 0x40c1b9404b8096 0x236055849e810f 0xe01080250005))) (q (q (w 0x128a04cc02502ed 0x444268409d8006 0x159c22c40a78006 0x47429280b3016e) (w 0x5540a782e7082a 0xed404e8025014e 0x2cc2184015802a 0x53c20a82bd03b6)) (q (w 0xf8c04c84d8814f 0x2ae00184dd09c2 0x13540e980990999 0x5dc249409989a2) (w 0x964256812f092e 0xec17380a7008a 0x940bf83b5067e 0xed419f80ab0132)))) (q (q (q (w 0x159c0924015802a 0xee00a80610096 0x1d40e5811b013d 0xc2658595031e) (w 0x18428b80cd0096 0x940c04099807a 0x5600a803b0132 0xa8201dc0030149)) (q (w 0x68c0e340ab83fe 0x5600a84ae8163 0x5fc00a80b10941 0x123a00ac03b013a) (w 0x73c09782af098a 0xb9c21181bf09aa 0xee00184cb0316 0xea055c26d0155))) (q (q (w 0xee00a80030a12 0x7e24282f7003d 0x4bc24581710989 0xb9c12b801f0976) (w 0x5400184a302fe 0xee0c584230076 0xec0df80ab0131 0xee00a818b0846)) (q (w 0x26627083e9039d 0xabc04c817f003d 0xb740614099890a 0xc04c84a302fe) (w 0xee01d801500c2 0x15c03b80550a71 0x1140534055891e 0x28402a819b0936)))))))) (q (q (q (q (q (q (q (w 0xb9c0e3811d025e 0xc0c9809d02fe 0x1160c584230076 0x80402c8035012d) (w 0x5ec02a80358526 0x3cc01a813080ab 0x5ec02a819b033e 0x4740ce80a101e2)) (q (w 0x2740bf82e7038e 0x12c022837500ca 0x108c01d80150006 0xc07040358316) (w 0xa4c2224045806a 0x126a02ac48f0097 0x28402a819b0096 0x8e417381c7023a))) (q (q (w 0x1140c9809d02fe 0xc0c58423006a 0x56012803b002a 0x136a01ac0030085) (w 0xee27183e303d2 0x1432021c07500ed 0xec26e404584e2 0x1fc1b282328077)) (q (w 0x1bc028804b80ea 0x13407780b302ba 0x53c20a80030946 0x1562b38155002a) (w 0x63c03a82ab00a1 0x15400d80cd079a 0x5f202ac0150ace 0xf8c23781c9059e)))) (q (q (q (w 0x15e0ca858309ba 0x13dc27e81b509d1 0x1660c58457087e 0xe6413f804b058d) (w 0x12e0aa81950b06 0xb3c1768069036d 0x108c02c83230096 0x15402b83b50316)) (q (w 0xc00a84a102aa 0x4a40cf84708097 0x76c0e380b900be 0x53c20a82bd02e6) (w 0x15e0c58423017e 0x3c18b80d70756 0xe541cc818b087e 0xba40aa81950b06))) (q (q (w 0x14ea007c3230342 0x2d41d0825301a2 0x89c00782e709d6 0xfbc0c5843f00d2) (w 0xe6414581a105d2 0x6542c18323072a 0x35c02b400f82aa 0x3c2ae84f909ce)) (q (w 0x160c02c83230732 0x5540d082e9032a 0xed402a804b0946 0x3e25080150006) (w 0xc03a807f0181 0x3bc037803e8097 0x542b3804d00a2 0x82416782ca807f))))) (q (q (q (q (w 0x11bc15182fd0732 0x138c27084d909be 0x160c0c5843f09ba 0x1560d082e9032a) (w 0x11ac0bf8031095d 0x160c0a784150316 0x105401f8055032a 0xc0aa804b029e)) (q (w 0xc62508015001e 0x9f404a814d00d9 0xcc01384590afa 0x2340598071009e) (w 0x1dc037801902ba 0x1d40ce80a100a2 0x3341e6818f0312 0x105400185670036))) (q (q (w 0x55400a814f07ee 0x66018800f0942 0x65c23180430465 0x115c257832f0346) (w 0x6401d80230316 0x5400780030062 0x1c008401b8942 0x6c28084eb09e6)) (q (w 0xc400c803b0046 0x128400a800f0006 0x6401d802303de 0xc250800f0062) (w 0x29400a81a105d2 0x5425540078006 0x62c2118090801f 0x1e01a80068023)))) (q (q (q (w 0xfbc0d3833309a9 0x660038015032a 0x81c06983790a8d 0x6e27084df08de) (w 0x2dc06981d10579 0x6c0078155041e 0x105420780030032 0xba40ca83ef029e)) (q (w 0x1e00380150342 0xb9c059811d022d 0x27406c80150a4a 0x12840aa814f082a) (w 0x120a007c025000e 0x4a00cc1ab016e 0x5cc15e806f020a 0x5fc0e383b50032))) (q (q (w 0x48408f814f082a 0x23c04e800f05ce 0x33c09580e28027 0xfb419a800d05b6) (w 0x69c0c6805d02a2 0x1494269822b0962 0x5405b82bd021e 0x10540bf800706ea)) (q (w 0xba40ca83ef029e 0xb9c090811f0342 0x5fc1da801303c6 0x3c0c584230006) (w 0x122a003c025013a 0x128412b801f0146 0x62c211817f0472 0x9404e800f000e)))))) (q (q (q (q (q (w 0x128c0a38010800f 0x9400380030942 0x1e1b8824a8007 0xa007c20b01c5) (w 0x21400140118112 0x5603e80028027 0xa00cc0810005 0x6cc001401b8332)) (q (w 0x8e0c88002803f 0xa013c5690005 0x173400140318092 0xee0d78002806b) (w 0xa01fc34f0005 0x7c400140438b1a 0x12e0a180028093 0xa027c1b10005))) (q (q (w 0x1604001405180d6 0x15e045800280ab 0xa02cc37f0005 0x20c001405d80f6) (w 0x18606e800280bf 0xa032c59f0005 0xca4126400381ca 0x56a003c323000e)) (q (w 0xa02034c1630126 0xdaa035c4fb05de 0x6b2036c5f101f6 0x54c00d400b8016) (w 0x56200dc0cd069a 0x17e057805f02ca 0xdc0d285450215 0x7ac13485bd049a)))) (q (q (q (w 0x8c410e8299023a 0xf1c1e182f90582 0xc29480cd0046 0xe030851706c2) (w 0x47406680690091 0xd2011c0c9021a 0x2dc0e68023019a 0x55c0674035803e)) (q (w 0x7341ce80b5072a 0x111c0ca85830746 0x5e40254069834a 0x4740068589021e) (w 0x654209821100d2 0x11b419880b7035a 0x56a006c1a5088e 0x7c02e8067050a))) (q (q (w 0x2c08382e68097 0x55c000405d816e 0x2a40bf8525021e 0x103c241805d0192) (w 0x2c06a814f082a 0x22000c0b7035a 0x44c030400b843e 0xac1f9405d814a)) (q (w 0xae02c80090066 0x129425382630955 0x128a033c1a105d2 0xf14257849d02ea) (w 0x3fc29983e9046a 0x19a034c14f084e 0xac0058059019a 0xdc0e6402b8086))))) (q (q (q (q (w 0x3340308073013e 0x16015800500b2 0x11c02282ab013d 0xfa405e84a28057) (w 0x1402e80610056 0x1340318050800b 0x1a4035402b80c2 0x1400880150006)) (q (w 0x9ec26f404580ba 0x11e26e84d909b6 0x11c1da80010955 0x4400a80ff0876) (w 0x1a40e2400180ea 0x4400a80010272 0x14030804500ea 0x11601380048003))) (q (q (w 0xc09c815f00d5 0x3fc11082510a66 0x7d4117824f049a 0x54009804500a6) (w 0x17400080050022 0x16d404d4001814a 0x1600f803e8007 0x14cc02780290951)) (q (w 0x14001800101fe 0x432001c0430002 0x9c00140298072 0x125416b81c8807f) (w 0x8a021c18b08ae 0x139c24b80b70072 0xf412c80170086 0x53c2078019002a)))) (q (q (q (w 0xd6c001801100c2 0xa200bc001007e 0x84c2738497016e 0x5c09c85cb019a) (w 0x3fc29980150026 0x44030814f081e 0x5e01f835b0006 0x7c02f806d00a9)) (q (w 0x84c0e240238096 0xd6c00b80230272 0x403080ff0a66 0xc008801500ea) (w 0x103c01a4003807e 0x5e04f8037029e 0x8e01d80cd0399 0x129c19f802f095d))) (q (q (w 0xe7400d81cc8053 0x62c23a802909f6 0x5c020802306ea 0x2c038809f006e) (w 0xc133800100c2 0x1600280008017 0xc0c122828d0559 0xc402b80650ade)) (q (w 0xac0278009013e 0x5e1338061009a 0x72402d82490931 0x2dc007810d0212) (w 0x16409c8033019a 0x53c207804f0012 0x184255819507de 0x3e00080030b8a))))))) (q (q (q (w 0x3a004c55f0011 0x99c0058005002e 0x1a007c0010006 0xfbc0e482510a92) (w 0x4e400784a9032a 0x1400b84ab0012 0x4001800b04ce 0x7241be846c800f)) (q (w 0x12b405b80c9010e 0x6541f7814f081e 0x7b405d40098272 0x724128802d0646) (w 0x3e255819507de 0x3c27d85790019 0x4e404f80370012 0x1714003807900e2))) (q (q (w 0x2c2558005002e 0x16001800100c2 0x7c02483490be1 0x3fc15d84a6800f) (w 0x2b40ad80070272 0x14bc1268209003a 0x14c03981f506b6 0xc0008061004e)) (w 0x4400c801500ea 0x14c1c34001800a 0x4c0088001004e 0x840128003000a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2518082 : (runProg 5 (evenMask 217) (s2518082,get4 s2518082 0) p2518082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h55 h59 h61 h76 h79 h80 h95 h107 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have u27 := (R (R (R Z3923 u12 12) u76 76) u91 91)
  have u51 := (R (R (R Z3934 u12 12) u76 76) u115 115)
  have u57 := (R (R (R Z3937 u12 12) u76 76) u121 121)
  have u60 := (R (R (R Z3938 u12 12) u76 76) u124 124)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2518082 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1836 98),Z3493,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u79 Z656 79),(R u57 Z2074 57),Z3883,(R u79 Z656 79)⟩,⟨(R u82 Z1120 82),Z2379,Z4164,(R u82 Z1120 82)⟩,⟨(R u60 (R u27 Z1403 27) 60),(R Z2883 u55 55),(R u60 (R u27 Z1403 27) 60),(R u60 (R u27 Z1403 27) 60)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1903 u97 97),Z3602,(R u1 Z207 1)⟩,⟨Z791,(R u123 (R u107 Z2204 107) 123),(R (R Z3924 u12 12) u76 76),Z791⟩,⟨Z1187,(R (R (R Z2486 u80 80) u111 111) u128 128),Z1187,Z1187⟩,⟨Z1503,(R u60 (R u57 Z2969 57) 60),Z1503,Z1503⟩⟩,⟨⟨Z330,(R Z1984 u55 55),Z3762,Z330⟩,⟨(R u18 Z983 18),Z2311,Z4019,(R u18 Z983 18)⟩,⟨Z1222,Z2710,Z1222,Z1222⟩,⟨Z1546,(R (R Z3224 u125 125) u128 128),Z1546,Z1546⟩⟩,⟨⟨(R u65 Z443 65),Z2039,Z3831,(R u65 Z443 65)⟩,⟨Z1064,Z2356,Z4075,Z1064⟩,⟨(R u82 Z1316 82),Z2781,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R u63 Z3273 63),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1852,Z3536,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u79 Z660 79),(R u34 Z2122 34),(R (R Z3895 u12 12) u76 76),(R u79 Z660 79)⟩,⟨(R Z1151 u55 55),(R u63 Z2396 63),(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R Z1469 u61 61),(R (R Z2907 u119 119) u128 128),(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z1911 34),Z3620,(R u65 Z231 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u123 (R u107 Z2212 107) 123),(R (R Z3931 u12 12) u76 76),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1197,(R (R (R u51 Z2615 51) u55 55) u59 59),Z1197,Z1197⟩,⟨Z1516,(R u60 Z3085 60),Z1516,Z1516⟩⟩,⟨⟨Z336,(R Z2006 u111 111),Z3801,Z336⟩,⟨(R u82 Z1009 82),(R (R Z2326 u111 111) u125 125),Z4030,(R u82 Z1009 82)⟩,⟨Z1228,Z2736,Z1228,Z1228⟩,⟨(R u63 Z1562 63),(R u63 Z3235 63),(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨(R u65 Z450 65),Z2043,Z3854,(R u65 Z450 65)⟩,⟨(R Z1072 u81 81),Z2361,Z4109,(R Z1072 u81 81)⟩,⟨(R u82 Z1328 82),Z2788,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u98 Z1739 98),Z3324,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1881,Z3546,(R u65 Z125 65)⟩,⟨(R Z718 u80 80),(R u98 Z2151 98),Z3903,(R Z718 u80 80)⟩,⟨Z1158,Z2456,Z1158,Z1158⟩,⟨Z1481,(R u57 Z2922 57),Z1481,Z1481⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1936 98),Z3641,(R u65 Z238 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u60 Z2235 60),Z3945,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1205,Z2647,Z1205,Z1205⟩,⟨Z1529,(R u60 (R Z3094 u59 59) 60),Z1529,Z1529⟩⟩,⟨⟨(R u79 Z343 79),Z2011,Z3813,(R u79 Z343 79)⟩,⟨Z1032,Z2330,Z4056,Z1032⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z2752 u113 113) u119 119) u125 125),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z1617,(R u63 (R u60 Z3265 60) 63),Z1617,Z1617⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z2047,Z3866,(R u107 (R u79 Z551 79) 107)⟩,⟨(R u18 Z1087 18),Z2368,Z4128,(R u18 Z1087 18)⟩,⟨(R (R u27 Z1363 27) u59 59),(R Z2804 u114 114),(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩,⟨(R u107 Z1777 107),Z3333,(R u107 Z1777 107),(R u107 Z1777 107)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1894,Z3591,(R u65 Z129 65)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z2160 98),Z3914,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2472,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z310,(R u98 Z1948 98),Z3735,Z310⟩,⟨(R u51 (R u27 Z937 27) 51),(R Z2299 u61 61),Z3952,(R u51 (R u27 Z937 27) 51)⟩,⟨Z1213,(R u60 Z2664 60),Z1213,Z1213⟩,⟨Z1538,(R Z3199 u61 61),Z1538,Z1538⟩⟩,⟨⟨Z353,Z2021,Z3827,Z353⟩,⟨(R Z1046 u17 17),Z2339,Z4067,(R Z1046 u17 17)⟩,⟨Z1267,Z2768,Z1267,Z1267⟩,⟨Z1631,(R u63 (R u60 Z3269 60) 63),Z1631,Z1631⟩⟩,⟨⟨(R u79 Z645 79),Z2055,Z3875,(R u79 Z645 79)⟩,⟨(R u82 Z1107 82),Z2374,Z4137,(R u82 Z1107 82)⟩,⟨Z1394,Z2872,Z1394,Z1394⟩,⟨(R u34 Z1802 34),Z3341,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1837 98),Z3495,(R u65 Z24 65)⟩,⟨(R u79 Z657 79),(R u107 Z2091 107),Z3884,(R u79 Z657 79)⟩,⟨Z1129,Z2381,Z1129,Z1129⟩,⟨(R (R (R Z1444 u76 76) u91 91) u124 124),(R Z2884 u55 55),(R (R (R Z1444 u76 76) u91 91) u124 124),(R (R (R Z1444 u76 76) u91 91) u124 124)⟩⟩,⟨⟨(R u1 Z211 1),Z1905,Z3614,(R u1 Z211 1)⟩,⟨Z792,(R u107 Z2205 107),(R (R Z3925 u12 12) u76 76),Z792⟩,⟨Z1190,(R u57 (R u51 Z2499 51) 57),Z1190,Z1190⟩,⟨Z1504,(R u57 Z2972 57),Z1504,Z1504⟩⟩,⟨⟨(R u79 Z331 79),Z1988,Z3763,(R u79 Z331 79)⟩,⟨(R u82 Z997 82),Z2320,Z4022,(R u82 Z997 82)⟩,⟨Z1223,(R (R Z2721 u55 55) u61 61),Z1223,Z1223⟩,⟨Z1551,(R (R Z3225 u125 125) u128 128),Z1551,Z1551⟩⟩,⟨⟨(R u65 Z446 65),Z2040,Z3833,(R u65 Z446 65)⟩,⟨Z1065,Z2357,Z4078,Z1065⟩,⟨(R u82 Z1319 82),Z2782,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3274 63),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1866,Z3538,(R u1 Z101 1)⟩,⟨Z663,(R u34 Z2125 34),Z3896,Z663⟩,⟨(R Z1153 u55 55),Z2435,(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨(R Z1470 u61 61),(R (R Z2909 u119 119) u128 128),(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1917 34),Z3633,(R u65 Z232 65)⟩,⟨(R u82 Z906 82),(R u123 (R u107 Z2216 107) 123),(R (R Z3935 u12 12) u76 76),(R u82 Z906 82)⟩,⟨Z1199,(R (R (R u51 Z2616 51) u55 55) u59 59),Z1199,Z1199⟩,⟨Z1525,(R u60 Z3087 60),Z1525,Z1525⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z2008 u111 111) u119 119),Z3803,(R u79 Z340 79)⟩,⟨(R u82 Z1011 82),(R Z2327 u125 125),Z4050,(R u82 Z1011 82)⟩,⟨Z1231,(R (R (R Z2747 u113 113) u119 119) u125 125),Z1231,Z1231⟩,⟨(R u63 (R u27 Z1566 27) 63),(R u63 Z3236 63),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩⟩,⟨⟨(R u65 Z452 65),Z2044,Z3858,(R u65 Z452 65)⟩,⟨(R Z1074 u81 81),Z2363,Z4110,(R Z1074 u81 81)⟩,⟨(R u82 Z1329 82),Z2793,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3325,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1886,Z3575,(R u65 Z126 65)⟩,⟨(R Z721 u80 80),(R u98 Z2154 98),Z3906,(R Z721 u80 80)⟩,⟨(R Z1176 u95 95),Z2458,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z1494 u95 95),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1937 98),Z3644,(R u65 Z239 65)⟩,⟨Z917,(R u60 Z2240 60),Z3946,Z917⟩,⟨Z1210,(R u60 (R u51 Z2652 51) 60),Z1210,Z1210⟩,⟨Z1530,(R u60 (R Z3096 u59 59) 60),Z1530,Z1530⟩⟩,⟨⟨(R u79 Z344 79),Z2016,Z3816,(R u79 Z344 79)⟩,⟨Z1038,Z2331,Z4060,Z1038⟩,⟨(R u57 Z1245 57),Z2753,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1620,(R u63 Z3266 63),Z1620,Z1620⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z2051,Z3868,(R u107 (R u79 Z556 79) 107)⟩,⟨(R u18 Z1089 18),Z2369,Z4129,(R u18 Z1089 18)⟩,⟨(R (R u27 Z1364 27) u59 59),(R Z2805 u114 114),(R (R u27 Z1364 27) u59 59),(R (R u27 Z1364 27) u59 59)⟩,⟨(R u107 Z1781 107),Z3335,(R u107 Z1781 107),(R u107 Z1781 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1898,Z3593,(R u65 Z130 65)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z2161 98),Z3917,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2482 u111 111) u128 128),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2965,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z316,Z1958,Z3739,Z316⟩,⟨(R (R (R Z965 u81 81) u91 91) u115 115),(R Z2300 u61 61),Z3957,(R (R (R Z965 u81 81) u91 91) u115 115)⟩,⟨Z1215,(R u60 Z2665 60),Z1215,Z1215⟩,⟨Z1539,(R Z3200 u61 61),Z1539,Z1539⟩⟩,⟨⟨Z363,Z2025,Z3828,Z363⟩,⟨Z1052,Z2342,Z4069,Z1052⟩,⟨(R (R (R Z1285 u81 81) u91 91) u121 121),(R Z2776 u50 50),(R (R (R Z1285 u81 81) u91 91) u121 121),(R (R (R Z1285 u81 81) u91 91) u121 121)⟩,⟨(R (R Z1654 u95 95) u128 128),(R u63 (R u60 Z3270 60) 63),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z646 79),Z2057,Z3880,(R u79 Z646 79)⟩,⟨(R u82 Z1109 82),Z2375,Z4140,(R u82 Z1109 82)⟩,⟨(R u27 Z1395 27),Z2875,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u34 Z1810 34),Z3488,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1838 98),Z3496,(R u65 Z25 65)⟩,⟨(R u79 Z658 79),Z2097,Z3885,(R u79 Z658 79)⟩,⟨Z1130,(R u63 Z2385 63),Z1130,Z1130⟩,⟨Z1452,Z2901,Z1452,Z1452⟩⟩,⟨⟨(R u65 Z221 65),(R u34 Z1906 34),Z3617,(R u65 Z221 65)⟩,⟨Z793,(R u123 (R u107 Z2210 107) 123),(R (R Z3928 u12 12) u76 76),Z793⟩,⟨Z1191,(R u51 Z2598 51),Z1191,Z1191⟩,⟨Z1507,(R (R (R Z3013 u114 114) u121 121) u124 124),Z1507,Z1507⟩⟩,⟨⟨(R u79 Z334 79),Z1997,Z3787,(R u79 Z334 79)⟩,⟨(R u82 Z998 82),(R (R Z2323 u111 111) u125 125),Z4024,(R u82 Z998 82)⟩,⟨Z1225,(R (R Z2722 u55 55) u61 61),Z1225,Z1225⟩,⟨(R u63 Z1557 63),(R (R Z3226 u125 125) u128 128),(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R u65 Z447 65),Z2041,Z3835,(R u65 Z447 65)⟩,⟨Z1069,Z2358,Z4104,Z1069⟩,⟨(R u82 Z1323 82),Z2783,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1735 98),Z3317,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1868,Z3540,(R u1 Z103 1)⟩,⟨Z669,(R u98 Z2145 98),Z3900,Z669⟩,⟨(R Z1154 u55 55),Z2448,(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨(R Z1471 u61 61),(R (R Z2910 u119 119) u128 128),(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1922 34),Z3635,(R u65 Z233 65)⟩,⟨(R u82 Z907 82),(R (R u107 Z2218 107) u111 111),(R (R Z3936 u12 12) u76 76),(R u82 Z907 82)⟩,⟨Z1200,(R (R (R u51 Z2619 51) u55 55) u59 59),Z1200,Z1200⟩,⟨Z1527,(R u60 (R Z3092 u59 59) 60),Z1527,Z1527⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z2009 u111 111) u119 119),Z3806,(R u79 Z341 79)⟩,⟨Z1023,(R (R Z2328 u111 111) u125 125),Z4053,Z1023⟩,⟨Z1234,(R (R (R Z2748 u113 113) u119 119) u125 125),Z1234,Z1234⟩,⟨(R u63 (R u27 Z1571 27) 63),(R u63 Z3246 63),(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z2045,Z3860,(R (R Z509 u66 66) u76 76)⟩,⟨(R u18 Z1077 18),Z2365,Z4113,(R u18 Z1077 18)⟩,⟨(R u82 Z1331 82),Z2794,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z1746,Z3328,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1892,Z3579,(R u65 Z127 65)⟩,⟨Z722,(R u98 Z2157 98),Z3908,Z722⟩,⟨(R (R Z1177 u95 95) u119 119),Z2459,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R (R u57 Z2934 57) u59 59) u61 61),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1942 98),Z3684,(R Z296 u66 66)⟩,⟨(R u51 (R u27 Z926 27) 51),(R u107 Z2250 107),Z3949,(R u51 (R u27 Z926 27) 51)⟩,⟨Z1211,(R u60 (R u51 Z2655 51) 60),Z1211,Z1211⟩,⟨Z1533,Z3177,Z1533,Z1533⟩⟩,⟨⟨Z345,Z2019,Z3817,Z345⟩,⟨Z1039,Z2332,Z4061,Z1039⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2755,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z1629,(R u63 Z3267 63),Z1629,Z1629⟩⟩,⟨⟨Z618,Z2052,Z3873,Z618⟩,⟨(R u18 Z1094 18),Z2370,Z4132,(R u18 Z1094 18)⟩,⟨(R (R u27 Z1366 27) u59 59),Z2859,(R (R u27 Z1366 27) u59 59),(R (R u27 Z1366 27) u59 59)⟩,⟨(R u107 Z1790 107),Z3337,(R u107 Z1790 107),(R u107 Z1790 107)⟩⟩⟩,⟨⟨⟨Z139,(R Z1900 u97 97),Z3594,Z139⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2166,(R (R Z3918 u12 12) u76 76),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨Z1182,(R (R (R Z2484 u80 80) u111 111) u128 128),Z1182,Z1182⟩,⟨Z1500,(R u60 (R u57 Z2966 57) 60),Z1500,Z1500⟩⟩,⟨⟨Z319,(R Z1982 u55 55),Z3756,Z319⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),Z2307,Z3960,(R (R (R Z967 u81 81) u91 91) u115 115)⟩,⟨Z1216,(R (R (R Z2697 u114 114) u115 115) u124 124),Z1216,Z1216⟩,⟨Z1541,(R Z3201 u61 61),Z1541,Z1541⟩⟩,⟨⟨(R u1 Z420 1),Z2028,Z3829,(R u1 Z420 1)⟩,⟨Z1053,Z2344,Z4070,Z1053⟩,⟨(R u18 Z1293 18),(R Z2778 u50 50),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 (R u60 Z3271 60) 63),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z647 79),Z2063,Z3881,(R u79 Z647 79)⟩,⟨(R u82 Z1113 82),Z2377,Z4158,(R u82 Z1113 82)⟩,⟨(R u27 Z1399 27),Z2878,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u98 Z1826 98),Z3489,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1839 98),Z3521,(R u65 Z28 65)⟩,⟨(R u79 Z659 79),(R u107 Z2103 107),Z3886,(R u79 Z659 79)⟩,⟨Z1132,(R u63 Z2390 63),Z1132,Z1132⟩,⟨Z1464,(R (R Z2906 u119 119) u128 128),Z1464,Z1464⟩⟩,⟨⟨(R u65 Z226 65),(R u34 Z1910 34),Z3619,(R u65 Z226 65)⟩,⟨Z797,(R u107 Z2211 107),(R (R Z3930 u12 12) u76 76),Z797⟩,⟨Z1192,(R u51 Z2604 51),Z1192,Z1192⟩,⟨Z1510,(R (R (R Z3015 u114 114) u121 121) u124 124),Z1510,Z1510⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z2005 u111 111) u119 119),Z3789,(R u79 Z335 79)⟩,⟨(R u82 Z1007 82),(R (R Z2325 u111 111) u125 125),Z4025,(R u82 Z1007 82)⟩,⟨Z1226,(R (R Z2726 u55 55) u61 61),Z1226,Z1226⟩,⟨(R u63 (R u27 Z1560 27) 63),(R (R Z3227 u125 125) u128 128),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩⟩,⟨⟨(R u65 Z449 65),Z2042,Z3837,(R u65 Z449 65)⟩,⟨(R Z1070 u81 81),Z2359,Z4105,(R Z1070 u81 81)⟩,⟨(R u82 Z1325 82),Z2787,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1736 98),Z3318,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1880,Z3543,(R u1 Z104 1)⟩,⟨Z671,(R u98 Z2148 98),Z3902,Z671⟩,⟨(R Z1155 u55 55),Z2453,(R Z1155 u55 55),(R Z1155 u55 55)⟩,⟨(R Z1473 u61 61),(R Z2911 u128 128),(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1932 98),Z3639,(R u65 Z237 65)⟩,⟨(R u82 Z910 82),Z2223,(R (R Z3939 u12 12) u76 76),(R u82 Z910 82)⟩,⟨Z1202,(R (R (R u51 Z2620 51) u55 55) u59 59),Z1202,Z1202⟩,⟨Z1528,(R u60 (R Z3093 u59 59) 60),Z1528,Z1528⟩⟩,⟨⟨Z342,(R (R Z2010 u111 111) u119 119),Z3810,Z342⟩,⟨Z1027,Z2329,Z4055,Z1027⟩,⟨Z1235,(R (R Z2750 u119 119) u125 125),Z1235,Z1235⟩,⟨Z1606,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z1606,Z1606⟩⟩,⟨⟨Z512,Z2046,Z3861,Z512⟩,⟨(R u18 Z1081 18),Z2367,Z4124,(R u18 Z1081 18)⟩,⟨(R u82 Z1332 82),(R Z2802 u114 114),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R (R Z1768 u33 33) u43 43),Z3331,(R (R Z1768 u33 33) u43 43),(R (R Z1768 u33 33) u43 43)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1893,Z3589,(R u65 Z128 65)⟩,⟨(R Z723 u80 80),(R u98 Z2158 98),Z3909,(R Z723 u80 80)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2460,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R (R u57 Z2935 57) u59 59) u61 61),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z300,(R u98 Z1943 98),Z3686,Z300⟩,⟨(R u51 (R u27 Z935 27) 51),(R u107 Z2254 107),Z3951,(R u51 (R u27 Z935 27) 51)⟩,⟨Z1212,(R u60 (R u51 Z2656 51) 60),Z1212,Z1212⟩,⟨Z1535,(R Z3198 u61 61),Z1535,Z1535⟩⟩,⟨⟨(R u79 Z346 79),Z2020,Z3826,(R u79 Z346 79)⟩,⟨Z1043,Z2333,Z4064,Z1043⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2767,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z1630,(R u63 Z3268 63),Z1630,Z1630⟩⟩,⟨⟨Z628,Z2054,Z3874,Z628⟩,⟨(R u82 Z1103 82),Z2371,Z4136,(R u82 Z1103 82)⟩,⟨(R (R u27 Z1367 27) u59 59),Z2871,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨(R u34 Z1800 34),Z3339,(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),(R Z1901 u97 97),Z3596,(R (R Z193 u66 66) u76 76)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u123 (R u107 Z2199 107) 123),(R (R Z3922 u12 12) u76 76),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1184,(R (R (R Z2485 u80 80) u111 111) u128 128),Z1184,Z1184⟩,⟨Z1501,(R u60 (R u57 Z2968 57) 60),Z1501,Z1501⟩⟩,⟨⟨(R u79 Z328 79),(R Z1983 u55 55),Z3758,(R u79 Z328 79)⟩,⟨(R u18 Z981 18),Z2309,Z4018,(R u18 Z981 18)⟩,⟨Z1217,Z2700,Z1217,Z1217⟩,⟨Z1542,Z3223,Z1542,Z1542⟩⟩,⟨⟨(R u1 Z421 1),Z2031,Z3830,(R u1 Z421 1)⟩,⟨Z1063,Z2345,Z4074,Z1063⟩,⟨(R u18 Z1299 18),(R Z2779 u50 50),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),(R u63 Z3272 63),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z648 79),Z2064,Z3882,(R u79 Z648 79)⟩,⟨(R u82 Z1115 82),Z2378,Z4161,(R u82 Z1115 82)⟩,⟨(R u60 (R u27 Z1401 27) 60),(R Z2880 u55 55),(R u60 (R u27 Z1401 27) 60),(R u60 (R u27 Z1401 27) 60)⟩,⟨(R u98 Z1828 98),Z3491,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2518082 ok2518082)
