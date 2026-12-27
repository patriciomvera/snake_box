import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2575935 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 126458870415456) (lf 155659) (lf 155659)) (lf 1384489) (lf 7852433491) (lf 3178821)) (node (lf 96217938927759) (lf 132503030849705) (lf 139103053717661) (lf 105562780467216)) (node (lf 84628054252200188107210772) (lf 1531963) (lf 132507057873069) (lf 131951999451166)) (node (lf 53330676293663) (lf 7047159881) (lf 2072701) (lf 117660227125306))) (node (node (node (lf 1543626759) (lf 128658296356966) (lf 1543626759) (lf 1543626759)) (lf 102816082665643) (lf 1540279456911474758) (lf 3490135)) (node (lf 7674638247921714299016) (lf 92487031319405306755432466) (lf 106994141370980030466244642) (lf 95667712540696)) (node (lf 32437673615379) (lf 16980074653) (lf 132506722107568) (lf 737315)) (node (lf 106113677910169) (lf 6241755211) (lf 3482023) (lf 12885729344))) (node (node (lf 5033287691) (lf 15906218155) (lf 123709622509781) (lf 3539303)) (node (lf 12013756563) (lf 1499191) (lf 1612345848116068390) (lf 10940022812)) (node (lf 10478164982626875817996) (lf 1441187618644951072) (lf 2040051) (lf 105564793733166)) (node (lf 417827) (lf 183623811153934) (lf 3522847) (lf 15436636262))) (node (node (lf 25839664226315) (lf 96218677297294) (lf 1810525) (lf 3424633)) (node (lf 47832447049751) (lf 31339772715033) (lf 9150634525732254580904) (lf 138548935098396)) (node (lf 720663361889681550) (lf 1679555) (lf 1693419988130136120) (lf 12214362166)) (node (lf 1368103) (lf 132505178579089) (lf 3277107) (lf 128657222615126)))) (node (node (node (node (lf 1335431) (lf 136354475212896) (lf 1335431) (lf 1335431)) (lf 7046897705) (lf 14832804051) (lf 3244363)) (node (lf 783705509597364358) (lf 106114751766673) (lf 1843297) (lf 9664413712)) (node (lf 101715631349909) (lf 12550824107) (lf 139104396091565) (lf 11677319203)) (node (lf 35736342732817) (lf 15638077641) (lf 16980549869) (lf 15369453626))) (node (node (node (lf 11208302727) (lf 138553901154406) (lf 11208302727) (lf 11208302727)) (lf 129204361715851) (lf 1777753) (lf 3440993)) (node (lf 5570207763) (lf 6863008549520194945170) (lf 8929278099347788546210) (lf 10201096216)) (node (lf 85232590957988797898440714) (lf 16980123821) (lf 7718330419) (lf 15435874339)) (node (lf 123708011454623) (lf 7315496973) (lf 3260681) (lf 131954281152576))) (node (node (lf 9597722763) (lf 1941677) (lf 136904298930389) (lf 3285391)) (node (lf 46731190542357) (lf 1396146674501730326) (lf 15504007335) (lf 105563585773596)) (node (lf 14832345237) (lf 106115221553312) (lf 1990887) (lf 11677679662)) (node (lf 1466531) (lf 6510223437) (lf 3326245) (lf 16107724912))) (node (node (lf 3154255887) (lf 35737416622097) (lf 53332555816989) (lf 3187075)) (node (lf 87421443301511) (lf 66524816023577) (lf 7181262891) (lf 100066161770526)) (node (lf 87971601760398) (lf 1876169) (lf 1121530463204868280) (lf 123157516910646)) (node (lf 56628540203047) (lf 132506252353681) (lf 3424567) (lf 138552827412566)))) (node (node (node (node (lf 1597579) (lf 15705350250) (lf 1597579) (lf 1597579)) (lf 15637749927) (lf 16443449557) (lf 3457359)) (node (lf 82209907429036952849072136) (lf 132503030800529) (lf 1585320401054597152) (lf 128652524994576)) (node (lf 7969822190145161576584) (lf 12953542837) (lf 1657386792527921232) (lf 12482723875)) (node (lf 53328528744465) (lf 1663051) (lf 3187075) (lf 133053390143546))) (node (node (node (lf 7305658333200028598407) (lf 138554169589866) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8633913991695749628042) (lf 53332287348761) (lf 3539297)) (node (lf 3422773267) (lf 7852171315) (lf 958565) (lf 123155503644696)) (node (lf 102814874558611) (lf 864793395117523100) (lf 1099011914909499570) (lf 16107462768)) (node (lf 106113677893777) (lf 13758980237) (lf 3424537) (lf 14362001475))) (node (node (lf 11476885643) (lf 1360113478899417102) (lf 136904298930329) (lf 3482023)) (node (lf 1237015) (lf 12282388631) (lf 66527500755017) (lf 10469720092)) (node (lf 18144022454287) (lf 680003) (lf 1892535) (lf 126455514972206)) (node (lf 827437) (lf 5436416017) (lf 3244331) (lf 16644595832))) (node (node (lf 25840603750407) (lf 35737416572945) (lf 68725987057741) (lf 3383707)) (node (lf 100615985488019) (lf 106115288703129) (lf 129758144315562) (lf 13087522846)) (node (lf 18144022470673) (lf 1026937276964864194) (lf 1024059) (lf 128655075131446)) (node (lf 100617059377319) (lf 50033618231379) (lf 3350935) (lf 15435874394)))) (node (node (node (node (lf 1105927) (lf 16242221170) (lf 1105927) (lf 1105927)) (lf 15637881001) (lf 16443416725) (lf 3342675)) (node (lf 114908697059465) (lf 8855301943827497320592) (lf 123709823844512) (lf 138548129792016)) (node (lf 17044376608779) (lf 12550840477) (lf 132507057856689) (lf 1335363)) (node (lf 88521357631633) (lf 99740291233316286277107722) (lf 3293443) (lf 13087801408))) (node (node (node (lf 92919001325703) (lf 136355683172466) (lf 92919001325703) (lf 92919001325703)) (lf 7315267629) (lf 53332287332377) (lf 3359079)) (node (lf 10403094675) (lf 1515701) (lf 2007269) (lf 133051108442136)) (node (lf 711654513434574986) (lf 35737953509409) (lf 139104933028083) (lf 16912449571)) (node (lf 123708011454617) (lf 15906611405) (lf 3359007) (lf 15033172035))) (node (node (lf 24740957921293) (lf 792729753094504590) (lf 6241869851) (lf 3309941)) (node (lf 47832447000599) (lf 31339772813337) (lf 132506789404841) (lf 128653330300956)) (node (lf 1288046537603203086) (lf 1859779) (lf 66528306077753) (lf 136351119769646)) (node (lf 1482921) (lf 62128917192781) (lf 3457327) (lf 123159664394326))) (node (node (lf 87420906365067) (lf 97318524526737) (lf 123709890928797) (lf 10939924496)) (node (lf 118209782210711) (lf 136902151184537) (lf 68727060930605) (lf 10604027934)) (node (lf 35736342749209) (lf 5839052807) (lf 876635) (lf 138550679928886)) (node (lf 127004935774343) (lf 102158438020455122562727954) (lf 3473729) (lf 16643981402))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128657893703776) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 2751782921) (lf 6241853525) (lf 3227973)) (node (lf 96217938911371) (lf 106114751783057) (lf 139103053652125) (lf 9664225296)) (node (lf 84628054252200188107210760) (lf 3959840811) (lf 139104127639757) (lf 133051511095326)) (node (lf 18143888220177) (lf 5973286921) (lf 8389566573) (lf 12482986042))) (node (node (node (lf 2617368583) (lf 131956831289446) (lf 2617368583) (lf 2617368583)) (lf 129204361732267) (lf 1540279456911474710) (lf 3539287)) (node (lf 7674638256168252850316) (lf 102816619585683) (lf 133606435250403) (lf 100065759117336)) (node (lf 32437673615371) (lf 12953493661) (lf 1990771) (lf 1335386)) (node (lf 123705863954585) (lf 7315497035) (lf 3514795) (lf 15369502784))) (node (node (lf 2885902347) (lf 1450157) (lf 123709622509769) (lf 3309929)) (node (lf 7748434236364146507923) (lf 31339772698647) (lf 1612345298024710182) (lf 95667980976156)) (node (lf 10537361557) (lf 1441187618644951072) (lf 2040039) (lf 11677491246)) (node (lf 811043) (lf 183623811121166) (lf 3178789) (lf 15704342595))) (node (node (lf 25839664226311) (lf 1450033) (lf 53332555817045) (lf 3449251)) (node (lf 47832446984199) (lf 66524279136297) (lf 1925227) (lf 10603487262)) (node (lf 720663361889681550) (lf 1745091) (lf 1693419987324829752) (lf 13087719478)) (node (lf 30239724216359) (lf 132506252353737) (lf 3309875) (lf 131955757547606)))) (node (node (node (node (lf 1597575) (lf 138553498501216) (lf 1597575) (lf 1597575)) (lf 7046766601) (lf 16443416787) (lf 3342667)) (node (lf 783713206178758790) (lf 132503030833297) (lf 1585320401323098192) (lf 123154966773776)) (node (lf 6789122479188201341064) (lf 12550824091) (lf 9298226494919463764140) (lf 11678277678)) (node (lf 53328528777233) (lf 14027399305) (lf 16980484317) (lf 126456320278586))) (node (node (node (lf 10134610055) (lf 131957099724906) (lf 10134610055) (lf 10134610055)) (lf 129205167022219) (lf 53332287348821) (lf 3473761)) (node (lf 1812127763) (lf 8929043885775664726162) (lf 827491) (lf 13087473688)) (node (lf 87421711769747) (lf 16980123805) (lf 16443662563) (lf 15436374118)) (node (lf 88521223381137) (lf 14027432139) (lf 3326217) (lf 133053792796736))) (node (node (lf 10403045515) (lf 15906218125) (lf 123709622493337) (lf 3375473)) (node (lf 86321931657363) (lf 1396146124410372118) (lf 1908841) (lf 10469531676)) (node (lf 8117288054694580748428) (lf 1597507) (lf 1990871) (lf 123156980039726)) (node (lf 1859747) (lf 7583965261) (lf 3309863) (lf 16241279043))) (node (node (lf 25840603750411) (lf 62126769446959) (lf 68725718605853) (lf 3219847)) (node (lf 100615985504407) (lf 101717107974297) (lf 130307900334283) (lf 102265185058846)) (node (lf 87421510402190) (lf 1745101) (lf 1024115) (lf 12214640694)) (node (lf 56628540137479) (lf 1008921229187940496) (lf 3473719) (lf 15033172058)))) (node (node (node (node (lf 1335443) (lf 16107044965) (lf 1335443) (lf 1335443)) (lf 12416589993) (lf 14564368533) (lf 3490127)) (node (lf 82209907429036952849055752) (lf 132504104607889) (lf 123709890961617) (lf 131951059927056)) (node (lf 7969822190145161560200) (lf 12953542829) (lf 1657386792527921200) (lf 12483584058)) (node (lf 53330676293657) (lf 6107537483) (lf 3227907) (lf 136351925076026))) (node (node (node (lf 9740205152083120300038) (lf 133057014022256) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3288703019) (lf 66526426882121) (lf 3162467)) (node (lf 5570256915) (lf 7852204085) (lf 1876195) (lf 126454038577176)) (node (lf 102814874558603) (lf 1135009372759752860) (lf 2007157) (lf 16241279011)) (node (lf 123705863938193) (lf 14832771277) (lf 3522841) (lf 14362894422))) (node (node (lf 13624369291) (lf 1360113478899384334) (lf 9150562459341049888920) (lf 3506545)) (node (lf 30238650343447) (lf 828762948696850582) (lf 66528037642313) (lf 123155772080156)) (node (lf 1288047087694594070) (lf 811075) (lf 1761463) (lf 128654538260526)) (node (lf 10773348927599370633250) (lf 7584096337) (lf 3326251) (lf 16912449603))) (node (node (lf 2080497671) (lf 62126769446953) (lf 53332555702301) (lf 83572547584016)) (node (lf 118208171532435) (lf 136902151184565) (lf 129207784521898) (lf 117658348077086)) (node (lf 35736342749213) (lf 1630279) (lf 942187) (lf 131953610063926)) (node (lf 96218610196615) (lf 47834460741651) (lf 3375425) (lf 15704342618)))) (node (node (node (node (lf 1543577607) (lf 16644874360) (lf 1543577607) (lf 1543577607)) (lf 8560118009301034123400) (lf 9003002018649834406036) (lf 3359063)) (node (lf 97317584773263) (lf 8855301943827363070096) (lf 123709823778976) (lf 85772107743256)) (node (lf 32437673631771) (lf 16980074677) (lf 132506990739664) (lf 1597603)) (node (lf 106113677910173) (lf 112163810721930) (lf 3326211) (lf 117660629778496))) (node (node (node (lf 92919001391241) (lf 138554706460786) (lf 92919001391241) (lf 92919001391241)) (lf 7315234829) (lf 66526963769417) (lf 3424615)) (node (lf 10403111059) (lf 1482901) (lf 1892455) (lf 136349643374616)) (node (lf 837755303000948874) (lf 175926222979120) (lf 139104664576213) (lf 16912769148)) (node (lf 123708011454609) (lf 14832738445) (lf 3440927) (lf 15033983072))) (node (node (lf 86321394720907) (lf 96768768688294) (lf 6107586635) (lf 3342709)) (node (lf 30238650327059) (lf 66524279136309) (lf 136905372803241) (lf 131951865233436)) (node (lf 88521357615255) (lf 696397) (lf 66527500640313) (lf 138550143057966)) (node (lf 1876137) (lf 62128917192721) (lf 3506479) (lf 14362124374))) (node (node (lf 96216999387275) (lf 132503030849709) (lf 139103322218701) (lf 95667175669776)) (node (lf 7896026202252887867526) (lf 136901614182553) (lf 110016824868412175078228012) (lf 15369224222)) (node (lf 53328528793625) (lf 1646665) (lf 876603) (lf 105565599039546)) (node (lf 127005338427527) (lf 963886882651390098) (lf 3506497) (lf 16912449626))))) (node (node (node (node (node (lf 1138823) (lf 131956428636256) (lf 1138823) (lf 1138823)) (lf 3825606697) (lf 7852433429) (lf 3293509)) (node (lf 96217938911367) (lf 132504104607919) (lf 1008927826794610844) (lf 13087408144)) (node (lf 119307280507029) (lf 3959840795) (lf 139104127639725) (lf 136350046027806)) (node (lf 35736342732825) (lf 7047028745) (lf 8389566557) (lf 123157785346106))) (node (node (node (lf 2617434119) (lf 133056342933606) (lf 2617434119) (lf 2617434119)) (lf 102816082649227) (lf 1540279456911376406) (lf 3318163)) (node (lf 7674638256168252850312) (lf 133603213631667) (lf 8634112179769926238370) (lf 102264782405656)) (node (lf 50029859659787) (lf 16980123829) (lf 7852679251) (lf 15033172003)) (node (lf 106113677910161) (lf 7315529805) (lf 3547567) (lf 126456722931776))) (node (node (lf 5033385995) (lf 11879686285) (lf 136904298930391) (lf 3195245)) (node (lf 15944596496403) (lf 1396146674501828646) (lf 15638257891) (lf 100066027552796)) (node (lf 121506572230805) (lf 12953526449) (lf 2040023) (lf 13087653934)) (node (lf 1368227) (lf 183623408467982) (lf 3227941) (lf 15705071722))) (node (node (lf 25840603766799) (lf 35737416622125) (lf 53332555817037) (lf 3473785)) (node (lf 87421443301523) (lf 66524279136281) (lf 7315742819) (lf 10940039198)) (node (lf 87971601793174) (lf 1679561) (lf 16712114393) (lf 117659958689846)) (node (lf 56628540153895) (lf 123709085524113) (lf 3326259) (lf 133055269191766)))) (node (node (node (node (lf 1204363) (lf 15435874405) (lf 1204363) (lf 1204363)) (lf 11879653543) (lf 14295916693) (lf 3359055)) (node (lf 1187857) (lf 106114751733905) (lf 1585320401323098144) (lf 15369109520)) (node (lf 7969714099905612644488) (lf 12550758555) (lf 9298240007367613317292) (lf 12214255651)) (node (lf 53330676293661) (lf 15638143177) (lf 139104597410012) (lf 128655343566906))) (node (node (node (lf 11208351879) (lf 133056611369066) (lf 11208351879) (lf 11208351879)) (lf 6862972516324592599178) (lf 66526426882133) (lf 3490145)) (node (lf 3422740499) (lf 3825639475) (lf 860261) (lf 117657945423896)) (node (lf 87421711769739) (lf 16980025501) (lf 16443662547) (lf 15704809578)) (node (lf 106113677893785) (lf 14832738507) (lf 3457297) (lf 136352327729216))) (node (node (lf 11476787339) (lf 1433647) (lf 136904298930377) (lf 3441009)) (node (lf 99516339658901) (lf 101717107957911) (lf 66528037642343) (lf 13087506460)) (node (lf 1302559) (lf 581699) (lf 1990839) (lf 11677769774)) (node (lf 434217) (lf 6510223433) (lf 3326247) (lf 16241942642))) (node (node (lf 2080497675) (lf 62125695688721) (lf 68725987057749) (lf 3342715)) (node (lf 118208171548823) (lf 106115288719513) (lf 129758144512202) (lf 105563719991326)) (node (lf 1318945) (lf 1876173) (lf 1024107) (lf 15369420854)) (node (lf 88858040197222780681601030) (lf 1080978823225868432) (lf 3506487) (lf 827482)))) (node (node (node (node (lf 1597587) (lf 16108003440) (lf 1597587) (lf 1597587)) (lf 11879653513) (lf 16443482325) (lf 3539279)) (node (lf 114908697059469) (lf 7084346957107568115856) (lf 123709890896033) (lf 133050571571216)) (node (lf 1269787) (lf 12953542813) (lf 1657386792527724592) (lf 12885426211)) (node (lf 53330676293649) (lf 7181393995) (lf 3260675) (lf 138550948364346))) (node (node (node (lf 9740205152083657170950) (lf 136355548954736) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3020251149) (lf 66526426882073) (lf 3309923)) (node (lf 5570453523) (lf 12416622771) (lf 1908965) (lf 128653061865496)) (node (lf 102815008776339) (lf 1135012671294636188) (lf 68727597867093) (lf 16241680498)) (node (lf 106113677861009) (lf 15906513101) (lf 3326235) (lf 737347))) (node (node (lf 13624500363) (lf 1360112928808026126) (lf 6241869907) (lf 3539313)) (node (lf 47830836387863) (lf 1515577) (lf 108807751488355205353373736) (lf 15369207836)) (node (lf 1288047087694594062) (lf 1663171) (lf 1117025763931635894) (lf 131953073193006)) (node (lf 1384611) (lf 6510223377) (lf 3359023) (lf 16913031292))) (node (node (lf 3154239495) (lf 62126769446929) (lf 68725987057693) (lf 85771570872336)) (node (lf 100615985488007) (lf 106115288604825) (lf 1941613) (lf 10603937822)) (node (lf 53328528793629) (lf 5839069255) (lf 942171) (lf 133053121708086)) (node (lf 127005338443943) (lf 63228026216531) (lf 3408193) (lf 16107044954)))) (node (node (node (node (lf 2617319431) (lf 16912449637) (lf 2617319431) (lf 2617319431)) (lf 1400875) (lf 1761367) (lf 3424599)) (node (lf 114909770817679) (lf 1466419) (lf 123709555343520) (lf 86871619387416)) (node (lf 50029859676187) (lf 12550774941) (lf 132506990739632) (lf 14362001443)) (node (lf 123705863954589) (lf 1679437) (lf 3350935) (lf 12885639232))) (node (node (node (lf 900812294115631238) (lf 138555109113976) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686315) (lf 53332287234073) (lf 3457383)) (node (lf 12013723795) (lf 2007221) (lf 1612345848116297798) (lf 138548666662936)) (node (lf 1286173) (lf 175926222979104) (lf 139104664576181) (lf 100067235512366)) (node (lf 319523) (lf 15906480269) (lf 3473695) (lf 1876163))) (node (node (lf 918828892453707914) (lf 96768768688270) (lf 6107586587) (lf 3252619)) (node (lf 47832446984211) (lf 35737953558553) (lf 132506789159081) (lf 133051376877596)) (node (lf 88521357615247) (lf 11953940565911115726914) (lf 1693419988130267224) (lf 102266795671606)) (node (lf 1876141) (lf 132506252353741) (lf 3522863) (lf 15369683030))) (node (node (lf 87420906365063) (lf 106114751783081) (lf 123709890863261) (lf 100065222246416)) (node (lf 1253401) (lf 9150449853405433594008) (lf 139104396091627) (lf 126454441230366)) (node (lf 35736342749201) (lf 5436416071) (lf 745531) (lf 12482797626)) (node (lf 8486322021408760414342) (lf 1744981) (lf 3522881) (lf 15033213024))))) (node (node (node (node (node (lf 1204359) (lf 133055940280416) (lf 1204359) (lf 1204359)) (lf 3825541129) (lf 14564368595) (lf 3342661)) (node (lf 711647915559436422) (lf 132503030849681) (lf 1135028616360984732) (lf 117657408552976)) (node (lf 88520954912905) (lf 3959775259) (lf 139104396091597) (lf 138549069316126)) (node (lf 53328528777241) (lf 14564335817) (lf 8389501021) (lf 12483076154))) (node (node (node (lf 9597689991) (lf 136354877866086) (lf 9597689991) (lf 9597689991)) (lf 129205167055019) (lf 1540278906820018198) (lf 3375457)) (node (lf 3422724115) (lf 133603213598867) (lf 8929260084949279064226) (lf 105563317338136)) (node (lf 50031738740763) (lf 12953428125) (lf 7852679219) (lf 15033720928)) (node (lf 123705863954577) (lf 7315628109) (lf 3211529) (lf 128655746220096))) (node (node (lf 5033517067) (lf 15906250925) (lf 123709622509721) (lf 3244397)) (node (lf 29139004497941) (lf 1396146674501828630) (lf 128108608643239) (lf 102265050841116)) (node (lf 10537361549) (lf 12953460897) (lf 2039991) (lf 117659421818926)) (node (lf 1400995) (lf 1712209) (lf 3260709) (lf 16107044931))) (node (node (lf 2080514063) (lf 35737416622121) (lf 68725987057755) (lf 3539321)) (node (lf 100615582834835) (lf 35737953542169) (lf 7315742795) (lf 95668115193886)) (node (lf 87971601793166) (lf 1745097) (lf 16712016057) (lf 12214550582)) (node (lf 30239724199943) (lf 132505178546321) (lf 3359031) (lf 136353804124246)))) (node (node (node (node (lf 1335435) (lf 15436914790) (lf 1335435) (lf 1335435)) (lf 12416524455) (lf 14832836821) (lf 3440975)) (node (lf 82209907429036952849072140) (lf 132504104607913) (lf 1585320401323032608) (lf 126453501706256)) (node (lf 7969822186296669536392) (lf 102816283967642) (lf 1974385) (lf 12215148598)) (node (lf 35736342700049) (lf 14564270217) (lf 3162371) (lf 131953878499386))) (node (node (node (lf 11208417415) (lf 136355146301546) (lf 11208417415) (lf 11208417415)) (lf 8633859947400709554314) (lf 66526963769431) (lf 3514795)) (node (lf 5570224147) (lf 3557187605) (lf 893029) (lf 10201284632)) (node (lf 102815008792731) (lf 16979959965) (lf 16309313715) (lf 16107044899)) (node (lf 123705863938201) (lf 15906480331) (lf 3490065) (lf 138551351017536))) (node (node (lf 13624270987) (lf 1360113478899417126) (lf 123709622395033) (lf 3457393)) (node (lf 954862087519248530) (lf 12416639155) (lf 62129454243913) (lf 117658213859356)) (node (lf 18144022454295) (lf 614467) (lf 1892567) (lf 15369355310)) (node (lf 434221) (lf 7583965257) (lf 3162411) (lf 16643981379))) (node (node (lf 3154239499) (lf 62126769446957) (lf 53332555767837) (lf 3416479)) (node (lf 100615582834823) (lf 101717107875993) (lf 129758144512170) (lf 10603749406)) (node (lf 18144022470681) (lf 1876181) (lf 1024091) (lf 126456051843126)) (node (lf 88859811084653856798556166) (lf 1728595) (lf 3522871) (lf 1876058)))) (node (node (node (node (lf 873787397950750854) (lf 16241279077) (lf 873787397950750854) (lf 873787397950750854)) (lf 15637815465) (lf 14832803989) (lf 3293523)) (node (lf 88520417992841) (lf 8855234388183685070992) (lf 123709823844560) (lf 136349106503696)) (node (lf 17044376608787) (lf 16980123835) (lf 1657386792259289136) (lf 12886237248)) (node (lf 88521357631641) (lf 6107521035) (lf 3285391) (lf 12885450816))) (node (node (node (lf 92918464454791) (lf 138554572243056) (lf 92918464454791) (lf 92918464454791)) (lf 7315234859) (lf 66526963769429) (lf 3342691)) (node (lf 10134659219) (lf 1482931) (lf 1941733) (lf 131951596797976)) (node (lf 102815008776331) (lf 1581121) (lf 112434676543674628493180980) (lf 16644333688)) (node (lf 123705863905425) (lf 14027432077) (lf 3391773) (lf 1597530))) (node (node (lf 15944059559947) (lf 97318524510351) (lf 6241869899) (lf 3178869)) (node (lf 47830433718279) (lf 35737953558581) (lf 132506789404873) (lf 126454307012636)) (node (lf 1288047087694561294) (lf 1728707) (lf 2039929) (lf 133052584837166)) (node (lf 1417385) (lf 7583965201) (lf 3440943) (lf 14362034262))) (node (node (lf 3154370575) (lf 106114751783085) (lf 139103322218709) (lf 86871082516496)) (node (lf 118208171532423) (lf 136902151184553) (lf 68727060930637) (lf 123155906297886)) (node (lf 18144022437905) (lf 6912925767) (lf 942139) (lf 136351656640566)) (node (lf 100616656707719) (lf 50033618214931) (lf 3440961) (lf 16241279066)))) (node (node (node (node (lf 4764803079) (lf 16913309820) (lf 4764803079) (lf 4764803079)) (lf 90068884532266470469812234) (lf 48934106587207) (lf 3473751)) (node (lf 7674566190327676371080) (lf 32439284424723) (lf 1859683) (lf 10939990040)) (node (lf 50031738724379) (lf 16980074669) (lf 132506990543024) (lf 14362632278)) (node (lf 88521357598865) (lf 5436448843) (lf 3449251) (lf 123158187999296))) (node (node (lf 1812062219) (lf 1417387) (lf 66526963769369) (lf 3506535)) (node (lf 14161207443) (lf 16443154581) (lf 1612345848116297766) (lf 86871887822876)) (node (lf 10478164982626875818004) (lf 175926222913568) (lf 9150688575524852891828) (lf 102266258800686)) (node (lf 352291) (lf 183623811153990) (lf 3490079) (lf 15435874371))) (node (node (lf 1171471) (lf 96768768655502) (lf 6107521051) (lf 3375481)) (node (lf 30238650327047) (lf 66524816023607) (lf 9150666052579048063176) (lf 136349911810076)) (node (lf 87421577519247) (lf 1646787) (lf 1693419988130267192) (lf 105565330604086)) (node (lf 1026919682631073954) (lf 123709085556881) (lf 3162419) (lf 126458199326806))) (node (node (lf 96216999387271) (lf 97318524493969) (lf 139103322218653) (lf 102264245534736)) (node (lf 48929945346057) (lf 9150449853405433495704) (lf 132507057873101) (lf 128653464518686)) (node (lf 53328528793617) (lf 4899528713) (lf 13946297028757492023354) (lf 13087752250)) (node (lf 8486322024707295297670) (lf 5973385299) (lf 3547567) (lf 15369764960))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d0241fc4af09f5 0x1a02420c26d04ea 0x2106420867b04d6 0xdc2421c3d3077d) (w 0x210428b4845870e 0x21263388638908f 0x19c42dc484b8be6 0x54c427c5f3109b)) (q (w 0x214e33185d690a3 0x133440448558c76 0x10fc35948579002 0x17ca42dc4cd10b3) (w 0x10fc35b485d8ce2 0x17f242fc835100a 0x198c2dd45fd8b4a 0x216440048618c76))) (q (q (w 0x168c2fd4859904e 0x1982431c5bf0682 0x219e2fb88658cc6 0x21ae1a088698abe) (w 0x1984436c6630c99 0x21c6093878490df 0x18a2439c6710ba9 0x124443ac6610cc6)) (q (w 0x21e6266855c90ef 0x55c43dc84d0c4d 0x21fe338865e90fb 0x197a440c6710c4d) (w 0x168431e48839092 0x175642e85d4910b 0x192a42ec87f0bcd 0x117421048878ce2)))) (q (q (q (w 0x16e62dc861b02aa 0x191a2e0c5a50b81 0xd7427d86030cba 0x16be31785ae89f7) (w 0x93a444c22704c1 0x9ac1a0488b83d2 0x1fd423486da911b 0x176432885bc911f)) (q (w 0x1b9c11386ea9123 0x15e42bd87829127 0x211e2668846912b 0x225e0c0817d0d15) (w 0x1ab423481970d9d 0x123c217843f0fae 0x5a44cc16d0922 0x5a244dc1c9054e))) (q (q (w 0x19a42ef489d834e 0x227e07c816a8bbf 0x18e2450c2df0589 0x21bc28948a3910e) (w 0x13c27848a58ac6 0x22440aa48a784ba 0x5ec06981569153 0x22b615a82a89157)) (q (w 0x146a457c1a902d1 0x13f427648b189fa 0x22d642781569167 0x22de3d783150f29) (w 0x127245cc2f103bd 0xc843bd48bb889e 0x5a45bc8b70656 0x20c45ec7b30e3e))))) (q (q (q (q (w 0x1d6c0418016917f 0x18b2460c73b0faa 0x23162fd88c38c5e 0x194430848c7891e) (w 0x232e14783489193 0x184a466c3e30939 0x233e2ed86138c5e 0x17a2468c2530786)) (q (w 0x21ec24748d38b3e 0x1e0c2b7879491ab 0x1edc391801691af 0x231e463833e8e47) (w 0x236639d87d5002d 0x1c5e3cc8717002d 0x1c9e39387bb002d 0x1c4e3bf8713002d))) (q (q (w 0x1eee23d847706e1 0x176245cc2f51171 0x17e412985d98b42 0x179e33885e691b7) (w 0x17ca46ec8670ac1 0x238616488df8bce 0xb24471c5a30bd9 0x12e42c648e58b7e)) (q (w 0x198c30e48e7896e 0x1094475c5bb11d3 0x23be338861a91db 0x234c2dd48f18cbe) (w 0x145c2d2865491e7 0x16fc47182ca91eb 0x1d8c387801691c7 0x16962d285dc91ef)))) (q (q (q (w 0x1e6c3b282df0fcd 0x1d94217877691f3 0x23bc31348fb8ed2 0x168e2d185be91fb) (w 0x1da43cf82df1011 0xc4413e81de8b7f 0x1e043ee871f0e8e 0x1cec45c48ff8486)) (q (w 0x22e61898317103e 0x1cec3ad827703bd 0x4dc00b4901903e 0xa842cb85e09207) (w 0x9f43ad45978b8e 0x1c7c0ef45c79202 0x18041ae49018fba 0x207c39d81de920b))) (q (q (w 0x74c2ce85c88e77 0x172604181668b3b 0x4d440fc0e502c9 0x1c7c3d98902920f) (w 0x94c43986268e3f 0x1c3c48380169207 0xcfa387c75d0ec6 0x4d43914909918a)) (q (w 0x89c12d490b826e 0x4dc041816a921b 0x244611384f0921f 0xcfa489c4a309dd) (w 0x19c4306491591b6 0x1eea48cc627122f 0x18ec260491b87c6 0x1de448d8772923b)))))) (q (q (q (q (q (w 0x126a48dc7630eda 0x1ea41b887bb07ba 0x247e3cc87a30f5e 0xf0c490c8c90b79) (w 0x167e2cf891c9247 0x33a2f4c8530bd1 0x52615d84170292 0xaee373892302ad)) (q (w 0x1fca429c8ed02ad 0x247644a878d0afa 0x248e37388530e8d 0x130205bc0b70291) (w 0x218c0ab4149899a 0x1c2c3a2801690c7 0x105c0a280ce924b 0x89412e41458172))) (q (q (w 0x94c4488156882f 0x14741c484e0924f 0x46c36b49298a3e 0x1482495c78b0dfa) (w 0x193a496c387071a 0x10bc3ac492f8b42 0x11ac3f549318e8e 0x1432235c6d31016)) (q (w 0x158a499c4b7076a 0xbf2437c51110de 0xd0217ec2ff03b2 0x84c14a42ff84d2) (w 0x1d9c0f487f0926b 0x142e25b850a926f 0x24e62a7854b1049 0x24ee3ef85490fc9)))) (q (q (q (w 0x17a412a49399272 0x24f6334858e8bd3 0x24fe0e980030b86 0x1a224a0c4cb0abd) (w 0x15824a1c90b00fa 0x104c0674945887e 0x42c08883110827 0x20bc16f87a6928f)) (q (w 0x15042a287e49293 0x25362a587e69297 0x1f924a5c94b1072 0x1dd24a7c7650a9a) (w 0x253e4a785530a96 0x9444a8c5d5067d 0x16442c7800292a7 0xb2442e85628b1f))) (q (q (w 0x7140e382608b23 0xb7416f86ba90bb 0x1cf416f874092ab 0x2566172856092af) (w 0x130a4a2c2e51289 0x12cc253495b83d2 0x16842f5495d8396 0x14402984f292bf)) (q (w 0x258e27a84ee92c3 0x147428f838907d5 0x13402784f292cb 0x25a616f834092cf) (w 0x18324b5c4fd09dd 0x16842fc4887910e 0x25b6299858c8b43 0x193a4b7c22704b9))))) (q (q (q (q (w 0x25c61a085a18b42 0x1bb24b9c4fd0b19 0x15143b2497585be 0x150425349778a8e) (w 0x154425349798a86 0x237c163497b8a9a 0x25b24bfc33d12fb 0x90c12e496d89ea)) (q (w 0x83412e4981847e 0x83401781fc9307 0x18f24c2c25d04c2 0x6a40b2463d92be) (w 0x1d54134869292bf 0x2626126826b130f 0x192a4c3c841130d 0xb943d6498b91de))) (q (q (w 0x263e331863a931b 0x21fe2b0887f0c19 0x146c28f821709c1 0x110422183709323) (w 0x265622683709327 0xb224cbc4350ac1 0x24ca31ec4c10c7a 0x23d42ee49338492)) (q (w 0x1aac34f80168bbb 0x1aae15c83488d3f 0xd74001893d0c01 0xc5c18a848691eb) (w 0x7560ea8016927b 0x59a4ccc3e306e1 0xecc24c499b80f2 0xd941b58453093a)))) (q (q (q (w 0x267e152830e933b 0x268624d83870931 0x59a4d1c4110b19 0x12924d2c079034e) (w 0x242424644a58966 0x26a61ed8490934f 0x1d1a4d5c62f0ca5 0x1cf406c89ad8a96)) (q (w 0x1d242ba87570a9a 0x3440b281a30d42 0xb7c2a08758935f 0x1d04361818912fe) (w 0xa9418b83210e7a 0x2694187867b053a 0x1d4c2ba87570456 0x26bc2b7875b0af2))) (q (q (w 0x26c60d18906935f 0x74a46fc8df0681 0xac429385978b2e 0x26d62be87f49367) (w 0x126a4dbc0d502a5 0x129a4dcc1bb07be 0x23d2253c54b0a9e 0x55a4ddc393072e)) (q (w 0xcf24dec2c711e6 0x246424548dd91ba 0x109447e8490937f 0xfdc1f888f49383) (w 0x113c225837091eb 0x265622489949387 0x12424ccc3dd1331 0x21dc2b1487b90f6))))))) (q (q (q (q (q (q (w 0x98243bc4cd087e 0x67c0b449839306 0x26ae4d5862c938b 0x123a4e3c3d30a29) (w 0x15bc3a449c987a6 0x27362b7875a9397 0x67c0b049cf8a76 0x24641df49d180f2)) (q (w 0x109a4eac49113a7 0x16f430f815908ba 0xb1a4ebc6110ca2 0x13f43ad49d991e6) (w 0x1d524eec56f13b7 0x21ec0a949db93b6 0x277e1e9851090f7 0x23b40a949e1899a))) (q (q (w 0x276a4f1c0e111db 0x18fc25e856f099a 0x279623b89cc93b7 0xd224f3c3cd0921) (w 0x128425e49e9851a 0x272c3ad46358c6a 0x1b0a4f6c53b13d7 0x119c234875b0642)) (q (w 0x181e303835c93df 0x1d024f8c7450735 0x220c2b149f385d2 0x1d443aa84cd097a) (w 0x13341e9886e93eb 0x144445184bc90df 0x27de26683d31147 0x276c4fcc62f0c41)))) (q (q (q (w 0x14da4edc0e1084a 0x143432b88790b02 0x194412086690cca 0x128432784f30c66) (w 0x27dc28882db093e 0x1d5426683d310de 0x1d3c3a687090e86 0xff41b584f509c6)) (q (w 0x24c42a6873d13ba 0x1d643a383770a46 0x27de0db849c87fb 0xc24154800d0459) (w 0x14c42798241056e 0x12642c589328553 0x1a840d4844b093a 0x27d437382e512ae))) (q (q (w 0x1c2c154849f13b6 0x3ea154c73d0ea2 0x24ce0b3816b0346 0xddc4e789dd0551) (w 0x15041fe874b0eb2 0x1d443a4854b0e8e 0x38415d42a98a9a 0xf1c33d86e700ce)) (q (w 0x125c0b681b70346 0x1a844f289cf8932 0x1cf41548429086a 0x1d641fe874b0a9a) (w 0x152c3a383770a82 0x21ba154c7510e92 0x15f439f831712ae 0x272c3ad84fd0eaa))))) (q (q (q (q (w 0x15343a884f50e96 0xff63a485410eb2 0x25fa2f7c5ff0bdd 0x1b0c37380e102e6) (w 0xc844d7874112ae 0x1cfc44d83170616 0xff42b7875b0afa 0x1d143a3854d0e7a)) (q (w 0x152c3a485410eb2 0x13ac4f68531053a 0xa6410d43fd8552 0x4240dc81b703be) (w 0x126426f82b7020e 0x1eec27e85050836 0x1d2c350856f0eb6 0xff42148931086a))) (q (q (w 0x1d3c3a489ed0a62 0x15340ff82a909d6 0x1d142a587470e16 0x1a82083c5410eb2) (w 0x10d43a58109939e 0xd220ffc4291262 0xe6c15442998432 0x41c002836b0e8a)) (q (w 0x10a421a8108820f 0x41e2a481068213 0x41c1b885031399 0x41e3a4874f0e8a) (w 0xddc288898b0841 0x1082154c93107a6 0x3840a943fd86ee 0x18cc33486008837)))) (q (q (q (w 0xf3c29a84a106ba 0x18fc2888879097a 0x19c4317864b0cbe 0x1334210861b0c42) (w 0x189432c43cf86ee 0x137e1ae85370c0a 0x1442275c4cd0979 0x10841e5861d10da)) (q (w 0xf3e2668377079e 0xd72282c4fd13d5 0x7fc1e745358c06 0x140c1dc875b06ee) (w 0x138c3a687090e86 0x1d643a3875109ea 0x13d415441ff8eaa 0x1d643aa84cd0e8e))) (q (q (w 0x6e435042a98ea2 0xf3e39e895705ca 0x1d041a081b71081 0x158c21a86a10372) (w 0x19442fc8665079e 0x5b41e385110c9e 0xaa43a58499092e 0x7fc1b884070812)) (q (w 0x1d143a78755099a 0x41c1f784f50a46 0x153439e85490ea2 0x15043ac854b0e8e) (w 0x189431a41078a0a 0xc47a8599099e 0x10941cb83f70042 0x186c42183c30842)))))) (q (q (q (q (q (w 0x18bc338863f0c1a 0xddc245862d0c4e 0x35435041ff87a6 0x23f424542a9884a) (w 0x18141ae43ef884a 0x122c22b884286bb 0x19c433186270c1e 0x10261e986390c76)) (q (w 0x1572267c23909f5 0xfc44dd450590ea 0x1084268802507ee 0x186c25e84c3077e) (w 0x18bc338863f0c1a 0x122c1f7862d0c4e 0x16f40aa44d186ee 0xf0c300c6110ca2))) (q (q (w 0x384163460380ce 0x13b402a839a8c0b 0x219c19e460d89de 0x11dc2c646118ac6) (w 0x273230ec53b0c37 0x1d6a30dc7490c36 0x188623084670b1a 0x1d34384874309a2)) (q (w 0x18be44086388c5b 0x186a31ac62d0e91 0x103c24e461b820e 0x127c31646398936) (w 0x1d1430683d30c5b 0x1d1c3a881070eaa 0x1d2c498836b0eb2 0x18ee2a585410c36)))) (q (q (q (w 0xf1c3a2862d0c19 0x41c3a7863b1322 0xdac3ac87470ea2 0x150430d874b1262) (w 0x273230dc7490a96 0x1d441bb810908f6 0x18ee3dd858c8c5b 0x1d3c3a2810713d6)) (q (w 0x1d0c31081fe8c9f 0x1d1c271874d0e12 0x1d243a88755073a 0x13b424f863483ff) (w 0x7fc4c883c70756 0xdc4327874b1262 0x148c3a2874f0c36 0x152c3a38751020e))) (q (q (w 0xefa0ffc5410eb2 0x198c307839d86ee 0xf1c1e7855f0cc2 0x104420a84970932) (w 0x1d443aa84cd0a66 0x19c403385b88c37 0x6dc32f86e70cf6 0x5b422988790346)) (q (w 0x126c24b83770c5a 0xdc41d683ab0e92 0x1d143a787550c36 0x1d1c2a6873d0ea2) (w 0xe4429985410eb2 0x152c0ff852b09da 0x21fc1df45b9820e 0x12641bb83cf0212))))) (q (q (q (q (w 0xf1c4cc8411082a 0x1d143a785b91322 0x1d1c2a6873d0ea2 0xe4429985410eb2) (w 0x152c0ff852b09da 0xddc4214109820e 0x1984331860f082b 0x16e61c8853310f2)) (q (w 0x1d544c883ab13e1 0x4243a589310b72 0x14ac27784ed00aa 0x1d44083874f03fe) (w 0x152c2a087590e8e 0x6e442341078a92 0x7fe03381548213 0x25722dcc2dd0681))) (q (q (w 0x72c252461b86b2 0xd5e1ab83fa894b 0x12a21fdc4b90a7d 0x72415544a98396) (w 0x8b60e3822c8557 0xe6a117c1c7045d 0x7140fe439b86aa 0x8c60e3823083fb)) (q (w 0x1382286c4b70a19 0x72445644e1896a 0x188619b89868a7f 0x25ea316c1cb12f1) (w 0x72c25346358396 0x14de2588536894f 0x87a1ccc34f0731 0x12b426a421f837e)))) (q (q (q (w 0xa860e082a089ab 0xfe20f6c1bd03d9 0x6f40f743f986a2 0x12860e184a083df) (w 0x26ca327c85d1309 0xd3c4dd46618962 0x19c61a888f48ccb 0xa268c42f09a1)) (q (w 0x166c00145998b32 0x164e2c980028b37 0x74a001c5950005 0x17140e945958b86) (w 0x15fe336857e83a7 0x16c22dbc66f0b6d 0x19442d645b18cc6 0x16ce2ff85b28b5b))) (q (q (w 0x173a2e1c6690c65 0x19ac32245c58cd2 0x164e32e85928b9f 0x14d20e9c65d03a5) (w 0x19242d445358cba 0xe32480028b53 0x16622ffc6250c2d 0x18941ae45998c4a)) (q (w 0x16ae2f885aa86bb 0x17322dac5f10b69 0x17c42e945cd8be2 0x17962f885e48ba7) (w 0x5a2cdc5f10b35 0x72c00b41c5838a 0x71e0e380168397 0x5a0e4c1c9002d)))))))) (q (q (q (q (q (q (q (w 0x1b9400b45f18e32 0x189639580168c2f 0x5a319c735002d 0x1b0400b46458e62) (w 0x194639b80168c93 0x5a32ec72d002d 0x240ef40178cf2 0x3e00781de8013)) (q (w 0x77a009c01303bd 0xd4c25041df8e36 0x12cc25444a18956 0x12ae1ac862c8953) (w 0x129a316c3590c69 0xd640e544a786b2 0x17c61a585f08397 0x185a0efc7bd03bd))) (q (q (w 0x1f0431246178de2 0x18ce3e686328c4b 0x192231ac7c90c89 0x1f4432846458d9a) (w 0x19463e2865c8c93 0x198200bc685002d 0xe541ce465d8382 0x1d4c2bc8748873b)) (q (w 0x15e43a94661820e 0xb36166853e8cc7 0x19a600780090391 0x8ba335c02b01f5) (w 0xcfa336c30f047e 0x168428a466f8bfa 0x16642f14679867e 0x1b0608e841a8d0b)))) (q (q (q (w 0x52a372c5071321 0x12609681670092 0x1c2e1eb892f0a29 0x11f41ef81b30935) (w 0x1c6e026822e8e33 0xd04395c8670ac5 0x146c13184cb0e5b 0x2449247318a3e)) (q (w 0x145239ac00f0026 0x1c2c2fc473787ae 0x180630083c08e17 0x26da3dec0070275) (w 0x15d43a447c1823a 0x13d4276485d8eae 0x21b627a851090cf 0x1992437c02d0389))) (q (q (w 0x190a1bcc37906ea 0x17f419e464386ba 0x5a243fc6230ccb 0x3440b4488180fa) (w 0xd241318516915b 0xa5a2acc2d50ab2 0x158a14bc3490486 0x1574325865f0ab2)) (q (w 0x140428e45598cbe 0xd042d0851691eb 0x257615e83fa924b 0x25e60b281050295) (w 0x13b24aec95d0b19 0x1d3c39a497b875a 0xdc23a7c2430e6b 0x268a240c4810906))))) (q (q (q (q (w 0x26164ae8483881e 0xe2628f83890a39 0x15742b182b30a6d 0x104010859a8567) (w 0x1864010c3c3077e 0x108421280af07f2 0xefc0208398815f 0xec404f49878786)) (q (w 0x145c1d384ce8763 0x1232267c4cd0a22 0x182a4c5c33d118a 0xf02010c9870042) (w 0x149421149a38722 0xc3c18f822e8a4b 0x26ce070897e935f 0x1d3a4ddc52b09dd))) (q (q (w 0x22c41c4853d09ba 0xf4c3aa84fd12e6 0x137428d474f878e 0x1d424e6c9911397) (w 0x18342a4849f09a2 0x1d1427e89ef0e9e 0x1d2438487430e9a 0x21d4159470986ca)) (q (w 0x15d422a83f10916 0x27bc24542b38ade 0xacc21088e90c52 0x12f425085c30cae) (w 0x1d441bb84cd0812 0x1c243aa83d30a92 0x1d5c2be873f020e 0x1d4c2b7875b0aea)))) (q (q (q (w 0x1d1c3ac87490af2 0xc8424242b39262 0x1224083836506ce 0x15d43ab857d0e7e) (w 0x15e43a9856f0eb6 0x1d42083c2b30e92 0x10261bb82b38a92 0xc3c32bc2b70555)) (q (w 0xe1c1c688b08e13 0xe36434833c870f 0x1d242ba854b0ead 0x266424d4107820e) (w 0x10a422782a88e8b 0x1d361bb84248553 0x1cf42a480d90ea2 0x2dc089474f8a9a))) (q (q (w 0xe1c46640b78222 0x135e26b861a8227 0x183627e88b10c1a 0x19843a481130cc5) (w 0x27ac083874b10ba 0xd042a689568cc7 0x21040c486550bfa 0x24f433d8741108e)) (q (w 0xf1c1f285490ea2 0x11fc361836706ca 0x1d6e3aa86611342 0x9cc06c80d703d9) (w 0xd0421284c10b9a 0x17f447788490c6e 0x27d4333865f0942 0x13340c282e90ac6)))))) (q (q (q (q (q (w 0x1d0206bc7550ea2 0x1d441bb80d7127a 0x113c3a386a10a92 0x1d6c24e84290886) (w 0x1d642be85790e7e 0x1b0c1b383650a46 0x19844d0874908fe 0x27ac083874b10ba)) (q (w 0x10d406b41ed8cc6 0x14f418f873481af 0x1d4c458897309ba 0x1d242be85790e7e) (w 0x217433083e313d6 0x1d0229ec1070e96 0x6a436186a101ae 0x42206bc19d0346))) (q (q (w 0x35448b86a10c96 0x1b9c03382bb0786 0x15243a8837701ae 0x5b4291875909c6) (w 0xf1c29e875503da 0x217433083e50cf6 0x180a06bc1070e96 0x19ec08e83d70812)) (q (w 0x1d2c0d781b70d86 0x7b40b6885d020e 0x1d4c06b84968213 0x41c3a587490af2) (w 0x145206bc85d135a 0x2194497856112da 0xba41a085f70bf2 0x19ec3a0884107ae)))) (q (q (q (w 0xaee0b681a70352 0x19ec2b181bb13e5 0x248c47780670cbe 0x5b426683770552) (w 0x10a415d86e701aa 0x27ac0f6853d0eaa 0x1a8422187470eb2 0x217433080d7089e)) (q (w 0x217415981070e96 0xaa627e873081af 0xd042f988ef0e9d 0x217421a82a90c42) (w 0x15e43a9849502da 0x69c4f580d70e92 0x1d640d4874105d2 0x1d2c0f681a30d42))) (q (q (w 0xaa642e89ad020e 0x17cc13183cf0681 0x13f4426851f0a9a 0x1d0433d875503fe) (w 0x1d640dc81b70212 0x7b424a816d10ba 0x1b9c08e85790ea6 0x1d2423f86c30552)) (q (w 0x27ac083874b01ae 0x23a420484248213 0x10d406a89b70b76 0x21743ac81090d42) (w 0x1b9c08e81ed02da 0x1d2423f86c30552 0x27ac083874b01ae 0x147a06bc85d135a))))) (q (q (q (q (w 0x10ac24541078526 0xbe41a4410988da 0x103c1d9884483db 0xaa627f851a83ff) (w 0xa52159c39110cd 0x266445842bb847a 0x10261e38520879f 0x147a154c9990551)) (q (w 0x150442e442b878e 0x90411640d781ae 0xdc4281895c8a7b 0x188647784208b9b) (w 0x55a330c3670909 0x120c1b8466381c2 0xc3a33dc4fd070e 0x26ac24846a1854e))) (q (q (w 0x10bc24846c38a22 0x141628284908dcf 0x141e1b5850712b9 0x5921fac3f50845) (w 0x364164473581e2 0x17363dd85cc8e7f 0x127424d844d0f75 0x15962b2858c8e93)) (q (w 0x27223a5c0d31379 0xc84362474f9186 0x1d4623384690ef2 0x23da3a9c5790ee1) (w 0x15bc3b347558256 0x1d6e23a89a68eb3 0x222422c2e90eed 0x89c187485d849a)))) (q (q (q (w 0x21a648b83c290cf 0x13ca43ac051038d 0xf5424749238946 0x1d5609687549263) (w 0x262a49ec22b061d 0x1dc24abc43f05d2 0x48c2cd49ab8ada 0x99c2ca49ad8242)) (q (w 0x11e41b849b784ca 0xadc18749bd88fa 0x4c00788f6856f 0xf5433e49cf8eda) (w 0x273e00489ce93b7 0x9724eec07f04bd 0x101c1ab49e5850e 0x214e06a885286af))) (q (q (w 0x27ae097819d02cd 0x129625285310aa9 0x155609b813511ed 0x13cc27783af0735) (w 0x273e3b689ce93db 0x27be14682f50691 0x10fc21889770eed 0x9ac266872c92ef)) (q (w 0x158c44184c08e5b 0x7f24f8c4cd1107 0x219443c49f38422 0x27ee0d2834893eb) (w 0x276a0fac1f504b5 0x273a4edc73d0102 0x5524fec2f105ea 0x102c1fd49ff823a))))))) (q (q (q (q (q (q (w 0x15c429b43fb8a5a 0xac42f186590542 0xefc1d185108817 0x192c31f86130796) (w 0x62c35f43a39092 0x75c13d89288a5b 0x17762ee82528bc7 0x72232cc8e10681)) (q (w 0x89438448e1817a 0x71c0e282608e13 0x196616e86589403 0x3ce07b80f30e45) (w 0x3de279853d09d9 0x16e229ec26d0cfd 0x175412745b984d6 0x17cc2f382c48bab))) (q (q (w 0x3d407888bc9407 0x1400680fa940b 0x281e0f4880081f7 0x282607280e90e45) (w 0x15e02b8059127d 0x16627783af09e5 0x19da1d7c3d70c05 0x1eba301c06900ee)) (q (w 0x282e3ce893f8ade 0x2836405856f0fd5 0x145a507c3770785 0x15bc3fa4a1187ae) (w 0xf4c3614a13906e 0x281e50387688d87 0x108a50ac3d70d15 0x15bc4144a1781c2)))) (q (q (q (w 0x1d643bc4a198fe2 0x1bb40bf86808eb3 0x4bc0b24a1b8f3e 0x287e2b78778943b) (w 0x28863c285711015 0x218a511c4750919 0x15bc37a4a2581a6 0x167c3074a278e0e)) (q (w 0x28a61bb84150b3f 0x18ca515c0770dd9 0x28b640c800f0012 0x28be13e82770011) (w 0x28c613e82770cd1 0x1e2400780090e25 0x28d604281689467 0x71412d4a3781d2))) (q (q (w 0x77c0078009038e 0x28ee02580869473 0x97412d804b10dd 0x28ce0098a3290df) (w 0x1bf251cc0131471 0x3c30b4a3d86ee 0x1bec00986fb0012 0x29060428716947f)) (q (w 0x147429083b50a15 0x39409a816a8a17 0x29060418a409487 0x291609a81370e2d) (w 0x291e3d283770f35 0x96a524c62d13d9 0x2202525c213041e 0x24642484881833e))))) (q (q (q (q (w 0x2936044816a9233 0x1b82310c3770c41 0x1c9a527c46708d2 0x29463c28137026a) (w 0x24a2529c1a302d1 0x124252ac1dd0a02 0xf5c43b4a5787a6 0x13f428e4a598322)) (q (w 0x29761ca83c094b7 0x2140408083002d 0x2986042816a94bf 0x1fea526c8e11499) (w 0x293e52786d108ea 0x19f2531c3771381 0x104c0854a6580d2 0x104e07480390222))) (q (q (w 0xe5e1cb83930ce1 0x582338c0b90215 0x27b2533c13501ca 0x10a424e4a69844e) (w 0x29b62a484a494d7 0xc4c1888a4b1471 0xd941b3848694df 0x11ae527846a890f)) (q (w 0x142a243c4871341 0x29aa538c25b044e 0x7cc4ee4a6b878e 0x88411281c7147e) (w 0x1ec0e249dd8de2 0x277412e825b00fe 0x1fc12c41c58de2 0xdc212cc27f03e6)))) (q (q (q (w 0xd21efc3df07ca 0x144a00ec383003a 0x27761358513899a 0x29ce38185750de9) (w 0xf0c1c1801f0069 0x7e1ea80910922 0x1bfa15ec2bd12e5 0x15dc38143838af2)) (q (w 0x1bac2be86f494eb 0xe0e1c186f494ef 0xddc0f4826911a1 0xf9e1f3837091a3) (w 0x1a9253cc8cf04a5 0x1a8a53dc793086a 0x1ac253ec777086a 0x202253fc42f086a))) (q (q (w 0x29fe53f86bb0862 0x2a063ec843f0d59 0x2124541c3770981 0xd9c1b583ec950b) (w 0x29fc54087e6950f 0x2a0644284be94ff 0x2332453c229114d 0x1c0a544c3651386)) (q (w 0x161c28a4a8b8a92 0x245c313864b0916 0x161e2c3848a951b 0xe6410f85d30c15) (w 0x15bc2b88047151f 0x161c31885a504a2 0x13de28a84f709f2 0x14d42e981d1043d)))))) (q (q (q (q (q (w 0x11c41cc86090c16 0x15c4084848b008e 0x169446182510ade 0xdd427b86550ca6) (w 0x2a341e083c3069e 0x65437b410987a6 0x1dca0e8c8970cee 0x1dc0ac437587a6)) (q (w 0xa2414689ce89ef 0x13e603b81568513 0x23da29ac18d118d 0x126a2c3c0e501d2) (w 0xd6425445d3834e 0x12ae25984aa8953 0x129a316c4b30c59 0x3e450244a78966))) (q (q (w 0xbb617689fc81f3 0x27ba0e8c1d11435 0x80c00e4653836a 0x80e0758586803b) (w 0x102a2c3c0130cd1 0x3a4440440b8a4e 0x1f060b787c08cd3 0x29523adc18d0eb5)) (q (w 0x764209488183ae 0x18361af860c8827 0x13b427780550735 0x161e0ef8586912f) (w 0x1c220eec1dd0bc5 0x1c20945e3801a 0x18361b2860c8827 0x1dba384c19312ad)))) (q (q (q (w 0x1a41e148c78e9a 0x186a4abc37707aa 0x28ca264c4c90a5e 0x143de47898f12) (w 0x27be1ea86988f7b 0x97a4fec3d50ce9 0xeac1cd4a0583c2 0x28ce25b88969437)) (q (w 0x295625a84b70a39 0x197a546c3771051 0x1b22542c563150a 0x1444374a91830e) (w 0x20a4266883c9527 0x2a5e1bb8148952b 0x8b254cc0eb02c9 0x15627784ed00aa))) (q (q (w 0x1432116c0811139 0x20e2286c4ef00b2 0x280244ec825099a 0x28bc0078a9b8026) (w 0x2a7613b827d03be 0x2400780130c91 0x88c12d4a9f9036 0x189c1bb88689543)) (q (w 0xef61de805c90d3 0x2400780130395 0xf5c34a4aa38966 0x2a9e53e8764954b) (w 0x157a554c0d5129d 0x31c02b455f899a 0x15e0a0813f018a 0x31e08c81170b35))))) (q (q (q (q (w 0x13c209fc1f705a5 0x12c30b41418722 0x2aae4618a5683ef 0x22220fbc02b03ed) (w 0x15b437f4aad92ce 0x2abe13e81f48dff 0x2ba558c3770985 0x85405b40af86ee)) (q (w 0x8560dc83490932 0xd22557c227155d 0x2ad617a8ab38372 0xb9421a80d90b21) (w 0xae45258aa28b23 0x2ae646d833a956f 0x4c00780090ca1 0x240e34abb9022))) (q (q (w 0x21541294abd8026 0x46e08d86d090ab 0x28b418b85770f11 0xca41928541157f) (w 0x146c24984849583 0x12d425b88e70ad2 0x4c25c836d06de 0xc9419583291582)) (q (w 0x121632184d486df 0x124e2bd85730f21 0x124c41685770f19 0xa3c52d83170927) (w 0xdbe1b784db0a82 0x1ae225cc57d0fad 0x46a26ac6af0aea 0x4c55f411b824e)))) (q (q (q (w 0xbdc17984b70a12 0x1472179c54106de 0xdbc2b382f3068a 0x38406986ac85e7) (w 0xd160f4863c85ef 0x1c9a1b7c3b307d5 0x136e00780130012 0x159e322818b002d)) (q (w 0x15a60c581870ce5 0x47e08f81270d7d 0xbdc35180d50ec9 0x5dc0bd868a85ef) (w 0x190e00780168c7b 0x189226dc7ff09b5 0x203c00780130012 0x1ffe0098a2c8f1b))) (q (q (w 0xf02407c1e9124d 0x209a467c251119e 0x1d72473c77703d2 0x152c2a6878101c2) (w 0x272403b887c945b 0x2afe03b83c490fb 0x3841644ac186ee 0x9ac4b889dc9587)) (q (w 0x2b1603b86f692e3 0xcfa563c02b02c9 0xa7c1654ac984d6 0x2b2e03b8926853f) (w 0x196a566c57d0fd5 0x26401e45e58bca 0x21043d440998716 0x1ecc4e1465b9312))))))))) (q (q (q (q (q (q (q (q (w 0x111c3ee86cf08fa 0x1acc0bc86fc9083 0xb744be85b89313 0x2b4604089e4959f) (w 0x41a45dc1a31175 0x7cc12f410789fa 0x2b5609688bc95a7 0x2b540b34ad7946e)) (q (w 0x2b662ba87d695ab 0x11b6238846d0c0d 0x27aa4f3c43b13cd 0xb6c2ce4adb8102) (w 0x1dc3794add85c6 0x2b8609888bc95bf 0x59a40fc12b103d 0x15bc3eb4ae38102))) (q (q (w 0x13ee1d384fa95cb 0x123a20bc07b082d 0x4b44cd4ae788ce 0xa0413d890095d3) (w 0x126423c83de95d7 0x1c644e18479893a 0x1f6434386cf15db 0x5b40c0817d02e6)) (q (w 0x5e435687b30fba 0x258e24f896295df 0x1b3a578c2751421 0x63c0c486ad103e) (w 0x2140418687117a 0x582579c16d0102 0x1b3a0b0c0e50256 0x63c0c486ad15ae)))) (q (q (q (w 0x5b40b481670176 0x189c4e44ad795e6 0xf6c5734af3909a 0x2bd62a088f895cf) (w 0x296a57bc0df0b1d 0x12e43c04af989b2 0x2bee2bc87d68973 0x27ca3a7c74f0bf5)) (q (w 0x39445f49f3805a 0x2b5245fc16502ce 0x22f20b0c161146e 0x58445f80830256) (w 0x25ca0b0c197146e 0x112c1ef48bf8a66 0x21da56ac4990936 0xf1c4364afd87a6))) (q (q (w 0x10a429984970b1a 0x2bfe1f0889690db 0x147c49683b906e1 0x25064328940925b) (w 0x265206dc0db15ed 0x11f624d849d08fa 0x147a57bc32b0d9d 0xfa424d4b0189fa)) (q (w 0xbdc3794b03834e 0x24b6207892c960b 0x942583c7bb0931 0x15ac3f24b099122) (w 0x8f412384f09617 0xf9e1f083e6848f 0x2c36148828b1201 0x1a1a587c56d0fc1))))) (q (q (q (q (w 0x16844ee4b1180d2 0x137626e83708b43 0x1eea589c9950931 0x6dc56a4b1587ca) (w 0x2b560c486ce836f 0x2c5e417856d1079 0x2c662b7856d0fe5 0x1fe258dc2df0679)) (q (w 0x1fda58ec83d0ade 0x20ea58fc56f0ad6 0x2c8658f87fb0aea 0x1fe2342c6850541) (w 0x1de2591c83d08ce 0x161446e49ab9356 0x2c962b687a68b0b 0x2b0a4b4c26912d1))) (q (q (w 0x15ac3ba48f391e6 0x2ca64e48834964f 0x952595c07710c5 0x2cb60ab88919122) (w 0x552049c0350125 0x16d430c4b2f909e 0x2ce05983f90252 0x4a61a68351084d)) (q (w 0x1a122dac22701ad 0x35a342c1c10162 0x276420d4b3190de 0xddc4ad49d981c2) (w 0x2cd6217848c9667 0x24c4246842f0d2d 0x1b7c4fe86e69263 0x20f44f786e693fb)))) (q (q (q (w 0x24c649889fd08ea 0x27f61ea83d30d25 0x1a2259bc56d1005 0x3644bf4b398ade) (w 0x15e43fd4b3b85ba 0x972418cb191062 0x2b3a58cc22104f2 0x1dc3744b3d81b2)) (q (w 0x1bfe37f8706967f 0x21164aa88450d45 0x25564aa898d0d4d 0x107417b80d90d39) (w 0x1abc2b786bc931b 0x2d0e06a84f89683 0x2af60ef800f1579 0x2d16009800f0271))) (q (q (w 0x2d1e2ba85791059 0x2d2603580db1209 0x200a5a5c2b10d09 0x15cc4194b4d8af2) (w 0x2d461bb89e2969f 0x1fd23ffc8190ffd 0x1a525a9c8330aea 0x15d43ce4b5580d2)) (q (w 0x15cc3f94b578f56 0x1e9a3f9cb470fee 0x254a5a3c79d0af2 0x19f25acc26900d2) (w 0x9a45adc69705be 0x20aa5aec33f067a 0xf4c3d44b5f8ae6 0x2d8e318849096c3)))))) (q (q (q (q (q (w 0x2e605c8419019d 0x1fa25a6cb4d0fd5 0x23144464b0f961e 0x2b943f44b659392) (w 0x55422f83c096cf 0x20aa5b4c5c1122e 0xc3a5b5c7f50af2 0x181a5a2cabd168a)) (q (w 0x1b625b6c47308de 0x1f0a5b7c6d10af2 0x1f923e1c7b50af2 0x15cc3f04b718ae6) (w 0x1a242b786988ae7 0x1a225bac26916e7 0x15c43fd4b778af2 0x1a2246bc8d70afa))) (q (q (w 0x21542604b798afa 0x7a453c8a0e96f7 0x2df6566878494f3 0x2dfe21782df1315) (w 0x1e7205ac0b50cb9 0x255a5c0c77b0afa 0x15c434c4b83922e 0x12c4256855c970b)) (q (w 0x1f5c07087668963 0x2b860998ae08abb 0x4e600280070271 0x1f5c5c3c5750fc9) (w 0x2e2e18d800e9713 0x190a5a2c5871689 0x1fa2321c0090026 0x15c43c74b0b9616)))) (q (q (q (w 0x49c3ae4b8d906e 0x2e165c2867e971f 0x54389857111b1 0x1fe25c8c00b0022) (w 0x13f457f4b938afa 0x17a41654aff9602 0x6340ca86748bd3 0x2e5e0738616972b)) (q (w 0x2be48b88ef015d 0x158a541c1e91505 0x1d9a5ccc2df085e 0x15e43f04b9b8ea6) (w 0x170c4db4b9d8fae 0x1d3e3a7833e8b87 0x2d924dbc56f0fd1 0x4c3224b6588d2))) (q (q (w 0x2a0a5cfc00f0012 0xddc3c5462f8c5e 0x4b609689d09743 0x142e28e82490a15) (w 0xd64008835501ed 0x2e8e2b7880a93a3 0xb2a45bc8b70d91 0x5d43644ba5853a)) (q (w 0x2ea623486c8974f 0x2af25d5c1330e2d 0x1b1a5d6c217047a 0x15cc3f24baf82ea) (w 0xca41928aa28ae7 0x11a446a89fe9763 0x5d40bf867491ab 0x20bc2bc87f89767))))) (q (q (q (q (w 0x20842bc87f0905f 0x2dde5bb8690976b 0x2ede401857b0f09 0x14b65d9852d0ced) (w 0x1e3a5d9c0770dd5 0x2de433f453d8a7a 0x2db42d5801e96f3 0x2ee60b886d2803f)) (q (w 0x1e462ba857d0f21 0x2eee0c0817b0d4d 0x1e443c185770fed 0x6040c9869c977b) (w 0x1abc2be86a4977f 0x1d9c2be875c9783 0x3c00487229787 0x5d434d4bc58026))) (q (q (w 0x61c35f4bc782f6 0x208a5e3cbc70d3a 0x29d43754bc986ee 0x2f163f78bc494eb) (w 0x27a25e5c7890afa 0x1a343214bcd834a 0x1a6c0c886748c87 0x13343d245698ad2)) (q (w 0x1af421887e88d1b 0x123c1e9885e979f 0x1a7242fc489091a 0x19ca5e8c17f0322) (w 0x2f465e8867702f6 0x1a2239dc56f0e75 0x9b41294bd380d2 0x2f563fa868917a6)))) (q (q (q (w 0x1525ebc3230ffd 0x15345de405589fa 0x2f142bc8aba97b3 0x2f6e1e988329577) (w 0x2f763c985711079 0x1e3a5efc54d1641 0x15c435e49b5936a 0x9b428b4be18d4a)) (q (w 0x24625f1c4cd07b6 0x153453a4919885e 0x22a6454825094eb 0x189a5cfc6d5173d) (w 0x2f964988b839706 0xef25f3c57d0da1 0x9c04c424b8496 0x2e615f80b88133))) (q (q (w 0x7da15fc24d0cb5 0xb044c6415f82be 0xef60cc8ae883ef 0x2a22154c36d0551) (w 0xbd410a465b86be 0x24a652a8928842b 0x2bb2257c4af09f5 0x60c02b41ab8356)) (q (w 0x57e05d815e80af 0x196a154c3610551 0x2954496436986d2 0x196e0ba88d489f7) (w 0x3c607a80f1038d 0x3d634484690ce9 0x1a22120c2411579 0x8f411748d587b6))))))) (q (q (q (q (q (q (w 0x24b64438a0e847b 0x24b4508498d8a2e 0x214e03b8852925b 0x114a544c8c9141d) (w 0xfb431cc49d0c72 0x29ec3c04abd933a 0x1940b889fe95d3 0x1c0c34a87f70dba)) (q (w 0xc4c1888a9e95db 0x1264225874497d3 0xfd41bb87f097d7 0xc5c5de43f5884a) (w 0x2f125f7cb2117db 0x24b25f8c7ff0aea 0x4a43d8492d87ae 0x29ae5358a0e8253))) (q (q (w 0x2fba124c2490a19 0x9f406b4bf38a9a 0x24360f8890c97eb 0x1e063c0842f0f09) (w 0x1bda4fac42f13e9 0x14b6296868b1772 0x2ee6405842f0fd1 0x1a625fbc16f0da5)) (q (w 0x202a5fcc70700ce 0x15f43f84b37966e 0x10bc4024bfb8f16 0x1e4a5fec8350fc6) (w 0x9f41a447818f02 0x229e27a88a697ff 0x1bb2600c2e90e59 0x1a025dfcbbb177e)))) (q (q (q (w 0x4d439a4c038322 0x22343468562980b 0x18c431485fd10ca 0x65452f468d8922) (w 0x64c34f4a5f9482 0x297c0b38137148a 0x2efc6028bbf02da 0x64c3524c0582da)) (q (w 0x2aac2fd4c078ef6 0x3ac52f81689557 0x67c4834c0982da 0x5b44838c089817) (w 0x303604089c49813 0x30125c5c31f1715 0x15345ab4c0f9812 0x1b240988baa9823))) (q (q (w 0x2eae52286ed02ea 0x1a32608cbf31821 0x1a3635982e907a6 0x1a3439682e909a9) (w 0x304406b8bf30a9a 0x1fc42ba88248d1b 0x10fc2a684d49827 0xc8434d443f8d1a)) (q (w 0x2f7c21f818d0326 0x8744a9443f9822 0x25b44ee468d861e 0x1184432892f10f2) (w 0xcfc4d385f70bf2 0x153406b8c1304d6 0x2e224b6cc1117be 0x25b4217854d0aa6))))) (q (q (q (q (w 0x2a6419086be92db 0x6340b6843f17be 0x10fe608896d0302 0x277609b81330d7d) (w 0x19125cbc0eb172d 0x185a322c135025e 0x277432286bf0262 0x25b40c68181087e)) (q (w 0x15345a9443f9822 0x175419f443f887e 0x10bc2a984b88bab 0x277660186a692db) (w 0x2a660b68a991336 0x1c4e389857d0e45 0x1a7c30b8b9702c9 0x2d4e5d386ec8d3f))) (q (q (w 0x189a21fc43f17b1 0x11a44e446218c42 0x2e2a5cbc7d70d9e 0x2ab427781f1096e) (w 0x186c3f98b8b844a 0x2e9e112830f054a 0x1dec2bb854d0f55 0x144413188a69807)) (q (w 0x1244315892f0a2e 0x24745fd84cd07a6 0x10fc5ef8ba712da 0x1fcc30d84f2914f) (w 0x2e9e02880530a9a 0xa8c18748a7914e 0x15343194c13844e 0x1fca60ac7230aea)))) (q (q (q (w 0x30666098c178a9a 0xddc36182b313a9 0x2f62159c61b07a6 0x229c21f8c151832) (w 0x2ea65d4879c9833 0x4c0f88a4b05a5 0x13bc18d831f096e 0x153430d87f3044e)) (q (w 0x12e205dc0bb0182 0x15342a984930566 0x2ec5fd896d099a 0x2f7c4538c19182a) (w 0x60435f41f1887e 0xc84159cb53031a 0x1bf2249cc051812 0x1a7a453c7a50302))) (q (q (w 0x60430b469f8326 0x25b61598bab0262 0x29d25a9cc0f17b1 0x124e2498c030302) (w 0x124a53ac1811701 0x2f7c5f981f116a6 0x2e2c5af41f1887e 0xc3c152861b1066)) (q (w 0x15344194493844a 0x124c5a9c78f0aee 0x20ac2a68b4e8927 0x124c5a986351826) (w 0x124e0f8843f17be 0x2d4c5d380bb0c69 0x7c421f8bdf0926 0x15d42a688388177)))))) (q (q (q (q (q (w 0x1e4a05dc0bb0ff2 0x4dc32441f19726 0x1ec4f2443f826a 0x1b9637283708927) (w 0xe6a5a7c56f11b1 0x14040ee43ad875a 0x296c10882d283bb 0x135413180e705de)) (q (w 0x11a4169c709134e 0xa8c18d86dd0ffe 0x8ac0e3842f0642 0x1f3418f896b129e) (w 0x1e4459087f30f56 0x15342ba82c10c36 0x2c824d3c0bb17e6 0x2ef415187f305a6))) (q (q (w 0xba407384d485a7 0xfec20c88dd0186 0x11844b9895d0a66 0x1f5c5e2842f05a6) (w 0x1c8c2a982a30636 0x25ac18f84fd0456 0x186c5de8b210fe6 0x8fc02a40c38f3a)) (q (w 0x1534061405592d6 0x30e05d8bf3134e 0x2e82073c1c9135d 0x27fa0e4ca8d0ae2) (w 0x25aa115c84d00be 0x2ec3f9861b061a 0x15345de8b210186 0x6540c986728177)))) (q (q (q (w 0x2a64075899b0187 0x6045ab423f82da 0x1a7c38b42d394e6 0x53439a8165047e) (w 0x2fcc05d82d302da 0x4dc0c68644847f 0x2ec5de83fb9756 0x25b211fc23f17e6)) (q (w 0xb4a20cc2b30266 0x2ee05d8bf3047e 0x2ea11fca7514ed 0x62c34040bb8a9a) (w 0x18ea169cb950d92 0xcea322c3650a06 0x146a34fc6410bfa 0x236a25ac4b5096e))) (q (q (w 0x249239ac88d04d6 0x110c2e6496d84ea 0x7de0fb8b048887 0x19d24cdc1890ce5) (w 0x1a6a4d3c185031e 0x23840b2499b9336 0x916122805c935f 0xd2239bc2750e6d)) (q (w 0x68c24c420f841e 0x4d409b863494eb 0x20543e483709533 0x20560748a528f93) (w 0x59a582c1371349 0x13f444b4b5392ce 0x266e4d3899a96bf 0x1d7a4aac9550ebd))))) (q (q (q (q (w 0x1bb451587a5101e 0x5f40b98674901f 0x1ac431e86f68ceb 0x6043ce463d97a2) (w 0xa1c34049a78dea 0x1abc0c286d09717 0x1bd40b986d09743 0x1a9c0b786ec974f)) (q (w 0x5e434d4bab8d92 0x28ce2598a3297a3 0x30c358818f0d15 0x2f664d387ea8187) (w 0xa2e148828b1789 0xa461d983b91321 0xb2214cc2990a39 0xb320f2c2e303ca))) (q (q (w 0x34c43e42cd817a 0x5cc5e843b382f6 0x21f603480168773 0x2ffa5e8c3d30fe9) (w 0xf944fb4bdf85ea 0x1b4c0b986f693ef 0x54a159c2b30f3e 0x13f41c44bff91ca)) (q (w 0x19861b286609807 0x1a22198c1d90661 0x6343684c058312 0x9ac19d4c098f3a) (w 0x30c4ee879e981f 0x27762bc88108187 0x1c4a33dca330cf5 0x28ce0058011002a)))) (q (q (q (w 0xee434e81850d7d 0x5cc3d743b99756 0x19545084bab8dc2 0x1a3c0f4867c9827) (w 0x306603488da982b 0x4cc09881c710dd 0x19b644d866c9837 0x2ae2569c28115a5)) (q (w 0x4c40e54ab9908a 0x34c27c41338266 0x307e0be86fc983b 0x308641181e90ee5) (w 0x27743f74c2384d6 0x30962bc882093bb 0x309e13488db12d1 0x1272472c8e509f1))) (q (q (w 0x144a614c3e5034e 0x16c42fb44e589ca 0x1b640c687a69857 0x1a42ee4c2d8af2) (w 0x1ea434082bf07ae 0x30c606988e4985f 0x30ce35f81890ced 0x1c12076c0ed1389)) (q (w 0x1ba24e2c8090302 0x30c261ac7690302 0x15e43574c3183d2 0xb944724c378d6a) (w 0x19d46194c3981a6 0xbdc0fb86e88ceb 0xd64259899883ef 0x17a60f485e885ef)))))))) (q (q (q (q (q (q (q (w 0x91e28082470a3d 0x109a280c8eb084d 0xb40fe4c3386ee 0x96c4f9825c9877) (w 0x30f6033815693e7 0x181a61fc06502ad 0xeca21cc439087a 0x13ec24e43b388ea)) (q (w 0x123c1d38514887b 0xf661ec86270c96 0x123a23ac0770785 0x242620c3c908ca) (w 0x9d434a4c4387b6 0x2c265848156988b 0x30ac0804c4780ca 0x10c2cd4c2b911a))) (q (q (w 0x94c12880ab004a 0x213443984f902aa 0x6640b2402580ee 0x19bc5b14043825e) (w 0x59409586328157 0x18ca096c12d0cd2 0x1a520ccc07d00f2 0x63436e8195025a)) (q (w 0x60438181930d72 0xef4319412d82da 0x1a5409680e501d2 0x65438186b90dba) (w 0x4b60c08193031a 0x4b43d583151779 0x3a4072863296c7 0x31260978bbc8c67)))) (q (q (q (w 0x59c3fb81370f21 0x1ae434a863300f2 0x2d8c36e81870316 0xbc43ff463382da) (w 0x2d8e1a4879185ea 0xc9c5b1828d17ad 0x5d435c86950dba 0x18cc381817b02fe)) (q (w 0x18ce09687ab02da 0x1e4406689e90ffd 0xec5eb40cd864e 0x1e4406689e98216) (w 0x5d434a86dd064e 0x5b40b2870302fe 0x336319812d0f56 0xc9c0a1879113d1))) (q (q (w 0x5fc0ba86950dba 0x18cc09687ab02da 0x4d45de412d819a 0x1b740c586950332) (w 0x4b438181691892 0x336319816d019a 0x594095819902d1 0x61c38186950dba)) (q (w 0x33435c817b0322 0x1a12066c16d0c66 0xa3c27d412d824a 0x13ee10e84f08333) (w 0x2d541e082510722 0x20ea319c69504da 0x4323c8cb1f17da 0x24f2086c499028a))))) (q (q (q (q (w 0x27dc34a4145826e 0x1eec36e844f0312 0x201c3e6881908fe 0x2c843c887ab019a) (w 0x24f60068a929077 0x201c3e68819036d 0x25e24f4c83b019a 0x1b740be8703076e)) (q (w 0x270c4f486950312 0x5b424c87cd1032 0x1eac06688071076 0x201c0b6849b0f22) (w 0x1b74624883b019a 0x1a540be87030312 0x20ee3c887ab13d2 0x27a624c8c291379))) (q (q (w 0x2a4e59083211779 0x20ec35c81850dba 0x260a3c8c7910f56 0x2d8e06b883b844e) (w 0x21345ebc5f30679 0x2232624c2e917db 0x117c3fb4aab9556 0x20b4278821d1152)) (q (w 0x13d41c8879109ce 0x117c183857e905b 0x94128815509d2 0x195432585a50b82) (w 0x1ccc3e5882d0a2a 0x110a012c3c10f22 0x11043e68819088a 0xf4c13580aa8883)))) (q (q (q (w 0x174c55240cd819a 0x2d0c28a8703078e 0x17e40c2884d125e 0xba419d86dd0be6) (w 0x20e435c84f50642 0x112422589850fca 0x206406688071326 0x9ac1b584290f9a)) (q (w 0x33620783170f56 0x110e29b85e50541 0x1fca066c0cd1779 0x1044066883312e6) (w 0x232431940cd881e 0x13d40a0440f8bb2 0x11160d081648283 0x1ffc224caf90c35))) (q (q (w 0xf8418d831f112e 0x1a5441984fd1602 0x2c84131826904d6 0x1b721f0cbbd0fe6) (w 0xc6c3ff44e98642 0x243c16881448a6f 0x2872168c62d14d2 0x23c44cb457f833a)) (q (w 0x26044c1800e8ba7 0x14040ac45e5844a 0xaa426c86e48c67 0xaa61b2836b07ba) (w 0x22da1b5c4dd079d 0xefa26cc127023a 0x2e2c3a044dd878e 0x3c0048a9a8e67)))))) (q (q (q (q (q (w 0x14c43168a6c8f57 0x22a64228954905b 0x126a283c47b0a0d 0x2d0a45bc1a707be) (w 0x30a4583495582f2 0x222406b4985834e 0x11fc0ce8498943b 0x23364668b0694db)) (q (w 0x12563dd84950c19 0x2a6e27683ab112d 0x5cc03580db02a5 0xeb602983ac80d7) (w 0xe6a583c5790f89 0x1a845c44b43955a 0x21445e84b9026a 0x13d44884b8b8106))) (q (q (w 0x62433786149897 0x313e337879a989b 0xcfa27dc4fb04a1 0x254427d4c518be6) (w 0x145427a89110e8e 0xf5c3cd8c4f0caa 0xe543f083910972 0x1b3c19089b689f7)) (q (w 0x12e43cd84fb0312 0x7a42a6876489f7 0x13d45c389130fbe 0x169432582530a2a) (w 0x233c30a8917043a 0xd22467c3d70782 0x244e113828514de 0x1f624a8c54d15e9)))) (q (q (q (w 0x23d448049b7891e 0x2bac12d81f5098e 0x2b543cd44c7844e 0x127247ac3110632) (w 0x1bcc1f48b030332 0x1ab40c3816f0fb2 0xc5448086cf05ea 0xa4c18986ab0692)) (q (w 0x66625c816d0f66 0x1bcc1f4843d1605 0x64c0bc8a6f8fb2 0x6643cd816d0f66) (w 0xef460588bc95ab 0x2bbc37943bd8cd2 0x1e6c25c83bd15df 0x2b5656a86ad0332))) (q (q (w 0x1b3c0c6817314dd 0x1e6c0b687b315aa 0x2c1445e4a6f8332 0x1f6437989b10cd2) (w 0x12e40c6817315ab 0x2c32582c1990f36 0x29be25c8a6f0632 0x60435683bd0de5)) (q (w 0x1ab2586c7d90326 0x29bc3678185160a 0x2d9a0ccc1990f36 0x2c1625c8a6f862e) (w 0x6340b98ad50d59 0x2c143cd84b9030a 0x7a42b5893a95ab 0x1d1c1908ab90fd2))))) (q (q (q (q (w 0x3e44ca826b0eca 0x1c644f4874700be 0x6ac4f589a50086 0x5b43ee87b315b6) (w 0x1e6c25c81990fc6 0x2bbc56a86cf160a 0x2bba07ccb050f36 0x1e6c25c80f9025e)) (q (w 0x2c3456a86cf160a 0x12e43cd8ad50d9e 0xc5425c40f9960a 0x1e6c0c586cf0333) (w 0x3e43ec8687032a 0x59409784b88ad7 0x1e6a49dc16d01d2 0x24ec379817d0332))) (q (q (w 0x104a0ccc0f90d0e 0x23d4189890105ea 0x5c43cd86f30972 0x5b40cc86cf0312) (w 0x27aa0ccc0f90d0e 0x1bcc25c812f158e 0x1b3c0b6856b02ee 0x1a1c0cc86ad0306)) (q (w 0x26f45f5419981f2 0x41402448f586d2 0x29b458740499082 0x1243eb84fb119e) (w 0x1d1c13488f50fc6 0x2b5c0b288bd00be 0x1bcc570890713d6 0x6240be86ad0d9e)))) (q (q (q (w 0x2c1425c879b031e 0x3e4343856b0332 0x1263ee87b302da 0x13ec2b688cf0fc1) (w 0x1a413684b9062a 0x1d1c53687e90fae 0x1f8c0d5868702c2 0x1ecc3ee819711ea)) (q (w 0x4bc0cb897881f3 0x210424d83b70972 0x1f743d980f91386 0x19ba07cc197027a) (w 0x119c3f4410584d2 0x18c20ccc3210fae 0x1243cd848f020a 0x1a1c1ea8199062a))) (q (q (w 0x5843a384b9077a 0x123207cc0f90fb2 0x32c0a5410588ce 0xc4418989008197) (w 0xcf402f88b48297 0x9ac59541619632 0x25fc14e868c8333 0x5940b380d100be)) (q (w 0x97461d825a876f 0x13ee5e6814a877b 0x4bc3678b650fad 0xb7432c80d102d6) (w 0x9ac02f80490d5a 0x19a438f81668ad7 0x2c4438fca43033e 0x1d1c3b281e90ad6))))))) (q (q (q (q (q (q (w 0x2bda2b5c4b900be 0x2b9c24787e908d2 0x1f9a420c3db0092 0x15d45f187e50a82) (w 0x18ae420862b125e 0x1a1a146c28d0295 0x1e6c3eb862b09f6 0x2b7c3a384b90ad6)) (q (w 0xa341a444fb8e8e 0x2c442b5c1bb051b 0x34432c462b8e8e 0x69c38f81690d5a) (w 0x2c4456f871f8092 0x1f64315879b04d6 0x7a425c805f09f6 0x245227dc7470eca))) (q (q (w 0x7a4024879b04d6 0x1fa2315c7470eca 0x1b3c35683170766 0x6940d881b50de6) (w 0x18ac2b5828d0fb2 0x13ec3a387650972 0x82c1c280348363 0x16bc1ed8c430bba)) (q (w 0x6d613682530bb6 0x176c2d189ff0fad 0x9b427d81e904a6 0x1243a381b10d0e) (w 0x1e6a105c6f30eca 0x82c3678315122a 0x1a1c13680490972 0x1d1c3b281e90362)))) (q (q (q (w 0x211c3f3420b89f6 0x44414b845107ae 0x12c45e80270826 0x68c4d88a5302ca) (w 0x3e6343850f01f2 0x1ab42dc8a6f0f35 0x3443a3804901f2 0x6d42d5860681f3)) (q (w 0x6c1c280ff0806 0x310c4d485dd091e 0x3e43ec83db07b2 0x16bc02487b10fb6) (w 0x192c2f985db1186 0x1a1c136825310e6 0x2dc200dc74703d2 0x191c572883f0a82))) (q (q (w 0xea411d87e703a6 0x1f6c2ee8515099a 0x94c439864b0e3a 0x244047820703d2) (w 0x9b412985db0b5e 0xab41eb804903d2 0x82c00d82c90596 0x9b412985d711a6)) (q (w 0x7a427d81b10d0e 0x6e3a387650972 0x3e63ef85491711 0xf6c247401b8036) (w 0x7a4588825281ff 0x1d945c485490fbe 0x22342f9887304d6 0x1243a3801b05aa))))) (q (q (q (q (w 0x230c1908b968223 0x6c16a888d0bf6 0x6c625c80490e8e 0x22f40f4807d0e3d) (w 0x152409b81350fbe 0x1f640d38b89076e 0x9ac25c87650362 0x12400d82d50e8e)) (q (w 0x1dc315401b8222 0x6c3798747066e 0x44622789f68037 0x3e20d8c1b70f76) (w 0xc5c3cd401b8036 0x6e5b384b90036 0x9cc137865d0719 0x24bc27284be836b))) (q (q (w 0xd042f985f91092 0x15043f384cd036a 0x1f843f28049015a 0x258c28942078fbe) (w 0x212449781b5097e 0x252c2f985f9099a 0x2b41038227067a 0xc043ef82c50592)) (q (w 0x179c5eb41b58092 0x15244a88049036a 0x12e400d87650fca 0x1bca0dacad90f36) (w 0x17c0ae87d713fe 0x9741a486cf0b82 0x12fc47f83150c82 0x127c55b84cd10ce)))) (q (q (q (w 0x1f7c286894b0a5e 0x1242918549062e 0x89c126850f0602 0x6d400d8b9d0626) (w 0x2abc30d42078972 0x89c18b814b0a1a 0x6d45ce82070626 0x52e25c801b0a1e)) (q (w 0xc0411388ff04b5 0x78425c801b049a 0x29a20dacb9d0296 0x12e400d84ab155a) (w 0x2bec3f0814b03c2 0x5545c586f2840f 0x17c0248867022a 0x2e22105c2271112))) (q (q (w 0x52c0f0820b0a5e 0x23e419e85f3109a 0x1e6c57d87e1040e 0x12e4024801b036a) (w 0x13d428980f88417 0x17e4497820b09de 0x81c3f388f9067a 0x1f84113825b04c6)) (q (w 0x7840da879b15f6 0x12425c801b0296 0x3e6113896a8037 0x6c3f184b90ae6) (w 0x6d60d788f48297 0x2c2a0a5c14b1615 0x12a430d84c70636 0x6c3f184b90296)))))) (q (q (q (q (q (w 0x98c265886a8297 0x17da103c51f0a36 0xc5c25c420b9282 0x55c06f80c684df) (w 0x25cc5ce427382aa 0xa5e00d87e3051b 0xe241e3863b136d 0xa5c230858b0a3e)) (q (w 0x23e419e85fb1186 0x1f7402487b30a82 0x2bac137879b1712 0x6c3f184b90636) (w 0x1474105833c852f 0x14e42c487e711f2 0xc6c57582970a66 0x6c3f180490972))) (q (q (w 0x82e137879b1712 0x7a14bc5ab16d9 0x279c134848f128a 0x230c34387d900d2) (w 0x266448b88650b5a 0x17e42fd83c707ce 0x1b3c10385f30bee 0x1f6c1908589067a)) (q (w 0x1f7402487b10f66 0x14ec3f388f90a66 0x6c3f187650a72 0x9bc3cd84b91712) (w 0x7e100820b0e8e 0x81e31d83e31395 0x123c2a483c71399 0x11842c582070fb2)))) (q (q (q (w 0x155c3ee80490f66 0xcf42fd88c3051a 0x12400d87e31712 0x148c4a5826f0f36) (w 0x240400f8af51712 0x12e418d826f1712 0x6e5b384b9063e 0x24f44378135010d)) (q (w 0x13ac3d2401f84ba 0x219c01788e0840f 0x2c9c3bc420b9112 0x231c4a7425d862e) (w 0x23bc12e85230a92 0xc5c3bc8a230c4e 0x66c362816d01a2 0x1a8c0d4876912ee))) (q (q (w 0x1524327419b8342 0x174a12ec2250bc6 0x22a425284250a66 0x1a8c3b18777154e) (w 0x82c3a9426f8036 0x1d9c5e1855502d6 0x7f2146c00d0ec6 0x243a162c2611306)) (q (w 0x23dc5e1855504ba 0x82c5cd425d851a 0x5ac5e180050ec6 0x22245cd420b84ba) (w 0x82c00380050276 0x972146c25d005e 0x1d4a105c20b0f7a 0x212c1a1438592de))))) (q (q (q (q (w 0x22a400d83770986 0x29a424f84ab094e 0x1dbc1c282630ea6 0x5b400281e103f6) (w 0x1d4a0fdc7670ebe 0x82c3b381fb1112 0xa340b488af14a6 0x4d45e141fb84ba)) (q (w 0x7ec042808311ee 0x9762be87668417 0x1dc43ba82270d41 0x1d9c146c5790aea) (w 0x23dc105825d0eba 0x7ee0fd8083010a 0x17240b2808511c1 0x67409789eb10ce))) (q (q (w 0x82c19088308417 0x7ee3b181fb1786 0x592105c5750ecd 0x26fc1ce425d8eaa) (w 0x66c05f826e8687 0x59c521816b01a2 0x1d9c3a8834313b6 0x1a8415382270ee2)) (q (w 0x23ec3b4824d026a 0xddc0fd854b0a82 0x253c3ba85490ede 0xd9402e40bf8416) (w 0xbc27080a10086 0x148447b81f30052 0x2b44143822504be 0xf4c33e87731632)))) (q (q (q (w 0x9341e389db07aa 0x15042a481fb0ed2 0x10e05f820b0eea 0x1dc4268849f14d1) (w 0x2754362839508d2 0x5a40b5816d025e 0x1da438687610ed6 0x152c2a088fb0eee)) (q (w 0x15243b7837703f6 0x10c105894f0eea 0x2fc47b80850ece 0x2863a883ee80bb) (w 0x284068890f00b9 0x150447d87690ece 0x1dbc1bb81fb0a96 0x82c4a787750a92))) (q (q (w 0x82021cbc30086 0x2bc210835b07e6 0x15f42bd891711de 0x861bb84910c4e) (w 0xcf202ec4fd1221 0x2e9c3ce40a190a2 0x1e4c16f877a817f 0x1eb40b986de8337)) (q (w 0x1fd4093878e83f7 0x82e5dd879e824f 0x512137c86701ad 0x142449442a78cae) (w 0xef406b434383ae 0xe16135824e86b7 0xfe21c4c28103e9 0xe56212842707fe)))))))))) (q (q (q (q (q (w 0x87448b89a309e1 0x2b241cecb590be6 0x1eec24a81128753 0xcfa1d9c8190f9a) (w 0xeac1d843b7965e 0x2c0410b88b08757 0xec60d789a0842f 0x311a0cec19d1341)) (q (w 0xf6634486f50aba 0xcfa1f1c31716ad 0x213462843f387c2 0x1b740b983e113fe) (w 0x2c8423f80770aea 0xf3c26b896a892b 0x20643e687bb08ee 0x27c09b8244894b))) (q (q (w 0x27ac1c780a502ce 0x2d543818c29034e 0xe3e1b2805f00ee 0xf0420583cb06b9) (w 0x108c22d83f107ee 0x20e45678997086a 0x209449c854301b2 0x245c477886503d2)) (q (w 0xb742f985f70e6a 0x1f2c45d84d50b72 0xdec2ba8791102e 0xdee16e8a2486bb) (w 0x1ae44e18495092d 0xe3c1ae8a7306f6 0x2ef41b2860d1066 0x2c843e688190fe6)))) (q (q (q (w 0xd762ba879107c2 0xdc42e685030ac9 0xd743dd8497019a 0x2c843e688190fe6) (w 0x2a94207435d8aea 0x85c3818833116e 0x21345f884d512aa 0x17e4281831b08a2)) (q (w 0xfcc1b885cd0be6 0x1f9418b8b57019a 0x1eec18f84970882 0x1f3440c87f3177a) (w 0x14521c7c7911642 0xd042fc892f154a 0x1c0c45b869504ea 0x312436e84f50f82))) (q (q (w 0x1f3440c8a9312ba 0x1f941b387910fee 0x1fcc1c388330882 0x113c26a82e91642) (w 0x1dd21e5c44d1072 0x3004412855106ba 0x20e421487910fee 0x20cc22784d5089a)) (q (w 0xd7659087f3070e 0xac406280c90885 0x1dd406c82c70202 0x1f042b0870305a2) (w 0x21342f388650b62 0x1d5c19e85f30bee 0xf2c23f86dd06ba 0x20e426a87e505d2))))) (w 0x10a4226844f0882 0x2ef418087f3163e 0x3263c88b210fee 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,14362787926),(14,1188999232510689289),(15,480377259018836667924221132934),(16,155185875094005305429377068496044394020887),(18,55500177474187909695934340127959277582),(33,100067303481398),(36,14362001441),(42,9335137998015013798062),(43,386577386038278509654456906192164514570246),(44,129207784546474),(46,9335137998013403193519),(53,529526884168629542562048714466003387629583),(73,370271081356612996638333846223948859146246),(76,114910240563337),(80,2398328948755641090070),(85,3579064711051689197600),(87,68623707732133950399835851584589807650),(89,282277532887434866873424109578),(90,4316911943906366947368),(91,8154433759264942268552),(92,134700644655253),(93,9150620989088540336225),(95,864778000343449633),(97,1008911879848984609),(99,123615100178952994481725446),(100,73148314098913716206452801),(101,66496823744058005826723980),(102,9335142491718163513391),(107,1425454),(109,117570471175457090184601610),(115,5132029044302060292531397067882630),(118,968361341327909006),(120,7158160953350030549130),(121,968361341193633882),(122,702640713217318928),(123,8670987639222433071242),(124,9335137998015013806255),(125,963870386017198219),(127,12987016787981905428497),(130,12987070831177367224352),(131,9335137998013805895825),(132,2535581006945450583438105581576206),(134,557138306314228841378277933192),(136,123708548259985),(137,9335137998014946812064),(141,85765866643483),(143,711654509138894875),(147,1080966172666748955),(148,188030850195478),(150,2312420019852856447709170228224006),(153,1022419930287661190),(156,86871888846983),(159,6789226075724801294471),(160,129204025663563),(162,1058448728715944075),(164,13208413754460270542886),(165,1089988769783078998),(175,85222285762590),(176,3793243927188003799253202512371734),(204,34154552733070276230897686),(205,9150449853946866901047),(206,1013430875927601309),(213,8412728714190879137937),(216,9335079445720152088721),(218,8892357587951122882713),(219,8412728728487013326993),(226,463043982848657011876903919646),(227,873792345753075846),(228,1135033562417520711),(229,124804368777350),(232,1008911880251637793),(233,14647165183078376472610),(234,873791246241448070),(238,9150670557278186627245),(239,107214464712872),(242,11437526317883373985814),(246,1121502421899804825),(247,10847144907794660253702),(248,16644522104),(250,1040428282691272873),(251,963870386419859479),(253,9150449837458353037343),(254,1035927981128999046),(255,1026942225639678146),(257,716156463526002742),(259,886434588447054839993682411584),(261,8265006119717513207839),(263,869291496448516256),(266,1013428676367556761),(267,1139543212648169641),(271,10994736881380184383498),(277,15237654669660730417181),(278,1013406134097330321),(279,1053937981860438154),(280,1053944579064422538),(286,1053939631262097546),(287,864793393640513569),(288,1067478468093370536),(290,918831641232777354),(291,1085496716772851885),(292,9298240007368083259562),(293,130302598029450),(300,788223404620783751),(302,55012028466727876987764790),(311,1058448728715903022),(313,8296213649545309759541139105619982),(324,7121262966551994310710),(325,1085466478122246234),(326,56523997470041351245226038),(328,74962293182703810289180872),(331,80095025335184220712615965),(332,8892393599154747941024),(335,11437247068317056942099),(336,11289920815357093109778),(339,73148682898672905106899083),(340,5132063720829809794315479663788201),(341,1089971177462849682),(345,1008911880251736097),(347,102816485294234),(349,7084346957107501006992),(350,1139543212648267957),(351,1080969473349263407),(354,8486322025257252274310),(358,102266997989527),(360,1058448729051619487),(361,864776900026572833),(374,869296444452053046),(377,139104932995265),(379,1085492319867273425),(382,1116998273120780440),(383,11806208971939372072977),(408,864793394580627612),(417,9335169526511208628397),(418,31435871654542306642878486),(427,119311374639250),(429,8486322025807008301102),(436,1085491218744606873),(437,5132046387855612801634709605466281),(439,1008927826593251472),(442,1080963972637270070),(444,247615514129584100224161562642),(445,19647073926776208520060942),(449,15704768542),(450,11142342363015744405542),(451,1139543212648243401),(452,1085494515534741673),(454,4464634540573453647904),(455,8929237555954213339183),(458,846853145309220564801958363154),(459,247615514129579596624601300998),(460,12175328519691929477130),(461,13691871370),(462,6511237861498072579747894041649166),(465,1616854395612930118),(468,4787230532435364524705638055550990),(469,7564079388915934544008),(470,14832722075),(471,4169279430226541232145),(472,1013430875927584921),(473,76473487400253688637005938),(475,2398292919958622126094),(476,864778000343957537),(478,8486322025807343861928),(487,626470506330048875623198916802),(492,4340886313113640291566213705056288),(495,8412728724089973784721),(496,1089933786348920879),(497,139104462790720),(499,8892357580805304238225),(503,29319845722928921377816598),(506,12618608837559453409302),(508,12470512453668838203410),(509,58035339139943329654644769),(510,1540287703315832914),(516,132506721845329),(517,1819518576525467666),(521,55616823422433217888854151),(522,12322934004627232448586),(523,842269899086766219),(524,58035339135439730027274273),(525,10551929453568162258970),(533,132506990280785),(540,123314123386405014953541657),(542,72846082662024456953004192),(543,9150427321111833264248),(545,307044495029234019142147137554),(546,869282149592932502),(548,76473487400253688770855081),(565,138553498763357),(566,123315045737123898500644930),(570,1504246260704862239),(572,68917073725751215135105169),(574,75264044999732556069077149),(576,9335079443521531822237),(577,139104060383445),(578,2434166482744992868098160277864488),(579,1135030814645682332),(585,1085463728873414795),(586,73148314116863784158355487),(592,194621209395299),(594,626470808782878217314353102962),(595,1859799),(597,2040035),(599,307042076882487431396084695084),(600,206716307021912),(602,16175112400),(604,14362820694),(612,15235178663),(615,4103505916690493054526937070523963172245274690),(616,164713781428663573040849659881202540625954),(618,16241590296),(620,7084108220690336047131),(621,1008905284121591904),(622,183632468197446),(623,2515308503280075497729613917339700),(628,1139543759181987868),(629,13208413754460270772294),(635,1288055334031802390),(636,1288055334098952214),(640,1292580927314640918),(642,36574286156395326617550880),(643,9335169527061703041229),(645,1135039612953886896),(658,12618099930801560543254),(662,1008893188419747873),(666,3579082725450198679581),(667,9335142475222738075762),(670,8855274904080005603375),(671,837771247731761298),(684,1020120928945452853645913292880),(686,963870381855465495),(687,13872496542763753201720),(691,47153494062834282639663137),(692,702645114417979425),(703,1013412731167154326),(706,37783396393906147640672288),(707,1026919683100868776),(711,14351864145614343323654),(712,4464580488031405129753),(713,14647012050793696149510),(714,14315123789751604543522),(715,2312442300355490579888528234397714),(716,14942159955973048975366),(717,15089733908562725388294),(718,15089887040847405711394),(719,1508763056686546982),(720,97020761645105967415173167),(721,3514655),(722,3547439),(724,3285257),(725,3350793),(726,3481873),(728,3449113),(729,3547417),(730,129205167022126),(731,3416349),(732,96718234826095207838384153),(735,9150593972441799458873),(736,3547423),(737,107295856132375647535620130),(738,3186987),(739,9298028306845622304814),(740,788217906391629963),(742,5132063721132041249219137427275970),(743,3219821),(746,2398292928205697630240),(748,3481903),(750,34155991687194967395319822),(751,3186995),(753,8929066404873044705419),(754,8412557569709665534091),(755,3383607),(756,31131869222130632009891854),(759,3547447),(760,80273610948675),(766,3547457),(767,3318099),(768,2951812335760220307470),(769,86871082655759),(770,11437373169657520209951),(776,4464580488581832179744),(777,3514703),(779,711649014735487006),(781,16242229475),(782,1139544312227045589),(784,1589827299216908370),(786,1035908187906162790),(790,1859767),(791,13023869747030877724719),(793,26297162157915291007500302),(794,1080944184179867760),(796,74961702814824861019668632),(798,1008893188151312417),(801,810742502202146832),(802,76473561160204537420161218),(804,1116972981198831736),(808,1053922586415644778),(809,106114214731921),(811,133053122240658),(812,19647073926779507122053142),(813,3579078221848289452046),(814,4316799350066922192914),(816,123160135016604),(817,10551929453568162258958),(818,238048629948448),(820,87421443252359),(821,7896026202252887867535),(822,601709588411321238805166506118),(823,238048629882912),(824,55616491358518594042486920),(826,711654512695713825),(828,4169450593402942259232),(829,9335137998014409965762),(834,282270278373146871828672757766),(838,463043377573595008880301309966),(847,197366699720752),(848,1094477525197996179),(853,106115020226720),(864,86441553801710807428620317),(865,4169450606599229603872),(882,5132063720829625326867595944067266),(883,12987052816778589241376),(895,138554169868318),(900,544988887400325145),(901,1445717610041049105),(903,450658537199416747288189943862),(905,102264380407942),(907,864771402066083904),(908,123708816728209),(909,1053937981860438159),(913,80273610948698),(915,1008886590141939808),(917,1445722007819452472),(918,299615645461891771489036132384),(920,596758433233301074223644999712),(921,8892195431967533416464),(922,34154552733070276633559054),(923,1657386792527601681),(925,1135006073687965787),(927,11437373169657520111641),(930,72846193360509895997669536),(932,76473745596118426715701408),(933,16926990841650492131713038),(934,1540287703315832854),(935,4169401060404110950432),(936,6899901992032109551670),(938,6715331001493094449206),(940,16912924726),(941,4612122915974116933661),(960,9150593984536695742522),(964,837768498281513018),(966,1035926881885814886),(968,16241279009),(981,68915929865478614002499726),(989,9335079445721964413122),(993,1916995),(996,1080980472493310064),(1017,1982698),(1023,1089970077414260850),(1031,4665429632826924035383116312084502),(1034,1013397337601589383),(1039,720663362091032723),(1046,614092012926716688527108096178),(1047,16644915320),(1048,2064618),(1053,1058448728514699406),(1055,13429788191944845393964),(1057,1504264404458881094),(1058,1116992773347090489),(1060,3383655),(1061,2941249),(1062,3383583),(1063,2629919),(1065,26599578080268481892442137),(1066,1616818657659502606),(1067,9150621011627119288416),(1068,9150621011629736509529),(1069,69518842983037269615321177),(1070,648596970684858415),(1071,106394622792095407274688544),(1072,2941215),(1073,19647110820264355939139598),(1074,3449209),(1075,1058448728716075162),(1076,1589827299149742094),(1078,911200341774156197037389709401),(1079,7158129430352400441490),(1080,8264979067335235330075),(1081,3383599),(1082,873792346357121158),(1083,299615645461932312132019552281),(1084,13872496542763753201752),(1085,29319698112917294823981078),(1086,5387097863744825712655),(1087,188570606698528),(1088,9150670557278186635437),(1089,36573843430029008950460454),(1090,3481959),(1091,3023183),(1092,1058448728514674830),(1093,11142297321521979711530),(1094,11806425149669892284448),(1095,1080949679992873053),(1096,1292558934397468686),(1097,8670739917045080899614),(1098,1523819),(1099,129758144512204),(1100,106393368057717874364260432),(1101,8965991420966902775942),(1102,9150675058121249792105),(1103,968374535870169230),(1104,11437526296992653131814),(1105,34156139369264188121284678),(1106,36574175493949131160223792),(1107,8486367051903113371681),(1108,1116998272919207993),(1109,10551974489564368805902),(1110,87971601694743),(1111,1013416029701980302),(1112,1139543212648366288),(1113,1139543212648317130),(1115,68917073743775511530954897),(1116,869297544836096124),(1117,1013424278857834649),(1118,963850593868234838),(1119,1139543212648267893),(1120,76168193357941247314985006),(1121,3514721),(1122,2892097),(1124,3481935),(1125,1085473625417785504),(1126,76473450448213247899746464),(1128,255041945181136770822800809998),(1129,3449143),(1130,648580475258617937),(1131,2064570),(1132,1134987379708313724),(1133,1445681871819423758),(1134,4464634531777360625696),(1135,1400655221998616608),(1136,873796744135131270),(1137,1292563332980850710),(1138,16926990828142991851642902),(1139,9150620988537844391975),(1140,3449175),(1141,2810143),(1142,26599578080260235488083990),(1143,3383639),(1144,3088727),(1145,10588822942266880737311),(1147,819735405792378934),(1149,9150593984536427307062),(1150,2892119),(1153,1589797059895279630),(1154,14315123807345938333762),(1155,842261101920067731),(1156,194068164771872),(1157,842260551895662682),(1158,8670811988390934077609),(1159,842269348257251467),(1160,1062978718233223343),(1161,72846451628422881728651424),(1162,2398292928205429145614),(1163,3383631),(1164,12359863518272464486432),(1165,68010231755555856700014646),(1166,1917114),(1167,557137098126423107632393748544),(1168,2744607),(1169,1094503917571096746),(1170,34155991687204313848217632),(1171,14508844000472858901004302),(1172,9150670557827942449320),(1173,8486340030308973068315),(1174,34155991790799199368519694),(1175,3481969),(1176,871585959133831136440144814112),(1177,557137701925101506208675774598),(1178,7084382987553988771984),(1179,1035927975893524519),(1180,7651246166),(1183,138551350747200),(1185,6899798441129872670736),(1186,13872496542762679066649),(1187,3914968098695956487066825440510088),(1188,9150639008432972570679),(1189,8053997654),(1190,136355750281302),(1191,7651115062),(1193,2398292928205697581070),(1195,12322888965331752443921),(1196,13872496542762075086873),(1197,13208332681418425950255),(1199,1013416029702013078),(1200,129207784136843),(1202,8892393616199057277072),(1203,129207784038539),(1204,96718529974000387191210001),(1205,1139543212648317098),(1206,34155991687204313848086545),(1207,1058448728581857422),(1208,299615645646426766220542205984),(1209,1139544862318485724),(1210,7084261359569871495198),(1213,1062978719844114637),(1214,1445686270402904086),(1215,2398328961401299927062),(1216,11745468558),(1217,96218677321870),(1218,76472970819351583290286225),(1219,100957481266341228285886534),(1220,8486213926217247629345),(1221,3579082729848245256224),(1222,34155991790799201516257294),(1223,3449191),(1224,74962293209726508034818248),(1225,8412728726839155589314),(1226,9187505493132019597506),(1227,13872496542762007986201),(1228,8892357587952331268290),(1229,702645114417717281),(1230,9150598488137598763160),(1231,1094477526070542490),(1232,123709823721632),(1234,1013397337668722827),(1235,864777996384026657),(1236,12987016787981636993041),(1237,138554170064950),(1238,123615100291544634567647238),(1239,58639506906351264882311302),(1240,1013412731167121555),(1241,26296534905579585849786399),(1242,16107651184),(1244,1013430876196315281),(1245,1103515515208163498),(1246,8412728729037172129949),(1248,29319698144468883111936022),(1249,8412728726838417309849),(1250,9150593953745940783137),(1251,1657386792527863856),(1252,1585329197751697440),(1255,819754099772031030),(1256,129205704016046),(1257,194069171617862),(1258,3579064711052293357600),(1259,101250895091998261088796686),(1260,26296202859679909463449626),(1262,1917157),(1263,1657386792527921249),(1264,13577348635934797389921),(1265,26599578080272879938953242),(1266,1085463728873414798),(1267,1585333595798052896),(1269,1013412731167154318),(1270,129207784259722),(1271,1134986279256858705),(1272,36574175471422335722389542),(1273,8597218666330316988586),(1274,127243907148985244444270679),(1276,3514711),(1277,869295894964723857),(1278,131951059804241),(1279,10551947455322220896270),(1280,7158124910807975280774),(1281,1445686270402904102),(1282,96768768458791),(1283,8486511180284925698087),(1284,716156463526002778),(1285,16913006656),(1286,16913268832),(1287,1504258906229702670),(1288,1657386792259026961),(1289,16913399920),(1290,1008885488952279121),(1291,12617969311018801094687),(1292,16913317990),(1293,14027415690),(1294,1058448727910498350),(1295,138550679658550),(1296,138553499009120),(1297,12987070831177165439005),(1299,16912728094),(1300,34155991790804699544371238),(1301,864777994169081871),(1302,1094476967924981783),(1303,8412584591307564245127),(1304,564559297937638673671957897362),(1305,1597626),(1306,788217906391597191),(1307,788217906391621767),(1308,8412526042313250930856),(1309,711653962940539014),(1310,1035914781552861214),(1311,810742502202261534),(1312,7084337941660231131200),(1313,842260551761551502),(1314,7084391984856363483200),(1315,1035945574924869696),(1316,1058471269039947914),(1317,101716571013289),(1318,480374841093338395980164317318),(1319,138548934877277),(1320,8264857502583775559738),(1321,1013397337601654926),(1322,16175112368),(1323,1585329197751664672),(1324,36574175471427282584936465),(1325,1139543212648366256),(1326,1504261105521393678),(1327,58034896418080613427060769),(1328,788217356300238983),(1329,31133418919791602235080726),(1330,819734300642893839),(1331,6899802946929194852494),(1332,1058470169796796554),(1333,100953607693287276587704334),(1336,623994626140594960057253593254),(1337,16241639454),(1338,1013430876934234265),(1339,12483543070),(1340,31133049948863736691679246),(1341,9150422813659485626426),(1342,9150404799260976144438),(1343,1117015867252736089),(1344,1914087023150120998),(1345,13208337187767973240879),(1346,36573843430029010091311142),(1347,131955691233424),(1348,1914086472320417806),(1349,127004197142558),(1350,1135033558256771143),(1351,262470491963684848499740205066),(1352,7084252339176946802713),(1354,9298276032309361516649),(1355,13208413754460270682150),(1356,8855279415932480438384),(1357,129758144512209),(1358,8412584591307564245134),(1359,1116991675178483832),(1360,1058442681200779430),(1361,124806650757288),(1362,1089950282312196177),(1363,9150548930945954291766),(1364,513440046414766103),(1365,34155733468816078933450784),(1368,1612345298024849446),(1369,1013416031379914905),(1370,1013416030842986649),(1371,1022418831984132266),(1373,128654941454504),(1374,614090803336724207551904940176),(1375,1504242962169978911),(1376,12322888959833321889823),(1377,11437373169657520111647),(1378,1008893184392421391),(1380,1441214007527989280),(1381,1771099121151472033814),(1382,15033172027),(1383,279794095952431733781381193750),(1384,1085463728873529489),(1385,1085463728806281351),(1390,123617129618052973334986786),(1393,788217906391629969),(1396,9150548933144977547322),(1398,86447125038232174110588975),(1400,1657386792259166225),(1401,1292595221972615200),(1404,9335137998015349260457),(1406,36574175471427282584993817),(1407,9335137998015013716113),(1408,1139543212648169648),(1409,1085491220019667089),(1411,15705071707),(1412,14508844018487257410486286),(1417,75264044999739153810210976),(1418,76472970819354333076275345),(1419,138555110015096),(1421,1441218405574565920),(1422,16913465464),(1423,1982589),(1424,2064626),(1425,1135043453593067613),(1426,128655746375744),(1428,106394622792077815088644128),(1429,19647110820272602343530518),(1430,14206428078128464511811598),(1432,7158129427602614665262),(1433,13208332681419566800943),(1434,12987052816778924843040),(1435,138554170409056),(1436,9664700432),(1437,3210026233041166532633),(1438,279800745413397015364444094489),(1439,819741997224288271),(1440,16912678936),(1441,71032730749526717695910054),(1442,68915671611059932532818076),(1443,15705047104),(1444,136126905203972540194504757103782497804303),(1445,289712426013869455805281026054),(1446,15705309280),(1447,1134987379708313691),(1448,31133086873877080428503066),(1449,8670987616130876784779),(1450,1089950282311655439),(1451,16241918016),(1452,292759817121169425),(1453,9150404794861318774800),(1454,96723215973965195295186976),(1455,1139543212648317132),(1456,1080969470195408960),(1457,1058448728111824942),(1460,130881457393760040955142158),(1461,16108044400),(1462,123314123386407213708361757),(1463,15704752156),(1465,16912613392),(1466,1134986275297042479),(1467,15704653840),(1468,12483428368),(1469,31435871654537908059422734),(1470,15033909344),(1471,36573585126071831024295968),(1472,12886425664),(1473,13023865240132715405329),(1474,138550948528144),(1478,138554572750960),(1479,6863008500583537827867),(1480,16913031354),(1481,16643981371),(1482,702640713217089569),(1484,113643491624268673533354039),(1485,15704965174),(1487,810742502202245148),(1488,702645110793838625),(1489,138553498271835),(1490,1396214294466838550),(1491,711654509071835169),(1492,864776896872423488),(1493,9298023790048297885727),(1494,1049464069583937707),(1495,6862891410292029530143),(1496,139103456207016),(1497,837756396002205711),(1498,15705358438),(1499,128657894359136),(1500,9298167937122211668057),(1502,1982650),(1503,864778000075071521),(1504,12483493912),(1505,12483739702),(1506,98967590600794),(1507,711654513232846881),(1508,1080990361923018823),(1509,102266662387880),(1511,9298122867041077305433),(1512,131947905630289),(1513,79170877382671),(1514,11142914363602015477798),(1516,1008911880251195425),(1517,1090003058870198353),(1518,138555109621880),(1519,869290946692645017),(1520,138550948593688),(1522,41875712291087372997746009915898724369),(1523,10469466140),(1524,1116998823010697336),(1525,72846193360509894789431449),(1526,157784281120800),(1527,1982657),(1528,133052987965608),(1529,1581239),(1530,106114751733806),(1531,8264843959342521901081),(1532,1134993977180651535),(1533,15436562534),(1534,9150666047630171045977),(1535,16926990787607296603275286),(1536,299615645461891771488432029721),(1537,1139543212648112304),(1538,648567828726947869),(1539,7084387477404552478753),(1540,864776896872398881),(1541,842260551761551505),(1542,788217356233130129),(1543,1441214007528063023),(1544,1499200),(1545,1945617168410738705),(1546,8486322008206566809616),(1547,1917111),(1548,1445681871819423761),(1549,58639802126322834567553158),(1550,10551785333982039891993),(1551,8486213898726973644817),(1552,8855473083357954695207),(1553,72544035498842526474166311),(1554,128658296324187),(1555,299601136580984302433082679310),(1557,2292130182306663800595177550299156),(1558,8633941003392942563361),(1559,72542633375177580191539238),(1560,31131906138136776894832665),(1561,1540287703248683030),(1562,8264961087019841667105),(1563,15704719384),(1564,36572035396880715940618265),(1566,1288047087694561297),(1567,10551749296938616537105),(1568,1585320401255899168),(1570,8928872712701510950961),(1573,1058456975657263213),(1574,1508741612518481937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575935,get4 s2575935 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575935 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac405484050885 0x36416381010846 0xf3c41984cd1272 0x2c7c2b185610996) (w 0x2ef418087f31642 0x125a1aec7cd1032 0x227428883c70b16 0x3e4277883309ea)) (q (w 0x10d40a5854f094e 0x89c3c8855706ba 0x1dd459087f3177a 0xb240f08b428297) (w 0x252c25580d909e6 0x16c4497814b1072 0x17e42f388ef10ca 0xb7419e85f30bee))) (q (q (w 0xd9c1b287910eea 0x52e3f98bbd044e 0x243444e82631149 0xba429b883309ea) (w 0xc7c07c84ef086a 0x151c316894f1072 0x89c0a582c10aa2 0x3e659087f3177a)) (q (w 0xf020a5cb590d29 0x2a9434a8b55189a 0x13bc31685e286bb 0xe6c029835d0eae) (w 0x1fcc5de84f10722 0x2d5c1aec58b00a7 0x20cc23f86dd06ca 0x312a088cb210222)))) (q (q (q (w 0xe3a1b3c5150722 0x8741ae438f8192 0x125438181a70296 0x2d5c06483e1093a) (w 0x1fcc1d9883317de 0x11ec36e87910fee 0x20643e68b210f76 0x1dd42a3883886bb)) (q (w 0x10d460043cb85d2 0x125c23f835c879f 0xd765ab8b21071e 0x17f444685b90795) (w 0x14c27a85150caa 0xf843c8814b043a 0x44410e814a80a7 0x1b741ef80530d72))) (q (q (w 0x11fc23d84770f76 0x1e4459087cd1032 0xf1c4198b5707c2 0x68c576414b86ba) (w 0x195424c83b10b82 0x140c28a89c306e2 0x2a1c5aa83a909ea 0x20643f981b10d2a)) (q (w 0xf843c88b210f9a 0x13a21b8c3c71066 0x2ef41b283e500a6 0xea2029c3c71642) (w 0x1a545aa83ed0a06 0xf1c41987f31642 0x19bc30a80248753 0x1c0a012c79100ee))))) (q (q (q (q (w 0xf7c01280cd130a 0xdc426a80530752 0x2c843e68819163e 0xf1c41983e10f22) (w 0x965ab835d0296 0x1a545aa839d067d 0x13f41f083c707d2 0x125a029cb210fe6)) (q (w 0x94029838f0766 0x1e4459087f316ae 0x965908bbd062e 0x16427989670735) (w 0x89c4b781f50c36 0x222411585f280a7 0x14c131820d067e 0x2d5c3c887f714e6))) (q (q (w 0x1fcc0128757062e 0xc7c3ff83210dba 0x3365de8b210636 0x129c14e8b3b0fc9) (w 0x29244f68867051a 0x20c042815d03aa 0x3340d1898309aa 0x206418d831f0ffe)) (q (w 0x89c3c887f70f9a 0x943ab831716ae 0x3365de8b210fe6 0x75409a89af10cd) (w 0xf2a0a5c083010a 0x34c55441d585ba 0x17c0a58a7302ae 0x1e443e687f3177a)))) (q (q (q (w 0x20ec3c881d517da 0x17320a5cbbd0fe6 0x1f3440c844b08a2 0x8ae18d8bf083ab) (w 0x12640ea84d50296 0xc5c5ab831f1342 0x2c843f980250eae 0x3220a5c0cd177a)) (q (w 0x2ef418b8b5703fe 0x1f34590814b0f76 0x311408840c99032 0x3e424e86b907ca) (w 0x1eec25288330192 0xc5c5ab80cd0296 0x2ef40128757044e 0x2c843e688190fe6))) (q (q (w 0x84452d8bda804b 0xc7c36e8b450cb6 0x2064590825b0642 0x89c01288070fee) (w 0x3260a68bbd0fe6 0x1a541ed865b09d1 0x1ffc140827f1066 0x9440387f71642)) (q (w 0x2c84064831f177a 0x2ef4590831b177a 0xb7c46f88a08193 0x2c8207cc29d019b) (w 0x1eaa088cbbd0636 0x17c41d8111063e 0x1f3440c8b210192 0x1d3a064cbbd0fe6)))))) (q (q (q (q (q (w 0x1b74419826308d2 0x186c190838903ea 0x20c34a8a69032a 0x1fdc590883b0102) (w 0x1fcc1138025100e 0xc7c5f8414b977a 0x75618d8b21177a 0x2ef406487030296)) (q (w 0x11a429a40c99642 0x85c1e383210dba 0x2c845de831f0ffe 0x9440387f70fe6) (w 0x52e06480d707c2 0x32406b83e11211 0x941e988068193 0x123c088814b1066))) (q (q (w 0x1b74234818d0192 0x1fdc5908bbd0642 0x2ef41f18025100e 0x9ec11540259642) (w 0x3265de8b210502 0x624088c3210da1 0x19a44858ae28297 0x8ae0d887ea83ff)) (q (w 0x52c34481ff134e 0x1edc3f78b21066e 0x5b45de80250aea 0x7fe5de8b2107c6) (w 0x1ec0fa861b14d1 0xa3641d822704fe 0xc6c18f805317e1 0xd765de87f31642)))) (q (q (q (w 0x24bc1eb83670781 0xd9e2f985f9122e 0x98c064833f0fea 0x17c146868906ba) (w 0xc6c18f8bf11076 0x15d40ff831716ae 0x2ef459087f3004a 0x2c840ea8bbc8193)) (q (w 0x1a2413a87f483ab 0x8445ab828d14b6 0x98c12d831703aa 0x89c01285751642) (w 0x1fca0ffcbbd0fe6 0xd9a029cbbd00a6 0x1a2441d805f03fe 0x1fd45de87f3051a))) (q (q (w 0x942ba80530502 0xa34344818f067e 0x2ef43f980250aea 0x7540ff80c909aa) (w 0x14e5908bbd07c6 0x1d2a064c54f0fe1 0x14c04541ff82f2 0xa360b681648423)) (q (w 0x226217ec54305f9 0x153c60587eb11aa 0xbec4d887f902ca 0x7a446187f105fa) (w 0xa341a087350bf6 0x9ac3b3805f177a 0x84406b8bef16ae 0x84c10c8a5b0fea))))) (q (q (q (q (w 0x2c8402980c103aa 0x2f401285750fe6 0xad41558007001a 0x1334492421185aa) (w 0xaae52d87f48427 0x2b22108c2cf0421 0x1fc43fa84f50b42 0x15444b584ef0ff2)) (q (w 0xc845d3862d0a8e 0x942ba87f31642 0x2fbc5ab805301ae 0xf3c3fa42b5977a) (w 0x25ac3fc87d70fe2 0x18b42a385530aa2 0x2ef418482b4859f 0xcfc38587f4856b))) (q (q (w 0x52c13484f509fa 0x1e4027868909e2 0x1fcc5908bbd0e46 0x14c06b80250aea) (w 0x29220a5cbef16ae 0xc2415a814b000a 0x1fbc3f98bbd0546 0x195c0a5c0250aea)) (q (w 0x1324262821a8547 0x27b404b809b0c36 0x2f40b281d5149a 0xa8c003800d0182) (w 0x84402987b70fe6 0x22a04bc0250aea 0x25c0298007001a 0x7fa045c14b0cae)))) (q (q (q (w 0xc24045409785ba 0xc8405f408b977a 0x15d45908bbd0137 0x1a320a5cbef004a) (w 0x17cc4268155022a 0x2ef4135814b1592 0x2d5c02f805301ae 0x7fe539808b17de)) (q (w 0x2be2108c04f1435 0x87430d895304c6 0x85c10884f109da 0x17c02980d703aa) (w 0x1fcc27e8bef16ae 0x7fc3fa82119642 0x52e0a580250aea 0xa3434482690d19))) (q (q (w 0x7fe06b81351816 0xb5410dc41303a9 0x2d5c50481ff0e46 0x15d4029805f17de) (w 0x1fcc0458145004a 0x2ef40a5812f02ba 0xdfc14b801c8547 0xf0c048848f0922)) (q (w 0x245c2d688c304a6 0x17cc2fc85fb10e6 0xa8c1a0401d87aa 0x1ed43f687eb003a) (w 0x1a3409786d101fa 0x1c8c03e868904d2 0x1fcc0a28a0903fe 0x22c02f805301ae))))))) (q (q (q (q (q (q (w 0x2ef40a58bef16ae 0x86a00ec0250aea 0x173210dcbbd025e 0x43417d844b089e) (w 0x7410d82b903aa 0x1fbc590868d02ba 0x1a2413480270f6e 0x28240ff872300fa)) (q (w 0x1fcc045814500be 0x942ba814b177a 0x2fbc5ab805301ae 0x62409786d0803b) (w 0x1f4344801d051a 0x15d450481ff0e46 0x2d5c02f8053004a 0x52c045814517de))) (q (q (w 0x44200ecbbd0fe6 0x50428a41ff830a 0x245c49783d70782 0x17cc2fc8943061a) (w 0x1fd41358ac90d1a 0x7426a81ff0422 0x2fbc5ab808b0296 0x1fcc5908bbd00be)) (q (w 0x14c06b80250aea 0xe8411a8a8e803b 0x22e1e0808f008e 0xf5c047c2170fe9) (w 0x15c271808b078e 0x17e448b85b70b5a 0xcfc4a985f30bea 0x1fb43f9830104d2)))) (q (q (q (w 0x14c06b87210f6a 0x75410083210da2 0x7fc4858019022a 0x15d418b8b5709aa) (w 0x15e5de8b21004a 0x13d427e85150fe9 0x2c841e0839109e2 0x22e01285750fe6)) (q (w 0x27c24d83bb0489 0xf4c3f581a7014a 0x22c1e382170fea 0x17cc2fc8917125e) (w 0xc8400e87f3067e 0x2d5c26a81ff061a 0x1a2401b8b21062e 0x15d448581d500ae))) (q (q (w 0x25aa02bcbbd004a 0x98c13587f50892 0x85c50d84f08283 0x1fcc590814b89fa) (w 0xdcc0ad80308423 0xe6c1df80370756 0x13d4278839117a6 0x245c02b801d0a2a)) (q (w 0x1fd42fc892f0be6 0x35c0a0833f0422 0x13540ff87f300a6 0xc34590831716ae) (w 0x15d448581d503f2 0x912018cbbd004a 0x153c052809f133a 0xdc3f581a70e92))))) (q (q (q (q (w 0x1fbc1e38bd307a6 0x35c01285750f6e 0x2c84190801d00a6 0x242c01881d5177a) (w 0x50410887f500ae 0x2d5c3f9805301ae 0x7541868b21062e 0xc60128575177a)) (q (w 0x13ca01bc4ef0fe5 0x186c01b85030736 0x1fcc5de830d0062 0xf6c04740319642) (w 0x16ac0494037878e 0xe042578b6d0476 0x52c3fa85150a2e 0xdc248848f0806))) (q (q (w 0x17ec49785ad1186 0x5b4344833f0bf2 0x294c0b487eb0cd2 0x50401880fd1412) (w 0x2c7c485830d0032 0x1ed43f687f309c6 0x1b4400e805301ae 0x2d5c01285750642)) (q (w 0x8045908bbd062e 0x28240b5403183aa 0x15e2a187f8806f 0x7a429387f1132e) (w 0x1f5c3b38b3b05ba 0x1edc0b580f301e2 0x219410e85d50aea 0x23e135833f0bee)))) (q (q (q (w 0x186c344828b15f1 0x942ba8a9b16b2 0x2d5c18d805301ae 0x85c27e8bbd062e) (w 0x1fd459087f303aa 0xdc26a81ff011e 0x514018830f043a 0x35c01285750fe6)) (q (w 0xc5c5ab801d00a6 0x1fe2018cb21177a 0x1f5c1fa84350a8e 0x265a047c0250aea) (w 0x1fe417484350a4a 0x227c3eb808f0a86 0x5ac06880bd0cae 0x17cc477830b003a))) (q (q (w 0x7fc19f85f710ca 0xc4184814109aa 0x15d402980d703aa 0xc5c5ab87f3004a) (w 0xa9a047cb21177a 0xdc521816b01d6 0x1fcc018830b011e 0x2ef400e80250aea)) (q (w 0xbbc1758bc4803b 0xde26683448063 0x2fc4d3847f0fd5 0x135403b837a811f) (w 0x15740f480c88127 0x35c03b84f9122a 0x21343b38a7300a6 0xc845d3833f0be6)))))) (q (q (q (q (q (w 0x942ba8bbd1642 0x2fbc5ab8263003a 0x1dc42a8b32814b 0x1574165852903d2) (w 0x1fd413585450fae 0x7453987f314b6 0x7a40528bef16ae 0x15d43b3805301ae)) (q (w 0x55a05ecb21004a 0x16942e082530672 0xb2429484bf0c82 0x1572064c1e90596) (w 0x1dc06480eb8a8a 0x7453980bd0996 0x14c06b8bef16ae 0x2f601285750ece))) (q (q (w 0x15d400e80eb14e5 0x269c27c40c9804a 0x35c01285750fd6 0x2fbc00e8a7300a6) (w 0x32405e85ed0b46 0x3c60be8c3e81d7 0x1edc3f781b101d5 0x32407886891642)) (q (w 0x2d5c05e85ed0b46 0x35c00e8a7317de 0x3ae012857500a6 0x3ac26a817909f1) (w 0x2f42f685a30192 0x2fbc5ab801d14e6 0x35a05ec05301ae 0x74539805309f2)))) (q (q (q (w 0xb242f685a30136 0x7a400e8b21177a 0x2d5c16f805301ae 0x942ba876717de) (w 0x269c11586888137 0x3263db87ef02fa 0x9a403288db0679 0x1fbc0d8868901d7)) (q (w 0x133415540f18f6e 0xe945a440f38996 0x1cd4492843b086e 0x1fd4135872d12e2) (w 0x1fb407887eb15fe 0x3ac34487210f6a 0x32407981e905be 0x1fe404d80d309aa))) (q (q (w 0x2c8425d861b017a 0x29cc02980d70fe6 0x1d9c5f78b57003a 0x26e05280250aea) (w 0x1c448280c700d5 0x1b445b6827308e6 0x17cc1908381109a 0x1ed43f6888d124a)) (q (w 0x1ae201826b0e42 0x2ef403582df00ad 0x29cc02980d71642 0x2fbc00e89a716ae) (w 0x2b2202bc0250aea 0x15c24786310bfa 0x14c06b8b570fe2 0x15d45f7801d134e))))) (q (q (q (q (w 0x269c1e980ab004a 0x2fbc5ab826b003a 0x1d9c04d805301ae 0xf6202bc0250aea) (w 0x1954045821d0a9e 0x1a24032866f0c2a 0x1edc3f78b210362 0x2d5c135801d14e6)) (q (w 0x1fc402980d717de 0x15d402b87eb0136 0x745398093004a 0x2fbc5ab826b0ece) (w 0x942ba805301ae 0x1a240d884d480d7 0x1ac03b83d706f6 0x29cc3db87ef1642))) (q (q (w 0x2fbc5ab826b003a 0x1fac3b3805301ae 0x1ae012857500ae 0x23c26a81b70d11) (w 0x1fbc590817902fa 0x2d5c00e8a730f6e 0x15d402b87eb17de 0x1dc06b4057804a)) (q (w 0x22e00e8a7300a6 0x75202bc05700d5 0x1fc402b87f515f2 0x15d43f98b210136) (w 0x1a2202bc0a5004a 0x151c02b406b8362 0x19bc32a8516811f 0x26e13583d30127)))) (q (q (q (w 0x15a052c62d00ad 0x141c5af40ab8aa2 0x754184813e817b 0x2ec0778bbd00ae) (w 0xc7c01887f90fd6 0x942ba8057011e 0x2ef459080a512d6 0x29405e80ab0fe6)) (q (w 0xc604787f31642 0x13340be866f1825 0x15440d887f10d12 0x7453987b70fde) (w 0x15c590808f0ff2 0x15d401887f504d6 0x35c5f78b57004a 0x133404d40a580a6))) (q (q (w 0x1fac4d385510fe2 0x23c3fc801d014a 0x15d401887f500ae 0x35c5f78b57004a) (w 0x98c079403180a6 0x2c2417484350ac6 0x154410e87f90fe2 0x16ec43282cf0a8e)) (q (w 0x15d43f98b2102ae 0x15c02980d7004a 0x29cc01884d502f2 0x14e5f78b57003a) (w 0x14a02bc55300ad 0x22c02b87d701aa 0x942ba803109aa 0x198a00ec01d14e6)))))))) (q (q (q (q (q (q (q (w 0x161a012c0e10a02 0x5ec429403184f6 0x5ec359405386ee 0x82a02bc6fd1002) (w 0x2efc35886f702f2 0x1c640d98b128117 0x248455f408f937a 0x2854402409b89f2)) (q (w 0x89c27740a593fa 0x2ee0d083488157 0x2f63c585711051 0xd22064c3d70785) (w 0x109206ac1bb0506 0x3be21880eb81b2 0x2232078c42f10f1 0xa1c29040f39406))) (q (q (w 0x1e7405f80a0827f 0x12dc12041418dea 0x56e03386968297 0x1b2437681710d01) (w 0x30b460441b78cea 0x1a420eac91d0642 0x24720fcc6b50362 0x6240fc41ff8642)) (q (w 0x1e9c0ff86d9030a 0x7545a688110f8a 0x6240358c3683f3 0x1fbc3db86d1030a) (w 0x7e42bc83210f3a 0xc5c48e81d5169a 0x19120fcc831123a 0x12d44c841ff86da)))) (q (q (q (w 0x8461b282908417 0xaa20edc1db06d5 0x77c3d5421b86da 0x7fe1b081fe83bf) (w 0x86a108c36d0421 0x20c2f2421b86c2 0x108c05a85608457 0xbd41788008816b)) (q (w 0x8ee299882c846b 0x18142b080231695 0x2982011c03f1586 0x29c221424181d2) (w 0x40416382b1080a 0x10d406c82e512b2 0x197c31185ef0b66 0x1524410424591de))) (q (q (w 0x15243f842738fe6 0x10941bb82730af2 0x15044178435048a 0x20c42c081f90a46) (w 0x2e6c06c87f30602 0x15e43284273982e 0x9ce1398c36851b 0x132c1e3852113f9)) (q (w 0x21944618b991132 0xb7c19e85f70bf6 0x68c5a38257169a 0x7e40b2844502d6) (w 0x20bc60b8b9b083a 0x9cc60687f30a82 0x4d4146890a84af 0x95e18682568523))))) (q (q (q (q (w 0x39450480e90519 0x896139822504ae 0xc6c04289831575 0xc3c09b8291063e) (w 0x10245b542579062 0x2e6452b84910996 0x17dc2fd88651186 0xa5e16f842f067a)) (q (w 0x2d32112c22504ad 0x344998257852e 0x8bc38d8b47000a 0x20bc18f830d062e) (w 0x20c40fc87f30a82 0x89460b8b9b083a 0x2f4c0f48c24845f 0x2d1c2a4868d0baa))) (q (q (w 0x1340b38317033e 0x1fcc131823d00a2 0x305c5cd883103f2 0x874139822501ae) (w 0x8f618d883080a3 0x95a028c051045d 0x8ec46e422f94a6 0x43411dc42906ae)) (q (w 0x5740138297169a 0x150441782df045e 0x2e6c20e81f90fe6 0x2d1c09a823d182e) (w 0x3a40058831062e 0x14418781370522 0x8ec3f9410d84e6 0x20b2117c82f03f2)))) (q (q (q (w 0x43c06780b9081a 0xa5416f8039045e 0x1504086882f126a 0xc7c00580e90cd2) (w 0x4dc09a8291168e 0x8f4028830f062e 0xc841398b9b044a 0x10744188c170fe6)) (q (w 0x14643f84228073 0x164201cc0391239 0xc5c48e40b9899a 0x2c1c3db40cf9062) (w 0xc7c18d8aa2821b 0x20bc2a087f2821f 0x8be4ba86e8844b 0x7ba11dc0e11865))) (q (q (w 0x2b0c21385cb06ee 0x179c4778599039a 0x17cc0e080b10d0a 0xfc039833d12fe) (w 0xc0427c86630836 0xc8436c41cd81c2 0x7be2bc891d1062 0x7e40f78bed0d81)) (q (w 0x8940678b4705be 0x305c5cd80390706 0x4f4070814083df 0x30f4035414185be) (w 0x2d3419e85f3109a 0x2d44cb842f0d5e 0x1edc3f780e10cba 0xb7c33286670c46)))))) (q (q (q (q (q (w 0x38416f897f0602 0x58418d8b4480d7 0x9c4133868901ae 0x247441881f90402) (w 0x8940678b4705be 0x2e6c01c838301c2 0x2d60f787ef182e 0x1a1442680730cc5)) (q (w 0x73c19e897f0be6 0xe5208cc11901c2 0x186401181cd083e 0x17cc063884d0bce) (w 0x384431834100e6 0xb7c33286670c46 0x1aa011c1170602 0x45c08c8023016a))) (q (q (w 0x1fcc291813d0282 0x2474180883103f2 0x2d1c60b8b9b05be 0xe41c18225019e) (w 0x4440f787b50e42 0x8e0f7891d1062 0x305c011854b0035 0x28f40a440398fe6)) (q (w 0x1bcc38287010dfa 0xca418988d680d7 0x31e2a6801c816b 0x1e3a088c58111ad) (w 0x150400e41178afa 0xddc2cf8a0e8233 0x26e1bb809a8283 0x1ac20b0cc070f09)))) (q (q (q (w 0x20ea0e6cbc717ee 0x146a0f7ca6912ce 0x13fc54d851f175a 0x34c3b3405980b2) (w 0x34c3bc41f98d5e 0x7e60fc856f0d7a 0x21a100c2230779 0x1a12111c007001a)) (q (w 0x27143d64225855a 0x8be117870484af 0x20d20cdc19b0eb9 0x9c63b987a905be) (w 0x21da139c05916bd 0x2bf43d4429785d2 0x1e7c3d287ad0d4e 0xa9e1728a588547))) (q (q (w 0x1c02109c2df0425 0x287c49b42a980ee 0xc2155ca1903d2 0x152c00e40318502) (w 0xae6068897e856b 0xb3e0f48c25126d 0x2e6a0eac1d51061 0x7401c82a5059e)) (q (w 0xc8c29642a5923a 0x13b40a584f2859f 0x1dbc07086fc8297 0x1dbc06c86b285d7) (w 0x1a2a177c3fd0846 0xb4c369879f0312 0x20742b8878685a7 0x122c47e842085e3))))) (q (q (q (q (w 0xbf61e9878e85f7 0x582185c9f90e99 0x2e045e08193159a 0xc3653c882282c3) (w 0x108c210837705d5 0xce63108a5685d7 0x11b20f8c11903e1 0xd5e2468491079a)) (q (w 0x9e613c827f147d 0xd7618b83210771 0x57c3384361944e 0x292c0e2801d0d42) (w 0x5b4126896f1126 0xec53b830104f2 0x76453b83610706 0x11f41f2808e82bf))) (q (q (w 0x28fc18f8a26811f 0x71418d8a26838b 0x13344c6415f82be 0x19f453c868e838b) (w 0x1a41368a7884f3 0xd9615280cc86c3 0x1e0c08e811f0d8d 0xa7401c411b8236)) (q (w 0x47e291801c823b 0x76e27e861d03b5 0x1f221b3cb8f0ecd 0x13d41e383b50a22) (w 0xf1422d802486d7 0x1c1421a869c86e3 0xdee2b7883c86e7 0x1aec34b81b11011)))) (q (q (q (w 0x1f440c28189031a 0xd54279437f9036 0xe3e113838986b2 0x1a9a14fc0dd053d) (w 0xe7634d86b1031a 0x16f21d0c1850da5 0x30f41ea80671512 0x28dc0728874874b)) (q (w 0xea66068ae315a2 0xafc24f896b0f5d 0x94c599856f043a 0x183c2d2898f04aa) (w 0xa521d5c1e90c2a 0x91c49f8b01042e 0xf0c1c887a9078e 0x9341d583c50192))) (q (q (w 0x1a045a38377011a 0x91c2a6875e848f 0x1e7406b854b0f36 0x1e9402f808500fa) (w 0x15bc26c42478a92 0x1714000821e8757 0x81411985950b2e 0xb2c1648253055a)) (q (w 0x16ec2de88d30bb2 0x148c02f83ab02b2 0x15f438a87a109c6 0x1e6c12386ed01c2) (w 0x1e942a6875f03d2 0xab409642058a92 0x234c2d182c902b2 0x9542f485d70bb6))))))) (q (q (q (q (q (q (w 0x1d7c070820503d2 0x148c02f857d0a9a 0x91c37680190f2e 0x15243d2879b0f3a) (w 0x117c319412d81ae 0xf141e88397040b 0x1d7c07089d7141e 0x1fc3408a470a9a)) (q (w 0x1e8402f879b025a 0x15243d280190e2a 0x152c3ce82470dda 0x4b644d88668033) (w 0x91e27e897b16bd 0x1f7c41386e71001 0x1aec0bc8704872f 0x10d4395888c8757))) (q (q (w 0x5cc36a43b185d2 0x2eaa1d9c7a30df6 0xacc36681b10ade 0xcdc33a83b90766) (w 0xed619b80bf0d7e 0x1e22124c24909dd 0x83c0fe43bb864e 0xa0c04081a504be)) (q (w 0x2a72107c00717e6 0x284212fc96f0622 0x133449643cb910e 0xc4c10c8a38879b) (w 0x86652a83490d56 0x1da435885911011 0x102c2ff83f8879f 0x926113824887a3)))) (q (q (q (w 0x3fa1ecc42f1445 0x265207fc26d1206 0x8521f0c4991372 0x10f424d421588a2) (w 0xddc217842487c7 0xe042ad848487cb 0xac44442098412 0xb94164402f805e)) (q (w 0x3ae21a80ea87db 0x2f7a05dc2850175 0xc4414d43f1835a 0x27ca14dc24303b2) (w 0xf2c06443f38a32 0xc3c4698ba48193 0x7a41e5c2530bae 0xfde23f849887eb))) (q (q (w 0x13f41c3848308a5 0xfe62a4801c870f 0x102623184651209 0x2d02205c9d30915) (w 0x5861ce81610642 0x2941b0439d866e 0x1da434588051002 0x201426683ce881b)) (q (w 0xf3e4048a071002 0xb24185c30b0bd9 0xddc1ea89c0881f 0x26a407a848c8827) (w 0x1a4c034830c883b 0xad40fb430d8ee6 0x14fc060895e883f 0x17a2060cbf3059a))))) (q (q (q (q (w 0x2c541f042cd80ee 0x2faa0ddc1bb0e92 0xa3c55a43e18372 0xa4e14989fa8847) (w 0x163221ec52b0039 0x86428544419376 0x2fcc1448a648433 0xd861eb83608887)) (q (w 0x19e427a8911105d 0x1eb441a817d07ae 0x98c51880310d2e 0x98412d807b009e) (w 0x1c1418786a10fa2 0x1ee40d82b70456 0x2532130c8e31879 0xa740be826101c2))) (q (q (w 0xadc1158705061e 0x1a5c0f087771036 0x140fe820d082e 0x252a222c07b133e) (w 0x1b7c0b8826101c2 0x1a5c22287ad062a 0x7840fe820d082e 0x206c115870500f6)) (q (w 0x267c3bb82b70a46 0x1ee002830f053a 0x28bc5f481f304b5 0x25bc18f8b16841b) (w 0x96c0f9802d153e 0x117c3fc41f3856e 0x1a5c0aa83d70782 0x964426891702b6)))) (q (q (q (w 0xcfc41a8a9f0be6 0x7cc13180310486 0xadc18787051036 0x1a5c12c8a9e82b7) (w 0x56c0fd817d063a 0x83438282b70f5a 0x26020adc2b71036 0x260c54f41f3810a)) (q (w 0x226c0ad808503e6 0x1f4418782b700f6 0xddc1b8407b803a 0x152c2de87e71192) (w 0x186c3fc877702aa 0x7d4486805f104e 0x2c74087827f1076 0x1c140fd8115044e))) (q (q (w 0x1fe418b837a82b7 0xfe403d415b82b6 0x5f41db41f3844e 0xa6c51781f58f5a) (w 0x21c111886f04c6 0x1f4440d805f0e0a 0x89c0f9804b022a 0x21421f41fb8d2e)) (q (w 0x56e0ad8a68841b 0x7ec03f86490262 0x7ee0f9820d0096 0x1fc1438c1b02b5) (w 0x7cc106804b0fa2 0xa140fa415b83f6 0x1a5c111886f04c6 0x1f4402f81fb02b6)))))) (q (q (q (q (q (w 0x8343828227022a 0x720adc82f03e6 0x2c943d741f38d42 0x2eac2b780be83eb) (w 0xee41d987990362 0xed205fc2b3036e 0x289a05fc0bf02e6 0xee41d986f10362)) (q (w 0x2fe05f82b3036e 0x5ce33b81790ce5 0x5cc0c7817d0d39 0x6de2a6801a82e7) (w 0xf020fdc2070f51 0x9ec550420786f2 0x8ae0348b38841b 0x7212cc0770de1))) (q (q (w 0x128c00e42618a62 0xdc644d801c8537 0x721bcc52f0039 0x187400e437b8a76) (w 0xed6516801c8767 0x721dbc9230039 0x267c00e43b98cda 0x76e0ed801c882f)) (q (w 0x7200cc0190039 0x110400e412d825a 0x760db801c887f 0x7c20dbcb5b0d01) (w 0x222a220cbc305be 0x4ac1694445846e 0x86614282188257 0x1404182290589)))) (q (q (q (w 0x1fac21787f8800b 0xb1647181588453 0x972224c3d313a9 0x283c3b7425d8406) (w 0x113e0d8867c889b 0x5d43af83150d89 0x2cfc5b444538302 0x114c24786310c4e)) (q (w 0x1ba41e387671786 0xfe4226445388c2 0xf7c362867d189a 0x246c23b847f04d6) (w 0xc5c3af84530ed2 0x1db459f82b50036 0x1de45e183c70ec6 0x2f0a1efc7670ade))) (q (q (w 0x114e362844d8642 0xc5c5e1445f830e 0x1b140c284618ebe 0x1a8c22f876908fe) (w 0x27ec192828888bf 0x1da2236c32905da 0x6340c4844f889e 0x113a0c6c7630eda)) (q (w 0x1d8c3b6817502e2 0x117c0c68460889f 0x16c101445388a6 0x1d7a02dc163013e) (w 0x1db40d88c350656 0x32c47b41638ec6 0x25403c807d0eaa 0x19a43aa409582ce))))) (q (q (q (q (w 0x51c02d4095812a 0x97202dc095013e 0x16e02d807900fa 0xec197832d139d) (w 0x114c0b6816300b6 0x1d7c23686e88077 0xec362818d089e 0x30424f82608077)) (q (w 0xddc26683491146 0xfe4192876f0512 0xecc00d831709ea 0xf1c4c98411080e) (w 0x26e445b87730eee 0x2c0c0dd849b130a 0x61c3af86e90ed2 0x1db4362818502de))) (q (q (w 0x1a8c229816d0ec6 0x1dba01dc44d0076 0x1cf422181c507f2 0x273c5598bdf04c6) (w 0x6c3bb832905da 0x111c22883250ee6 0x126c53a83e1078e 0x1a8c37487690ebe)) (q (w 0x60c0b8818b0312 0xec33e844d0d8a 0x5b43b1876d08a6 0xf404c88148077) (w 0xbe424e80b70716 0x42201ec21508a2 0xec3ac405b8ada 0x2560d984788077)))) (q (q (q (w 0x2665e183210eb1 0x1b7a04fc3f90685 0x2de205bc7ad06fe 0x3065c08b7d032a) (w 0x27a065c185186d 0xef204fc1190486 0xe32084c1d70442 0xb3c0e8414785be)) (q (w 0x1c9c0bf801682c7 0x61e0c983a0802f 0x5840c38a910f3d 0x6365e386f6830f) (w 0x62e321818b173d 0x105a00cc019168d 0xedc5a341b3948a 0x6438b804d009e))) (q (q (w 0xd8415a879a809f 0x6cc3af804f0f4a 0x1c5c03c804d0d02 0x6652087410032) (w 0xf4c057840107f9 0x297c393404f91de 0x1722041c083010a 0x243c09b80fb0342)) (q (w 0xdb425988968367 0x27c20ddc9dd096e 0x8b20e2c1e906ee 0x23c42b1420381a2) (w 0x8860c087a8842b 0x185a116cbb91079 0x5ec3524017802e 0xcac46b425d8dd6))))))))) (q (q (q (q (q (q (q (q (w 0xbd44654261862a 0x6ec1938a388513 0x1660dd8058859f 0x2662176c1bb0f75) (w 0x6ec00942f98376 0x3e0dd800e8027 0x1d12004c1bb0011 0x6ec24043158376)) (q (w 0xdb60dd85868687 0x11f21bfc1bb1471 0x6ec0d5438b8376 0xe360dd86e48357) (w 0x77a1d0c1bb07cd 0x6ec5a241df8376 0xef60dd8984876f 0x6d21f3c1bb1199))) (q (q (w 0x6ec48941b58376 0x6c60dd81b087fb 0x23a11ac1bb0469 0x6ec018408f8376) (w 0x9ce0dd82728063 0xf8212fc1bb04bd 0x6ec04a43e18376 0x6ee06c83ec812b)) (q (w 0xf0a10cc3170431 0x3840944207840e 0x15f43da43c38f62 0x1f4c2b787b487db) (w 0x10462b8877c880f 0x132c1a188bf028d 0x51e27e851d1806 0x1a0a1a1c3ed0ef9)))) (q (q (q (w 0x19c1e384cb027e 0x22141e283bf097a 0x384094861f1192 0x1ec41a9834f069a) (w 0x1f4a09fc3f90f7e 0x2224458877d0ae2 0x78402f83c70996 0xf141df83ed897a)) (q (w 0x17bc46488850592 0xd3409486230c3e 0xfe43df8353069e 0xefc1f684c2882f) (w 0x187c4648885078a 0xfb61a9834f069a 0x10bc221c1190f9d 0x101a223ca530f72))) (q (q (w 0x263c25e84cb1162 0x111c02f83c50c1e 0xfb42108353069e 0x10421a8c34d06a2) (w 0x104652d87d314e2 0x65436581b50f71 0x1e5c34183410312 0x10441318285050e)) (q (w 0x12f40f084cb041a 0x183c2fe898f0986 0xd441e383bf0c2a 0x105c06880d90d52) (w 0xd343d8813f0dde 0x1efc1a9834b069e 0x43a106c2b507f2 0x25ac1df83c7042e))))) (q (q (q (q (w 0xd0c31f8613069e 0x130c3da856f0fa6 0x1d0c1a6835303d2 0xd061fc87bf041a) (w 0x93c13184dd1601 0x15bc3e98341043a 0x18fc2d286130f6a 0x1d0c0f484c30c82)) (q (w 0xd4c1a7834d041a 0x110a106c3f90f7e 0xa143cb824f85be 0x1f3a1a0c20d0a42) (w 0x2ac3cb82df0956 0xb044f983f3050a 0x4a2055c22707f2 0x263c26182c3056a))) (q (q (w 0xd041e383bf0c1e 0xd3c1a683ed0156 0xfe43df820d06a6 0x67c45681288157) (w 0xa4c3cb40ed81da 0x1a0c07686a905ba 0x2afc02f80690dde 0x184c16a834f078a)) (q (w 0x7a4261863f13f2 0x1efc1a683530e86 0x2ae055820d07f2 0x1aa409f80bb0ddd) (w 0x4643e782e5056a 0x83416a824f0f2e 0x1a408386828177 0xd341df83c5078e)))) (q (q (q (w 0x15c43cb87d3069e 0x130c31f8613049e 0x1df405d874303d2 0xd4c1a6820d0156) (w 0x2ae3e183f90f7e 0x2ee32085fd181d 0x1f1c1a9834d09d6 0x1efa076c2df0156)) (q (w 0x4643e780ed07f2 0x101a076c7430f2e 0x3b61a180ed062e 0xf0c09482030ddd) (w 0x1ee41eb868301da 0x184c4fc8843077e 0x2ac3e3834f069a 0x4d409640ab856a))) (q (q (w 0x1bbc00280850be2 0xf1430788e90786 0xd2c1a7888900be 0xad41a180ed0582) (w 0x2ac31f84c303c2 0x1f0c3df834d06a6 0x31c3b040ab87f2 0x4940aa40ab8156)) (q (w 0xe8428f406d80da 0x222441d81fc81db 0xadc0ef410781ae 0x496113883b1302) (w 0x892094c1d70401 0x198c1658ac3007e 0x2ac2e085ef0836 0x1a040bb86ec827f)))))) (q (q (q (q (q (w 0x35a0b9c1730d4e 0x1cfc3bc41d784fe 0x77e2b78b410556 0x7f619c845b0891) (w 0x1af4546824501d5 0x118c26f4201907a 0x812101c0ab08ca 0x1dc4eb83c508b6)) (q (w 0x98c19d87ae840b 0x89c41b825b07fa 0x158c0f080d7152a 0x17bc32f81bb03be) (w 0x3ac31188ef0bfa 0xad43f48a8d086a 0xb043fd88d71062 0x5b441e82e501fa))) (q (q (w 0xaf20efc3f90232 0x2ac4394420d848e 0x1022112c1bd0386 0x9ca113c06d01b6) (w 0x454092420d841a 0x91e331841b00be 0x201444780a5091d 0x26c4605816d032e)) (q (w 0x20aa127c9b5120e 0x4b408b427394ba 0x68c02f80a504e6 0x1c606816502d6) (w 0x3943fa800d002a 0x2245214117922e 0x3400389b51816 0x361278627022e)))) (q (q (q (w 0x34044ca991369 0x7a40dd400d800e 0x2c6c4278662822f 0x284c18b89b4849f) (w 0x414158820284e7 0x21943138561091a 0x27642dd884d06fa 0x38420d89e310f6)) (q (w 0x204c3d482710302 0x89a082c8350ee6 0x1342101c9e70156 0x2ac2c942278156) (w 0xe055800284ff 0x133a149c0ab0b35 0x2ac48242b18156 0xb0e055858e857b))) (q (q (w 0x36a16ac0ab1359 0x2ac25740db8156 0xd06055868485bb 0x10e2057c0ab015d) (w 0x2ac01043438156 0xd2e05583568043 0x13a104c0ab0411 0x5340e6404f8156)) (q (w 0x46e0a6811a8157 0x822055c0ab0319 0xfec20c418d895a 0x8260a6841e839b) (w 0x6ca167c3f1059d 0x10c402941b397e6 0xf60d4803c80a7 0x5a2161c2c30579))))) (q (q (q (q (w 0x60c100434d8342 0x31c3bc83010d7a 0xc4c11a89468307 0x1ebc0c48c268403) (w 0x1fa441e81830402 0x1a640f482b50232 0x574042807d01ae 0x1de402f802b004e)) (q (w 0x236409786e1018e 0x1f64148135026e 0x27bc17d845b0815 0x294c405846b045a) (w 0x1f446c87fb01d2 0x60c5468137026a 0xad43f481190dc2 0x8b4209415d8d32))) (q (q (w 0x59c06881a31016 0xf2a100c7e902d6 0x230402681e904d2 0x344072802b11b2) (w 0x21a4498423580be 0x5940d1880b13de 0x574100805f046a 0x60c06388290ef2)) (q (w 0x62415a87e90232 0x93a0aec6e10d32 0x6240ae870717f2 0xad43f480c70ef2) (w 0x1b8434c8119107a 0x6e4535842482bb 0x16f440588e91192 0x5c433183a50b76)))) (q (q (q (w 0x1a643838bf901c2 0x230402683f48403 0x5940b3802b11b2 0x2364074834c846b) (w 0x684483813700fa 0x98c02f823480fb 0x59c06888b90692 0x684483807d02ca)) (q (w 0x60c0ae87af0402 0x31c41487790dc2 0xad43f48a8d0232 0x2f3c209407d8d32) (w 0x1fa435e80d90fd2 0x98c53c85c682bb 0x124411681ed0622 0x1fa450789170c4e))) (q (q (w 0x60e5f987790912 0x35c07481b311b1 0x17c0348a67069a 0x2fcc3bc815d0306) (w 0x4dc46c41839052 0x299c06b8167146e 0x17220d9c05f00d2 0x241c51b88d9026e)) (q (w 0x7b446880d683db 0x1fa40c187af0366 0x1fea0c1c82902ba 0xf540c187950afa) (w 0x1f446b41838976 0x12ec04687fb0aea 0x1f60ae8183032e 0x1f438380e10749))))))) (q (q (q (q (q (q (w 0x31c3bc407d8fd2 0x2f7c321407d80fa 0x1c020aec323064e 0x6043d741838442) (w 0x2a8c0a541b38e0e 0x7b61c7810c8297 0x1e6207bc0f70461 0x4340e34201862e)) (q (w 0xdac26686348443 0x46405187d107d2 0x21f44f581a70496 0x954131805f04b2) (w 0x21242d2864b1116 0x7a41b1835f0c82 0x18d454b88bc8147 0x15bc3ea88b3056a))) (q (q (w 0x72c08c87230fa2 0x7a410e80a306aa 0xfe431280c711ee 0x3dc11084ed01ae) (w 0x28e0e383550396 0x22cc3e889e10c69 0x21cc3ea864b0232 0x8b61aa81cb0ade)) (q (w 0x22cc31a83850401 0x8b45a783550396 0x13d405187270e46 0x7a410e822109da) (w 0xd5407b80c711ee 0xfe431281cb038e 0x7b438940a381ae 0x80a051c1c70146)))) (q (q (q (w 0x1ce440e85a31186 0x10dc15e40f788ce 0x8065d786ea83db 0x26004800f002d) (w 0x200200bc93717a9 0x6563d2868f032a 0x2df2101c8a71001 0x6cc4054221847e)) (q (w 0x8b61d587ac8367 0x35a118c49301ad 0x33c0ea4235850e 0x9fc304839883ab) (w 0x92e15889c8847f 0x1e743fd875b0fd5 0x10d45c9424f8da2 0xac61e3873084b3))) (q (q (w 0x1c22010c0211381 0x83215ec2e90b0a 0x91c06b429b8536 0x49609280d685d3) (w 0x4a217dc0cf168d 0x1faa189cbf304ee 0x2fb4123434d90e2 0x42613d8108848f)) (q (w 0x6f60df81bd04a9 0x198a004c0130011 0xa4c31b401391e6 0xddc10241bf8942) (w 0xcbc196878884f7 0xcb607a868a8527 0x123a197c0eb0d4d 0xd2a1a7c3c908e2))))) (q (q (q (q (w 0xb9c2ce83438686 0x2cd459442e7869e 0x37e06f81568697 0xfda03ec07d0d31) (w 0x21b42b141af835e 0x17e4432892f0abe 0xd46266833d0bee 0x2cd20edc21b03b5)) (q (w 0xad425c87810c42 0xfe45fd81f10912 0x1e140ed82928437 0x1dfc46b891d0436) (w 0x12e43c083388437 0xfe45fd8489056a 0x116422e821b024e 0xd42149c11b0f06))) (q (q (w 0x2fec0f885530336 0xce646b847f07f2 0x14421481af14f5 0x31c3ae819b01c2) (w 0xa4c3c283390972 0x116422e821b024e 0x14608d88d70f06 0xd9c2ae844112fd)) (q (w 0x15f418282b5018e 0x189c59a405180a2 0x6be4648414824f 0x17cc42683b502a5) (w 0x92a10dc75d1636 0x10dc21d892f1186 0x2c6c30885f90bf6 0x25b2125c3d3099a)))) (q (q (q (w 0x86c3c9429387b6 0x2c6a10dc051018e 0x7c40aa884d0be6 0x24a40a383308673) (w 0x51e04f84fd050e 0xa1e2be87ed0495 0x2f0425c825916a1 0xa1c5be81b1056a)) (q (w 0x35c5bc8147136a 0x235c48e807700ce 0x15f43db81f1112a 0x31c5e184410672) (w 0x14410d83f917f6 0x1b0c273844880a3 0x51e07083e480cf 0x14203fc07f01ad))) (q (q (w 0x11411f40518222 0x11650783c5073e 0x882028c0511701 0x1e52088c051029a) (w 0x1dfc33f86a50362 0x86c2be87b68437 0x2de45e085810356 0x53405f811111ae)) (q (w 0x146028817902fa 0x186430788e90729 0x54409082d5008a 0xad40248377029e) (w 0x1460288b80808b 0x192c326804f13e9 0x1cc06f4111885e 0x19cc0d6815c80e7)))))) (q (q (q (q (q (w 0x9dc0b1800881bf 0x5b41a4827d0506 0x24141837e829f 0x5b4193832317be) (w 0x2f7c19183ba8013 0x5dc0b886a50d8e 0x754401415d82da 0x564181889082c7)) (q (w 0x1e320acc077058a 0xc8c19381ad17be 0x15e0a680571256 0x5de46b832b0235) (w 0x15741148bd110f5 0x4645f982b50972 0x5e62be81770fd6 0x17ac54081c3037d))) (q (q (w 0x17a426682cb00e2 0x2fec4da81f1126e 0x38415a84b882fb 0x15e1fc80568357) (w 0x1b7a06fc0df0a59 0x6b608c8bdd0656 0x1141e981eb0281 0x15dc15a80490e72)) (q (w 0x1160a885710afa 0xcac1bf82f50155 0xa0c0b6814f0d56 0x2e3454a80448157) (w 0xc4c02b80df0156 0xec06784e3029a 0x15c408c83f917e6 0x1160bc817b02fe)))) (q (q (q (w 0xfe4022817d01ad 0x12407080cf09c6 0x15dc5f9803b056a 0x48409181790afa) (w 0x1161a68307060a 0x261c2b18add0c15 0xe9c464865f0472 0x187c477851707de)) (q (w 0x109408883d313be 0xbc405e842f0392 0x2ac5c68739152a 0x5d40bd80df035a) (w 0x384271814d02fe 0x2fcc01d82b50092 0x15e1fc83130232 0x2ac31e80090a59))) (q (q (w 0x53418980571442 0xfe43f8405787f2 0x4440f481588223 0xec15a804901c2) (w 0x15c06b804517e6 0x5e42bb857d0ae2 0x2fcc2ae4045819e 0x13f42154121856a)) (q (w 0x48e08c80bd072e 0xad425c83e503e1 0x23a43138123029f 0x4840a985bb109a) (w 0xfe414282b502ee 0x48e02280cf0afa 0x2fcc5fd82cd1785 0xc1c09080d707f2))))) (q (q (q (q (w 0x4820bac57d060a 0x24dc0ac41778afa 0x2fcc0acc57d1786 0x5d406b817707f2) (w 0xb3c35e41238246 0x37c35580ab0666 0xfe40a6828503ba 0x11406785710232)) (q (w 0x48c0bd817f02da 0x17a4088404596fa 0x15f40a88305060e 0xec15a804901c2) (w 0x35c5f98b7d0246 0xfe40ac40ab808a 0xec15a804901c2 0x35c5f98b7d0246))) (q (q (w 0xd02022c0ab008a 0x1c416582c9055a 0xed201fc03f03d2 0x1e045314071808a) (w 0xbf403882b50972 0x4641fc878b0f0a 0xfc0ab40ab808a 0x37e2e085ef02a6)) (q (w 0x160c22b805701ad 0x277c20a847501e2 0xfbc49788c90cbe 0xf941bb861f11de) (w 0x1e2c3c784cd05fa 0x4643c0879307f2 0x1d7415a804901c2 0x1e14055811f17e6)))) (q (q (q (w 0x4fa02bc0cf008a 0x55c039805f140a 0x188c15a85c10972 0x1d743c58285029e) (w 0x47c038878517e6 0x15e1fc804500ae 0xb2c10f80010541 0x165446985c50bbe)) (q (w 0x8cc16d82e30b76 0x2b2c47284f9165a 0x15c06b81e91766 0x1e1c0a68071023e) (w 0x1d741fc878b0e22 0x11408c879317e6 0xab42cb405789c6 0xb2c16482330162))) (q (q (w 0x95412984f703ca 0x188c2d285c10bde 0x35c0f48bb307ca 0x97400480e1023e) (w 0x15c15a80490402 0x1e2c3888787029a 0x1e145f9875d07f2 0x33c02281190f26)) (q (w 0x2fcc0d5875c8013 0x15e10a80ea808b 0x1e4c3528ae905ca 0xc945e540718972) (w 0x6e45ef88d700e7 0xad425c837700e2 0xfe43c580090626 0x1c608c8bf30eba)))))))) (q (q (q (q (q (q (w 0x14f435281b111ad 0x35c0f48acb1872 0x1e4c266804500e2 0x1e2c3ae878f0232) (w 0x241fc8bf30efe 0x2de40d88bc0808b 0x46c47683af086a 0xad425c83770656)) (q (w 0x26d446b81f10f6e 0x1142be812117f6 0x158a022c00907f2 0x76c5d840ab85ca) (w 0x24058c8d7041a 0x2e42078c119008a 0x3c41ac83551166 0x57433f4045808a))) (q (q (w 0x1e4c266807081e3 0x1c608c83f90f16 0x4463c583610cfd 0x2f042be816f0da1) (w 0xcac02281b100e2 0x2f9a038c00911ae 0x1c45bc80f102e2 0x1c646b832b008a)) (q (w 0x2f040d881590221 0x1c406b81e90b22 0x7c419584cd0236 0xfe45fd89b511ae) (w 0xad402480e10012 0x1c65f980450076 0xecc10582f71535 0x1c446b84fd0226)))) (q (q (q (w 0x1140b6800907f2 0x2648e8a330232 0x29da022c96116a5 0x2a41e840718012) (w 0x2a62008101058e 0x3c631185ef022d 0x14140fe8721009d 0x12e421783770ab2)) (q (w 0x2fec1e984cd056a 0x2df40f8811f136a 0xa3c14c404f87f2 0x44627e820d1762) (w 0x13e48e804f11ae 0xe2208bcbf31785 0x5400580110146 0x1e4c153878a8237))) (q (q (w 0x82090c6a50cfe 0x2a44a2412386ee 0x1acc41382e501b2 0x2194112812305de) (w 0x16cc2f788ef1092 0x124431886270c52 0x15f415a84b914fe 0x2940d08bf30242)) (q (w 0x47c0278071034a 0x2df41fc811904e6 0x300c02c83ea8153 0x15414283251602) (w 0x7c40558bc080b3 0x8441a389648157 0x13f402c843d12e6 0x694054805985e6))))) (q (q (q (q (w 0x104a090c04f00e2 0x2f45f08b8501b2 0x68415a84b914fe 0x4840278071034a) (w 0x2f606783f90232 0x2437b81a500b1 0x2f41fc8a21176e 0x52a004c04f0152)) (q (w 0x2f7c5e5404f8736 0x2de41b080d70652 0x12e40d481b1136a 0x1660388325056a) (w 0x1334477865f0155 0x7c41bb843501d6 0x2a625c82731782 0xf6228803d14e9))) (q (q (w 0x44c33d83dd0415 0x17c0b340ab87ce 0x21604280d6817b 0x35a090c25b01ad) (w 0xa1406b41238502 0x52e1268294827f 0x35a040c08101ad 0x280406b414d9222)) (q (w 0x54651b80d6829f 0x35a0acca6901ad 0x2adc06b415d93ca 0x5c612689d082df) (w 0x35a0bac24d0e35 0x93407341778b92 0x156126805481cf 0xee20bcc90f01ad)))) (q (q (q (w 0x93415d417d849a 0x6964f980d682ff 0x35a0d4cae301ad 0x2f7c06b41ab85a2) (w 0x6e61fe80d6835b 0x35a021c04301ad 0x17406b401f803e 0x6fe56980d680bb)) (q (w 0x35a06ac0d501ad 0x90406b41c3981a 0x57e0af80d68393 0x35a0eac1ef01ad) (w 0x83c06b40318062 0x7961d480d683bb 0x35a096c12d01ad 0x97c06b41eb8492))) (q (q (w 0xbe01780d683df 0x35a03dc07b01ad 0x42406b415b82b6 0x1600280d68213) (w 0x35a041c08301ad 0x4a406b41fd8432 0x80651a80d68253 0x35a107c31301ad)) (q (w 0xad402440d7848e 0x774195813a8093 0x6b4039413b8352 0x2df45bc81911782) (w 0x2fcc002820f0276 0x1c6038800902da 0xca419286531795 0x26d405c8bc080e7)))))) (q (q (q (q (w 0x2de205cc1e903e2 0x2e403989b506c2 0x1c45fd80090092 0x5b4088407191ae) (w 0x2646b80710012 0x5b42b481510acd 0xfe4004891c80e3 0x59433581668013)) (q (w 0x2f0a039c2b502da 0x2a2004cbf30012 0xad40048bfb00b2 0x2600480b111ae) (w 0x2202cc13f0241 0x247408d811907f2 0x14453b4009822e 0xad43c040518012))) (q (q (w 0xb040cd877b0e5a 0x2e02054c7930012 0x3940a740b18012 0x19fc04081c30cd2) (w 0x133414b82930d4a 0x2de205cc78b05fa 0x2f041498a090386 0x15f45fd8afd099a)) (q (w 0x46c05882df0172 0x2e602882c1000a 0x1f643588a7f00ad 0x26d405c8b7c80af) (w 0x446041814e8173 0x44407281c30181 0x240c9839d02a2 0x70c09540c182da)))) (q (q (w 0x54439380e502ca 0x201442b837700ae 0x2c416f80c11002 0x2e40b682b50092) (w 0x14416080050012 0x3ca02bc1f10236 0x7a4054888b0606 0x22342f9887304d6)) (q (w 0xb7c4da805717f6 0x9fc30440a98162 0x17bc3098987053e 0x1d4320863f0746) (w 0x5040a4857d0082 0x291c26681e91452 0x1e943cf87a916c2 0x106004877b0e2a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805962143481282566),(2,8671005642624014049326),(4,1581242),(6,1080951332012187760),(7,98967590600843),(9,26296202859673312393682958),(11,91282754853987862792847407),(12,58035339139938382456430656),(13,14362787926),(14,1753174),(15,480377259018814141679008792622),(16,18943588268311194510422007630669299744),(17,15704932439),(18,26297162157928485549760526),(23,1058448726903808046),(24,1085466478256726062),(27,299615645461810701747874029590),(28,1917106),(29,12214255649),(30,9187491964737058709648),(31,51509897286393485911977136659542229007),(32,326709292092769387030489126884809543966767),(33,100066228879406),(34,1058470167984726155),(36,704545),(39,8670888547935063441546),(40,16644522142),(41,3800466176179932749849),(42,9335137998015013797935),(43,614090803705731159816017469486),(44,1085473624478236718),(45,309519165554813896897805541390),(46,9335137998013403193390),(51,34156102475772741496127520),(53,886440030384621484789832400926),(54,1288079523354763275),(56,393712085986813761698077720609),(57,6715330999843625779233),(61,74961887160647514367918126),(62,76170222490771708669861920),(63,79724190687278),(64,87420906364974),(65,67706930164296152949047329),(66,87420772081710),(68,1080951332146298992),(69,1008911880251703329),(71,9187491965286881665169),(73,4169432579004432777248),(74,1013428676434567313),(75,2398324455051618361358),(76,12215099446),(77,31133049921837739807072278),(79,16980517037),(80,2398328948755641090070),(81,94018043199622),(82,131956428898385),(84,5030631863957349661212819539288096),(85,5132063720829846719331574595731616),(87,8376917447770257617167462351634466),(88,1523776),(89,282277532887434866873424109578),(90,1581229),(91,9335169499568207233057),(93,1616854392995512367),(94,87971601793039),(95,105563720744993),(97,1008911879848984609),(99,183),(100,4169432573505733533710),(101,1053925880050753565),(102,36572404367797585294180384),(103,1917121),(106,1013416031379660846),(107,4766829272729370187430001906024479),(109,14351814606019314769930),(111,8782565639842110285384908540207126),(115,5132029044302060202455005937057839),(117,12618117929805699014681),(118,8892393609601316421777),(119,12618009843414642122777),(120,103669853607938883508887577),(122,702640713217318928),(123,71284962740797043295105425112717058071),(124,54103894832584708849975328),(125,963870386017198219),(127,279803768724034196522601160718),(130,2765619107595204950145381918234197714673066010),(131,71032878246906565814698030),(132,8892366574258851520558),(134,1917123),(135,139103456157864),(136,4543740129987522966229906062950433),(137,9335137998014946812064),(140,249),(141,1925315),(142,1916979),(143,115),(144,96768433111086),(145,132503030800430),(146,1058448727105191982),(147,15200662105624071036960),(148,8671005642625155178542),(150,71031550081317865295757358),(153,1022419930287661190),(156,86871888846983),(159,132504104607790),(160,3837386685927330725902),(162,1058448728715944075),(163,103367622153040725920899103),(165,7084346956007787855919),(166,1062978718233223214),(168,720663361822449710),(172,1058470169796493358),(173,1116995521522630702),(174,1085460978416599086),(175,6899793932026177134622),(176,1008911879848075288),(177,128657893703713),(183,1022418831782789166),(184,129205704015919),(185,864778000075456545),(186,1053936882281472047),(187,720663361889591342),(188,842260551560159278),(190,70729318626414208002080815),(191,7084346955458032042031),(193,8855301933377975492641),(195,1008911880117485601),(197,54408008319310177917214753),(198,4132543599405718667321),(202,8486511185785705512993),(204,34154552733070276230897686),(206,1013430875927601309),(210,8597218666330316947502),(213,1058448729051488302),(214,869287647553724462),(215,15680241426042370842698),(216,1139534413803233425),(217,9298167925029865488417),(218,1085491218274820249),(219,9150449851753615007760),(220,8892389095555858694190),(221,11437526309087280939033),(222,166029410197518),(223,1085460428459401262),(226,299615645461891783583664103471),(227,873792345753075846),(228,716157013416009774),(229,124804368777350),(230,7084391982655930638369),(232,1008911880251637793),(233,14647165183078376472610),(234,1058470169796747310),(235,97318121644078),(237,76473708761182573151404201),(239,1134975279509544985),(242,72844938689145368904605742),(245,9298240006267967332398),(246,117270269065098162682298440),(247,1058452027854667822),(248,1523832),(249,102815746965651),(250,138554170146880),(251,963870386419859479),(252,1135007171856293911),(253,886437612163876186140134916160),(254,8892384591956231323694),(255,1139544861915750605),(256,720663361621123118),(257,8486511185786645037089),(258,3357699273068780970006),(259,6774572423133787505701352387002382),(260,100065758928919),(261,9150670557827942711496),(262,139104396075234),(263,1058472369222688814),(264,1117025214175879373),(265,299615645461855742691950067744),(266,1544801199621603384),(267,1139543212648169641),(271,10994736881380184383498),(273,86871284777103),(275,20106662772053658818463093247217106978),(276,1117015858930720855),(277,79173226192911),(278,9150449838560012861473),(279,9150449851754554531870),(280,1085460978416574510),(282,132503030603822),(285,12618036865013211652127),(286,15705006261),(290,6957173539756478022558477596229657),(293,168800160858396484364908374668606683144224),(295,76170591641843556288233520),(299,9150593972440189042721),(304,1581213),(311,1058448728715903022),(312,9150666030035837517881),(316,4665404862538723675837768451358734),(317,3800439154582168526870),(319,1787947744971800582),(324,1085473624411078809),(325,1085466478122246234),(326,1053922586415644763),(328,8633918487047965851782),(333,139104396075239),(336,11289920815357093109778),(337,5030631862445970881631764957560864),(338,128658295873575),(340,1080950779504091151),(341,1135033562148757543),(344,596758430023418982762189094944),(345,1008911880251736097),(346,215),(347,102816485294234),(348,5571209475026080645152),(350,37783396411920546149957657),(351,1080969473349263407),(353,247613398103517339262421909510),(361,1008911880117420065),(366,37480722275694266527842348),(371,479138343840596636246881671159805177495577),(372,708172733762614003680923615263),(373,103371643899066700337438802),(374,1139534415615557826),(379,1085492319867273425),(380,1085491219483205826),(381,1916992),(383,11806208971939372072977),(389,1400676114867347478),(390,4868347812305910135883642096189487),(394,8892344074404669964448),(406,1008892088102395920),(407,846809020918896792027456340023),(417,1010265462141132823406598946841),(418,31435871654542306642878486),(421,106394622792065170369339424),(423,1585335794821341216),(424,5132006769236935738216188605825056),(429,8486322025807008301102),(430,1139513520666378273),(432,4169428079252425007121),(434,4746653336244966521927695692324896),(436,1085491218744606873),(438,98968060395688),(439,1008927826593251472),(440,873801144060690566),(441,9150296712869919252510),(442,1080963972637270070),(444,1859763),(445,16980549845),(449,15704768542),(451,76473708761182572614697112),(453,9187491972985744785565),(454,626472622171585114112280559810),(459,871584749544235018415329902624),(461,13691871370),(462,1008889883777048600),(465,1616854395612930118),(470,14832722075),(472,299615645498780756036223762457),(473,139104060448981),(475,6899893026069574566044),(478,9335065929973467701393),(486,36574175471421784489861134),(487,5030631862445970836595770831593519),(492,106390084357094681826557981),(495,8154402232967904018479),(496,8892344074403461996697),(497,8892344067806392090784),(498,12618117938603604238358),(499,9335137992516784636064),(503,29319845722928921377816598),(508,231),(518,594280740356571452454466150447),(519,31133086873877631727878166),(525,10551929453568162258970),(526,106391228158818840012849184),(529,1085491218207809689),(542,2007267),(543,1139540463869198506),(544,102266795728953),(546,91277921235013572783104045),(565,138553498763357),(577,139104060383445),(579,1135030814645682332),(592,194621209395299),(600,206716307021912),(621,1008905284121591904),(635,1288055334031802390),(636,1288055334098952214),(662,1008893188419747873),(703,1013412731167154326),(706,37783396393906147640672288),(715,2312442300355490579888528234397714),(718,15089887040847405711394),(721,3514655),(722,3547439),(724,3285257),(726,3481873),(728,3449113),(730,129205167022126),(735,9150593972441799458873),(736,3547423),(737,107295856132375647535620130),(743,3219821),(748,3481903),(750,34155991687194967395319822),(755,3383607),(766,3547457),(768,2951812335760220307470),(769,86871082655759),(776,4464580488581832179744),(786,1035908187906162790),(791,13023869747030877724719),(794,1080944184179867760),(796,74961702814824861019668632),(809,106114214731921),(812,19647073926779507122053142),(816,123160135016604),(817,10551929453568162258958),(818,238048629948448),(820,87421443252359),(823,238048629882912),(847,197366699720752),(883,12987052816778589241376),(895,138554169868318),(903,450658537199416747288189943862),(905,102264380407942),(915,1008886590141939808),(918,299615645461891771489036132384),(920,596758433233301074223644999712),(921,8892195431967533416464),(923,1657386792527601681),(925,1135006073687965787),(936,6899901992032109551670),(940,16912924726),(1031,4665429632826924035383116312084502),(1034,1013397337601589383),(1039,720663362091032723),(1047,16644915320),(1048,2064618),(1055,13429788191944845393964),(1058,1116992773347090489),(1060,3383655),(1061,2941249),(1062,3383583),(1067,9150621011627119288416),(1068,9150621011629736509529),(1069,69518842983037269615321177),(1070,648596970684858415),(1071,106394622792095407274688544),(1072,2941215),(1073,19647110820264355939139598),(1074,3449209),(1081,3383599),(1087,188570606698528),(1088,9150670557278186635437),(1089,36573843430029008950460454),(1090,3481959),(1093,11142297321521979711530),(1094,11806425149669892284448),(1100,106393368057717874364260432),(1108,1116998272919207993),(1109,10551974489564368805902),(1111,1013416029701980302),(1117,1013424278857834649),(1121,3514721),(1122,2892097),(1124,3481935),(1129,3449143),(1131,2064570),(1136,873796744135131270),(1138,16926990828142991851642902),(1139,9150620988537844391975),(1141,2810143),(1149,9150593984536427307062),(1155,842261101920067731),(1156,194068164771872),(1157,842260551895662682),(1163,3383631),(1164,12359863518272464486432),(1166,1917114),(1167,557137098126423107632393748544),(1170,34155991687204313848217632),(1171,14508844000472858901004302),(1172,9150670557827942449320),(1175,3481969),(1179,1035927975893524519),(1188,9150639008432972570679),(1191,7651115062),(1195,12322888965331752443921),(1197,13208332681418425950255),(1200,129207784136843),(1203,129207784038539),(1204,96718529974000387191210001),(1205,1139543212648317098),(1209,1139544862318485724),(1214,1445686270402904086),(1220,8486213926217247629345),(1221,3579082729848245256224),(1227,13872496542762007986201),(1229,702645114417717281),(1234,1013397337668722827),(1237,138554170064950),(1240,1013412731167121555),(1241,26296534905579585849786399),(1242,16107651184),(1251,1657386792527863856),(1252,1585329197751697440),(1260,26296202859679909463449626),(1267,1585333595798052896),(1269,1013412731167154318),(1270,129207784259722),(1276,3514711),(1279,10551947455322220896270),(1283,8486511180284925698087),(1285,16913006656),(1286,16913268832),(1287,1504258906229702670),(1289,16913399920),(1291,12617969311018801094687),(1292,16913317990),(1294,1058448727910498350),(1295,138550679658550),(1299,16912728094),(1301,864777994169081871),(1309,711653962940539014),(1310,1035914781552861214),(1314,7084391984856363483200),(1315,1035945574924869696),(1319,138548934877277),(1320,8264857502583775559738),(1321,1013397337601654926),(1325,1139543212648366256),(1329,31133418919791602235080726),(1340,31133049948863736691679246),(1342,9150404799260976144438),(1343,1117015867252736089),(1345,13208337187767973240879),(1346,36573843430029010091311142),(1349,127004197142558),(1355,13208413754460270682150),(1361,124806650757288),(1363,9150548930945954291766),(1365,34155733468816078933450784),(1374,614090803336724207551904940176),(1376,12322888959833321889823),(1377,11437373169657520111647),(1378,1008893184392421391),(1380,1441214007527989280),(1381,1771099121151472033814),(1383,279794095952431733781381193750),(1400,1657386792259166225),(1401,1292595221972615200),(1408,1139543212648169648),(1419,138555110015096),(1421,1441218405574565920),(1422,16913465464),(1425,1135043453593067613),(1429,19647110820272602343530518),(1430,14206428078128464511811598),(1432,7158129427602614665262),(1433,13208332681419566800943),(1434,12987052816778924843040),(1435,138554170409056),(1437,3210026233041166532633),(1438,279800745413397015364444094489),(1439,819741997224288271),(1440,16912678936),(1443,15705047104),(1446,15705309280),(1454,96723215973965195295186976),(1457,1058448728111824942),(1461,16108044400),(1463,15704752156),(1465,16912613392),(1466,1134986275297042479),(1467,15704653840),(1468,12483428368),(1469,31435871654537908059422734),(1470,15033909344),(1471,36573585126071831024295968),(1472,12886425664),(1473,13023865240132715405329),(1482,702640713217089569),(1485,15704965174),(1488,702645110793838625),(1489,138553498271835),(1492,864776896872423488),(1498,15705358438),(1504,12483493912),(1505,12483739702),(1506,98967590600794),(1508,1080990361923018823),(1513,79170877382671),(1516,1008911880251195425),(1522,41875712291087372997746009915898724369),(1526,157784281120800),(1529,1581239),(1530,106114751733806),(1533,15436562534),(1534,9150666047630171045977),(1535,16926990787607296603275286),(1536,299615645461891771488432029721),(1538,648567828726947869),(1541,842260551761551505),(1544,1499200),(1546,8486322008206566809616),(1547,1917111),(1548,1445681871819423761),(1550,10551785333982039891993),(1551,8486213898726973644817),(1552,8855473083357954695207),(1553,72544035498842526474166311),(1557,2292130182306663800595177550299156),(1559,72542633375177580191539238),(1560,31131906138136776894832665),(1563,15704719384),(1568,1585320401255899168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575935 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x26d421782df0389 0xad4024804117f6 0x1d627180570152 0xe8c21684330585) (w 0x220c06e80e300de 0xddc1a28b7b1506 0x2014503885704d6 0x1d439287fd1002)) (q (w 0xad4024804105be 0x15c27182c10152 0x1ccc580404183e2 0x10bc01083c707aa) (w 0x1c543d2879f148e 0x1b9a010c0090ef6 0x2df402bc42f0562 0xb7c58d85fb1186))) (q (q (w 0xad400d84fd0042 0x86160811f0082 0x5445ca881f0221 0x5b40c9839d03ca) (w 0x2401080b116fa 0x14402080050236 0x2002010c1f10582 0xad400d80571666)) (q (w 0x17cc2fd88491186 0x13f41608b1b05be 0x1040108055093e 0x2cca037c1f10162) (w 0xb7c02482630d3e 0x296c2658a8480eb 0x10bc5fd81e900ea 0x15424f804905be)))) (q (q (q (w 0x1bc020802116fa 0x8646b81f10162 0xcba020c81f05a5 0x10d410a4055948e) (w 0x2bc45bc406f81d6 0x17e4214892f077a 0x26d4266833d0c22 0x8405882df0236)) (q (w 0x6a03acbfb00a2 0x2f0421a80a9856a 0xbe41c687311176 0x46c5c084410766) (w 0xb04004807509fa 0x1ba004c0510042 0x2446b406f86ee 0x1d627e80aa8013))) (q (q (w 0x394064805f02d1 0x5445bc871304ea 0xddc0378bc10362 0x26d45fd82df099a) (w 0x46c00280490162 0x84028800902da 0x5b408d80750582 0xef203ac0210012)) (q (w 0xd844418b790852 0xb7c0f484cd06ee 0x1245fd89b50162 0x84028800900ea) (w 0xbe410540518236 0x44c0b883e70906 0x8403a805109fa 0x7c446b800902da))))) (q (q (q (q (w 0x861f483e28013 0x22028c1a302a1 0x15a004c3f90232 0x1a6202bcb1b118a) (w 0x1b4203ac6e10312 0x67c07d40ab980a 0x2e61a5801a8163 0x5b404180410185)) (q (w 0x2448e40418102 0x2af423f819c8013 0x20e15a816d1336 0x30635b81850db5) (w 0xf9c1b4844b123d 0x1e642c0850f0346 0x260048bc28193 0xd0a060c0c10f51))) (q (q (w 0xf643d740dd869e 0x22071c7ad0f3e 0x1f44144009818e 0x396180800880fb) (w 0x1f8a079c3170011 0xad4380827101ae 0x3ee00483370ee6 0x22088c3110011)) (q (w 0x16d400441138632 0x46e1b88008822f 0x22095c1370011 0x4d4004412f825e) (w 0x4c60988008826b 0x2209bc3210011 0x39410f413b861e 0x53e07282a08293)))) (q (q (q (w 0x220b8c3090011 0xc740044191863e 0x67648380088337 0x1c3a0d4c90b0011) (w 0x26c400441c381ca 0x5360a6800883bb 0x220f2c9eb0011 0x7cc00441f18ea2)) (q (w 0x8560728a5083e7 0x2210cca450011 0x2874004415982b2 0x87e18d80088437) (w 0x22059c0e50165 0x302c00440e781ce 0x5e60bc80088443 0x22099c1330011))) (q (q (w 0x6ac004417d82fa 0x8961db80088357 0x220a2c1450011 0x6e4004423984de) (w 0x7e00f80088373 0x2202ec05d0011 0x43c004423f96c6 0x9060728596821f)) (q (w 0x22122c0e50489 0x57c00442478522 0x7560ea800882bf 0x2211ec23d0011) (w 0x4b4004424986ba 0x7ae0f58008825b 0x220f7c1ef0011 0x1ec004402f805e)))))) (q (q (q (q (q (w 0x93615b800880f7 0x220adc15b0011 0x42400441cd839a 0x9662bf80088213) (w 0x2200cc0190011 0x41c00441fd83fa 0x4960928008820f 0x2212dc2e90011)) (q (w 0x39401f400981ae 0x35e07280de807f 0x37e2b682df0f5d 0x23ec266837700cd) (w 0x1dcc3bb876f0ee2 0x8ec41340678036 0xbac47d842f0e0a 0x106c37640e58036))) (q (q (w 0x17f42e0833f0ebe 0x97603e880a8477 0x298a12fc117019d 0xf4c00e842f01c2) (w 0xe0c41782b5176a 0x9be08b8b6b1736 0x58c139c57917b1 0x2d3408b825f04de)) (q (w 0xde40ea425f822e 0xb7c4d9801c84df 0x2e6c17d8383056a 0x3ee07d87a8803b) (w 0x1ec13ac26f0039 0x3cc159813b053a 0x6441268137044a 0x45c418425f84be)))) (q (q (q (w 0xde40f5427784be 0x4ec12f883103d7 0x25840ac425f84ee 0x9f659189c884ef) (w 0x2722140c25b0151 0x189c09b8b1b1752 0x3cc140884d0be6 0xa1611f810e8507)) (q (w 0x115c579428780be 0x1d9c143860102aa 0x9dc08a828306ea 0x8bc12586ec8507) (w 0xa0c37486f90dfa 0x3cc07d858109c6 0x92c0ad82848497 0x189c05c424b84ee))) (q (q (w 0x98442682b5149e 0x4540f7805f02aa 0xb7c313827c8173 0x6c20d8009109a) (w 0x1d6405c8a0b056a 0x4541258a13144e 0x276400d40b984be 0xe0c15a829d05be)) (q (w 0x20bc01c82fb1736 0x97c08a80b902ab 0x187c22b81ae8173 0x57c07083e507de) (w 0x74421783d306ee 0x95c1018bd90306 0x6b4551415f8092 0x83c0bd81111682))))) (q (q (q (q (w 0x3cc0678a2704ee 0x2e40b6803b02be 0x2fb43cf40b984be 0x1da407982810b7e) (w 0x57e3f58b4d1746 0x2e8c07981370565 0x2e437b87eb02be 0x17c09240b98232)) (q (w 0x54e0a98157022a 0xde421f83ad0471 0x45c4b584fd00ba 0xde400f823880bb) (w 0x148401681d5013a 0x7bc0dc81a506b6 0x7e08b813f00b2 0x3dc06d81ed0919))) (q (q (w 0x54c03689e71882 0x17cc2fd884d1186 0x20f43d782df067a 0x1de439c87fb103a) (w 0xb7c00480a8805b 0x15bc3b387f90f3a 0x7c02e8a27005a 0x46402e8a0d0172)) (q (w 0x4cc09640098172 0x8c40ae815900fe 0x7c00482b303a2 0x1e92004c0b9022e) (w 0xb63d6875f028e 0x38416f887f07c9 0xbec5cd8bb5105e 0x241c182b50036)))) (q (q (q (w 0x16608c8009169a 0x5b40b181fd04e5 0x31c05c800900b2 0x4b404281248013) (w 0xb7c3324059800a 0x2c7459a8a0b0c62 0x43c23581ef141a 0x9dc0e58085047e)) (q (w 0x1402c812f026a 0x2415a801b0086 0x1fe12280ea80db 0x72408d82b902f1) (w 0x2dfc17d409d853a 0x2bc31388988173 0x11a423783d50e42 0x19a40a880b901ea))) (q (q (w 0x4bc095824716de 0x10bc03f8c37013a 0x2ed441782df06ee 0x6c01c82fb1736) (w 0x1604036811f056a 0x20c40368b4d0012 0x73410a406d80da 0x61c0b38151015f)) (q (w 0x5b407981370082 0x10402c88308083 0x41a06dc00900da 0x2040b48831005e) (w 0x4bc095813500e2 0x1b4020816d01b6 0x1b40208a0d0012 0x6ac60b40418012))))))) (q (q (q (q (q (q (w 0x2608c80410012 0xe2020c0d90cb1 0xdb2036c11702e2 0x4ec126819104de) (w 0x74036813b03d6 0x1b409d829d00f6 0xc413a835a803b 0x93409d829d003a)) (q (w 0x1d7a00ec06d00f6 0x7dc45480a117fe 0x1eb452381fa8063 0x6c11d8641067e) (w 0x1bf41a886ec80db 0x4842c581e10062 0x6c40eb814d1152 0x56c02580870736))) (q (q (w 0x4dc0878139047e 0xad407d843d03fe 0x45c08a800901e6 0x2cc2018c01d04ee) (w 0x2a8c06a8bf50446 0x7bc107811102de 0xcd2025c1170012 0x2cc41ad813103b2)) (q (w 0x1b2038c1170252 0x6c12d884d0be6 0x1c43ac8a2704c6 0x127c01882b50096) (w 0xc600e811504ee 0x9e01380290435 0x44c09c8a3b020d 0x1c411a81231546)))) (q (q (q (w 0x42413b805d003e 0x252200fc01d0062 0x7c0aa402981be 0x56200ec01d022a) (w 0x49411c837912ce 0x2a8c5fa8348803f 0x45c107811102de 0x12e0eb81728063)) (q (w 0x12a02ec137017d 0x66c0b78aa30216 0x2cc40b681130286 0x4cc098802f004e) (w 0x7c13b8031017e 0x7e00e816d022e 0x33c05f81371061 0x7608c801f003a))) (q (q (w 0x2d0406c86591415 0x22bc52981e1021e 0xbc131821b047e 0x4d40e58b31010a) (w 0x14021805902b2 0xad400d8009022e 0x2140df4005803a 0x2cec04e8c36803f)) (q (w 0xe417d829d05be 0xad400d8043105e 0x6a2013c005003a 0x240d18151051a) (w 0xc600e81350256 0x13340378051186d 0x91c5b58b9b05be 0x2441782fb176a))))) (q (q (q (q (w 0x4ac00282b50036 0x1eb2004c01d004e 0x7c1b6404380aa 0x42401c8247047a) (w 0x14013812b0012 0x8e401c4005803a 0x5940b3808511c2 0x140b6801d02ee)) (q (w 0x72c01782008013 0x4d4018801f82b2 0x140b680090256 0x32c5b74027803a) (w 0x7c01382fb005f 0x24097812b026a 0x46400e800502da 0x93a002c3f9018e))) (q (q (w 0xb7c00940098452 0x25ac10f8aa2803b 0x9e07186c8803f 0x99413382e70679) (w 0x13e447583e48063 0x14621480948097 0x44432980b51789 0x217202ac6af0d12)) (q (w 0xae0b381650056 0x140b3807901cd 0x5ac058816680b3 0x643d4406d80f2) (w 0x1c60e3813a8033 0x1e9434083610f51 0x308400940798ebe 0x2aac38082a90ee6)))) (q (q (q (w 0x22c45482a3079e 0xad400d8a7f07f2 0x1e9203dc119000a 0x1bb43cf86a700a6) (w 0x2065f684f880a7 0x28f4382824501dd 0x160434e86f70dd2 0x7dc14d80530102)) (q (w 0x22c03d82b50036 0x464454811f000a 0x1d7c61887a480a7 0x218a03dc6a70dda) (w 0x29f403b88e51846 0x308400e408586e6 0x66415488350ee6 0x1bf43968704810f))) (q (q (w 0x1ec04280870e02 0x43c10640859152 0x7dc124808503b6 0x14c1fc82b50036) (w 0x14e0638119000a 0x189c119859d01b9 0x7a4426880f165a 0x22ac17082d901a6)) (q (w 0x1ebc51587a500f6 0x1e843cf875f0d4e 0x21604586ed0e2a 0x1acc40680311051) (w 0x218c4728a0703d2 0x213431385f300ee 0xc43bc408789f2 0x21c3b587690d46)))))) (q (q (q (q (q (w 0x17642f98627037a 0x218c27c85bd109a 0x289c00281f900ee 0x21e08c88448063) (w 0x1404580850062 0x522018c3f900a6 0xb2c2e882410002 0x2cb411988d303a6)) (q (w 0x30740f4880f0b76 0x1ec170820905b2 0x1d7c3538a2b0f4a 0x47c37687150f42) (w 0x8240404001800a 0x138c1fc8001000a 0x40438053144e 0x10a000c4e307f2))) (q (q (w 0x10e35387a501e2 0x17b44fc80510849 0x26240f483770592 0x23c454822d0086) (w 0x2fc01d817303ee 0x40b682b50092 0x31c00283f90062 0xc608e8ace8003)) (q (w 0x14603b811d012d 0x30da029c00105f5 0x14c5cd800500a2 0x28f403f40518002) (w 0x6c08c870507f2 0x1a7408f8581056a 0x1bfa029c6ff0dd2 0x402880530492)))) (q (q (q (w 0x5f2000c001182e 0x4bc0368073000e 0x1e00281870186 0x4643d683f90085) (w 0x1d7c00282b50036 0x6410c81668087 0x10e608804280a3 0x1dda029c19302c1)) (q (w 0xe0442d82dd088a 0x271c49288590806 0x9ac42f83d31556 0x17e449785f310e6) (w 0x1ee44685fb1186 0x2165e4807f1069 0x47c03d87730d6e 0x20d203dc005079e))) (q (q (w 0x1ec55586b7057a 0x29fc1fc83cf00a6 0x46445482b50036 0x14e002804309c6) (w 0x1ac43b480d90061 0x1c53f8b6b1556 0x46445482b50036 0x10c000800500a6)) (q (w 0x230c59983968063 0x17cc2fd83c71092 0x61c087833d042e 0x14106849f026e) (w 0x36420740538086 0x14c1558a191682 0x29fc00d88a9000a 0xc408c82b507f2))))) (q (q (q (q (w 0xf1c0f8822680a7 0x13f41068731093e 0x1ddc3b382bd0ef2 0x1dac35187690ede) (w 0x10c029803b0e1a 0xfe453f801b1152 0xc60188119056a 0x20bc61b837700fd)) (q (w 0x16041fc8053976a 0x1c5cd8831023e 0x46415a801b0062 0x9ac02040078002) (w 0xc650982ab1682 0x40c2f085a90065 0x30ac15780a7029e 0x47c04683bd0852))) (q (q (w 0x1444685f70b62 0x1a406282068067 0x1b5c080840507ae 0x305409b84350962) (w 0xec44cb84d30066 0x7a448b88650b62 0x79c473893703c6 0x19642f985f70382)) (q (w 0x214135888d159e 0x1604002811f01b2 0x22344258a828067 0x1aec35b86b3099a) (w 0xc600280310066 0x7c49483bd02fd 0x13f40ed8387013e 0x69c010401f800a)))) (q (q (q (w 0x1964131826916e6 0x2d0406c80050556 0xad400d8031003e 0x22a4003804307f2) (w 0xda010c1190002 0x61406c86d706ee 0x71435940318092 0x30405b84290062)) (q (w 0x40418137077a 0xc600280490086 0x15bc3fc84cd00dd 0x1240ef8a131432) (w 0x22a400380311682 0xf8c089828a8063 0x2dcc2b783e91742 0x10c0c7816d03be))) (q (q (w 0x7c5a08031000e 0x8415a83f90062 0x7e08c80070002 0x1460082b5154d) (w 0x863bb86a30076 0x8341d982f70e61 0x253c53e8a1f09fa 0x1dbc3b380210ee6)) (q (w 0x7c01d877707f2 0x10c08f81191152 0xa7459e401f800e 0x2e6c0118b6b186e) (w 0x10c00282b50036 0x4dc0174021803e 0x84011c01f0086 0x2e6a010c01f1062)))))))) (q (q (q (q (q (q (q (w 0x160415a801b00a6 0x46408f83f9003e 0x8c017c01f1062 0x121c1f486388047) (w 0xc615a816d1336 0x66c039817503e5 0x8c018812f03ca 0x7c08c8021005e)) (q (w 0x10c0008005000e 0x15c3824001818e 0x1e27e86e90dee 0xc2a00fc06901fd) (w 0x2c7406c81bb086a 0x6c50c8b410556 0xfe408c82b501e6 0x860008bf3000a))) (q (q (w 0x2fcc01080f30eb1 0x21844ad40018002 0xaa45e488230cc6 0xb5c2e140218e02) (w 0x38400989270942 0x1cbc61088130042 0x47c38087a90552 0x239c5654021800a)) (q (w 0x8e1358b2b05be 0x1cb2017c5f31591 0x1bf43808705085e 0xc6376822f0dee) (w 0x98c13480ed0cf9 0x16144c54033800a 0x179c01f841a8083 0x38408f8005109a)))) (q (q (q (w 0x1062178040807f 0x18c450b84551669 0x38421780d70c46 0x1e943ce82b50036) (w 0x47c3af879f0f5a 0x10e08c83f9000a 0x239c493803f005d 0x384002826b104e)) (q (w 0x1fc422c8b34805f 0xfc461841b1002 0x218c2f985fb109a 0x38401782df111a) (w 0x4641fc82b50036 0xbe002804304d6 0x133413583750125 0xbc3b4876f0eee))) (q (q (w 0x4641fc80050086 0xbc01880a8805f 0xbe00283f90232 0x4c22c803f024d) (w 0x208c610801b020a 0x2ff43fa880504e2 0x1c0415a8773106a 0xfe40178005023e)) (q (w 0x812009c0c70232 0xad400d8a4701c2 0x4c14d879d0ebe 0x38413d402f800a) (w 0x143bb88270ff2 0xa6c08c82b50036 0x38416f80808063 0xdec1ef8972807f))))) (q (q (q (q (w 0x1413180331602 0x116c072403389fa 0x19bc30a86231582 0x46415a801b0066) (w 0x1d9c002876f0ed2 0xad400d8031007e 0x4c017829b000a 0x8bc00380a8805f)) (q (w 0x4c08c802f0dda 0xe7c1ff818c800f 0x283c01284250982 0x26c30a86230c82) (w 0x35c03b837711ca 0x6c07082ab1432 0x1c287811f0a8a 0x1d6400983f9000a))) (q (q (w 0x4e0038a27000e 0x283458e804b1431 0x1d6415a801b01c2 0xfe40038005004b) (w 0x31c0038a270026 0x76c0a58928800f 0x40d8800509fa 0x8c010401387f2)) (q (w 0x30ba010c0e1000a 0x4a011c7a9099a 0x6c4011802f813e 0x4643d680011416) (w 0x1c1fc87a503d2 0x82018c0050ebe 0x138c15a801b005e 0xc408c800707f2)))) (q (q (q (w 0x2c7403b801c8043 0x8415a801b0556 0xc408c83f9000a 0x17cc0d88b5c803b) (w 0x27fc2b7884d0ef2 0x1d9c04c8b3f0d8a 0x1c0008005003a 0x1aa00ec0310232)) (q (w 0x73c0a440218176 0x9fc2f085d1029e 0x18c03080ad0006 0x179c129888b0592) (w 0xbfc06685f310e6 0x9a408c822f0e0a 0x138c00081b10cee 0x7a437686e3000e))) (q (q (w 0x1ba408f8a8b0dfa 0x745138005003a 0x1e02e8003818e 0x8741c8849f09e5) (w 0x221412a8ac11666 0x188c30f85a51192 0x7a4024802d1456 0x46400280030076)) (q (w 0xc3cf83f90406 0x11c21680b2803b 0x13dc12a8425084e 0x15bc56283771582) (w 0x176446485a313f2 0x16fc56185eb0bda 0x80c503811904ae 0x38400e818107f2)))))) (q (q (q (q (q (w 0x47c05f813d000a 0x1c0d980490076 0x1e0038a270006 0xf1c13c8a79183d) (w 0xe2c30182bf00f2 0x5b400283f9011e 0x1c0da803b0092 0xc05f8001018e)) (q (w 0x4dc1fc8a18803b 0xda016c003017e 0xddc58e8a1305be 0x282c016804901c2) (w 0x6d409b801d000a 0x31c01d80070002 0x82016c003017e 0x1bf4117870103d2))) (q (q (w 0x7401686ed1516 0x31c01d8007036a 0x1400182b5017e 0xbec001c001023e) (w 0x6c14e89b2800f 0x20bc15a803905be 0x860148b16803b 0x464001801d000d)) (q (w 0xc1c180031736 0x4dc0018830800f 0xc60b8007017e 0x22403686348007) (w 0x29e2003c00d0cd2 0x18940e1805f07a6 0x67c002806d02ce 0x6c00082210cd2)))) (q (q (q (w 0x71c0e589ec801b 0x34393401d8256 0x9ac00e800d80da 0x88415a800700a2) (w 0x4002819f0cd2 0x8a014c3f90006 0x1d7c3d287ad03d2 0xafc484841c8047)) (q (w 0x11a400f402d8046 0x239c36f87f90d2e 0x7c217802c803f 0x46415a801b081a) (w 0xc341fc8029000a 0xafc05282b50036 0x4dc1fc80050052 0x1640958246803f))) (q (q (w 0x40cf86690442 0xd9441740298006 0xa7400d840d00ce 0xfe40118039056a) (w 0x46400f8029057e 0x3e45cd401f800a 0xb601c882f054a 0x1e00082b5000d)) (q (w 0x2c743ac83d30425 0x1441358a0d1432 0x67c3348221000e 0x7c00280030002) (w 0x2f4c02d402f87f2 0x1034186856f0452 0x29415a801b04ba 0xbc15f83f9003e))))) (q (q (q (q (w 0x3200fc0050232 0x9ac05780010cd2 0x14334800700a2 0x5b40ce82b507f2) (w 0x360018001003e 0x29453c812f0179 0x340ca82bf05a6 0x7c0b680490076)) (q (w 0x361fc8003000a 0x1b400fc11b00e1 0x19a415a802f803a 0x20c2018c0010442) (w 0xa600180310052 0x25cc330836f0415 0x4dc27e820d087a 0x30644b440338232))) (q (q (w 0xe61348b1d0556 0x1e943408b83004d 0x15bc00440278f3e 0x260138b7304d2) (w 0x512013c03916e5 0x65c015804506f2 0x6c12e8009025e 0x408c8033056a)) (q (w 0x14014800d0006 0x24644ab400987f2 0x1e9434087ad07aa 0xcb405c400d8f3e) (w 0x2e6c0168b4d04d2 0x3409b8009105e 0xa408c82b50036 0x6a006c00507f2)))) (q (q (q (w 0x26ac010807d0082 0x2c5c59b81f5056a 0xfe40048119001a 0x9a45bb40098052) (w 0x2dd4505400d805a 0xb2c2f585d904a6 0x17c026813b053a 0x594015816701a2)) (q (w 0xec097813703d2 0x240ca82d302da 0xc00283f90052 0x1406480228013) (w 0x2400081190362 0x212c26040218006 0x1a3c266888d06ee 0x1a5c34981b7182a))) (q (q (w 0x209c1b088348047 0x59c074801c8053 0x40d181dd14a6 0x20fc2e785a68057) (w 0xf040488393006a 0x1cdc1eb84d3046e 0x30840f381e315e2 0x16b400b825304a2)) (q (w 0x17e44398917125e 0x1401489690be6 0x1dba00bc00101fa 0x5c3b98777079a) (w 0x6c42c082bf0046 0x842718119000a 0xac02f801b07f2 0xc0048001056a))))))) (q (q (q (q (q (w 0x4c1218880802f 0x2408c83f9002e 0x14400c88148027 0xc5200bc1a303ba) (w 0xda41f382ed0896 0xfe40068b468033 0x140d881190026 0x1d62006c0010012)) (q (w 0x4640188a0b004e 0x34001800507f2 0xcea006c00d1062 0x59414e80d112fa) (w 0x1442e801d028a 0x305454b868e8027 0xd8436b40238d26 0x9e02481890db6))) (q (q (w 0x94c068805f14a5 0xddc32085a5006e 0x1a4c60a868f0046 0x6c402482bf004e) (w 0xfe401082df0002 0x4dc05b803b000a 0x3400180090232 0xc00481a30032)) (q (w 0x269400f40198002 0x7743348831003a 0x15bc055401d8002 0xb7c014401f80ea) (w 0x9640748013036e 0x7740158119003e 0x5c01d80490346 0x7415f83f90002)))) (q (q (q (w 0xc004800d0032 0x4e00c8831000a 0x6400e801f1415 0x4c00081b5001a) (w 0xe06380030012 0x444112400981e6 0x40018653016a 0x240128a26801b)) (q (w 0x2fcc1fc8119000a 0x13340a040138006 0x1450c82ab163a 0x3200bc00317e6) (w 0x284a006c00304c2 0x28345b982ab01fe 0x240018bf308d6 0x13342ee4019800a))) (q (q (w 0x2dcc50c82ab04da 0x760018bf3000a 0x4a00fc2610005 0x4e006801f0a5a) (w 0x2c741a584cd0c5d 0x1d641fc8a0d1432 0x1c15a801b0232 0x24235800517e6)) (q (w 0x1e001801304c2 0xfe412e822b0031 0x9840048007056a 0x20c2003c0050006) (w 0x6745f98669005e 0xad400080030342 0x284c03480168033 0x46400bc00516e6))))) (q (q (q (q (w 0x12400c80a507f2 0x1e0098009000e 0x245f980311061 0x286200cc0130006) (w 0x245068b7317ca 0x2fcc00d800504c2 0x6415a811907f2 0x44400140098006)) (q (w 0x7c0c584da803f 0xa2405a80190012 0x4c13081a1000e 0x72003c0030002) (w 0x4645098b1d07ae 0x289c5b9806507f2 0x14001800d01e6 0x108c05a8224800b))) (q (q (w 0xc0038111036a 0x152002c0050002 0x3cc32980b50e76 0xc08880fd011a) (w 0xf5c00b40098002 0x6c002803d07f2 0x3cc5098b7317e6 0x40038009056a)) (q (w 0x3c027400d8006 0xf8421180b50422 0xfe4004803d001a 0x40038111019e) (w 0xd64000c003000a 0x1600580008007 0x2003c0110001 0x1c00280a3002a)))) (q (w 0x44f6810c800b 0x280070006 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h55 h59 h61 h94 h95 h109 h123 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575935 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4135,(R u1 Z12 1),(R u1 Z12 1)⟩,Z970,(R u34 Z2125 34),Z3632⟩,⟨Z334,Z1215,Z2374,Z3903⟩,⟨Z588,Z1447,Z2783,Z3977⟩,⟨Z787,(R u34 Z1813 34),Z3177,Z4054⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4153,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1051,(R (R Z2191 u47 47) u59 59),Z3722⟩,⟨Z402,Z1260,Z2513,Z3922⟩,⟨Z630,(R u94 Z1536 94),(R (R Z2910 u119 119) u128 128),(R Z3997 u109 109)⟩,⟨Z809,(R u34 Z1910 34),Z3335,Z4071⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1109 82),Z2250,Z3792⟩,⟨(R u65 Z449 65),Z1341,(R (R Z2619 u55 55) u59 59),Z3942⟩,⟨(R Z695 u30 30),(R (R Z1631 u31 31) u64 64),(R u127 (R u123 Z3045 123) 127),Z4019⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3467,Z4092⟩⟩,⟨⟨Z303,(R (R Z1181 u95 95) u119 119),Z2329,Z3860⟩,⟨Z531,Z1402,Z2697,Z3960⟩,⟨(R Z771 u95 95),(R u98 Z1731 98),(R (R Z3094 u59 59) u64 64),Z4036⟩,⟨Z917,Z2053,Z3559,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4139,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z985 18),(R u98 Z2148 98),Z3665⟩,⟨(R Z349 u103 103),Z1222,Z2435,(R Z3908 u109 109)⟩,⟨Z603,(R u94 Z1478 94),Z2794,Z3981⟩,⟨Z791,(R u98 Z1837 98),(R u94 Z3221 94),Z4058⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4157,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1065,Z2223,Z3760⟩,⟨(R u1 Z415 1),Z1282,Z2539,Z3926⟩,⟨Z643,(R u94 Z1541 94),(R u61 Z2930 61),Z4005⟩,⟨Z813,(R u34 Z1924 34),Z3355,Z4075⟩⟩,⟨⟨(R u65 Z221 65),(R u94 (R u82 Z1120 82) 94),Z2261,Z3823⟩,⟨Z472,(R (R Z1366 u31 31) u59 59),(R u123 Z2635 123),Z3946⟩,⟨(R u94 Z716 94),(R (R Z1657 u95 95) u128 128),(R u127 (R u123 Z3055 123) 127),(R Z4024 u109 109)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z2013 39),Z3496,Z4096⟩⟩,⟨⟨(R u39 Z310 39),Z1190,Z2333,Z3866⟩,⟨Z543,Z1413,(R u61 Z2720 61),Z3964⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1737 98),(R Z3123 u128 128),Z4041⟩,⟨Z935,Z2057,Z3575,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4144,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1000 82),(R u98 Z2157 98),Z3684⟩,⟨Z378,Z1227,(R (R Z2460 u47 47) u64 64),Z3913⟩,⟨Z616,(R u94 Z1527 94),(R (R Z2880 u55 55) u64 64),Z3985⟩,⟨Z795,Z1852,Z3318,Z4062⟩⟩,⟨⟨⟨Z139,Z4161,Z139,Z139⟩,Z1075,Z2230,Z3764⟩,⟨(R u1 Z423 1),(R u18 Z1297 18),(R u34 (R u18 Z2561 18) 34),Z3931⟩,⟨Z650,(R u94 Z1547 94),(R Z2963 u125 125),Z4010⟩,⟨Z817,(R u98 Z1938 98),Z3434,Z4081⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1153 u31 31) u55 55),Z2268,Z3830⟩,⟨Z512,(R u123 Z1383 123),Z2655,(R Z3951 u109 109)⟩,⟨Z726,(R u34 (R u1 Z1668 1) 34),(R u127 (R u123 Z3062 123) 127),Z4028⟩,⟨(R u18 Z896 18),(R u39 Z2018 39),Z3521,Z4100⟩⟩,⟨⟨Z317,Z1199,Z2343,Z3881⟩,⟨Z550,Z1432,(R (R Z2750 u119 119) u125 125),Z3968⟩,⟨Z779,(R u98 (R Z1745 u66 66) 98),(R u63 (R u61 Z3128 61) 63),Z4045⟩,⟨Z948,Z2065,Z3613,(R Z4127 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4148,Z88,Z88⟩,(R u82 Z1011 82),(R u98 Z2163 98),Z3706⟩,⟨Z386,Z1232,(R (R Z2484 u111 111) u128 128),Z3917⟩,⟨Z620,(R u94 Z1532 94),Z2898,Z3991⟩,⟨Z805,Z1877,Z3325,Z4066⟩⟩,⟨⟨⟨Z175,Z4165,Z175,Z175⟩,(R u18 Z1089 18),Z2236,Z3784⟩,⟨(R u65 Z437 65),(R u94 (R u82 Z1325 82) 94),(R u98 (R u82 Z2587 82) 98),Z3937⟩,⟨(R Z666 u109 109),Z1623,Z2992,Z4015⟩,⟨Z822,(R u98 Z1948 98),Z3460,Z4085⟩⟩,⟨⟨Z261,(R Z1176 u95 95),(R u61 Z2286 61),Z3848⟩,⟨Z522,Z1397,Z2680,Z3956⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 (R u65 Z1695 65) 98),Z3086,Z4032⟩,⟨(R u82 Z907 82),Z2025,Z3540,Z4115⟩⟩,⟨⟨Z328,Z1211,Z2368,Z3899⟩,⟨Z557,Z1439,Z2768,Z3973⟩,⟨Z783,(R u39 Z1764 39),(R u63 (R u61 Z3138 61) 63),Z4049⟩,⟨Z953,Z2089,Z3617,(R Z4131 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4136,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z973 18),(R u34 Z2128 34),Z3635⟩,⟨Z340,Z1216,Z2375,Z3904⟩,⟨Z590,(R u61 Z1465 61),Z2787,Z3978⟩,⟨Z788,(R u34 Z1814 34),(R u61 Z3182 61),(R Z4055 u109 109)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4154,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1053,(R (R Z2193 u47 47) u59 59),Z3724⟩,⟨Z403,Z1273,Z2525,Z3923⟩,⟨Z632,(R u94 Z1538 94),Z2912,(R Z3998 u109 109)⟩,⟨Z810,(R u34 Z1911 34),Z3337,Z4072⟩⟩,⟨⟨(R u1 Z211 1),(R u94 (R u82 Z1113 82) 94),Z2254,Z3799⟩,⟨Z455,Z1349,(R (R Z2620 u55 55) u59 59),Z3943⟩,⟨(R u94 Z703 94),(R (R Z1632 u30 30) u64 64),(R u127 (R u123 Z3049 123) 127),Z4020⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3488,Z4093⟩⟩,⟨⟨Z306,Z1182,Z2330,Z3861⟩,⟨Z532,Z1403,Z2700,Z3961⟩,⟨(R Z772 u111 111),(R u98 Z1732 98),(R (R Z3096 u59 59) u64 64),Z4037⟩,⟨Z922,Z2054,Z3560,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4140,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z986 18),(R u98 Z2151 98),Z3670⟩,⟨(R Z352 u103 103),Z1224,(R (R Z2456 u47 47) u64 64),Z3909⟩,⟨Z612,(R u94 Z1479 94),Z2804,Z3982⟩,⟨Z792,(R u98 Z1838 98),(R u94 Z3223 94),Z4059⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4158,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1069,Z2224,Z3761⟩,⟨(R u1 Z417 1),Z1285,(R u34 (R u18 Z2551 18) 34),Z3927⟩,⟨Z645,(R u94 Z1542 94),(R u123 Z2940 123),Z4006⟩,⟨Z814,(R u98 Z1932 98),Z3359,Z4076⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1121 82),Z2262,Z3826⟩,⟨Z486,(R (R Z1367 u31 31) u59 59),Z2647,Z3947⟩,⟨Z719,Z1659,(R u127 (R u123 Z3056 123) 127),Z4025⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z2014 39),Z3505,Z4097⟩⟩,⟨⟨Z314,Z1191,Z2339,Z3868⟩,⟨Z544,Z1423,Z2732,Z3965⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1739 98),(R u63 (R u61 Z3125 61) 63),Z4042⟩,⟨Z937,(R Z2059 u103 103),Z3577,(R Z4124 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4145,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1007 82),(R u98 Z2158 98),Z3686⟩,⟨Z379,Z1228,Z2472,Z3914⟩,⟨Z617,(R u94 Z1528 94),(R (R Z2881 u55 55) u64 64),Z3986⟩,⟨Z796,(R u39 Z1854 39),Z3321,Z4063⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4162,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1077 18),Z2231,Z3765⟩,⟨(R u1 Z424 1),(R u18 Z1303 18),(R u98 (R u82 Z2577 82) 98),Z3934⟩,⟨Z652,(R u94 Z1551 94),Z2965,Z4011⟩,⟨Z818,(R u98 Z1942 98),Z3439,Z4082⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1154 u31 31) u55 55),Z2273,Z3831⟩,⟨Z518,(R Z1388 u95 95),Z2664,Z3952⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),(R u127 (R u123 Z3063 123) 127),Z4029⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z2019 39),Z3525,Z4101⟩⟩,⟨⟨(R u39 Z318 39),Z1200,Z2344,Z3895⟩,⟨Z551,Z1433,(R (R Z2752 u119 119) u125 125),Z3970⟩,⟨Z780,Z1746,(R u63 (R u61 Z3135 61) 63),Z4046⟩,⟨Z949,Z2068,Z3614,(R Z4128 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4150,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1021,Z2166,Z3716⟩,⟨Z387,Z1234,(R (R Z2485 u111 111) u128 128),Z3918⟩,⟨Z621,(R u94 Z1533 94),(R (R Z2906 u119 119) u128 128),Z3992⟩,⟨Z806,(R (R Z1900 u103 103) u109 109),Z3327,Z4068⟩⟩,⟨⟨⟨Z184,Z4166,Z184,Z184⟩,(R u18 Z1095 18),Z2240,Z3787⟩,⟨(R u65 Z443 65),(R u94 (R u82 Z1331 82) 94),Z2594,Z3938⟩,⟨(R Z669 u109 109),(R (R (R Z1628 u30 30) u31 31) u64 64),Z2997,Z4016⟩,⟨Z823,(R u98 Z1949 98),Z3463,Z4086⟩⟩,⟨⟨Z275,(R (R Z1177 u95 95) u119 119),(R u61 Z2293 61),Z3849⟩,⟨Z524,Z1398,Z2691,Z3957⟩,⟨Z751,(R u34 Z1723 34),Z3091,Z4033⟩,⟨(R u82 Z909 82),Z2031,Z3542,Z4116⟩⟩,⟨⟨Z329,Z1212,Z2369,Z3900⟩,⟨Z562,Z1440,Z2778,Z3974⟩,⟨Z784,Z1799,(R u63 (R u61 Z3139 61) 63),Z4050⟩,⟨Z962,(R Z2112 u109 109),Z3618,(R Z4132 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4137,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z981 18),(R u34 Z2137 34),Z3639⟩,⟨Z343,Z1217,(R Z2377 u109 109),Z3905⟩,⟨Z595,(R u61 Z1466 61),Z2788,Z3979⟩,⟨Z789,(R u34 Z1815 34),(R u61 Z3183 61),Z4056⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4155,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1063,(R (R Z2195 u47 47) u59 59),Z3756⟩,⟨Z404,Z1274,Z2537,Z3924⟩,⟨Z633,(R u94 Z1539 94),(R u61 Z2918 61),Z3999⟩,⟨Z811,(R u34 Z1917 34),Z3339,Z4073⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1114 82),Z2255,Z3811⟩,⟨Z460,(R (R Z1363 u31 31) u59 59),(R u123 Z2622 123),Z3944⟩,⟨Z704,(R u94 Z1643 94),(R u127 (R u123 Z3050 123) 127),Z4021⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3491,Z4094⟩⟩,⟨⟨Z308,Z1184,Z2331,Z3862⟩,⟨Z539,Z1404,(R u61 Z2705 61),Z3962⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1735 98),(R u123 Z3100 123),Z4039⟩,⟨Z926,Z2055,Z3561,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4141,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z997 82),(R u98 Z2152 98),Z3680⟩,⟨Z353,Z1225,(R (R Z2458 u47 47) u64 64),Z3911⟩,⟨Z613,(R u94 Z1481 94),Z2805,Z3983⟩,⟨Z793,(R u98 Z1839 98),(R (R Z3224 u125 125) u128 128),Z4060⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4159,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1070,Z2226,Z3762⟩,⟨(R u1 Z420 1),(R u18 Z1290 18),(R u34 (R u18 Z2557 18) 34),Z3929⟩,⟨Z646,(R u94 Z1545 94),(R u123 Z2941 123),Z4008⟩,⟨Z815,(R u98 Z1936 98),Z3395,Z4077⟩⟩,⟨⟨(R u65 Z232 65),Z1129,Z2266,Z3828⟩,⟨Z497,Z1370,Z2652,Z3948⟩,⟨Z724,(R u34 (R u1 Z1663 1) 34),(R u127 (R u123 Z3057 123) 127),Z4026⟩,⟨(R u18 Z891 18),(R u39 Z2016 39),Z3506,Z4098⟩⟩,⟨⟨(R u39 Z315 39),Z1192,Z2341,Z3872⟩,⟨Z545,Z1426,(R (R Z2747 u119 119) u125 125),Z3966⟩,⟨Z777,(R u98 Z1740 98),(R u63 (R u61 Z3126 61) 63),Z4043⟩,⟨Z938,(R Z2060 u103 103),Z3578,(R Z4125 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4146,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1008 82),(R u98 Z2160 98),Z3688⟩,⟨Z383,Z1229,Z2476,Z3915⟩,⟨Z618,(R u94 Z1529 94),(R (R Z2883 u55 55) u64 64),Z3987⟩,⟨Z797,(R u39 Z1866 39),Z3323,Z4064⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4163,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1082 18),Z2233,Z3773⟩,⟨(R u1 Z426 1),(R u82 Z1316 82),(R u98 (R u82 Z2583 82) 98),Z3935⟩,⟨Z656,(R u94 Z1552 94),Z2977,Z4012⟩,⟨Z820,(R u98 Z1943 98),Z3449,(R Z4083 u109 109)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1155 u31 31) u55 55),(R u61 Z2282 61),Z3832⟩,⟨Z519,Z1394,Z2673,Z3954⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 (R u65 Z1692 65) 98),(R u123 Z3068 123),Z4030⟩,⟨(R u82 Z901 82),(R u39 Z2020 39),Z3536,Z4102⟩⟩,⟨⟨(R u39 Z319 39),Z1202,Z2345,Z3896⟩,⟨Z555,Z1437,Z2753,(R Z3971 u109 109)⟩,⟨Z781,(R u39 Z1751 39),(R u63 (R u61 Z3136 61) 63),Z4047⟩,⟨Z950,Z2076,Z3615,(R Z4129 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4151,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1023,Z2170,Z3719⟩,⟨Z388,Z1235,(R (R Z2486 u111 111) u128 128),Z3919⟩,⟨Z622,(R u94 Z1534 94),(R (R Z2907 u119 119) u128 128),Z3995⟩,⟨Z807,Z1905,Z3328,(R Z4069 u109 109)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4167,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1103 82),Z2241,Z3789⟩,⟨(R u65 Z446 65),(R u94 (R u82 Z1332 82) 94),(R (R Z2615 u55 55) u59 59),Z3939⟩,⟨Z671,(R (R (R Z1629 u30 30) u31 31) u64 64),Z2998,Z4017⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1950 98),Z3464,Z4090⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1179 u95 95) u119 119),(R u61 Z2295 61),Z3854⟩,⟨Z528,Z1400,Z2692,Z3958⟩,⟨Z752,(R u34 (R Z1729 u2 2) 34),(R (R Z3092 u59 59) u64 64),Z4034⟩,⟨(R u82 Z912 82),Z2051,Z3543,Z4117⟩⟩,⟨⟨Z331,Z1213,Z2370,Z3901⟩,⟨Z565,Z1443,Z2781,Z3975⟩,⟨Z785,(R u34 Z1800 34),(R u63 (R u61 Z3140 61) 63),Z4051⟩,⟨Z967,Z2117,Z3619,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4138,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z984 18),(R u98 Z2145 98),Z3641⟩,⟨(R Z348 u103 103),Z1218,(R Z2380 u109 109),Z3907⟩,⟨Z602,(R u61 Z1467 61),Z2793,Z3980⟩,⟨Z790,(R u98 Z1836 98),(R u61 Z3185 61),Z4057⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4156,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1064,(R (R Z2196 u47 47) u59 59),Z3758⟩,⟨(R u1 Z414 1),Z1280,Z2538,Z3925⟩,⟨Z634,(R u94 Z1540 94),(R u61 Z2919 61),Z4000⟩,⟨Z812,(R u34 Z1922 34),Z3352,Z4074⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1115 82),Z2256,Z3813⟩,⟨Z471,(R (R Z1364 u31 31) u59 59),Z2624,Z3945⟩,⟨(R u94 Z705 94),(R u94 Z1646 94),(R u127 (R u123 Z3051 123) 127),Z4023⟩,⟨(R u82 (R u65 Z862 65) 82),Z2011,Z3493,Z4095⟩⟩,⟨⟨(R u39 Z309 39),Z1187,Z2332,Z3864⟩,⟨Z541,Z1406,(R u61 Z2708 61),Z3963⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1736 98),(R u123 Z3106 123),(R Z4040 u109 109)⟩,⟨Z934,Z2056,Z3572,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4142,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z998 82),(R u98 Z2154 98),Z3683⟩,⟨Z377,Z1226,(R (R Z2459 u47 47) u64 64),Z3912⟩,⟨Z615,(R (R Z1499 u95 95) u125 125),Z2859,Z3984⟩,⟨Z794,(R u98 Z1840 98),Z3317,Z4061⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4160,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1072,Z2229,Z3763⟩,⟨(R u1 Z421 1),(R u18 Z1296 18),(R u34 (R u18 Z2560 18) 34),(R Z3930 u109 109)⟩,⟨Z647,(R u94 Z1546 94),(R u123 Z2953 123),Z4009⟩,⟨Z816,(R u98 Z1937 98),Z3397,Z4078⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1151 u31 31) u55 55),Z2267,Z3829⟩,⟨(R Z510 u66 66),(R u123 Z1371 123),Z2653,Z3950⟩,⟨Z725,(R u34 (R u1 Z1666 1) 34),(R u127 (R u123 Z3061 123) 127),Z4027⟩,⟨(R u18 Z894 18),(R u39 Z2017 39),Z3517,Z4099⟩⟩,⟨⟨(R u39 Z316 39),Z1197,Z2342,Z3875⟩,⟨Z546,Z1428,(R (R Z2748 u119 119) u125 125),Z3967⟩,⟨Z778,(R u98 Z1742 98),(R u63 (R u61 Z3127 61) 63),Z4044⟩,⟨Z940,Z2064,Z3579,(R Z4126 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4147,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1009 82),(R u98 Z2161 98),Z3704⟩,⟨Z384,Z1231,(R (R Z2482 u111 111) u128 128),Z3916⟩,⟨Z619,(R u94 Z1530 94),(R (R Z2884 u55 55) u64 64),Z3988⟩,⟨Z804,(R u39 Z1867 39),Z3324,Z4065⟩⟩,⟨⟨⟨Z173,Z4164,Z173,Z173⟩,(R u18 Z1083 18),Z2235,Z3774⟩,⟨(R u65 Z434 65),(R u94 (R u82 Z1319 82) 94),(R u98 (R u82 Z2586 82) 98),Z3936⟩,⟨Z658,Z1606,Z2990,Z4014⟩,⟨Z821,(R u98 Z1944 98),Z3452,(R Z4084 u109 109)⟩⟩,⟨⟨Z249,Z1158,(R u61 Z2284 61),Z3842⟩,⟨Z521,Z1395,Z2679,Z3955⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 (R u65 Z1694 65) 98),Z3071,Z4031⟩,⟨(R u82 Z906 82),(R u39 Z2021 39),Z3539,(R Z4114 u109 109)⟩⟩,⟨⟨(R u39 Z320 39),Z1210,Z2367,Z3897⟩,⟨Z556,Z1438,Z2767,Z3972⟩,⟨Z782,(R u39 Z1763 39),(R u63 (R u61 Z3137 61) 63),Z4048⟩,⟨Z951,Z2077,Z3616,(R Z4130 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4152,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1048,Z2172,Z3721⟩,⟨Z401,Z1247,Z2488,Z3921⟩,⟨Z628,(R u94 Z1535 94),(R (R Z2909 u119 119) u128 128),Z3996⟩,⟨Z808,(R u34 Z1906 34),Z3333,Z4070⟩⟩,⟨⟨(R u1 Z205 1),(R u94 (R u82 Z1107 82) 94),Z2242,Z3791⟩,⟨(R u65 Z447 65),(R u82 Z1334 82),(R (R Z2616 u55 55) u59 59),Z3940⟩,⟨(R Z694 u30 30),(R (R (R Z1630 u30 30) u31 31) u64 64),Z3015,Z4018⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3465,Z4091⟩⟩,⟨⟨Z300,(R (R Z1180 u95 95) u119 119),(R u61 Z2296 61),Z3858⟩,⟨Z529,Z1401,Z2694,Z3959⟩,⟨Z761,(R u98 Z1730 98),(R (R Z3093 u59 59) u64 64),Z4035⟩,⟨(R u82 (R Z916 u66 66) 82),Z2052,Z3553,Z4118⟩⟩,⟨⟨Z332,Z1214,Z2371,Z3902⟩,⟨Z574,Z1445,Z2782,Z3976⟩,⟨Z786,(R u34 Z1803 34),(R u61 Z3149 61),Z4052⟩,⟨Z969,(R u34 Z2119 34),Z3620,Z4134⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
